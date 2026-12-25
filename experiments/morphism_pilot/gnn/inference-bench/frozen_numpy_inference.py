import argparse
import collections
import gzip
import hashlib
import io
import json
import math
import pickle
import random
import statistics
import time
import zipfile
from dataclasses import dataclass
from pathlib import Path

import numpy as np
from scipy.special import erf, expit
from threadpoolctl import threadpool_limits, threadpool_info


class FloatStorage:
    pass


def rebuild_tensor(storage, offset, shape, stride, *unused):
    if not isinstance(storage, np.ndarray) or storage.dtype != np.dtype("float32"):
        raise ValueError("unsupported tensor storage")
    shape, stride = tuple(shape), tuple(stride)
    if len(shape) != len(stride) or any(type(x) is not int or x < 0 for x in (*shape, *stride, offset)):
        raise ValueError("invalid tensor extent")
    last = offset + sum((a-1)*b for a,b in zip(shape,stride) if a)
    if last >= storage.size:
        raise ValueError("tensor extent exceeds storage")
    return np.ndarray(shape, dtype=np.float32, buffer=storage,
                      offset=offset*4, strides=tuple(x*4 for x in stride)).copy()


class NarrowReader(pickle.Unpickler):
    def __init__(self, data, archive, root):
        super().__init__(io.BytesIO(data))
        self.archive = archive
        self.root = root
        self.storages = {}
        self.allowed = {("collections", "OrderedDict"): collections.OrderedDict,
                        ("torch._utils", "_rebuild_tensor_v2"): rebuild_tensor,
                        ("torch", "FloatStorage"): FloatStorage}

    def find_class(self, module, name):
        if (module,name) not in self.allowed:
            raise pickle.UnpicklingError(f"unapproved checkpoint global: {module}.{name}")
        return self.allowed[(module,name)]

    def persistent_load(self, token):
        if not isinstance(token,tuple) or len(token)!=5:
            raise ValueError("unsupported checkpoint storage token")
        tag, kind, key, location, count = token
        if tag!="storage" or kind is not FloatStorage or location!="cpu" or not str(key).isdigit():
            raise ValueError("only float32 CPU storage supported")
        if type(count) is not int or not 0<count<10_000_000:
            raise ValueError("invalid storage size")
        if key not in self.storages:
            raw=self.archive.read(self.root+"data/"+str(key))
            if len(raw)!=count*4:
                raise ValueError("storage size mismatch")
            self.storages[key]=np.frombuffer(raw,dtype="<f4")
        return self.storages[key]


def load_checkpoint(path):
    raw=Path(path).read_bytes()
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        if "checkpoint.pt" in z.namelist():
            raw=z.read("checkpoint.pt")
    digest=hashlib.sha256(raw).hexdigest()
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names=[n for n in z.namelist() if n.endswith("/data.pkl")]
        if len(names)!=1 or sum(x.file_size for x in z.infolist())>100_000_000:
            raise ValueError("unsupported artifact")
        root=names[0][:-len("data.pkl")]
        if z.read(root+"byteorder")!=b"little":
            raise ValueError("unsupported checkpoint endian")
        data=NarrowReader(z.read(names[0]),z,root).load()
    if set(data)!={"config","state_dict"}:
        raise ValueError("unsupported checkpoint fields")
    weights=data["state_dict"]
    if not all(isinstance(v,np.ndarray) and v.dtype==np.float32 and np.isfinite(v).all() for v in weights.values()):
        raise ValueError("invalid model weights")
    return data["config"],weights,digest


@dataclass
class Graph:
    id: str
    x: np.ndarray
    edges: np.ndarray

    @staticmethod
    def from_record(record):
        x=np.asarray(record["nodes"],dtype=np.float32)
        edges=np.asarray(record["edges"],dtype=np.int64).reshape(-1,3)
        if x.ndim!=2 or x.shape[1]!=32 or not len(x) or not np.isfinite(x).all():
            raise ValueError("bad node features")
        role=x[:,16:19]
        if not np.all((role==0)|(role==1)) or not np.all(role.sum(1)==1):
            raise ValueError("bad node roles")
        if len(edges) and (edges[:,:2].min()<0 or edges[:,:2].max()>=len(x) or
                           edges[:,2].min()<0 or edges[:,2].max()>=16):
            raise ValueError("bad edge")
        return Graph(str(record.get("id","")),x,edges)


@dataclass
class Prepared:
    x: np.ndarray
    src: np.ndarray
    dst: np.ndarray
    rel: np.ndarray
    role: np.ndarray
    hist: np.ndarray


def prepare(g, sorted_edges):
    src=np.concatenate((g.edges[:,0],g.edges[:,1]))
    dst=np.concatenate((g.edges[:,1],g.edges[:,0]))
    rel=np.concatenate((g.edges[:,2],g.edges[:,2]+16))
    if sorted_edges and len(dst):
        order=np.argsort(dst,kind="stable")
        src,dst,rel=src[order],dst[order],rel[order]
    hist=np.bincount(rel,minlength=32).astype(np.float32)
    return Prepared(g.x,src,dst,rel,g.x[:,16:19].argmax(1),hist)


def gelu(x):
    return x*np.float32(.5)*(np.float32(1)+erf(x*np.float32(.7071067811865476)))


def norm(x,w,b):
    shift=x-x.mean(1,keepdims=True)
    return shift/np.sqrt((shift*shift).mean(1,keepdims=True)+np.float32(1e-5))*w+b


def lin(x,w,b=None):
    y=x@w.T
    return y if b is None else y+b


def pool(h, groups, count, fast):
    sizes=np.bincount(groups,minlength=count).astype(np.float32)
    sums=np.zeros((count,h.shape[1]),np.float32)
    maxima=np.full_like(sums,-np.inf)
    if fast:
        order=np.argsort(groups,kind="stable")
        labels=groups[order]
        starts=np.r_[0,np.flatnonzero(labels[1:]!=labels[:-1])+1]
        sorted_h=h[order]
        sums[labels[starts]]=np.add.reduceat(sorted_h,starts,axis=0)
        maxima[labels[starts]]=np.maximum.reduceat(sorted_h,starts,axis=0)
    else:
        np.add.at(sums,groups,h)
        np.maximum.at(maxima,groups,h)
    maxima[~np.isfinite(maxima)]=0
    return np.concatenate((sums/np.maximum(sizes[:,None],1),maxima),axis=1),sizes


class FrozenModel:
    def __init__(self,config,weights):
        self.hidden=int(config["hidden"])
        self.layers=int(config["layers"])
        self.w=weights
        self.hist=weights["head.0.weight"].shape[1]==12*self.hidden+4+32
        if not self.hist and weights["head.0.weight"].shape[1]!=12*self.hidden+4:
            raise ValueError("unknown architecture head")
        self.gain=[1+np.tanh(weights[f"layers.{i}.relation_gain.weight"]) for i in range(self.layers)]
        self.node_cache={}
        self.node_cache_limit=100000

    def enc(self,x):
        w=self.w
        x=(x-w["feature_mean"])/w["feature_std"]
        return norm(gelu(lin(x,w["encoder.0.weight"],w["encoder.0.bias"])),
                    w["encoder.2.weight"],w["encoder.2.bias"])

    def encode_cached(self,x):
        x=np.ascontiguousarray(x,dtype=np.float32)
        blob=x.view(np.dtype((np.void,x.shape[1]*4))).reshape(-1)
        _,idx,inv=np.unique(blob,return_index=True,return_inverse=True)
        unique=x[idx]
        out=np.empty((len(unique),self.hidden),np.float32)
        missing=[]
        keys=[]
        for i,row in enumerate(unique):
            key=row.tobytes()
            if key in self.node_cache:
                out[i]=self.node_cache[key]
            else:
                missing.append(i)
                keys.append(key)
        if missing:
            values=self.enc(unique[missing])
            out[missing]=values
            if len(self.node_cache)+len(keys)>self.node_cache_limit:
                self.node_cache.clear()
            for key,v in zip(keys,values):
                self.node_cache[key]=v.copy()
        return out[inv]

    def forward(self, prepared, fast=False, cached_nodes=False):
        if not prepared:
            return np.empty(0,np.float32)
        counts=np.array([len(p.x) for p in prepared],dtype=np.int64)
        offsets=np.r_[0,np.cumsum(counts[:-1])]
        x=np.concatenate([p.x for p in prepared])
        graph=np.repeat(np.arange(len(prepared)),counts)
        roles=np.concatenate([p.role for p in prepared])
        h=self.encode_cached(x) if cached_nodes else self.enc(x)
        if self.layers:
            src=np.concatenate([p.src+offset for p,offset in zip(prepared,offsets)])
            dst=np.concatenate([p.dst+offset for p,offset in zip(prepared,offsets)])
            rel=np.concatenate([p.rel for p in prepared])
            if fast and len(dst):
                if np.any(dst[1:]<dst[:-1]):
                    order=np.argsort(dst,kind="stable")
                    src,dst,rel=src[order],dst[order],rel[order]
                starts=np.r_[0,np.flatnonzero(dst[1:]!=dst[:-1])+1]
                unique=dst[starts]
            degree=np.maximum(np.bincount(dst,minlength=len(x)),1).astype(np.float32)[:,None]
            for i in range(self.layers):
                a=f"layers.{i}."
                gain=self.gain[i] if fast else 1+np.tanh(self.w[a+"relation_gain.weight"])
                msg=lin(h,self.w[a+"message.weight"])[src]*gain[rel]+self.w[a+"relation_bias.weight"][rel]
                agg=np.zeros_like(h)
                if fast:
                    if len(dst):
                        agg[unique]=np.add.reduceat(msg,starts,axis=0)
                else:
                    np.add.at(agg,dst,msg)
                update=gelu(lin(np.concatenate((h,agg/degree),axis=1),self.w[a+"update.weight"],self.w[a+"update.bias"]))
                h=norm(h+update,self.w[a+"norm.weight"],self.w[a+"norm.bias"])
        n=len(prepared)
        role, sizes=pool(h,graph*3+roles,n*3,fast)
        role=role.reshape(n,3,-1)
        source,target,mapping=role[:,0],role[:,1],role[:,2]
        globally,total=pool(h,graph,n,fast)
        features=[source,target,mapping,np.abs(source-target),source*target,globally,
                  np.log1p(sizes.reshape(n,3)),np.log1p(total[:,None])]
        if self.hist:
            features.append(np.log1p(np.stack([p.hist for p in prepared])))
        vector=np.concatenate(features,axis=1)
        w=self.w
        y=gelu(lin(vector,w["head.0.weight"],w["head.0.bias"]))
        y=gelu(lin(y,w["head.3.weight"],w["head.3.bias"]))
        return expit(lin(y,w["head.5.weight"],w["head.5.bias"]).reshape(-1))

    def clear_cache(self):
        self.node_cache.clear()


class NumpyFrontierRanker:
    def __init__(self,model,batch_size=32,cache_capacity=8192,cached_nodes=True):
        self.model=model
        self.batch_size=batch_size
        self.capacity=cache_capacity
        self.cached_nodes=cached_nodes
        self.cache=collections.OrderedDict()

    def score_frontier(self,graphs):
        start=time.perf_counter()
        values=[None]*len(graphs)
        pending=[]
        lookup={}
        hits=duplicates=0
        for i,g in enumerate(graphs):
            key=(g.x.shape,g.x.tobytes(),g.edges.tobytes()) if self.capacity else None
            if self.capacity and key in self.cache:
                values[i]=self.cache[key]
                self.cache.move_to_end(key)
                hits+=1
            elif self.capacity and key in lookup:
                lookup[key].append(i)
                duplicates+=1
            else:
                ids=[i]
                if self.capacity:
                    lookup[key]=ids
                pending.append((g,key,ids))
        prep_start=time.perf_counter()
        model_ms=0.
        for begin in range(0,len(pending),self.batch_size):
            block=pending[begin:begin+self.batch_size]
            data=[prepare(g,True) for g,_,_ in block]
            t=time.perf_counter()
            scores=self.model.forward(data,True,self.cached_nodes)
            model_ms+=(time.perf_counter()-t)*1000
            for score,(_,key,ids) in zip(scores,block):
                value=float(score)
                for i in ids:
                    values[i]=value
                if self.capacity:
                    self.cache[key]=value
                    self.cache.move_to_end(key)
                    if len(self.cache)>self.capacity:
                        self.cache.popitem(last=False)
        return values,{"model_scored":len(pending),"cache_hits":hits,"duplicate_hits":duplicates,
                       "lookup_ms":(prep_start-start)*1000,"model_ms":model_ms,
                       "total_ms":(time.perf_counter()-start)*1000}


def sample_graphs(path,count,seed):
    rng=random.Random(seed)
    sample=[]
    raw=Path(path).read_bytes()
    if raw[:2]==b"PK":
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            name=next(n for n in z.namelist() if n.endswith("equational-graphs.jsonl.gz"))
            raw=z.read(name)
    stream=gzip.GzipFile(fileobj=io.BytesIO(raw))
    for i,line in enumerate(stream):
        if i<count:
            sample.append(line)
        else:
            j=rng.randrange(i+1)
            if j<count:
                sample[j]=line
    return [Graph.from_record(json.loads(line)) for line in sample]


def load_predictions(artifact,ids):
    with zipfile.ZipFile(artifact) as z:
        pred={}
        for line in z.read("predictions.jsonl").splitlines():
            row=json.loads(line)
            if row["id"] in ids:
                pred[row["id"]]=float(row["score"])
        return pred


def timed(fn,repeats):
    walls=[]
    cpu_times=[]
    last=None
    for _ in range(repeats):
        wall=time.perf_counter()
        cpu=time.process_time()
        last=fn()
        walls.append((time.perf_counter()-wall)*1000)
        cpu_times.append((time.process_time()-cpu)*1000)
    return last,{"wall_ms_median":statistics.median(walls),"cpu_ms_median":statistics.median(cpu_times),"wall_ms_runs":walls}


def benchmark(model,graphs,repeats,batch_size):
    def naive():
        return np.array([model.forward([prepare(g,False)],False,False)[0] for g in graphs])
    def batched():
        ranker=NumpyFrontierRanker(model,batch_size,0,False)
        return np.asarray(ranker.score_frontier(graphs)[0])
    def amortized():
        model.clear_cache()
        ranker=NumpyFrontierRanker(model,batch_size,0,True)
        return np.asarray(ranker.score_frontier(graphs)[0])
    reference,base=timed(naive,repeats)
    fast,bt=timed(batched,repeats)
    cached,ct=timed(amortized,repeats)
    model.clear_cache()
    ranker=NumpyFrontierRanker(model,batch_size,len(graphs)*2,True)
    _,cold=ranker.score_frontier(graphs)
    (warm,warm_telemetry),wt=timed(lambda:ranker.score_frontier(graphs),repeats)
    prefill_nodes=len(model.node_cache)
    return reference,{"naive_single":base,"batch_no_cache":bt,"batch_node_cache":ct,
                      "full_score_cache_cold":cold,"full_score_cache_warm":{**wt,**warm_telemetry},
                      "unique_cached_node_features":prefill_nodes,
                      "max_abs_batch_delta":float(np.max(np.abs(fast-reference))),
                      "max_abs_node_cache_delta":float(np.max(np.abs(cached-reference))),
                      "max_abs_full_cache_delta":float(np.max(np.abs(warm-reference))),
                      "batch_speedup":base["wall_ms_median"]/bt["wall_ms_median"],
                      "node_cache_speedup":base["wall_ms_median"]/ct["wall_ms_median"]}


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--dataset",required=True)
    parser.add_argument("--artifact",action="append",required=True)
    parser.add_argument("--count",type=int,default=256)
    parser.add_argument("--seed",type=int,default=41)
    parser.add_argument("--batch-size",type=int,default=32)
    parser.add_argument("--repeats",type=int,default=3)
    parser.add_argument("--output",required=True)
    args=parser.parse_args()
    graphs=sample_graphs(args.dataset,args.count,args.seed)
    ids={g.id for g in graphs}
    report={"scope":"frozen inference only on original anonymous synthetic CI graph corpus; no label usage; no gold",
            "threads":1,"gpu":"unmeasured","dataset_sha256":hashlib.sha256(Path(args.dataset).read_bytes()).hexdigest(),
            "graphs":len(graphs),"nodes":sum(len(g.x) for g in graphs),"forward_edges":sum(len(g.edges) for g in graphs),
            "models":[]}
    with threadpool_limits(limits=1):
        report["blas"]=threadpool_info()
        for path in args.artifact:
            cfg,w,digest=load_checkpoint(path)
            model=FrozenModel(cfg,w)
            saved=load_predictions(path,ids)
            if len(saved)!=len(graphs):
                raise ValueError("artifact predictions do not match frozen sample IDs")
            scores,timing=benchmark(model,graphs,args.repeats,args.batch_size)
            oracle=np.array([saved[g.id] for g in graphs])
            delta=float(np.max(np.abs(scores-oracle)))
            report["models"].append({"artifact":Path(path).name,"checkpoint_sha256":digest,"config":cfg,
                    "max_abs_ci_torch_prediction_delta":delta,**timing})
            if delta>2e-5 or timing["max_abs_batch_delta"]>2e-5 or timing["max_abs_node_cache_delta"]>2e-5:
                raise RuntimeError("frozen inference parity tolerance exceeded")
    Path(args.output).write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps(report,indent=2))


if __name__=="__main__":
    main()

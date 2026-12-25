import argparse,collections,hashlib,itertools,json,math,random
from pathlib import Path
import occurrence_graph as v2
import occurrence_pair_graph as v3

def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def bits(m):return tuple(j for j in range(m.bit_length()) if m>>j&1)

def direct(ds,T,A,D):
    fractions=[];valid=[]
    for scope,rows in T:
        allowed=set(rows);cube=list(itertools.product(*(bits(D[i])for i in scope)))
        good=set(x for x in cube if x in allowed)
        assert good
        valid.append(good);fractions.append(len(good)/len(cube))
    G=v3.graph(ds,T,A,D,fractions,True);base=v2.graph(ds,T,A,D,fractions,True)
    N={k:i for i,k in enumerate(G['debugKeys'])}
    assert len(N)==len(G['nodes'])
    E=collections.defaultdict(list)
    for x,y,r in G['edges']:E[x].append((G['debugKeys'][y],r))
    for j,k in enumerate(base['debugKeys']):
        x=base['nodes'][j].copy()
        if k[0]=='tuple':
            f=k[1];scope=T[f][0];r=dict(k[2]);x[31]=float(tuple(r[i]for i in scope)in valid[f])
        assert x==G['nodes'][N[k]]
    assert G['edges'][:len(base['edges'])]==base['edges']
    expected=set();checks=0
    for f,(s,R) in enumerate(T):
        for j,k in itertools.combinations(range(len(s)),2):
            u,v=s[j],s[k];other=math.prod(len(bits(D[i]))for i in s if i not in (u,v))
            for x,y in itertools.product(bits(D[u]),bits(D[v])):
                selected=[r for r in itertools.product(*(bits(D[i]) for i in s)) if r[j]==x and r[k]==y and r in valid[f]]
                key=('pair',f,tuple(sorted(((u,x),(v,y)))));expected.add(key)
                z=[0.]*32;z[14]=z[18]=z[22]=1.;z[29]=len(selected)/len(valid[f]);z[30]=len(selected)/other
                assert z==G['nodes'][N[key]]
                edges=[(('factor',f),11),(('value',u,x),14),(('value',v,y),14)]+[(('tuple',f,tuple(sorted(zip(s,r)))),15)for r in selected]
                assert collections.Counter(edges)==collections.Counter(E[N[key]])
                checks+=1
    assert expected=={k for k in N if k[0]=='pair'}
    return fractions,checks,len(G['nodes']),len(G['edges'])

def alias(ds,T,A,D,F,rng):
    # Reuse only independently tested alias transformation; check v3 attributed graph and all pair-node keys.
    src=Path(v2.__file__).read_text()
    src=src[src.index('def alias_check('):].replace('if t=="tuple":','if t in ("tuple","pair"):')
    env={'collections':collections,'graph':v3.graph,'bits':bits}
    exec(src,env);assert env['alias_check'](ds,T,A,D,F,rng)

def run(root):
    meta=json.loads((root/'PRELABEL_GLOBAL_AUDIT.json').read_text());stat=collections.Counter();r=random.Random(4712203);cohorts={}
    for c,m in meta['cohorts'].items():
        p=root/c/'LINEAR_PRELABEL.json';assert sha(p)==m['prelabelSha256'];cs=collections.Counter()
        for v in json.loads(p.read_text())['presentations']:
            ds=tuple(v['domainSizes']);T=tuple((tuple(t['scope']),tuple(map(tuple,t['allowedRows'])))for t in v['tables']);D=tuple((1<<d)-1 for d in ds)
            f,k,n,e=direct(ds,T,(),D);alias(ds,T,(),D,f,r);cs.update(instances=1,fullDomainAliasTests=1,pairCountChecks=k,nodes=n,edges=e)
            # One prospective label-free coordinate restriction, guaranteed only local table positivity; no GAC or global solving.
            candidates=list(itertools.product(range(len(ds)),range(max(ds))));r.shuffle(candidates)
            for i,a in candidates:
                if a>=ds[i]:continue
                q=D[:i]+(1<<a,)+D[i+1:]
                if not all(any(all(q[j]>>x&1 for j,x in zip(s,row))for row in allowed)for s,allowed in T):continue
                f,k,n,e=direct(ds,T,((i,a),),q);alias(ds,T,((i,a),),q,f,r);cs.update(partialAliasTests=1,pairCountChecks=k,nodes=n,edges=e);break
        assert cs['instances']==m['count']
        cohorts[c]=dict(cs);stat.update(cs);print(c,dict(cs),flush=True)
    rep={'scope':'Prelabel manifests only; full domains and one prospectively chosen locally supported coordinate restriction per presentation, no GAC, SAT labels or objective outcomes. Separate occurrence-local-v3 encoder; v2 unchanged.',
         'prelabelAuditSha256':sha(root/'PRELABEL_GLOBAL_AUDIT.json'),'encoderSha256':sha(Path(v3.__file__)),'baseEncoderSha256':sha(Path(v2.__file__)),'auditSourceSha256':sha(Path(__file__)),
         'counts':dict(stat),'cohorts':cohorts,'pass':True}
    out=root/'V3_PRELABEL_ALIAS_COUNT_AUDIT.json';out.write_text(json.dumps(rep,indent=2)+'\n');print('PASS',sha(out),dict(stat))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('root',type=Path);q=a.parse_args();run(q.root)


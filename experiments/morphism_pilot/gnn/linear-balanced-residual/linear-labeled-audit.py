import argparse,collections,functools,gzip,hashlib,itertools,json,math
from pathlib import Path
import occurrence_graph

def sha(path):
    x=hashlib.sha256()
    with open(path,'rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):x.update(b)
    return x.hexdigest()

def records(path):
    with gzip.open(path,'rt') as f:
        for line in f:yield json.loads(line)

def bits(x):return frozenset(i for i in range(x.bit_length()) if x>>i&1)
def as_sets(x):return tuple(bits(y) for y in x)
def as_masks(D):return tuple(sum(1<<x for x in d) for d in D)
def solver(ds,T):
    @functools.cache
    def gac(D):
        D=list(D);np=0
        while True:
            orig=tuple(D)
            for scope,rows in T:
                np+=1
                feasible=[r for r in rows if all(v in D[i] for i,v in zip(scope,r))]
                if not feasible:return None,np
                for j,i in enumerate(scope):
                    D[i]=D[i].intersection(r[j] for r in feasible)
                    if not D[i]:return None,np
            if orig==tuple(D):return tuple(D),np
    @functools.cache
    def dfs(D):
        i=next((i for i,d in enumerate(D) if len(d)>1),None)
        if i is None:return (1,1,0,0)
        e=1;c=0;p=0;child=[]
        for v in sorted(D[i]):
            Q,probes=gac(D[:i]+(frozenset({v}),)+D[i+1:]);c+=1;p+=probes
            if Q is not None:child.append(Q)
        hit=0
        for Q in child:
            hit,a,b,t=dfs(Q);e+=a;c+=b;p+=t
            if hit:break
        return hit,e,c,p
    def fractions(D):
        return tuple(sum(all(v in D[i] for i,v in zip(s,r)) for r in R)/math.prod(len(D[i]) for i in s) for s,R in T)
    return gac,dfs,fractions

def check(root,cohort):
    P=root/cohort;M=json.loads((P/'LINEAR_LABEL_MANIFEST.json').read_text());pre=json.loads((P/'LINEAR_PRELABEL.json').read_text())
    assert M['prelabelSha256']==sha(P/'LINEAR_PRELABEL.json')
    assert M['graphEncodingSha256']==sha(Path(occurrence_graph.__file__))
    for f,h in M['files'].items():assert sha(P/f)==h
    assert len(pre['presentations'])==len(M['presentations'])
    assert M['split'] in ('train','validation')
    groups=collections.defaultdict(list);costs={};regrets={}
    for x in records(P/'linear-frontiers.jsonl.gz'):
        assert x['split']==M['split'] and x['completeSurvivorObserved']
        groups[x['presentation']].append(x)
    for x in records(P/'linear-costs.jsonl.gz'):
        assert x['id'] not in costs and x['split']==M['split']
        costs[x['id']]=x
    for x in records(P/'linear-train-regret.jsonl.gz'):
        assert M['split']=='train';k=(x['frontierId'],x['leftId'],x['rightId']);assert k not in regrets;regrets[k]=x
    gs=iter(records(P/'linear-graphs.jsonl.gz'));count=collections.Counter()
    for p0,p1 in zip(pre['presentations'],M['presentations']):
        assert all(p0[k]==p1[k] for k in p0)
        pid=p0['id'];ds=p0['domainSizes'];T=tuple((tuple(t['scope']),tuple(map(tuple,t['allowedRows']))) for t in p0['tables'])
        gac,dfs,frac=solver(ds,T)
        D,_=gac(tuple(frozenset(range(d)) for d in ds));seen=set();gmap={tuple(map(tuple,x['parentAssignments'])):x for x in groups.pop(pid)}
        assert len(gmap)==p1['stats']['parents']
        if D is None:
            g=gmap[()];assert g['rootFiltered'] and g['parentDomains'] is None and not g['children'];assert p1['fullSolutions']==0
            seen.add(());count['filtered']+=1
        else:
            assert dfs(D)[0]==int(bool(p1['fullSolutions']))
            def walk(D,A,dep):
                g=gmap[A];seen.add(A);assert list(as_masks(D))==g['parentDomains']
                i=next((j for j,s in enumerate(D) if len(s)>1),None)
                assert g['nextSymbol']==i
                if i is None:
                    assert g['terminalWitness'] and not g['children'];count['terminal']+=1;return
                allvals=sorted(D[i]);assert g['allPropagatedCandidates']==allvals
                actual={}
                for v in allvals:
                    Q,_=gac(D[:i]+(frozenset({v}),)+D[i+1:]);count['gacChecks']+=1
                    if Q is not None:actual[v]=Q
                assert sorted(actual)==g['soundSurvivorDomain']==[x['candidate'] for x in g['children']]
                for row in g['children']:
                    v=row['candidate'];Q=actual[v];b=tuple(sorted((*A,(i,v))));assert tuple(map(tuple,row['assignments']))==b
                    assert list(as_masks(Q))==row['propagatedDomains']
                    hit,e,c,p=dfs(Q);assert hit==row['h']==row['label'] and e+c==row['c']
                    co=costs.pop(row['id']);assert (co['h'],co['expansions'],co['childGacCalls'],co['childLocalTableProbes'],co['c'])==(hit,e,c,p,e+c)
                    graph=next(gs);assert graph['id']==row['id'] and graph['label']==hit and graph['split']==M['split']
                    f=frac(Q);g2=occurrence_graph.graph(ds,T,b,as_masks(Q),f)
                    assert g2['nodes']==graph['nodes'] and g2['edges']==graph['edges']
                    count['graphs']+=1;count['positive']+=hit;count['negative']+=1-hit;count['baselineCost']+=e+c
                for a,b in itertools.combinations(g['children'],2):
                    delta=b['h']*a['c']-a['h']*b['c']
                    if delta and M['split']=='train':
                        z=regrets.pop((g['id'],a['id'],b['id']))
                        assert z['delta']==delta and z['weight']==abs(delta) and z['preferred']==('right' if delta>0 else 'left');count['regrets']+=1
                count['groups']+=1
                if dep<M['depth']:
                    for v,Q in actual.items():walk(Q,tuple(sorted((*A,(i,v)))),dep+1)
            walk(D,(),0)
        assert seen==set(gmap)
        count['presentations']+=1;count['parents']+=len(seen)
        gac.cache_clear();dfs.cache_clear()
    assert not costs and not regrets and not groups
    assert next(gs,None) is None
    for k,j in [('graphs','graphs'),('gacChecks','candidateGacChecks'),('parents','parents'),('positive','positive'),('negative','negative'),('regrets','trainRegretPairs'),('groups','groups'),('filtered','rootFiltered'),('terminal','terminalParents')]:assert count[k]==M['counts'].get(j,0),(k,count[k],M['counts'].get(j,0))
    return dict(count)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('root',type=Path);p.add_argument('out',type=Path);a=p.parse_args()
    cohorts=['train','train-extra-360','train-extra-720','validation','validation-extra-48'];report={}
    for c in cohorts:
        report[c]=check(a.root,c);print(c,report[c],flush=True)
    a.out.write_text(json.dumps({'scope':'train and validation only; test not inspected','method':'Independent frozenset direct-table GAC and fixed eager DFS with exact probes; reconstruct ALL structurally observed complete survivor groups, labels, costs, regret, graph records and file hashes.', 'cohorts':report},indent=2)+'\n')

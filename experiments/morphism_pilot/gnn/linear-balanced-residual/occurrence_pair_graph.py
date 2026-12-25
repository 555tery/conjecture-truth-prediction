import itertools,math
from occurrence_graph import graph as graph_v2,bits

def graph(ds,tables,partial,propagated,fractions,debug=False):
    a=graph_v2(ds,tables,partial,propagated,fractions,True)
    keys=a['debugKeys'];ix={key:i for i,key in enumerate(keys)}
    for f,(sc,rows) in enumerate(tables):
        good=[row for row in rows if all(propagated[i]>>v&1 for i,v in zip(sc,row))]
        den=math.prod(propagated[i].bit_count() for i in sc)
        assert good and abs(len(good)/den-fractions[f])<1e-14
        for row in good:
            a['nodes'][ix[('tuple',f,tuple(sorted(zip(sc,row))))]][31]=1.
        for j,k in itertools.combinations(range(len(sc)),2):
            u,v=sc[j],sc[k]
            other=math.prod(propagated[i].bit_count() for i in sc if i not in (u,v))
            for x,y in itertools.product(bits(propagated[u]),bits(propagated[v])):
                selected=[r for r in good if r[j]==x and r[k]==y]
                key=('pair',f,tuple(sorted(((u,x),(v,y)))))
                z=[0.]*32;z[14]=1.;z[18]=1.;z[22]=1.
                z[29]=len(selected)/len(good)
                z[30]=len(selected)/other
                p=len(a['nodes']);keys.append(key);a['nodes'].append(z)
                a['edges'].extend([[p,ix[('factor',f)],11],[p,ix[('value',u,x)],14],[p,ix[('value',v,y)],14]])
                for row in selected:a['edges'].append([p,ix[('tuple',f,tuple(sorted(zip(sc,row))))],15])
    assert len(set(keys))==len(keys)
    if not debug:a.pop('debugKeys')
    return a

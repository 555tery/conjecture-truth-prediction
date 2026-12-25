import numpy as np
from cross_family_shapes import desc, difference, pool, view, top
from family_distribution_alignment import fit, eval_map, ed, pca, split_proofs


def main():
    P=np.array([[0.,0.],[1.,0.],[1.,2.],[2.,3.]])
    Q=np.array([[0.,-1.],[1.,0.]])
    a,b=desc(P),desc(7*P@Q+np.array([5.,-3.]))
    assert all(np.allclose(x,y) for x,y in zip(a,b))
    assert desc(np.array([[0.,0.],[1.,0.],[0.,0.]])) is None
    assert difference(a[0],desc(P[[0,2,1,3]])[0])>0
    assert top([0,1,2],[1.,1.,2.])==[0,1]
    made=[{"id":"a","module":"a","family":"list","theorem":"f","transitions":3,"terminal":False,"viewed_states":4,"geo_size":10.,"raw":["p","q","r","s"]}]
    query=dict(made[0],module="b",family="metric",theorem="g",raw=["t","u","v","z"])
    assert len(pool(query,made)[0])==1
    query["raw"][0]="p"
    assert pool(query,made)==([],1)
    X=np.array([[1.,0.],[-1.,0.],[0.,3.],[0.,-3.]])
    M=np.array([4.,5.]);Y=2*X+M
    params=fit(X,Y)
    assert params is not None
    ma,mb,s,R,*_=params
    out=eval_map(X,Y,[],[],ma,mb,s,R)
    assert out["initial_energy_distance"]<1e-10 and abs(s-2.)<1e-12
    assert abs(ed(X,X))<1e-12
    assert pca(X,Y)[2]==2
    ps=[dict(module="m",theorem=str(i)) for i in range(30)]
    a,b=split_proofs(ps)
    assert len(a)+len(b)==len(ps)
    assert {x[0]["theorem"] for x in a}.isdisjoint(x[0]["theorem"] for x in b)
    print("shape and family-alignment synthetic invariants passed")


if __name__=="__main__":
    main()

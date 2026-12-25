import numpy as np
from shared_gnn import stable
from edit_distribution_alignment import signed_wl_counts, direct_components, unit, apply_params, matches, summarize_match, restrict
from family_distribution_alignment import fit, ed


def main():
    a={"nodes":[{"tag":"sort","role":"goal"}],"edges":[]}
    b={"nodes":[{"tag":"sort","role":"goal"},{"tag":"const","role":"goal"}],"edges":[{"a":1,"b":0,"kind":"argument"}]}
    d=signed_wl_counts(b)-signed_wl_counts(a)
    assert np.linalg.norm(d)>0
    assert np.allclose(unit(d),-unit(-d))
    assert np.allclose(unit(np.zeros(4)),0)
    row={"components":{"global":{"normalized":[1.,0.]},"local":{"normalized":[0.,1.]}}}
    assert np.array_equal(direct_components(row)["typed_local"],np.array([0.,1.]))
    X=np.array([[1.,0.],[-1.,0.],[0.,3.],[0.,-3.]])
    Y=2*X+np.array([4.,5.])
    ma,mb,s,Q,*_=fit(X,Y)
    assert ed(apply_params(X,ma,mb,s,Q),Y)<1e-10
    p={"module":"A","theorem":"a","family":"list","terminal":False,"hashes":["x","y","z"],
       "counts":np.array([9.,10.,11.]),"tactics":["a","b"],"edits":{"typed_local":np.array([[1.,0.],[0.,1.]])},
       "id":"1","Z":np.array([[1.,0.],[0.,1.]]),"geo_size":10.}
    a=restrict(p,"internal")
    q1=restrict(dict(p,module="B",theorem="b",family="nat",id="2",hashes=["A","B","C"]),"internal")
    q2=dict(q1,theorem="c",id="3",hashes=["D","E","F"],Z=q1["Z"]+2.)
    pools,excluded=matches([a],[q1,q2])
    assert not excluded and len(pools[0][1])==2
    r=summarize_match(pools,lambda X:X)
    assert r["queries"]==1 and r["proof_macro_average"]["edit_nearest"]==0
    c=restrict(dict(q2,hashes=["x","B","C"]),"full")
    assert matches([a],[c])[1]==1
    term=restrict(dict(p,terminal=True),"internal")
    assert len(term["edits"]["typed_local"])==1 and len(term["used_counts"])==2
    print("edit alignment invariants passed (synthetic fixtures only)")


if __name__=="__main__":
    main()

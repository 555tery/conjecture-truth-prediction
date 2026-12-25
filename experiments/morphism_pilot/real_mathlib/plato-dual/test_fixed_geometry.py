import numpy as np
from fixed_geometry import evaluate, knn_weights, retrieval


def main():
    TX=np.arange(104,dtype=float).reshape(-1,1)/104
    TY=TX+.2
    X=np.linspace(.02,.87,33).reshape(-1,1)
    Y=X+.2
    r=evaluate(TX,TY,X,Y,np.zeros(len(X),bool),np.zeros(len(TX),bool))
    assert r["neighbors"]["5"]["local_field"]["all"]["relative_sse_vs_zero"]<1e-23
    assert r["neighbors"]["1"]["local_field"]["all"]["retrieval"]["strict_top1"]==1.
    w,diag=knn_weights(np.array([[0.],[0.],[2.]]),np.array([[0.]]),1)
    assert np.allclose(w,[[.5,.5,0]]) and diag["tied_cutoff_queries"]==1
    r=retrieval(np.zeros((2,1)),np.zeros((2,1)),np.ones(2,bool))
    assert r["strict_top1"]==.5 and r["strict_mrr"]==.75 and r["same_embedding_top1"]==1
    print("fixed geometry unit invariants passed (synthetic only)")


if __name__=="__main__":
    main()

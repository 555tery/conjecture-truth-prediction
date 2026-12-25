import copy
import unittest
import numpy as np
from geometric_proof_terms import structure, wl, frozen_gnn, models


def fixture():
    return {"schema":"lean-proof-expr-dag-v1","proofValues":True,"maxDepth":1,
            "roots":[0],
            "symbols":[{"type":1,"value":4,"depth":0,"kind":"theorem","universeArity":0},
                       {"type":1,"value":None,"depth":1,"kind":"theorem","universeArity":0}],
            "nodes":[["levelZero"],["sort",0],["const",1,[]],["bvar",0],["lam","explicit",1,3],["app",2,4]]}


class GeometryTests(unittest.TestCase):
    def test_proof_statement_scope(self):
        g=fixture()
        x,a=structure(g,"proof")
        y,b=structure(g,"statement")
        self.assertGreater(len(x),len(y))
        self.assertTrue(any(r=="out:root-proof" for row in a for r,_ in row))
        self.assertFalse(any("root-proof" in r for row in b for r,_ in row))
        self.assertFalse(any(r=="out:declaration-type" for row in a for r,_ in row))

    def test_no_dependency_body(self):
        g=fixture()
        g["symbols"][1]["value"]=4
        with self.assertRaises(AssertionError):
            structure(g,"proof")

    def test_permutation_invariance(self):
        g=fixture()
        g["symbols"][0]["value"]=5
        labels,adj=structure(g,"proof")
        order=list(reversed(range(len(labels))))
        index={j:i for i,j in enumerate(order)}
        perm_labels=[labels[i] for i in order]
        perm_adj=[[(r,index[j]) for r,j in adj[i]] for i in order]
        self.assertTrue(np.allclose(wl(labels,adj), wl(perm_labels,perm_adj), atol=1e-12))
        self.assertTrue(np.allclose(frozen_gnn(labels,adj),frozen_gnn(perm_labels,perm_adj),atol=1e-12))

    def test_fit_orthogonal_scale(self):
        X=np.array([[1.,0.],[0.,1.],[-1.,0.],[0.,-1.]])
        R=np.array([[0.,-1.],[1.,0.]])
        Y=3*X@R+[1,2]
        out,s=models(X,Y,X,Y)
        self.assertAlmostEqual(s,3)
        self.assertTrue(np.allclose(out["orthogonal_scale"][0],Y))
        self.assertTrue(np.allclose(out["orthogonal_scale"][1],X))


if __name__=="__main__":
    unittest.main()

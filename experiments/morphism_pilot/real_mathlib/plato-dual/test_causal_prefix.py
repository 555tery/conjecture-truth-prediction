import unittest
import numpy as np
from causal_prefix import score_weights, eligible, rank_score, examples

class CausalTests(unittest.TestCase):
    def test_future_mutation_is_invariant(self):
        q={"before":2,"past":[0,1]}
        ctx=[{"before":i+2,"past":[i,i+1]} for i in range(7)]
        rng=np.random.default_rng(12)
        tx=rng.normal(size=(9,4));td=rng.normal(size=(9,4))
        qx=rng.normal(size=(4,4));qd=rng.normal(size=(4,4))
        w=score_weights(q,ctx,tx,td,qx,qd)
        self.assertLess(np.count_nonzero(w['state']),len(ctx))
        qd[2:]=999;qx[3:]=-999
        w2=score_weights(q,ctx,tx,td,qx,qd)
        for key in w:np.testing.assert_array_equal(w[key],w2[key])

    def test_rank_ties(self):
        self.assertEqual(rank_score({"a":.5,"b":.5},"a"),[.5,1.,.75,.5])
        self.assertEqual(rank_score({"a":1.},"b"),[0.,0.,0.,0.])

    def test_context_does_not_contain_outcome(self):
        r=[dict(id=str(i),index=i,module="M",theorem="T",family="F",label="x",kind="K",nodes=9,goals=1,
                beforeHash=str(i),afterHash=str(i+1),terminal=False) for i in range(3)]
        path=[[{"id":str(i)} for i in range(3)]]
        ctx,out=examples(path,r,2)[0]
        r[2].update(label="changed",kind="other",terminal=True,afterHash="changed")
        ctx2,out2=examples(path,r,2)[0]
        self.assertEqual(ctx,ctx2)
        self.assertNotEqual(out,out2)

if __name__=="__main__":unittest.main()

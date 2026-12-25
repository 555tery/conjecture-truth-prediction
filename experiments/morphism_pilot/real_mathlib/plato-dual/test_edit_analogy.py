import unittest
import json
import numpy as np
import edit_analogy as m


def record(i,kind,family="ref",size=100,bhash=None):
    return {"id":f"{family}:{i}","module":family,"theorem":f"{family}.{i}","family":family,
            "tacticKind":kind,"weakFamily":m.weak_family(kind),"sourceStart":i,"sourceEnd":i+1,
            "beforeGoals":2,"afterGoals":1,"goalDelta":-1,"nodesBefore":size,"nodesAfter":size-5,
            "edgesBefore":size*2,"edgesAfter":size*2-5,
            "focusOnly":False,"beforeGraphHash":bhash or f"{family}.b{i}","afterGraphHash":f"{family}.a{i}",
            "index":i}


class AnalogyTests(unittest.TestCase):
    def test_expected_tie_weights(self):
        self.assertTrue(np.allclose(m.weights([0,0,1],1),[.5,.5,0]))
        self.assertTrue(np.allclose(m.weights([0,1,1],2),[.5,.25,.25]))
        self.assertTrue(np.allclose(m.weights([0,0,0],3),[1/3]*3))

    def test_weak_parser_mapping(self):
        self.assertEqual(m.weak_family("Lean.Parser.Tactic.rwSeq"),"rewrite_normalize")
        self.assertEqual(m.weak_family("Lean.Parser.Tactic.tacticCases"),"branch_eliminate")
        self.assertNotEqual(m.weak_family("x.one"),m.weak_family("x.two"))

    def test_candidate_exclusion(self):
        q=record(0,"rw","query")
        self.assertTrue(m.eligible(q,record(0,"simp")))
        self.assertFalse(m.eligible(q,record(1,"simp","query")))
        self.assertFalse(m.eligible(q,record(1,"simp",size=300)))
        self.assertFalse(m.eligible(q,record(1,"simp",bhash=q["beforeGraphHash"])))
        t=record(2,"simp")
        t["afterGoals"]=0
        self.assertFalse(m.eligible(q,t))

    def test_graph_ranking_ignores_tactic_labels(self):
        old=m.NULL_DRAWS
        m.NULL_DRAWS=4
        try:
            q=[record(0,"rw","query")]
            t=[record(i,k) for i,k in enumerate(("rw","simp","cases","exact"))]
            tr={k:np.array([[1.,0.],[.5,.5],[0.,1.],[-1.,0.]]) for k in ("edit_global","edit_local")}
            qu={k:np.array([[1.,0.]]) for k in tr}
            a=m.compare(t,tr,q,qu)
            json.dumps(a,allow_nan=False)
            for e in t:
                e["tacticKind"]="arbitrary.label"
                e["weakFamily"]="arbitrary"
            b=m.compare(t,tr,q,qu)
            self.assertEqual(a["scored_queries"],1)
            self.assertEqual(a["query_details"][0]["matches"]["edit_global"]["top_candidates"][0]["id"],
                             b["query_details"][0]["matches"]["edit_global"]["top_candidates"][0]["id"])
            self.assertNotEqual(a["metrics"]["edit_global"]["1"]["exact"]["all"]["micro"],
                                b["metrics"]["edit_global"]["1"]["exact"]["all"]["micro"])
        finally:
            m.NULL_DRAWS=old


if __name__=="__main__":
    unittest.main()

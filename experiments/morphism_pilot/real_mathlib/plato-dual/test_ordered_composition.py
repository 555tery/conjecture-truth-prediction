import unittest
import numpy as np
from ordered_composition import eligible, label_score, representations, summarize, windows, compare


def rec(i, family="A"):
    return dict(id=str(i), module=family, family=family, theorem=family+"t", sourceStart=i, sourceEnd=i+1,
                afterGoals=1, beforeGoals=1, nodesBefore=10, nodesAfter=10, edgesBefore=9, edgesAfter=9,
                focusOnly=False, beforeGraphHash=family+str(i), afterGraphHash=family+str(i+1),
                tacticKind=str(i), weakFamily=str(i), index=i)


class CompositionTests(unittest.TestCase):
    def test_window_excludes_terminal_and_focus_only(self):
        rs=[rec(i) for i in range(5)]
        rs[4]["afterGoals"]=0
        rs[1]["focusOnly"]=True
        self.assertEqual([p["ids"] for p in windows([rs],rs,2)],[["2","3"]])

    def test_matching(self):
        a=windows([[rec(0),rec(1)]],[rec(0),rec(1)],2)[0]
        b=windows([[rec(0,"B"),rec(1,"B")]],[rec(0,"B"),rec(1,"B")],2)[0]
        self.assertTrue(eligible(a,b))
        self.assertFalse(eligible(a,a))
        b["hashes"].append(a["hashes"][0])
        self.assertFalse(eligible(a,b))

    def test_order_bag(self):
        rs=[rec(i) for i in range(4)]
        p=windows([rs[:2],rs[2:]],rs,2)
        x=np.array([[1,0],[0,1],[0,1],[1,0]],dtype=float)
        reps=representations(p,{"edit":x})
        np.testing.assert_allclose(reps["edit_bag"][0],reps["edit_bag"][1])
        self.assertFalse(np.allclose(reps["edit_ordered"][0],reps["edit_ordered"][1]))
        np.testing.assert_allclose(reps["edit_ordered"][0],reps["edit_reverse"][1])
        np.testing.assert_allclose(label_score(["a","b"],["b","a"]),[0,0,1])

    def test_cluster(self):
        x=[[1,1,1],[0,0,0],[0,0,0]]
        d=summarize(x,["a","b","b"],[[0,0,0]]*3)
        self.assertEqual(d["macro_theorem"],[.5,.5,.5])
        self.assertIsNone(d["cluster_bootstrap_delta_95"])

    def test_empty(self):
        self.assertEqual(compare([],{},[],{})["scored_queries"],0)


if __name__=="__main__":
    unittest.main()

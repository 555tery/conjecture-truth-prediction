import unittest
from rank import validate, run, evaluate, fit

def row(state, split, action, features, bounded, priority=0, match=0):
    return dict(state_id=state,theorem_id=state,family=split,split=split,action=action,priority=priority,features=features,applicable=1,bounded=bounded,cost=1,censored=1-bounded,exact_match=match)

class ContractTests(unittest.TestCase):
    def test_pairwise(self):
        rows=[row("train1","train","a",[0],0),row("train1","train","b",[1],1),row("test1","test","a",[0],0),row("test1","test","b",[1],1)]
        result=run(validate(rows))
        self.assertEqual(result["bounded"]["test_by_family"]["test"]["learned"]["tested_to_first_witness_or_end"],1)
        self.assertEqual(result["bounded"]["test_by_family"]["test"]["baseline"]["tested_to_first_witness_or_end"],2)
    def test_group_leakage(self):
        rows=[row("train1","train","a",[0],1),row("test1","test","a",[0],1)]
        rows[1]["theorem_id"]="train1"
        with self.assertRaises(ValueError):
            validate(rows)
    def test_priority(self):
        rows=[row("test1","test","a",[0],1,1),row("test1","test","b",[10],0)]
        result=evaluate(validate(rows),{"vocab":[],"weights":[0,100]})
        self.assertEqual(result["test"][0]["learned"]["first_action_bounded"],1)
    def test_censor(self):
        r=row("test1","test","a",[0],0)
        r["censored"]=0
        with self.assertRaises(ValueError):
            validate([r])

if __name__=="__main__":
    unittest.main()

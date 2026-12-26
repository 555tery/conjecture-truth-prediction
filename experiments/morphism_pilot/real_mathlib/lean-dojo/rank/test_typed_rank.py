import unittest
from typed_rank import encode,run
from rank import validate

class Contract(unittest.TestCase):
    def row(self,group,split,action,kind,feature,bounded):
        return dict(state_id=group,theorem_id=group,family=group,split=split,action=action,candidate_kind=kind,candidate_origin="global",priority=2,features=[1,feature],applicable=1,bounded=bounded,cost=4,censored=1-bounded,bank_index=int(action[-1]),generation_hb=3)
    def test_no_declaration_name(self):
        a=self.row("x","train","lemma1","exact",1,1)
        self.assertEqual(encode(a),encode(dict(a,action="different7",candidate_type="forbiddenName",bounded=0,censored=1)))
    def test_var_count(self):
        x=[self.row("a","train","a1","exact",1,1),self.row("a","train","a2","rw",0,0),self.row("b","test","b1","rw",0,0),self.row("b","test","b2","exact",1,1),self.row("b","test","b3","apply",0,0)]
        r=run(validate(x))
        self.assertEqual(r["splits"]["test"]["actions"],3)
        self.assertEqual(r["bounded"]["train_pairs"],1)
        self.assertEqual(r["bounded"]["test"]["b"]["generation_hb"],3)
if __name__=="__main__":
    unittest.main()

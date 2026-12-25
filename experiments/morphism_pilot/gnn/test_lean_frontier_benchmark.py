import json
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from lean_frontier_benchmark import append_independent_checks, audit_rows, family_audit, prepare_candidates


class BenchmarkTests(unittest.TestCase):
    def test_axiom_audit(self):
        a = audit_rows("'MorphismPilot.certificate' depends on axioms: [propext,\n Classical.choice]\n"
                       "'MorphismPilot.witness' does not depend on any axioms",
                       ["MorphismPilot.certificate","MorphismPilot.witness"])
        self.assertTrue(a["complete"])
        self.assertEqual(a["forbidden"],[])
        forbidden = audit_rows("'MorphismPilot.certificate' depends on axioms: [sorryAx]",["MorphismPilot.certificate"])
        self.assertEqual(forbidden["forbidden"],["sorryAx"])
        self.assertFalse(audit_rows("",["MorphismPilot.certificate"])["complete"])

    def test_expected_type_and_direct_proof_checks(self):
        code, required = append_independent_checks("theorem demo : True := True.intro",[
            {"declaration":"demo","expected_type":"True","required_direct_refs":["True.intro"]}])
        self.assertIn("example : True := @demo",code)
        self.assertIn("#print axioms demo",code)
        self.assertIn("proof.getUsedConstantsAsSet.contains `True.intro",code)
        self.assertEqual(required,["demo"])
        with self.assertRaises(ValueError):
            append_independent_checks("",[])
        with self.assertRaises(ValueError):
            append_independent_checks("",[{"declaration":"bad\n#eval IO.println \"bad\"","expected_type":"True"}])

    def test_manifest_staging_and_unlabeled(self):
        with tempfile.TemporaryDirectory() as tmp:
            root=Path(tmp)
            (root/"Candidate.lean").write_text("theorem demo : True := True.intro",encoding="utf-8")
            staging=root/"stage"
            staging.mkdir()
            manifest={"symbolic_priority_provenance":"fixed before verification",
                      "candidates":[{"id":"a","goal_id":"g","lean_file":"Candidate.lean",
                                     "checks":[{"declaration":"demo","expected_type":"True"}]}]}
            file=root/"manifest.json"
            file.write_text(json.dumps(manifest),encoding="utf-8")
            g=SimpleNamespace(id="a",label=None)
            items,required,provenance=prepare_candidates(file,[g],staging,root)
            self.assertEqual(items[0].claim,"g")
            self.assertEqual(required,{"a":["demo"]})
            self.assertEqual(provenance,"fixed before verification")
            self.assertTrue(items[0].file.is_file())
            with self.assertRaisesRegex(ValueError,"must not have labels"):
                prepare_candidates(file,[SimpleNamespace(id="a",label=1)],staging,root)
            manifest["candidates"][0]["label"]=0
            file.write_text(json.dumps(manifest),encoding="utf-8")
            with self.assertRaisesRegex(ValueError,"must not encode"):
                prepare_candidates(file,[g],staging,root)

    def test_family_audit(self):
        with tempfile.TemporaryDirectory() as tmp:
            file=Path(tmp)/"training.json"
            file.write_text(json.dumps({"splits":{"train":{"families":["a"]},
                                                   "validation":{"families":["b"]}}}),encoding="utf-8")
            self.assertFalse(family_audit([SimpleNamespace(family="c")],file,False)["development_only"])
            with self.assertRaisesRegex(ValueError,"overlaps"):
                family_audit([SimpleNamespace(family="a")],file,False)
            self.assertTrue(family_audit([SimpleNamespace(family="b")],file,True)["development_only"])


if __name__=="__main__":
    unittest.main()

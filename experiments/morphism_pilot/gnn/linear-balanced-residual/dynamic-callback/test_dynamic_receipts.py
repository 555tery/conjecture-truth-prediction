import json,tempfile,unittest
from pathlib import Path
from run_diverse_dynamic_blind import bind_receipts,sha,ARCHIVE_LOCK_SHA,VALIDATION_LOCK_SHA
class TestReceipts(unittest.TestCase):
 def test_binding_and_tamper(self):
  # Fabricated receipt fixture only: no external dataset or actual test artifact.
  with tempfile.TemporaryDirectory()as tmp:
   root=Path(tmp);pre={};hashes=[];foldAudits=[];extra={};
   def w(p,v):p.write_text(json.dumps(v));return p
   for name in ('test-a','test-b'):
    f=root/name;f.mkdir();ids=[dict(id=f'{name}-fixture-{i}',split='test',family='fixture',domainSizes=[2],tables=[dict(scope=[0],allowedRows=[[0],[1]])])for i in range(32)]
    p=w(f/'LINEAR_PRELABEL.json',dict(split='test',cohort=name,presentations=ids));l=w(f/'PRELABEL_HASHES.json',dict(fixture=True));z=w(f/'dummy.json',dict(fixture=True));m=w(f/'LINEAR_LABEL_MANIFEST.json',dict(split='test',cohort=name,prelabelSha256=sha(p),presentations=[r|{'fullSolutions':2}for r in ids],files={z.name:sha(z)}));pre[name]={'prelabel':sha(p),'ledger':sha(l)};hashes.append(dict(prelabel=sha(p),manifest=sha(m)));foldAudits.append(dict(presentations=32,independentSetGacDfsCount=True,noFurtherSelection=True));extra[name]=dict(prelabelSha256=sha(p),ledgerSha256=sha(l),labelManifestSha256=sha(m),setGacDfsGraphAudit={'presentations':32},directMembershipAudit={'presentations':32})
   model=w(root/'model.json',{'fixture':True});preproof=w(root/'preproof.json',dict(modelProofSha256=sha(model),testPrelabels=pre));ia=dict(presentations=64,hashes=hashes,foldAudits=foldAudits);audit=w(root/'audit.json',dict(modelProofSha256=sha(model),prelabelProofSha256=sha(preproof),independentAudit=ia));ext=w(root/'extra.json',dict(archiveLockSha256=ARCHIVE_LOCK_SHA,validationLockSha256=VALIDATION_LOCK_SHA,archiveLockCommit='model-fixture',validationLockCommit='validation-fixture',modelProofSha256=sha(model),prelabelProofSha256=sha(preproof),cohorts=extra)|{'pass':True});static=w(root/'static.json',dict(modelProofSha256=sha(model),prelabelProofSha256=sha(preproof),auditProofSha256=sha(audit),modelLockCommit='model-fixture',validationLockCommit='validation-fixture',audit=ia,models=[{}]*21));x,r=bind_receipts(root,pre,model,preproof,audit,ext,static);self.assertEqual(len(x),64);self.assertTrue(r['pass'])
   (root/'test-a'/'dummy.json').write_text('tamper');self.assertRaises(AssertionError,bind_receipts,root,pre,model,preproof,audit,ext,static)
if __name__=='__main__':unittest.main()

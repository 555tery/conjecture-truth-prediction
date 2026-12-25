"""Receipt-checked CLI bridge to metadata's blind evaluator. No training and no data generation.
Run only after independently audited test-only artifact has been published after model lock.
"""
import argparse,gc,hashlib,json,os
from pathlib import Path
from diverse_dynamic_blind import preflight_models,run_dynamic

ARCHIVE_LOCK_SHA='24bd44446d2c8a3991584ad25c95c0a835456ae2a0e39b6de6add4ed1efa938c'
VALIDATION_LOCK_SHA='57ee3a85358d113515f39bb68c3200c35d74eee5f1da7bd9e90df193ce1c4bc0'

def sha(p):
 h=hashlib.sha256()
 with open(p,'rb')as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def read(p):return json.loads(Path(p).read_text())

def bind_receipts(root,pre,model_proof_path,prelabel_proof_path,audit_proof_path,extra_audit_path,static_report_path):
 msha=sha(model_proof_path);psha=sha(prelabel_proof_path);pp=read(prelabel_proof_path);ap=read(audit_proof_path);extra=read(extra_audit_path)
 assert pp=={'modelProofSha256':msha,'testPrelabels':pre}
 assert ap['modelProofSha256']==msha and ap['prelabelProofSha256']==psha
 ia=ap['independentAudit'];assert ia['presentations']==64 and len(ia['hashes'])==len(ia['foldAudits'])==2
 assert extra['pass']is True and extra['archiveLockSha256']==ARCHIVE_LOCK_SHA and extra['validationLockSha256']==VALIDATION_LOCK_SHA
 assert extra['modelProofSha256']==msha and extra['prelabelProofSha256']==psha and set(extra['cohorts'])=={'test-a','test-b'}
 static=read(static_report_path);assert static['modelProofSha256']==msha and static['prelabelProofSha256']==psha and static['auditProofSha256']==sha(audit_proof_path)
 assert static['modelLockCommit']==extra['archiveLockCommit']and static['validationLockCommit']==extra['validationLockCommit']and static['audit']==ia and len(static['models'])==21
 verified=[];manifests={}
 for j,name in enumerate(('test-a','test-b')):
  folder=root/name;mp=folder/'LINEAR_LABEL_MANIFEST.json';pl=folder/'LINEAR_PRELABEL.json';ledger=folder/'PRELABEL_HASHES.json';mh=sha(mp);ph=sha(pl);lh=sha(ledger);manifests[name]=mh
  assert ia['hashes'][j]['manifest']==mh and ia['hashes'][j]['prelabel']==ph
  fa=ia['foldAudits'][j];assert fa['presentations']==32 and fa['independentSetGacDfsCount']is True and fa['noFurtherSelection']is True
  ex=extra['cohorts'][name];assert ex['labelManifestSha256']==mh and ex['prelabelSha256']==ph and ex['ledgerSha256']==lh
  assert ex['setGacDfsGraphAudit']['presentations']==32 and ex['directMembershipAudit']['presentations']==32
  M=read(mp);P=read(pl);assert M['split']==P['split']=='test' and M['cohort']==P['cohort']==name and M['prelabelSha256']==ph
  assert len(M['presentations'])==len(P['presentations'])==32
  assert [s['id']for s in M['presentations']]==[s['id']for s in P['presentations']]
  # Bind all adjacent gzip files to independently audited manifest; no partial replacement allowed.
  for filename,digest in M['files'].items():
   assert Path(filename).name==filename and sha(folder/filename)==digest
  for a,b in zip(M['presentations'],P['presentations']):
   assert a['split']==b['split']=='test'
   assert all(a[k]==b[k]for k in ('id','family','domainSizes','tables'))
   verified.append(a)
 assert len(verified)==64 and len({s['id']for s in verified})==64
 audit=dict(modelProofSha256=msha,prelabelProofSha256=psha,auditProofSha256=sha(audit_proof_path),independentAdditiveAuditSha256=sha(extra_audit_path),staticReportSha256=sha(static_report_path),manifestHashes=manifests,staticAudit=ia)|{'pass':True}
 return verified,audit

def main():
 p=argparse.ArgumentParser();p.add_argument('--root',type=Path,required=True,help='only frozen/audited test-a/test-b artifact root');p.add_argument('--archives',type=Path,required=True);p.add_argument('--lock-dir',type=Path,required=True);p.add_argument('--model-proof',type=Path,required=True);p.add_argument('--prelabel-proof',type=Path,required=True);p.add_argument('--audit-proof',type=Path,required=True);p.add_argument('--independent-audit',type=Path,required=True);p.add_argument('--static-report',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
 assert sha(a.lock_dir/'FROZEN_MODEL_ARCHIVES.json')==ARCHIVE_LOCK_SHA
 assert sha(a.lock_dir/'FROZEN_VALIDATION_RESULTS.json')==VALIDATION_LOCK_SHA
 # Fresh fixed resource environment. Same process/CPU allocation every method, no accelerator.
 if hasattr(os,'sched_getaffinity'):
  cpu=sorted(os.sched_getaffinity(0));assert len(cpu)>=2;os.sched_setaffinity(0,set(cpu[:2]))
 import torch
 torch.set_num_threads(2);torch.set_num_interop_threads(1);torch.use_deterministic_algorithms(True)
 import blind_diverse_evaluation as blind
 L,V,archiveModels,proof=blind.verify_models(a.archives,a.lock_dir)
 previous=read(a.model_proof);assert all(previous[k]==v for k,v in proof.items()) and previous['allCheckpointSchemasVerified']is True
 assert V['rowFields']==['variant','seed','modelSha256','protocolSha256','inferenceSeconds','residual','pairTieOnly'] and len(V['rows'])==21
 hashes={(r[0],int(r[1])):(r[2],r[3])for r in V['rows']};assert len(hashes)==21
 records=[]
 for proto,w in archiveModels:
  saved,model,arch,mu,sd=blind.restore(proto,w);key=(proto['variant'],int(proto['seed']));ms,ps=hashes[key];assert ms==proto['modelSha256'];records.append(dict(saved=saved,modelSha256=ms,protocolSha256=ps));del model
 # Actual immutable checkpoint parity on synthetic cases BEFORE reading test-data manifests.
 models,preflight=preflight_models(records);del records;gc.collect()
 pre=blind.check_prelabel(a.root,L,proof,False)
 specs,audit=bind_receipts(a.root,pre,a.model_proof,a.prelabel_proof,a.audit_proof,a.independent_audit,a.static_report)
 # Recompute metadata's full independent state audit, not merely trust receipt content. Discard graph tensors
 # before benchmarking. This verification is not charged to any rank policy, identical gate to all.
 d,recomputed,auditSeconds=blind.dataset(a.root,pre,archiveModels);assert recomputed==audit['staticAudit'];del d;del archiveModels;gc.collect()
 audit['recomputedAuditSeconds']=auditSeconds
 # Strict runtime only over verified mathematical specifications; no archive/test labels passed to policy.
 run_dynamic(specs,models,preflight,audit,ARCHIVE_LOCK_SHA,a.out)
if __name__=='__main__':main()

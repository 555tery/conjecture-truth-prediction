
import argparse,hashlib,json,re,subprocess,time
from pathlib import Path
EXPECTED={"certificate","sourceLaw","transported","discovered"}
ALLOWED={"propext","Classical.choice","Quot.sound"}
FORBIDDEN=re.compile(r"\b(sorryAx|Lean\.trustCompiler|Lean\.ofReduceBool|ofReduceBool|native_decide|admit|sorry)\b")
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def audit_axioms(log):
 out={}
 for name in EXPECTED:
  full=r"FiniteRep\."+name
  r=re.search(r"['\x60]?"+full+r"['\x60]?\s+depends on axioms:\s*\[([^\]]*)\]",log,re.S)
  if r:out[name]=sorted(set(x.strip()for x in r.group(1).split(",")if x.strip()))
  elif re.search(r"['\x60]?"+full+r"['\x60]?\s+does not depend on any axioms",log):out[name]=[]
 return out
def run(certs,cwd,out,timeout):
 out.mkdir(parents=True,exist_ok=True);data=json.loads((certs/"MANIFEST.json").read_text());assert len(data)==9
 report=[]
 for rec in data:
  assert rec["split"]in("train","validation") and rec["proofMethod"]=="decide"
  p=certs/(rec["id"]+".lean");assert sha(p)==rec["sha256"]
  s=p.read_text();assert not FORBIDDEN.search(s)
  start=time.perf_counter_ns();log="";code=None;status="unknown"
  try:
   r=subprocess.run(["lake","env","lean",str(p.resolve())],cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=timeout)
   log=r.stdout;code=r.returncode
   axioms=audit_axioms(log)
   if code==0 and set(axioms)==EXPECTED and all(set(x)<=ALLOWED for x in axioms.values()) and not FORBIDDEN.search(log) and not re.search(r"\berror:",log):
    status="certified_pure_decide"
   elif code==0:status="unknown_axiom_audit"
   else:status="unknown_lean_error"
  except subprocess.TimeoutExpired as e:
   log=e.stdout or "";log=log.decode(errors="replace")if isinstance(log,bytes)else log;axioms=audit_axioms(log);status="unknown_timeout"
  except OSError as e:log=str(e);axioms={};status="unknown_tool_error"
  dt=(time.perf_counter_ns()-start)/1e6
  lp=out/(rec["id"]+".lean.log");lp.write_text(log)
  row={"id":rec["id"],"split":rec["split"],"sourceSha256":rec["sha256"],"status":status,"returnCode":code,"elapsedMs":dt,"axioms":axioms,"logSha256":sha(lp)}
  report.append(row);print(row,flush=True)
 O={"scope":"Pure decide Lean verification of frozen train/validation witness proofs only. No test labels, no native trust. Timeout/error/axiom failure is UNKNOWN verification status, not negative mathematical label.","certificateManifestSha256":sha(certs/"MANIFEST.json"),"timeoutSecondsPerCase":timeout,"allowedAxioms":sorted(ALLOWED),"cases":report,"certified":sum(x["status"]=="certified_pure_decide"for x in report),"unknown":sum(x["status"]!="certified_pure_decide"for x in report)}
 (out/"LEAN_PURE_DECIDE_REPORT.json").write_text(json.dumps(O,indent=2)+"\n")
 print("certified",O["certified"],"unknown",O["unknown"],"sha",sha(out/"LEAN_PURE_DECIDE_REPORT.json"))
if __name__=="__main__":
 a=argparse.ArgumentParser();a.add_argument("certs",type=Path);a.add_argument("cwd",type=Path);a.add_argument("out",type=Path);a.add_argument("--timeout",type=int,default=240);q=a.parse_args();run(q.certs,q.cwd,q.out,q.timeout)


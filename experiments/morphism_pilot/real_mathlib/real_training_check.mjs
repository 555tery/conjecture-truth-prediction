import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { checkCandidate } from "./kernel-check.mjs";
import { cases as dfa } from "./dfa_cases.mjs";
import { cases as graph } from "./graph_hom_cases.mjs";

const project=process.cwd();
const dir=resolve(process.argv[2]??"/tmp/real-training-corpus");
await mkdir(dir,{recursive:true});
const certificates=resolve(dir,"training-certificates");
const setup=await checkCandidate({id:"setup",code:"namespace MorphismPilot\ntheorem certificate : True := True.intro\nend MorphismPilot"},{project,certificates});
if(setup.status!=="success")throw Error("Lean kernel setup failed");
const opts={project,certificates,skipVersionCheck:true,timeoutMs:30000};
const jobs=[...dfa(),...graph()].flatMap(c=>c.candidates.map(d=>({caseId:c.id,family:c.family,split:c.split,candidate:d})));
const rows=[];
let next=0;
const parallel=Math.max(1,Math.min(4,Number(process.argv[3]??3)));
const summary=r=>({status:r.status,code:r.code,timedOut:r.timedOut,sha256:r.sha256,audit:r.audit,elapsedMs:r.elapsedMs,
  reason:r.reason,diagnostic:r.status==="unknown"?(r.stdout+"\n"+r.stderr).slice(0,1200):null});
await Promise.all(Array.from({length:parallel},async()=>{
  while(next<jobs.length) {
    const {caseId,family,split,candidate:c}=jobs[next++];
    // An exact finite oracle proposes which direction to certify.
    // The oracle alone never becomes a label.
    const expected=c.refutation?0:1;
    const r=await checkCandidate(c.refutation??c,opts);
    const row={caseId,id:c.id,family,split,oracle:c.oracle,label:r.status==="success"?expected:null};
    row[expected?"actual":"refutation"]=summary(r);
    rows.push(row);
  }
}));
rows.sort((a,b)=>a.caseId.localeCompare(b.caseId)||a.id.localeCompare(b.id));
const counts={positive:rows.filter(r=>r.label===1).length,negative:rows.filter(r=>r.label===0).length,
  unknown:rows.filter(r=>r.label===null).length};
const families=Object.fromEntries([...new Set(rows.map(r=>r.family))].map(f=>[f,{
  positive:rows.filter(r=>r.family===f&&r.label===1).length,
  negative:rows.filter(r=>r.family===f&&r.label===0).length,
  unknown:rows.filter(r=>r.family===f&&r.label===null).length
}]));
await writeFile(resolve(dir,"training-report.json"),JSON.stringify({toolchain:setup.version,counts,families,rows},null,2)+"\n");
console.log(JSON.stringify({counts,families},null,2));
// This is a gate on the reference generator, not a way to coerce unknown labels.
if(counts.unknown)throw Error("some expected certificates need review; unknown labels preserved");

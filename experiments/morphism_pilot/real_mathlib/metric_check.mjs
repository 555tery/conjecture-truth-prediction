import assert from "node:assert/strict";
import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { checkCandidate } from "./kernel-check.mjs";
import { cases } from "./metric_cases.mjs";

const project=process.cwd();
const dir=resolve(process.argv[2]??"/tmp/mathlib-metric-report");
await mkdir(dir,{recursive:true});
const certificates=resolve(dir,"metric-certificates");
const setup=await checkCandidate({id:"setup",code:"namespace MorphismPilot\ntheorem certificate : True := True.intro\nend MorphismPilot"},{project,certificates});
assert.equal(setup.status,"success");
const opts={project,certificates,skipVersionCheck:true,timeoutMs:12000};
const candidates=cases()[0].candidates;
const rows=[];
const summarize=r=>({status:r.status,elapsedMs:r.elapsedMs,audit:r.audit,diagnostic:r.status==="unknown"?(r.stdout+"\n"+r.stderr).slice(0,800):null});
let index=0;
await Promise.all(Array.from({length:2},async()=>{
  while(index<candidates.length){
    const c=candidates[index++];
    const actual=await checkCandidate(c,opts);
    const refutation=c.refutation?await checkCandidate(c.refutation,opts):null;
    const label=actual.status==="success"?1:refutation?.status==="success"?0:null;
    assert.ok(!(actual.status==="success"&&refutation?.status==="success"),c.id+" conflicting certificates");
    rows.push({id:c.id,oracle:c.oracle,actual:summarize(actual),refutation:refutation?summarize(refutation):null,label});
  }
}));
rows.sort((a,b)=>a.id.localeCompare(b.id));
const counts={positive:rows.filter(r=>r.label===1).length,negative:rows.filter(r=>r.label===0).length,unknown:rows.filter(r=>r.label===null).length};
await writeFile(resolve(dir,"metric-report.json"),JSON.stringify({toolchain:setup.version,cases:rows,counts},null,2)+"\n");
console.log("Metric certificates",counts);
assert.equal(counts.positive,6,"expected six verified positive candidates");
assert.equal(counts.negative,57,"expected 57 certified refutations of admissibility");

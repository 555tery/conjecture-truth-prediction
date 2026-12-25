import assert from "node:assert/strict";
import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { cases as groupCases } from "./torsor_cases.mjs";
import { cases as latticeCases } from "./lattice_cases.mjs";
import { checkCandidate } from "./kernel-check.mjs";
import { cases as syntheticCases } from "../learning_cases.mjs";
import { solve, translate } from "../solver.mjs";
import { makeFeatures, makeSymbolicScore } from "../features.mjs";
import { train, predict } from "../mlp.mjs";

const project=process.cwd();
const dir=resolve(process.argv[2]??"/tmp/mathlib-morphism-report");
await mkdir(dir,{recursive:true});
const certificates=resolve(dir,"certificates");
const first=await checkCandidate({id:"setup",code:"namespace MorphismPilot\ntheorem certificate : True := True.intro\nend MorphismPilot"},{project,certificates});
assert.equal(first.status,"success",JSON.stringify(first));
const opts={project,certificates,skipVersionCheck:true,timeoutMs:12000};
function info(r){return {id:r.id,status:r.status,reason:r.reason,elapsedMs:r.elapsedMs,audit:r.audit,sha256:r.sha256,diagnostic:r.status==="unknown"?(r.stdout+"\n"+r.stderr).slice(0,1000):null};}
function withAudit(c,d) {
  return {...d,code:d.code+`\nopen Lean in
run_cmd do
  let some info := (← getEnv).find? \`MorphismPilot.certificate | throwError "missing certificate"
  let some proof := info.value? true | throwError "missing proof"
  unless proof.getUsedConstantsAsSet.contains \`${c.sourceTheorem} do
    throwError "source theorem not referenced"
  unless proof.getUsedConstantsAsSet.contains \`MorphismPilot.witness do
    throwError "recovered bridge not referenced"
`};
}
function exact(c,d){
  return c.theory.axioms.every(a=>JSON.stringify(translate(a.left,d.mapping,false))===JSON.stringify(translate(a.right,d.mapping,false)));
}

const report={toolchain:first.version,group:[],lattice:[],note:"Small held-out group-action extension of earlier synthetic model; lattice corpus is development-only, no learned comparison yet. Unknown is not false."};
const startTraining=performance.now();
const rows=syntheticCases().filter(c=>c.split==="train").flatMap(c=>{
  const feature=makeFeatures(c.theory,c.options);
  return solve(c.theory,c.options).states.filter(s=>Object.keys(s.mapping).length).map(s=>({features:feature(s.mapping),label:Number(s.exists)}));
});
const model=train(rows,{seed:17,hidden:24,epochs:16});
report.trainingMs=performance.now()-startTraining;
for(const c of groupCases()){
  const labels=[];
  for(const d of c.candidates){
    const r=await checkCandidate(d,opts);
    labels.push({...info(r),exactLabel:d.exactLabel});
  }
  const expected=c.candidates.filter(d=>d.exactLabel===1).length;
  const observed=labels.filter(d=>d.status==="success").length;
  const matches=labels.every(d=>(d.status==="success")===Boolean(d.exactLabel));
  const comparisons={};
  const methods=["plain","symbolic","neural","exact"];
  for(const strategy of methods){
    const start=performance.now();
    let ordered=[...c.candidates];
    if(strategy==="symbolic"||strategy==="neural"){
      const score=strategy==="symbolic"?makeSymbolicScore(c.theory,c.options):m=>predict(model,feature(m));
      const feature=strategy==="neural"?makeFeatures(c.theory,c.options):null;
      ordered=ordered.map(d=>({d,p:score(d.mapping)})).sort((a,b)=>b.p-a.p).map(x=>x.d);
    }
    if(strategy==="exact")ordered=ordered.filter(d=>exact(c,d));
    const attempts=[];
    for(const d of ordered){
      const result=await checkCandidate(d,opts);
      attempts.push(info(result));
      if(result.status==="success")break;
    }
    comparisons[strategy]={elapsedMs:performance.now()-start,success:attempts.at(-1)?.status==="success",attempts};
  }
  report.group.push({id:c.id,family:c.family,expected,observed,matches,labels,comparisons});
  console.log(c.id, "certified", observed, "/",expected, "compared",Object.fromEntries(Object.entries(comparisons).map(([k,v])=>[k,{ms:v.elapsedMs,attempts:v.attempts.length,success:v.success}])));
}

const jobs=latticeCases().flatMap(c=>c.candidates.map(d=>({c,d})));
let index=0;
const results=[];
await Promise.all(Array.from({length:2},async()=>{
  while(index<jobs.length){
    const {c,d}=jobs[index++];
    const r=await checkCandidate(withAudit(c,d),opts);
    results.push({caseId:c.id,family:c.family,split:"development",...info(r)});
  }
}));
for(const c of latticeCases()){
  const labels=results.filter(r=>r.caseId===c.id).sort((a,b)=>a.id.localeCompare(b.id));
  const successes=labels.filter(r=>r.status==="success").map(r=>r.id);
  report.lattice.push({id:c.id,family:c.family,successes,labels});
  console.log(c.id,"certified",successes);
}
await writeFile(resolve(dir,"report.json"),JSON.stringify(report,null,2)+"\n");
assert.ok(report.group.every(c=>c.matches),"group certificates disagree with exact bounded labels; inspect report");
const expectedLattice={"bool-implication-inf":"and","bool-implication-sup":"or","set-inclusion-inf":"and","set-inclusion-sup":"or","nat-divisibility-inf":"gcd","nat-divisibility-sup":"lcm","set-boolean-ring":"xor-and"};
assert.ok(report.lattice.every(c=>c.successes.includes(expectedLattice[c.id])),"at least one expected lattice certificate did not compile; inspect report (unknown is not false)");


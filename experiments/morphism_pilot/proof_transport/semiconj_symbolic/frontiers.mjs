import fs from "node:fs/promises";
import {resolve} from "node:path";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
const out=resolve(process.argv[2]??".");
const rows=(await fs.readFile(resolve(out,"evaluator-labels.jsonl"),"utf8")).trim().split("\n").map(JSON.parse);
const hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const inputs=[],labels=[],groups=[],audit=[];
for(let d=0;d<6;d++){
 const parents=new Map();
 for(const x of rows){
  const prefix=x.coefficients.slice(0,d),key=JSON.stringify([x.caseId,prefix]);
  const p=parents.get(key)??{caseId:x.caseId,prefix,children:new Map()};
  const v=x.coefficients[d],child=p.children.get(v)??{value:v,localCompletions:0,validCompletions:0};
  child.localCompletions++;child.validCompletions+=x.label;
  p.children.set(v,child);parents.set(key,p);
 }
 let included=0,pairs=0,n=0;
 for(const p of parents.values()){
  const children=[...p.children.values()].sort((a,b)=>a.value-b.value);
  const pos=children.filter(x=>x.validCompletions>0).length,neg=children.length-pos;
  if(!pos||!neg)continue;
  const groupId="POLYFRONTIER-"+hash([p.caseId,p.prefix]);
  const evalRows=[];
  for(const c of children){
   const id="POLYSTATE-"+hash([p.caseId,[...p.prefix,c.value]]);
   inputs.push({id,groupId,caseId:p.caseId,prefix:p.prefix,nextCoefficient:d,candidate:c.value,family:"integer-polynomial-semiconjugacy",split:"train",passesLocal:true});
   const r={id,groupId,label:Number(c.validCompletions>0),localCompletionCount:c.localCompletions,validCompletionCount:c.validCompletions};
   labels.push(r);evalRows.push(r);
  }
  groups.push({groupId,caseId:p.caseId,parentPrefix:p.prefix,domain:[-2,-1,0,1,2],survivingCandidates:children.map(x=>x.value),excludedBySoundLocalFilter:[-2,-1,0,1,2].filter(v=>!p.children.has(v)),
    children:evalRows,parentLabel:1,complete:true,mixed:true,pairs:pos*neg});
  included++;pairs+=pos*neg;n+=children.length;
 }
 audit.push({depth:d,parents:parents.size,mixedGroups:included,pairs,rows:n});
}
assert.equal(new Set(inputs.map(x=>x.id)).size,inputs.length);
const write=(name,rows)=>fs.writeFile(resolve(out,name),rows.map(x=>JSON.stringify(x)).join("\n")+"\n");
await write("frontier-inputs.jsonl",inputs);
await write("frontier-evaluator-labels.jsonl",labels);
await write("frontier-evaluator-groups.jsonl",groups);
await fs.writeFile(resolve(out,"frontier-audit.json"),JSON.stringify({audit,groups:groups.length,states:inputs.length,pairs:groups.reduce((s,g)=>s+g.pairs,0),
 semantics:"Label indicates existence of at least one complete valid chart extending the partial prefix plus child coefficient. All 5 next-coefficient candidates reviewed against exhaustive complete finite grammar. Missing children have no complete local-screen survivor; that screen is sound. All local survivors evaluated exactly. Only mixed groups retained; case-wise splits mandatory. Input files have no exact feasibility labels or completion counts."},null,2)+"\n");
console.log(JSON.stringify({audit,groups:groups.length,states:inputs.length,pairs:groups.reduce((s,g)=>s+g.pairs,0)}));

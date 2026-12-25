import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {resolve,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
import {performance} from "node:perf_hooks";
const dir=dirname(fileURLToPath(import.meta.url)),out=resolve(process.argv[2]??dir);
const contexts=JSON.parse(await fs.readFile(resolve(dir,"contexts.json"),"utf8"));
const source=JSON.parse(await fs.readFile(resolve(dir,"source.json"),"utf8"));
const range=n=>Array.from({length:n},(_,i)=>i),hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const key=(i,j)=>i*16+j;
const from=xs=>new Map(xs.filter(x=>x[2]).map(([i,j,c])=>[key(i,j),BigInt(c)]));
function add(a,b){const r=new Map(a);for(const [k,v]of b){let t=(r.get(k)||0n)+v;if(t===0n)r.delete(k);else r.set(k,t)}return r}
function scale(a,r){r=BigInt(r);return r===0n?new Map():new Map([...a].map(([k,v])=>[k,v*r]));}
function mul(a,b){const r=new Map();for(const [i,x]of a)for(const[j,y]of b){assert.ok((i%16)+(j%16)<16);const k=i+j,t=(r.get(k)||0n)+x*y;if(t===0n)r.delete(k);else r.set(k,t)}return r}
function powers(a,n){const p=[new Map([[0,1n]])];for(let i=1;i<=n;i++)p.push(mul(p.at(-1),a));return p}
const linear=(coef,ps)=>coef.reduce((r,c,i)=>add(r,scale(ps[i],c)),new Map());
const evalP=(p,x,y)=>p.reduce((s,[i,j,c])=>s+BigInt(c)*BigInt(x)**BigInt(i)*BigInt(y)**BigInt(j),0n);
const evalG=(coef,z)=>coef.reduce((s,c,i)=>s+BigInt(c)*z**BigInt(i),0n);
const evalChart=(v,x,y)=>BigInt(v[0])*x+evalG(v.slice(1),y);
const tuples=[];function go(v){if(v.length===6){if(v[0]||v.slice(2).some(Boolean))tuples.push(v);return}for(let a=-2;a<=2;a++)go([...v,a]);}go([]);
assert.equal(tuples.length,15620);
const grid=range(3).map(i=>i-1).flatMap(x=>range(3).map(i=>i-1).map(y=>[x,y]));
const separating=range(3).map(i=>i-1).flatMap(x=>range(9).map(i=>i-4).map(y=>[x,y]));
const inputs=[],labels=[],summary=[],sample=[],baselineFiles=[];
const certdir=resolve(out,"certificates");await fs.mkdir(certdir,{recursive:true});
function term(coeff,x,y,i,j){const args=[];if(i)args.push(i===1?x:x+"^"+i);if(j)args.push(j===1?y:y+"^"+j);if(coeff!==1||!args.length)args.unshift("("+coeff+")");return args.join(" * ")}
function expr(terms,x,y){return terms.map(([i,j,c])=>term(c,x,y,i,j)).join(" + ")||"0";}
function chart(v){return expr([[1,0,v[0]],...v.slice(1).map((c,j)=>[0,j,c])].filter(x=>x[2]),"p.1","p.2")}
function render(c){
 return `import Mathlib

namespace Input

def scalar (z : ℤ) : ℤ := ${expr(c.scalar.map((k,i)=>[i,0,k]).filter(x=>x[2]),"z","unused")}

def next (p : ℤ × ℤ) : ℤ × ℤ :=
  (${expr(c.targetX,"p.1","p.2")}, ${expr(c.targetY,"p.1","p.2")})

#check Function.Semiconj.iterate_right

end Input
`;
}
for(const c of contexts){
 const start=performance.now(),F=from(c.targetX),Y=from(c.targetY),Yp=powers(Y,4);
 const evalGrid=pts=>pts.map(([x,y])=>[BigInt(x),BigInt(y),evalP(c.targetX,x,y),evalP(c.targetY,x,y)]);
 const local=evalGrid(grid),sep=evalGrid(separating);
 const successes=[],hard=[],easy=[];
 let checkedLocal=0,coeffChecks=0,checkedSep=0;
 const equality=(v,[x,y,X,Y])=>evalChart(v,X,Y)===evalG(c.scalar,evalChart(v,x,y));
 for(const v of tuples){
  let fail=local.find(q=>{checkedLocal++;return !equality(v,q)});
  const id="POLYSEMICONJ-"+hash([c.id,v]);
  if(fail){
   const rec={id,caseId:c.id,coefficients:v,label:0,passesLocal:false,witness:fail.slice(0,2).map(Number)};
   easy.push(rec);continue;
  }
  const g=from([[1,0,v[0]],...v.slice(1).map((a,i)=>[0,i,a])]),gF=add(scale(F,v[0]),linear(v.slice(1),Yp));
  const gp=powers(g,c.scalar.length-1);
  const Gg=linear(c.scalar,gp),difference=add(gF,scale(Gg,-1));
  assert.ok([...difference.keys()].every(k=>Math.floor(k/16)<=2&&k%16<=8));
  coeffChecks+=Gg.size+gF.size;
  fail=sep.find(q=>{checkedSep++;return !equality(v,q)});
  assert.equal(difference.size===0,fail===undefined);
  const label=Number(difference.size===0);
  const rec={id,caseId:c.id,coefficients:v,label,passesLocal:true,witness:fail?fail.slice(0,2).map(Number):null,
   residual:[...difference].sort((a,b)=>a[0]-b[0]).map(([k,x])=>[Math.floor(k/16),k%16,x.toString()])};
  (label?successes:hard).push(rec);
  inputs.push({id,caseId:c.id,family:"integer-polynomial-semiconjugacy",coefficients:v,prefix:v.slice(0,-1),candidate:v.at(-1),passesLocal:true,split:"train"});
  labels.push(rec);
 }
 assert.equal(successes.length+hard.length+easy.length,tuples.length);
 const byHash=xs=>xs.slice().sort((a,b)=>a.id.localeCompare(b.id));
 const pick=[...byHash(successes).slice(0,3),...byHash(hard).slice(0,3),...byHash(easy).slice(0,1)];
 sample.push(...pick);
 const inputLean=render(c),caseDir=resolve(out,"case-inputs");await fs.mkdir(caseDir,{recursive:true});
 await fs.writeFile(resolve(caseDir,c.id+".lean"),inputLean);
 for(const r of pick){
  const name="Candidate_"+r.id.slice(-10);
  let text=inputLean+`\nnamespace ${name}\n\ndef chart (p : ℤ × ℤ) : ℤ := ${chart(r.coefficients)}\n\n`;
  if(r.label){
   text+=`#count_heartbeats in
theorem one_step : Function.Semiconj chart Input.next Input.scalar := by
  rintro ⟨x, y⟩
  simp [chart, Input.next, Input.scalar] <;> ring

#count_heartbeats in
theorem transported (n : ℕ) (u : ℤ × ℤ) :
    chart ((Input.next^[n]) u) = (Input.scalar^[n]) (chart u) :=
  (one_step.iterate_right n) u

#print axioms transported

`;
  }else{
   const [x,y]=r.witness;
   text+=`#count_heartbeats in
theorem refutation : ¬ Function.Semiconj chart Input.next Input.scalar := by
  intro h
  have he := h ((${x}, ${y}) : ℤ × ℤ)
  norm_num [chart, Input.next, Input.scalar] at he

#print axioms refutation

`;
  }
  text+="end "+name+"\n";
  await fs.writeFile(resolve(certdir,name+".lean"),text);
  r.certificate=name+".lean";
  if(r.label){
   const bname="Stock_"+r.id.slice(-10);
   const stock=inputLean+`\nnamespace ${bname}\n\ndef chart (p : ℤ × ℤ) : ℤ := ${chart(r.coefficients)}\n\n
#count_heartbeats in
theorem stock_baseline (n : ℕ) (u : ℤ × ℤ) :
    chart ((Input.next^[n]) u) = (Input.scalar^[n]) (chart u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, ih]
    apply congrArg (Input.scalar^[n])
    rcases u with ⟨x, y⟩
    simp [chart, Input.next, Input.scalar] <;> ring

#print axioms stock_baseline

end ${bname}
`;
   await fs.writeFile(resolve(certdir,bname+".lean"),stock);
   r.baselineCertificate=bname+".lean";
   baselineFiles.push({id:r.id,caseId:r.caseId,file:bname+".lean"});
  }
 }
 summary.push({caseId:c.id,candidates:tuples.length,positive:successes.length,localHardNegatives:hard.length,easyNegative:easy.length,
   localSurvivors:successes.length+hard.length,localChecks:checkedLocal,exactCoefficientChecks:coeffChecks,independentSeparatingChecks:checkedSep,
   kernelSample:pick.length,elapsedMs:performance.now()-start});
}
const writeJSONL=(name,rows)=>fs.writeFile(resolve(out,name),rows.map(r=>JSON.stringify(r)).join("\n")+"\n");
await writeJSONL("candidate-inputs.jsonl",inputs);
await writeJSONL("evaluator-labels.jsonl",labels);
await writeJSONL("kernel-sample-evaluator.jsonl",sample);
await writeJSONL("baseline-sample-evaluator.jsonl",baselineFiles);
await fs.writeFile(resolve(out,"sources-input.json"),JSON.stringify(contexts.map(c=>({id:c.id,scalar:c.scalar})),null,2)+"\n");
await fs.writeFile(resolve(out,"targets-input.json"),JSON.stringify(contexts.map(c=>({id:c.id,targetX:c.targetX,targetY:c.targetY})),null,2)+"\n");
const report={sourceTheorem:source.theorem,mathlib:source.mathlib,cases:summary,
  totalGrammarCandidates:summary.reduce((s,c)=>s+c.candidates,0),localSurvivors:inputs.length,positive:labels.filter(r=>r.label).length,hardNegative:labels.filter(r=>!r.label).length,
  kernelSample:sample.length,stockBaselines:baselineFiles.length,independentAudit:"Every sample-filter negative has exact integer counterexample. Every surviving candidate has exact BigInt polynomial coefficient label, independently checked on a full 3×9 separating grid (degree in x≤2, y≤8).",
  selection:"Input contexts fixed before labels. Kernel sample deterministically stratified by case and positive/hard/easy negative class using candidate-ID hash; not a population test. Local survivors all preserved as inputs/labels. Case-wise holdout required; no target family.",
  compileStatus:"Generated; Lean typecheck pending."};
await fs.writeFile(resolve(out,"report.json"),JSON.stringify(report,null,2)+"\n");
console.log(JSON.stringify(report));

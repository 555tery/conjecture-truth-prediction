import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {resolve,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const dir=dirname(fileURLToPath(import.meta.url)),out=resolve(process.argv[2]??dir);
const C=JSON.parse(await fs.readFile(resolve(dir,"contexts.json"),"utf8"));
const S=JSON.parse(await fs.readFile(resolve(dir,"source.json"),"utf8"));
const generic=await fs.readFile(resolve(dir,"GeneralMatrixSource.lean"),"utf8");
const hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const range=n=>Array.from({length:n},(_,i)=>i),mul=(A,B)=>A.map(r=>[r[0]*B[0][0]+r[1]*B[1][0],r[0]*B[0][1]+r[1]*B[1][1]]);
const det=P=>P[0][0]*P[1][1]-P[0][1]*P[1][0];
const tuples=[];for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++)for(let d=-3;d<=3;d++)tuples.push([[a,b],[c,d]]);
const lin=(r,v)=>r.map((a,i)=>a===0?null:a===1?v+" "+i:"("+a+") * "+v+" "+i).filter(Boolean).join(" + ")||"0";
const mat=M=>`!![${M[0].join(", ")}; ${M[1].join(", ")}]`;
function source(c){return `namespace MatrixSource

def M : Matrix (Fin 2) (Fin 2) ℚ := ${mat(c.source)}

theorem sourceTwo (v : Fin 2 → ℚ) :
    M *ᵥ (M *ᵥ v) = (${c.trace} : ℚ) • (M *ᵥ v) - (${c.det} : ℚ) • v := by
  have ht : M.trace = (${c.trace} : ℚ) := by norm_num [M, Matrix.trace, Fin.sum_univ_two]
  have hd : M.det = (${c.det} : ℚ) := by norm_num [M, Matrix.det_fin_two]
  simpa only [ht, hd] using GeneralMatrixSource.stepTwo M v

end MatrixSource

`;}
function target(c){return `namespace PairTarget

abbrev State := Fin 2 → ℚ

def next (v : State) : State :=
  fun i => if i = 0 then ${lin(c.target[0],"v")} else ${lin(c.target[1],"v")}

def state (v : State) : Nat → State
  | 0 => v
  | n+1 => next (state v n)

def Statement : Prop :=
  ∀ (v : State) (n : Nat), state v (n+2) =
    (${c.trace} : ℚ) • state v (n+1) - (${c.det} : ℚ) • state v n

end PairTarget

`;}
function chart(P){return `def chart (v : PairTarget.State) : Fin 2 → ℚ :=
  fun i => if i = 0 then ${lin(P[0],"v")} else ${lin(P[1],"v")}

`;}
const inp=[],labels=[],manifest=[],sum=[],certdir=resolve(out,"certificates");
await fs.mkdir(certdir,{recursive:true});
await fs.writeFile(resolve(out,"GeneralMatrixSource.lean"),generic);
for(const c of C){
 const p=[],neg=[],sing=[];
 for(const P of tuples){
  const id="CHART-"+hash([c.id,P]),D=det(P),L=mul(P,c.target),R=mul(c.source,P);
  let witness=null;for(let i=0;i<2&&!witness;i++)for(let j=0;j<2;j++)if(L[i][j]!==R[i][j]){witness={i,j,left:L[i][j],right:R[i][j]};break}
  const x={id,caseId:c.id,P,det:D,label:Number(D!==0&&!witness),witness,kind:D===0?"singular":witness?"not-intertwining":"valid"};
  (x.kind==="valid"?p:x.kind==="singular"?sing:neg).push(x);
  inp.push({id,caseId:c.id,P,nonzeroEntries:P.flat().filter(Boolean).length,coefficientL1:P.flat().reduce((s,z)=>s+Math.abs(z),0),coefficientMax:Math.max(...P.flat().map(Math.abs))});labels.push(x);
 }
 assert.equal(p.length+neg.length+sing.length,tuples.length);
 const sorted=x=>x.slice().sort((a,b)=>a.id.localeCompare(b.id));
 const pick=[...sorted(p),...sorted(neg).slice(0,2),...sorted(sing).slice(0,2)];
 for(const x of pick){
  const name="Candidate_"+x.id.slice(-10);
  let text=generic+source(c)+target(c)+"namespace "+name+"\n\n"+chart(x.P);
  if(x.kind==="valid"){
   text+=`#count_heartbeats in
theorem chart_injective : Function.Injective chart := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [chart] at h0 h1
  funext i
  fin_cases i
  · change u 0 = v 0; linarith
  · change u 1 = v 1; linarith

#count_heartbeats in
theorem chart_step (v : PairTarget.State) :
    chart (PairTarget.next v) = MatrixSource.M *ᵥ chart v := by
  funext i
  fin_cases i <;> simp [chart, PairTarget.next, MatrixSource.M, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] <;> ring

#count_heartbeats in
theorem chart_linear (a b : ℚ) (u v : PairTarget.State) :
    chart (a • u - b • v) = a • chart u - b • chart v := by
  funext i
  fin_cases i <;> simp [chart, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring

#count_heartbeats in
theorem transported_step (v : PairTarget.State) :
    PairTarget.next (PairTarget.next v) =
      (${c.trace} : ℚ) • PairTarget.next v - (${c.det} : ℚ) • v := by
  apply chart_injective
  simp only [chart_step, chart_linear]
  exact MatrixSource.sourceTwo (chart v)

#count_heartbeats in
theorem transported : PairTarget.Statement := by
  intro v n
  exact transported_step (PairTarget.state v n)

#print axioms transported

`;
  } else if(x.kind==="not-intertwining"){
   const w=x.witness,vec=range(2).map(i=>Number(i===w.j));
   text+=`#count_heartbeats in
theorem refutation : ¬ (∀ v : PairTarget.State,
    chart (PairTarget.next v) = MatrixSource.M *ᵥ chart v) := by
  intro h
  have he := congrFun (h (![ ${vec.join(", ")} ] : Fin 2 → ℚ)) ${w.i}
  norm_num [chart, PairTarget.next, MatrixSource.M, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at he

#print axioms refutation

`;
  }else{
   const row=x.P.find(r=>r.some(Boolean))??[0,0],v=row.some(Boolean)?[row[1],-row[0]]:[1,0];
   assert.ok(x.P.every(r=>r[0]*v[0]+r[1]*v[1]===0));const i=v.findIndex(Boolean);
   text+=`#count_heartbeats in
theorem refutation : ¬ Function.Injective chart := by
  intro h
  have he : chart (![ ${v.join(", ")} ] : Fin 2 → ℚ) = chart (![0, 0] : Fin 2 → ℚ) := by
    funext j
    fin_cases j <;> norm_num [chart]
  have hm := congrFun (h he) ${i}
  norm_num at hm

#print axioms refutation

`;
  }
  text+="end "+name+"\n";await fs.writeFile(resolve(certdir,name+".lean"),text);manifest.push({id:x.id,caseId:c.id,kind:x.kind==="valid"?"transport":"refutation",file:name+".lean"});
 }
 const stock=`import Mathlib\n\n`+target(c)+`namespace StockBaseline

#count_heartbeats in
theorem stock : PairTarget.Statement := by
  intro v n
  let w := PairTarget.state v n
  change PairTarget.next (PairTarget.next w) = (${c.trace} : ℚ) • PairTarget.next w - (${c.det} : ℚ) • w
  funext i
  fin_cases i <;> simp [PairTarget.next, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] <;> ring

#print axioms stock

end StockBaseline
`;
 await fs.writeFile(resolve(certdir,"Stock_"+c.id+".lean"),stock);manifest.push({caseId:c.id,kind:"stock",file:"Stock_"+c.id+".lean"});
 sum.push({caseId:c.id,grammar:tuples.length,positive:p.length,nonintertwining:neg.length,singular:sing.length,kernelSample:pick.length+1});
}
const write=(name,rows)=>fs.writeFile(resolve(out,name),rows.map(r=>JSON.stringify(r)).join("\n")+"\n");
await write("candidate-inputs.jsonl",inp);await write("evaluator-labels.jsonl",labels);await write("kernel-manifest-evaluator.jsonl",manifest);
await fs.writeFile(resolve(out,"report.json"),JSON.stringify({source:S,summary:sum,certificates:manifest.length,semantics:"Exact integer matrix polynomial identities and determinant criterion; labels are candidate chart validity, not target recurrence truth. All positive charts sampled for cost comparison; four controls per context refute strict predicates.",compileStatus:"pending"},null,2)+"\n");
console.log(JSON.stringify({summary:sum,certificates:manifest.length}));

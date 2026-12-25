import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {resolve,dirname} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const dir=dirname(fileURLToPath(import.meta.url)),out=resolve(process.argv[2]??dir);
const targets=JSON.parse(await fs.readFile(resolve(dir,"targets.json"),"utf8"));
const source=JSON.parse(await fs.readFile(resolve(dir,"source.json"),"utf8"));
const hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const tuples=[];function go(v){if(v.length===4){tuples.push(v);return}for(let a=-3;a<=3;a++)go([...v,a]);}go([]);
const val=(c,n,d)=>c.reduce((s,x,i)=>s+BigInt(x)*BigInt(n)**BigInt(i)*BigInt(d)**BigInt(3-i),0n);
const local=[[0,1],[1,2],[1,1]],full=[[0,1],[1,3],[2,3],[1,1]];
const sourceLean=`import Mathlib

namespace CompactBoxSource

def Box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

theorem compact : IsCompact Box := by
  unfold Box
  exact isCompact_Icc.prod isCompact_Icc

#check IsCompact.image

end CompactBoxSource

`;
function expr(cs,x){return cs.map((c,i)=>!c?null:i===0?"("+c+")":(c===1?"":"("+c+") * ")+x+(i>1?"^"+i:"")).filter(Boolean).join(" + ")||"0"}
function targetLean(c){return `namespace BandTarget

def denominator (x : ℝ) : ℝ := ${expr(c.denominator,"x")}

def offset (x : ℝ) : ℝ := ${expr(c.offset,"x")}

def residual (p : ℝ × ℝ) : ℝ := denominator p.1 * p.2 - offset p.1

def Region : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ residual p ∧ residual p ≤ 1}

def Statement : Prop := IsCompact Region

end BandTarget

`}
function chart(c,r){return `def reflectX (x : ℝ) : ℝ := ${r.flip?"1 - x":"x"}

def signedY (y : ℝ) : ℝ := ${r.sign<0?"-y":"y"}

def boxY (y : ℝ) : ℝ := ${r.sign<0?"1 - y":"y"}

def numerator (x : ℝ) : ℝ := ${expr(r.Q,"x")}

noncomputable def chart (p : ℝ × ℝ) : ℝ × ℝ :=
  (reflectX p.1, (signedY p.2 + numerator p.1) / BandTarget.denominator (reflectX p.1))

`}
const positiveProof=`def inverse (p : ℝ × ℝ) : ℝ × ℝ :=
  (reflectX p.1, boxY (BandTarget.residual p))

private theorem reflect_twice (x : ℝ) : reflectX (reflectX x) = x := by
  simp [reflectX] <;> ring

private theorem denominator_ne (x : ℝ) : BandTarget.denominator x ≠ 0 := by
  unfold BandTarget.denominator
  positivity

#count_heartbeats in
theorem chart_residual (a b : ℝ) :
    BandTarget.residual (chart (a, b)) = boxY b := by
  change BandTarget.denominator (reflectX a) *
      ((signedY b + numerator a) / BandTarget.denominator (reflectX a)) -
      BandTarget.offset (reflectX a) = boxY b
  field_simp [denominator_ne] <;>
    simp [reflectX, signedY, numerator, boxY, BandTarget.denominator, BandTarget.offset] <;> ring

#count_heartbeats in
theorem chart_inverse (p : ℝ × ℝ) : chart (inverse p) = p := by
  apply Prod.ext
  · exact reflect_twice p.1
  · change (signedY (boxY (BandTarget.residual p)) + numerator (reflectX p.1)) /
      BandTarget.denominator (reflectX (reflectX p.1)) = p.2
    rw [reflect_twice]
    field_simp [denominator_ne] <;>
      simp [reflectX, signedY, boxY, numerator, BandTarget.residual,
      BandTarget.denominator, BandTarget.offset] <;> ring

#count_heartbeats in
theorem chart_image : chart '' CompactBoxSource.Box = BandTarget.Region := by
  ext p
  constructor
  · rintro ⟨⟨a, b⟩, hp, rfl⟩
    change (0 ≤ a ∧ a ≤ 1) ∧ (0 ≤ b ∧ b ≤ 1) at hp
    rcases hp with ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩
    change 0 ≤ reflectX a ∧ reflectX a ≤ 1 ∧
      0 ≤ BandTarget.residual (chart (a, b)) ∧ BandTarget.residual (chart (a, b)) ≤ 1
    rw [chart_residual]
    unfold reflectX boxY
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hp
    change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ BandTarget.residual p ∧ BandTarget.residual p ≤ 1 at hp
    rcases hp with ⟨ha0, ha1, hb0, hb1⟩
    refine ⟨inverse p, ?_, chart_inverse p⟩
    change (0 ≤ reflectX p.1 ∧ reflectX p.1 ≤ 1) ∧
      (0 ≤ boxY (BandTarget.residual p) ∧ boxY (BandTarget.residual p) ≤ 1)
    unfold reflectX boxY
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

#count_heartbeats in
theorem chart_continuous : Continuous chart := by
  have hx : Continuous (fun p : ℝ × ℝ => reflectX p.1) := by
    unfold reflectX
    fun_prop
  have hn : Continuous (fun p : ℝ × ℝ => signedY p.2 + numerator p.1) := by
    unfold signedY numerator
    fun_prop
  have hd : Continuous (fun p : ℝ × ℝ => BandTarget.denominator (reflectX p.1)) := by
    simp only [BandTarget.denominator, reflectX]
    fun_prop
  exact hx.prodMk (hn.div hd (fun p => denominator_ne (reflectX p.1)))

#count_heartbeats in
theorem transported : BandTarget.Statement := by
  change IsCompact BandTarget.Region
  rw [← chart_image]
  exact CompactBoxSource.compact.image chart_continuous

#print axioms transported

`;
const stockProof=`namespace StockBaseline

#count_heartbeats in
theorem stock : BandTarget.Statement := by
  change IsCompact BandTarget.Region
  let B : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-5 : ℝ) 5
  have hc : IsCompact B := isCompact_Icc.prod isCompact_Icc
  apply hc.of_isClosed_subset
  · have hcont : Continuous BandTarget.residual := by
      unfold BandTarget.residual BandTarget.denominator BandTarget.offset
      fun_prop
    have h0 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have h1 : IsClosed {p : ℝ × ℝ | p.1 ≤ 1} := isClosed_le continuous_fst continuous_const
    have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ BandTarget.residual p} := isClosed_le continuous_const hcont
    have h3 : IsClosed {p : ℝ × ℝ | BandTarget.residual p ≤ 1} := isClosed_le hcont continuous_const
    exact h0.inter (h1.inter (h2.inter h3))
  · intro p hp
    change 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ BandTarget.residual p ∧ BandTarget.residual p ≤ 1 at hp
    rcases hp with ⟨h0, h1, h2, h3⟩
    have hs0 : 0 ≤ p.1 ^ 2 := sq_nonneg _
    have hs1 : p.1 ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
    have hc0 : 0 ≤ p.1 ^ 3 := by positivity
    have hc1 : p.1 ^ 3 ≤ 1 := by
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr hs1)]
    have hP0 : -4 ≤ BandTarget.offset p.1 := by unfold BandTarget.offset; linarith
    have hP1 : BandTarget.offset p.1 ≤ 4 := by unfold BandTarget.offset; linarith
    have hD : 1 ≤ BandTarget.denominator p.1 := by unfold BandTarget.denominator; linarith
    have hy0 : -5 ≤ p.2 := by
      by_contra hn
      have hh : BandTarget.denominator p.1 * p.2 ≤ p.2 := by
        simpa using mul_le_mul_of_nonpos_right hD (by linarith : p.2 ≤ 0)
      unfold BandTarget.residual at h2
      linarith
    have hy1 : p.2 ≤ 5 := by
      by_contra hn
      have hh : p.2 ≤ BandTarget.denominator p.1 * p.2 := by
        simpa using mul_le_mul_of_nonneg_right hD (by linarith : 0 ≤ p.2)
      unfold BandTarget.residual at h3
      linarith
    exact ⟨⟨h0, h1⟩, ⟨hy0, hy1⟩⟩

#print axioms stock

end StockBaseline
`;
const certs=resolve(out,"certificates");await fs.mkdir(certs,{recursive:true});
const input=[],label=[],manifest=[],summary=[];
for(const c of targets){
 const pos=[],hard=[],easy=[];
 const exact=(Q,flip,sign,[n,d])=>val(Q,n,d)-val(c.offset,flip?d-n:n,d)-BigInt(sign<0?d**3:0);
 function witness(Q,flip,sign,pts){
  for(const [n,d]of pts){const delta=exact(Q,flip,sign,[n,d]);if(delta!==0n){
   const b=delta>0n?(sign===1?1:0):(sign===1?0:1);return {n,d,b,delta:delta.toString()}}}
  return null;
 }
 for(const flip of [false,true])for(const sign of [-1,1])for(const Q of tuples){
  const id="BAND-"+hash([c.id,flip,sign,Q]),loc=witness(Q,flip,sign,local),counter=loc??witness(Q,flip,sign,full);
  const x={id,caseId:c.id,flip,sign,Q,label:Number(counter===null),witness:counter,passesLocal:loc===null};
  (x.label?pos:x.passesLocal?hard:easy).push(x);
  if(x.passesLocal){input.push({id,caseId:c.id,flip,sign,Q,passesLocal:true});label.push(x)}
 }
 const sorted=x=>x.slice().sort((a,b)=>a.id.localeCompare(b.id));
 const pick=[...sorted(pos),...sorted(hard),...sorted(easy).slice(0,2)];
 assert.equal(pos.length,4);
 for(const x of pick){
  const name="Candidate_"+x.id.slice(-10);
  let text=sourceLean+targetLean(c)+"namespace "+name+"\n\n"+chart(c,x);
  if(x.label)text+=positiveProof;
  else{
   const w=x.witness;
   text+=`#count_heartbeats in
theorem refutation : ¬ (∀ p ∈ CompactBoxSource.Box, chart p ∈ BandTarget.Region) := by
  intro h
  have hp := h (((${w.n} : ℝ) / ${w.d}, (${w.b} : ℝ))) (by norm_num [CompactBoxSource.Box, Set.mem_prod, Set.mem_Icc])
  norm_num [BandTarget.Region, BandTarget.residual, BandTarget.denominator,
    BandTarget.offset, chart, reflectX, signedY, numerator] at hp

#print axioms refutation

`;
  }
  text+="end "+name+"\n";
  await fs.writeFile(resolve(certs,name+".lean"),text);
  manifest.push({id:x.id,caseId:c.id,kind:x.label?"transport":"refutation",file:name+".lean"});
 }
 await fs.writeFile(resolve(certs,"Stock_"+c.id.replaceAll("-","_")+".lean"),sourceLean+targetLean(c)+stockProof);
 manifest.push({caseId:c.id,kind:"stock",file:"Stock_"+c.id.replaceAll("-","_")+".lean"});
 summary.push({caseId:c.id,grammarCandidates:4*tuples.length,positive:pos.length,hardNegative:hard.length,easyNegative:easy.length,localSurvivors:pos.length+hard.length,kernelSample:pick.length+1});
}
const write=(name,rows)=>fs.writeFile(resolve(out,name),rows.map(r=>JSON.stringify(r)).join("\n")+"\n");
await write("candidate-inputs.jsonl",input);
await write("evaluator-labels.jsonl",label);
await write("kernel-manifest-evaluator.jsonl",manifest);
await fs.writeFile(resolve(out,"report.json"),JSON.stringify({source,summary,labels:"Exact by polynomial degree at most 3. Four rational a points distinguish any residual nonzero polynomial. Negative has concrete source box point outside target. Positive chart image equality and continuity Lean proofs generated.",compileStatus:"pending",kernelFiles:manifest.length},null,2)+"\n");
console.log(JSON.stringify({summary,kernelFiles:manifest.length}));

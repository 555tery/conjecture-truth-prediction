import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {performance} from "node:perf_hooks";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const dir=dirname(fileURLToPath(import.meta.url));
const read=async n=>JSON.parse(await fs.readFile(resolve(dir,n),"utf8"));
const S=await read("source.json"),T=await read("target.json");
assert.equal(S.jobs,T.jobs);assert.equal(S.slots,T.slots);
const range=n=>Array.from({length:n},(_,i)=>i);
const matrix=S.choices.map(row=>range(S.slots).map(i=>Number(row.includes(i))));
const target=T.masks.map(row=>range(T.slots).map(i=>Number(Boolean(row&(1<<i)))));
function perms(n){const out=[];function go(p){if(p.length===n)out.push(p);else for(const i of range(n))if(!p.includes(i))go([...p,i])}go([]);return out}
const ps=perms(S.jobs),qs=perms(S.slots),pCount=ps.length,qCount=qs.length;
let t0=performance.now(),bruteChecks=0,brute=[];
for(const p of ps)for(const q of qs){
 let ok=true;for(let i=0;i<T.jobs&&ok;i++)for(let j=0;j<T.slots;j++){bruteChecks++;if(target[i][j]!==matrix[p[i]][q[j]]){ok=false;break}}
 if(ok)brute.push({p,q});
}
let bruteMs=performance.now()-t0;t0=performance.now();
let factorChecks=0,factorized=[];
function matchCols(lists,row,used,p){if(row.length===T.slots){factorized.push({p,q:row});return}for(const j of lists[row.length])if(!used.has(j)){used.add(j);matchCols(lists,[...row,j],used,p);used.delete(j)}}
for(const p of ps){
 const lists=range(T.slots).map(j=>range(S.slots).filter(k=>range(T.jobs).every(i=>{factorChecks++;return target[i][j]===matrix[p[i]][k]})));
 if(lists.every(x=>x.length))matchCols(lists,[],new Set(),p);
}
const factorMs=performance.now()-t0;
assert.deepEqual(factorized,brute);assert.equal(brute.length,1);
const {p,q}=brute[0],ip=range(p.length).map(x=>p.indexOf(x)),iq=range(q.length).map(x=>q.indexOf(x));
let laws=0;for(let j=0;j<T.jobs;j++)for(let k=0;k<T.slots;k++){assert.equal(target[j][k],matrix[p[j]][q[k]]);laws++}
const pop=m=>{let x=0;while(m){m&=m-1;x++}return x};
let positive=0,negative=0,allOutages=[];
for(let A=0;A<(1<<T.slots);A++){
 let hall=true;
 for(let J=0;J<(1<<T.jobs);J++){let N=0;for(let j=0;j<T.jobs;j++)if(J&(1<<j))N|=T.masks[j];if(pop(J)>pop(N&A)){hall=false;break}}
 function exists(j,used){if(j===T.jobs)return true;let choices=T.masks[j]&A&~used;while(choices){let bit=choices&-choices;if(exists(j+1,used|bit))return true;choices^=bit}return false}
 let exact=exists(0,0);assert.equal(exact,hall);if(exact)positive++;else negative++;
 allOutages.push({availableMask:A,feasible:exact});
}
const source=await fs.readFile(resolve(dir,"Source.lean"),"utf8"),targetLean=await fs.readFile(resolve(dir,"Target.lean"),"utf8");
let text="import Mathlib\n\n"+source.replace(/^import Mathlib\s*/,"")+"\n"+targetLean.replace(/^import Mathlib\s*/,"");
text+=`

namespace DiscoveredHallTransport

def jobMap (j : MaskScheduleTarget.Job) : SetFamilySource.Job :=
  ([${p.join(", ")}] : List (Fin 6))[j.val]!

def jobInverse (j : SetFamilySource.Job) : MaskScheduleTarget.Job :=
  ([${ip.join(", ")}] : List (Fin 6))[j.val]!

def jobEquiv : MaskScheduleTarget.Job ≃ SetFamilySource.Job where
  toFun := jobMap
  invFun := jobInverse
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

def slotMap (k : MaskScheduleTarget.Slot) : SetFamilySource.Slot :=
  ([${q.join(", ")}] : List (Fin 8))[k.val]!

def slotInverse (k : SetFamilySource.Slot) : MaskScheduleTarget.Slot :=
  ([${iq.join(", ")}] : List (Fin 8))[k.val]!

def slotEquiv : MaskScheduleTarget.Slot ≃ SetFamilySource.Slot where
  toFun := slotMap
  invFun := slotInverse
  left_inv x := by fin_cases x <;> decide
  right_inv x := by fin_cases x <;> decide

theorem eligible_iff (j : MaskScheduleTarget.Job) (k : MaskScheduleTarget.Slot) :
    MaskScheduleTarget.Eligible j k ↔
      slotEquiv k ∈ SetFamilySource.choices (jobEquiv j) := by
  fin_cases j <;> fin_cases k <;> decide

def activeChoices (A : Finset MaskScheduleTarget.Slot) (j : SetFamilySource.Job) :
    Finset SetFamilySource.Slot :=
  SetFamilySource.choices j ∩ A.map slotEquiv.toEmbedding

theorem neighbor_transport (A : Finset MaskScheduleTarget.Slot)
    (J : Finset MaskScheduleTarget.Job) :
    (MaskScheduleTarget.neighbors A J).map slotEquiv.toEmbedding =
      (J.map jobEquiv.toEmbedding).biUnion (activeChoices A) := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨k, hk, rfl⟩
    change k ∈ A.filter (fun z => ∃ j ∈ J, MaskScheduleTarget.Eligible j z) at hk
    rcases Finset.mem_filter.mp hk with ⟨hkA, j, hjJ, hej⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨jobEquiv j, Finset.mem_map.mpr ⟨j, hjJ, rfl⟩, ?_⟩
    exact Finset.mem_inter.mpr ⟨(eligible_iff j k).mp hej,
      Finset.mem_map.mpr ⟨k, hkA, rfl⟩⟩
  · intro hx
    rcases Finset.mem_biUnion.mp hx with ⟨j', hj', hx⟩
    rcases Finset.mem_map.mp hj' with ⟨j, hjJ, rfl⟩
    rcases Finset.mem_inter.mp hx with ⟨hEl, hA⟩
    rcases Finset.mem_map.mp hA with ⟨k, hkA, rfl⟩
    apply Finset.mem_map.mpr
    refine ⟨k, ?_, rfl⟩
    change k ∈ A.filter (fun z => ∃ j' ∈ J, MaskScheduleTarget.Eligible j' z)
    exact Finset.mem_filter.mpr ⟨hkA, ⟨j, hjJ, (eligible_iff j k).mpr hEl⟩⟩

theorem image_inverse (B : Finset SetFamilySource.Job) :
    (B.map jobEquiv.symm.toEmbedding).map jobEquiv.toEmbedding = B := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_map.mp hj with ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact Finset.mem_map.mpr ⟨jobEquiv.symm x, Finset.mem_map.mpr ⟨x, hx, rfl⟩,
      jobEquiv.apply_symm_apply x⟩

theorem transported_hall : MaskScheduleTarget.HallStatement := by
  classical
  intro A
  constructor
  · intro h
    have hc (B : Finset SetFamilySource.Job) :
        B.card ≤ (B.biUnion (activeChoices A)).card := by
      let J := B.map jobEquiv.symm.toEmbedding
      have hJ : J.map jobEquiv.toEmbedding = B := image_inverse B
      have hC := congrArg Finset.card hJ
      rw [Finset.card_map] at hC
      have hN := congrArg Finset.card (neighbor_transport A J)
      rw [Finset.card_map, hJ] at hN
      rw [← hC, ← hN]
      exact h J
    obtain ⟨f, hf, hm⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (activeChoices A)).mp hc
    let schedule : MaskScheduleTarget.Job → MaskScheduleTarget.Slot :=
      fun j => slotEquiv.symm (f (jobEquiv j))
    refine ⟨schedule, ?_, ?_⟩
    · intro j k he
      exact jobEquiv.injective (hf (slotEquiv.symm.injective he))
    · intro j
      have hMap : slotEquiv (schedule j) = f (jobEquiv j) :=
        slotEquiv.apply_symm_apply _
      rcases Finset.mem_inter.mp (hm (jobEquiv j)) with ⟨hEl, hA⟩
      rcases Finset.mem_map.mp hA with ⟨k, hkA, he⟩
      have hk : k = schedule j := slotEquiv.injective (he.trans hMap.symm)
      refine ⟨?_, (eligible_iff j (schedule j)).mpr ?_⟩
      · rw [← hk]
        exact hkA
      · rw [hMap]
        exact hEl
  · rintro ⟨schedule, hs, hm⟩
    let f : SetFamilySource.Job → SetFamilySource.Slot :=
      fun j => slotEquiv (schedule (jobEquiv.symm j))
    have hf : Function.Injective f := by
      intro i j he
      exact jobEquiv.symm.injective (hs (slotEquiv.injective he))
    have hmem (i : SetFamilySource.Job) : f i ∈ activeChoices A i := by
      let j := jobEquiv.symm i
      have hji : jobEquiv j = i := jobEquiv.apply_symm_apply _
      have hEl := (eligible_iff j (schedule j)).mp (hm j).2
      rw [hji] at hEl
      exact Finset.mem_inter.mpr ⟨hEl, Finset.mem_map.mpr ⟨schedule j, (hm j).1, rfl⟩⟩
    have hc := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (activeChoices A)).mpr ⟨f, hf, hmem⟩
    intro J
    have hh := hc (J.map jobEquiv.toEmbedding)
    rw [Finset.card_map, ← neighbor_transport A J, Finset.card_map] at hh
    exact hh

#print axioms transported_hall

end DiscoveredHallTransport
`;
const out=resolve(process.argv[2]??dir);await fs.mkdir(out,{recursive:true});
await fs.writeFile(resolve(out,"GeneratedTransport.lean"),text);
const digest=x=>createHash("sha256").update(x).digest("hex");
const report={sourceTheorem:S.theorem,mathlib:S.mathlib,grammar:"All independent bijections of target jobs and target slots to the source job and slot sorts.",nominalCandidates:pCount*qCount,brute:{candidates:pCount*qCount,checks:bruteChecks,solutions:brute.length,milliseconds:bruteMs},factorized:{rowPermutations:pCount,checks:factorChecks,solutions:factorized.length,milliseconds:factorMs},independentAgreement:true,eligibilityLaws:laws,uniqueWitness:{jobMap:p,slotMap:q},targetOutageIndependentAudit:{availabilityMasks:allOutages.length,feasible:positive,infeasible:negative,allOutages},inputHashes:{source:digest(source),target:digest(targetLean)},generatedProofHash:digest(text),sourceDependency:"transported_hall both directions call Finset.all_card_le_biUnion_card_iff_exists_injective; neighbor cardinality transported by explicit equivalences",certificateStatus:"Generated; Lean typecheck pending."};
await fs.writeFile(resolve(out,"report.json"),JSON.stringify(report,null,2)+"\n");
console.log(JSON.stringify({...report,targetOutageIndependentAudit:{availabilityMasks:allOutages.length,feasible:positive,infeasible:negative}}));

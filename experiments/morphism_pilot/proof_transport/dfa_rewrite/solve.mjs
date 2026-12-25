import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {performance} from "node:perf_hooks";
import {createHash} from "node:crypto";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
const dir=dirname(fileURLToPath(import.meta.url));
const read=async n=>JSON.parse(await fs.readFile(resolve(dir,n),"utf8"));
const S=await read("source.json"),T=await read("target.json");
const range=n=>Array.from({length:n},(_,i)=>i);
const permutation=[];function perms(p=[]){if(p.length===T.vertices)permutation.push(p);else for(const i of range(T.vertices))if(!p.includes(i))perms([...p,i])}
perms();assert.equal(S.states,T.vertices);
assert.equal(S.transition.length,S.states);assert.ok(S.transition.every(row=>row.length===S.alphabet&&row.every(x=>Number.isInteger(x)&&x>=0&&x<S.states)));
const edgeSet=new Set(T.edges.map(e=>e.join(",")));assert.equal(edgeSet.size,T.edges.length);
const transition=range(T.vertices).map(s=>range(T.labels).map(a=>{const ts=T.edges.filter(([u,b])=>u===s&&a===b).map(x=>x[2]);assert.equal(ts.length,1);assert.ok(ts[0]>=0&&ts[0]<T.vertices);return ts[0]}));
assert.equal(T.edges.length,T.vertices*T.labels);
const mapList=[];function maps(q=[]){if(q.length===T.labels)mapList.push(q);else for(const i of range(S.alphabet))maps([...q,i])}
maps();
let start=performance.now(),bruteChecks=0,bruteFirstFailures=0,brute=[];
for(const p of permutation)for(const q of mapList){
 let ok=true;
 for(let s=0;s<T.vertices&&ok;s++)for(let a=0;a<T.labels;a++){
  bruteChecks++;
  if(p[transition[s][a]]!==S.transition[p[s]][q[a]]){ok=false;bruteFirstFailures++;break}
 }
 if(ok)brute.push({p,q});
}
let bruteMs=performance.now()-start;
start=performance.now();let factorizedChecks=0;const factorized=[];
function products(xs,cb,row=[]){if(row.length===xs.length){cb(row);return}for(const x of xs[row.length])products(xs,cb,[...row,x])}
for(const p of permutation){
 const possibilities=range(T.labels).map(a=>range(S.alphabet).filter(b=>range(T.vertices).every(s=>{factorizedChecks++;return p[transition[s][a]]===S.transition[p[s]][b]})));
 if(possibilities.every(x=>x.length))products(possibilities,q=>factorized.push({p,q}));
}
let factorizedMs=performance.now()-start;
assert.deepEqual(factorized,brute);assert.equal(brute.length,1);
const {p,q}=factorized[0],inverse=range(S.states).map(i=>p.indexOf(i));
let exactLaws=0;
for(let s=0;s<T.vertices;s++)for(let a=0;a<T.labels;a++)for(let t=0;t<T.vertices;t++){
 assert.equal(edgeSet.has([s,a,t].join(",")),S.transition[p[s]][q[a]]===p[t]);exactLaws++;
}
assert.equal(new Set(p).size,S.states);assert.deepEqual(p.map(x=>inverse[x]),range(T.vertices));
const source=await fs.readFile(resolve(dir,"Source.lean"),"utf8"),target=await fs.readFile(resolve(dir,"Target.lean"),"utf8");
let text="import Mathlib\n\n"+source.replace(/^import Mathlib\s*/,"")+"\n"+target.replace(/^import Mathlib\s*/,"");
text+=`

namespace DiscoveredTransport

def vertexMap (s : RewriteTarget.Vertex) : AutomatonSource.State :=
  ([${p.join(", ")}] : List (Fin 7))[s.val]!

def inverseMap (s : AutomatonSource.State) : RewriteTarget.Vertex :=
  ([${inverse.join(", ")}] : List (Fin 7))[s.val]!

def vertexEquiv : RewriteTarget.Vertex ≃ AutomatonSource.State where
  toFun := vertexMap
  invFun := inverseMap
  left_inv s := by fin_cases s <;> decide
  right_inv s := by fin_cases s <;> decide

def labelMap (a : RewriteTarget.Label) : AutomatonSource.Letter :=
  ([${q.join(", ")}] : List (Fin 4))[a.val]!

def mapped : DFA RewriteTarget.Label AutomatonSource.State :=
  AutomatonSource.machine.comap labelMap

theorem edge_iff (s : RewriteTarget.Vertex) (a : RewriteTarget.Label)
    (t : RewriteTarget.Vertex) :
    RewriteTarget.Edge s a t ↔ mapped.step (vertexEquiv s) a = vertexEquiv t := by
  fin_cases s <;> fin_cases a <;> fin_cases t <;> decide

theorem trace_iff_eval (s : RewriteTarget.Vertex) (w : List RewriteTarget.Label)
    (t : RewriteTarget.Vertex) :
    RewriteTarget.Trace s w t ↔ mapped.evalFrom (vertexEquiv s) w = vertexEquiv t := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons he ht ih =>
      rw [DFA.evalFrom_cons, (edge_iff _ _ _).mp he]
      exact ih
  · induction w generalizing s with
    | nil =>
      intro h
      have h' : s = t := vertexEquiv.injective h
      subst t
      exact RewriteTarget.Trace.nil s
    | cons a w ih =>
      intro h
      rw [DFA.evalFrom_cons] at h
      let q := vertexEquiv.symm (mapped.step (vertexEquiv s) a)
      have hq : mapped.step (vertexEquiv s) a = vertexEquiv q :=
        (vertexEquiv.apply_symm_apply _).symm
      refine RewriteTarget.Trace.cons ((edge_iff s a q).mpr hq) (ih q ?_)
      simpa only [← hq] using h

theorem transported_split : RewriteTarget.SplitStatement := by
  intro s t w ht hlen
  have he := (trace_iff_eval s w t).mp ht
  have hc : Fintype.card AutomatonSource.State ≤ w.length := by
    simpa [AutomatonSource.State] using hlen
  obtain ⟨q, a, b, c, hw, hb, hne, h₁, h₂, h₃⟩ :=
    mapped.evalFrom_split (s := vertexEquiv s) (t := vertexEquiv t) hc he
  let z := vertexEquiv.symm q
  have hz : vertexEquiv z = q := vertexEquiv.apply_symm_apply q
  refine ⟨z, a, b, c, hw, ?_, hne, ?_, ?_, ?_⟩
  · simpa [AutomatonSource.State] using hb
  · apply (trace_iff_eval s a z).mpr
    simpa only [hz] using h₁
  · apply (trace_iff_eval z b z).mpr
    simpa only [hz] using h₂
  · apply (trace_iff_eval z c t).mpr
    simpa only [hz] using h₃

theorem transported_pumping : RewriteTarget.PumpStatement := by
  intro s t w h hlen
  obtain ⟨q, a, b, c, hw, hb, hne, ha, hr, hc⟩ :=
    transported_split s t w h hlen
  refine ⟨a, b, c, hw, hb, hne, ?_⟩
  intro n
  exact RewriteTarget.Trace.comp ha
    (RewriteTarget.Trace.comp (RewriteTarget.Trace.repeat hr n) hc)

#print axioms transported_split
#print axioms transported_pumping

end DiscoveredTransport
`;
const out=resolve(process.argv[2]??dir);await fs.mkdir(out,{recursive:true});
await fs.writeFile(resolve(out,"GeneratedTransport.lean"),text);
const digest=x=>createHash("sha256").update(x).digest("hex");
const report={sourceTheorem:S.theorem,mathlib:S.mathlib,sourceStateCount:S.states,sourceAlphabet:S.alphabet,targetLabelCount:T.labels,targetEdgeCount:T.edges.length,
 grammar:"All bijections target vertices→source states, all functions target labels→source letters; not restricted to permutations on alphabet.",nominalCandidates:permutation.length*mapList.length,brute:{candidates:permutation.length*mapList.length,checks:bruteChecks,firstFailures:bruteFirstFailures,solutions:brute.length,milliseconds:bruteMs},factorized:{statePermutations:permutation.length,checks:factorizedChecks,solutions:factorized.length,milliseconds:factorizedMs},independentAgreement:true,edgeEquivalenceChecks:exactLaws,uniqueWitness:{stateMap:p,labelMap:q},bothSourceAndTargetHashes:{source:digest(source),target:digest(target)},generatedProofHash:digest(text),sourceDependency:"transported_pumping → transported_split → mapped.evalFrom_split (Mathlib DFA.evalFrom_split)",certificateStatus:"Generated; Lean typecheck pending. No candidate accepted based on Lean failures."};
await fs.writeFile(resolve(out,"report.json"),JSON.stringify(report,null,2)+"\n");
console.log(JSON.stringify(report));

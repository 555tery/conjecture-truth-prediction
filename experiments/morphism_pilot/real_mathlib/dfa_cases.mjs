import assert from "node:assert/strict";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

// Frozen before testing model outcomes. No group operations or group-derived cases.
const specs=[
  {id:"dfa-terminal-reset",step:[[1,0,2],[2,1,1],[2,0,1]],start:0,accept:[2],hiddenAlphabet:[2,0],hiddenState:[1,2,0]},
  {id:"dfa-threshold-duplicate",step:[[0,1,1],[1,2,2],[2,0,0]],start:1,accept:[0,2],hiddenAlphabet:[1,0],hiddenState:[2,0,1]},
  {id:"dfa-asymmetric-reset",step:[[1,2,0],[2,2,0],[2,0,1]],start:2,accept:[1],hiddenAlphabet:[0,1],hiddenState:[1,0,2]}
];
const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const alphabetMaps=[0,1,2].flatMap(a=>[0,1,2].map(b=>[a,b]));
const inverse=p=>p.map((_,i)=>p.indexOf(i));
function transformed(s,alphabet,state) {
  const si=inverse(state);
  return {step:[0,1,2].map(x=>[0,1].map(a=>state[s.step[si[x]][alphabet[a]]])),
    start:state[s.start],accept:state.filter((_,i)=>s.accept.includes(i)).sort((a,b)=>a-b)};
}
function mismatch(t,u) {
  if(t.start!==u.start)return {kind:"start",lhs:t.start,rhs:u.start};
  for(let s=0;s<3;s++)for(let a=0;a<2;a++)if(t.step[s][a]!==u.step[s][a])
    return {kind:"step",state:s,letter:a,lhs:t.step[s][a],rhs:u.step[s][a]};
  for(let s=0;s<3;s++)if(t.accept.includes(s)!==u.accept.includes(s))
    return {kind:"accept",state:s,lhs:t.accept.includes(s),rhs:u.accept.includes(s)};
  return null;
}
function table(values,expr,k=0) {
  return values.length-k===1?String(values[k]):`if ${expr}.val = ${k} then ${values[k]} else ${table(values,expr,k+1)}`;
}
function transition(t) {
  const rows=t.step.map(row=>"("+table(row,"a")+")");
  return `fun s a => ${table(rows,"s")}`;
}
function acceptExpr(t) {
  return `fun s => ${table([0,1,2].map(i=>t.accept.includes(i)?"true":"false"),"s")}`;
}
export function machineDefs(s,t) {
  return `def sourceStep : Fin 3 → Fin 3 → Fin 3 := ${transition(s)}
def targetStep : Fin 3 → Fin 2 → Fin 3 := ${transition(t)}
def sourceAccept : Fin 3 → Bool := ${acceptExpr(s)}
def targetAccept : Fin 3 → Bool := ${acceptExpr(t)}
def source : DFA (Fin 3) (Fin 3) where
  step := sourceStep
  start := ${s.start}
  accept := {x | sourceAccept x = true}
def target : DFA (Fin 2) (Fin 3) where
  step := targetStep
  start := ${t.start}
  accept := {x | targetAccept x = true}`;
}
export function candidateDefs(alphabet,state) {
  return `def alphabetMap : Fin 2 → Fin 3 := fun x => ${table(alphabet,"x")}
def stateMap : Fin 3 → Fin 3 := fun x => ${table(state,"x")}
def stateInv : Fin 3 → Fin 3 := fun x => ${table(inverse(state),"x")}`;
}
const isoDef=`def stateIso : Fin 3 ≃ Fin 3 where
  toFun := stateMap
  invFun := stateInv
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

def shifted : DFA (Fin 2) (Fin 3) :=
  DFA.reindex stateIso (source.comap alphabetMap)`;
const pre=`import Mathlib
set_option maxHeartbeats 1000000
namespace DfaPilot
`;
function positiveCode(base) {
  return base+`
private theorem fields {α σ : Type} {M N : DFA α σ}
    (hs : M.step = N.step) (ht : M.start = N.start) (ha : M.accept = N.accept) : M = N := by
  cases M
  cases N
  simp_all

theorem witness : target = shifted := by
  apply fields
  · funext s a
    fin_cases s <;> fin_cases a <;> rfl
  · rfl
  · ext s
    change targetAccept s = true ↔ sourceAccept (stateInv s) = true
    fin_cases s <;> decide

theorem certificate : target.accepts = List.map alphabetMap ⁻¹' source.accepts := by
  calc
    target.accepts = shifted.accepts := congrArg DFA.accepts witness
    _ = (source.comap alphabetMap).accepts := DFA.accepts_reindex (source.comap alphabetMap) stateIso
    _ = List.map alphabetMap ⁻¹' source.accepts := DFA.accepts_comap source alphabetMap

end DfaPilot

open Lean in
run_cmd do
  let some info := (← getEnv).find? \`DfaPilot.certificate | throwError "missing certificate"
  let some proof := info.value? true | throwError "missing proof"
  unless proof.getUsedConstantsAsSet.contains \`DFA.accepts_comap do
    throwError "source alphabet theorem not referenced"
  unless proof.getUsedConstantsAsSet.contains \`DFA.accepts_reindex do
    throwError "source state theorem not referenced"
  unless proof.getUsedConstantsAsSet.contains \`DfaPilot.witness do
    throwError "verified bridge not referenced"
`;
}
function negativeCode(base,bad) {
  if(!bad)return null;
  let proof;
  if(bad.kind==="start")proof=`  have e := congrArg (fun M : DFA (Fin 2) (Fin 3) => M.start) h
  have ne : target.start ≠ shifted.start := by decide
  exact ne e`;
  else if(bad.kind==="step")proof=`  have e := congrArg (fun M : DFA (Fin 2) (Fin 3) => M.step ${bad.state} ${bad.letter}) h
  have ne : target.step ${bad.state} ${bad.letter} ≠ shifted.step ${bad.state} ${bad.letter} := by decide
  exact ne e`;
  else {
    const s=bad.state;
    const hleft=bad.lhs?"hp":"hn";
    proof=`  have e := congrArg (fun M : DFA (Fin 2) (Fin 3) => (${s} : Fin 3) ∈ M.accept) h
  have ${hleft} : ${bad.lhs?"":"¬ "}((${s} : Fin 3) ∈ target.accept) := by
    change ${bad.lhs?"":"¬ "}(targetAccept ${s} = true)
    decide
  have ${bad.rhs?"hp":"hn"} : ${bad.rhs?"":"¬ "}((${s} : Fin 3) ∈ shifted.accept) := by
    change ${bad.rhs?"":"¬ "}(sourceAccept (stateInv ${s}) = true)
    decide
  exact ${bad.lhs?"hn (Eq.mp e hp)":"hn (Eq.mpr e hp)"}`;
  }
  return base+`
theorem refutes : target ≠ shifted := by
  intro h
${proof}

end DfaPilot
`;
}
export function cases() {
  const out=[];
  for(const s of specs){
    const t=transformed(s,s.hiddenAlphabet,s.hiddenState);
    const candidates=[];
    for(const [ai,a] of alphabetMaps.entries())for(const [pi,p] of permutations.entries()){
      const transformedCandidate=transformed(s,a,p),bad=mismatch(t,transformedCandidate);
      const id=`a${ai}-p${pi}`,base=pre+machineDefs(s,t)+"\n"+candidateDefs(a,p)+"\n"+isoDef+"\n";
      candidates.push({id,alphabet:a,state:p,oracle:{kind:bad?"finite-field-mismatch":"exact-finite-table-agreement",mismatch:bad},
        checks:["DfaPilot.witness","DfaPilot.certificate"],code:positiveCode(base),
        refutation:bad?{id:id+"-refutation",checks:["DfaPilot.refutes"],code:negativeCode(base,bad)}:null});
    }
    const positive=candidates.filter(c=>!c.refutation).length;
    assert.ok(positive>=1&&positive<54);
    out.push({id:s.id,family:"finite-dfa-interpretation",split:"train",source:s,target:t,
      sourceTheorems:["DFA.accepts_comap","DFA.accepts_reindex"],sourceFile:"Mathlib/Computability/DFA.lean",candidates});
  }
  return out;
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
  const cc=cases();
  if(process.argv[2]==="--json")console.log(JSON.stringify(cc,null,2));
  else console.log(JSON.stringify(cc.map(c=>({id:c.id,candidates:c.candidates.length,
      positiveOracle:c.candidates.filter(x=>!x.refutation).length,
      negativeOracle:c.candidates.filter(x=>x.refutation).length,
      negativesByLaw:Object.fromEntries(["start","step","accept"].map(k=>[k,c.candidates.filter(x=>x.oracle.mismatch?.kind===k).length])),
      target:c.target})),null,2));
}

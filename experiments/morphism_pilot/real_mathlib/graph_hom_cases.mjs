import assert from "node:assert/strict";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
const pathEdges=n=>Array.from({length:n-1},(_,i)=>[i,i+1]);
const completeEdges=n=>Array.from({length:n},(_,i)=>Array.from({length:n-i-1},(_,j)=>[i,i+j+1])).flat();
const bipartiteEdges=(a,b)=>Array.from({length:a},(_,i)=>Array.from({length:b},(_,j)=>[i,a+j])).flat();
const specs=[
  {id:"graph-path3-triangle",source:{n:3,edges:pathEdges(3)},target:{n:3,edges:completeEdges(3)}},
  {id:"graph-bipartite4-edge",source:{n:4,edges:bipartiteEdges(2,2)},target:{n:2,edges:[[0,1]]}},
  {id:"graph-path4-path3",source:{n:4,edges:pathEdges(4)},target:{n:3,edges:pathEdges(3)}}
];
const adj=(g,u,v)=>g.edges.some(([a,b])=>(u===a&&v===b)||(u===b&&v===a));
function maps(n,m){return n===0?[[]]:Array.from({length:m},(_,i)=>maps(n-1,m).map(t=>[i,...t])).flat();}
function table(values,expr,k=0){return values.length-k===1?String(values[k]):`if ${expr}.val = ${k} then ${values[k]} else ${table(values,expr,k+1)}`;}
function adjTerm(g){const rows=Array.from({length:g.n},(_,i)=>"("+table(Array.from({length:g.n},(_,j)=>adj(g,i,j)?"true":"false"),"v")+")");return `fun u v => ${table(rows,"u")}`;}
export function dataDefs(s,t) {
 return `def sourceAdj : Fin ${s.n} → Fin ${s.n} → Bool := ${adjTerm(s)}
def targetAdj : Fin ${t.n} → Fin ${t.n} → Bool := ${adjTerm(t)}`;
}
export function candidateDefs(s,t,f){return `def mapPoint : Fin ${s.n} → Fin ${t.n} := fun x => ${table(f,"x")}`;}
function instances(s,t){return `def source : SimpleGraph (Fin ${s.n}) where
  Adj u v := sourceAdj u v = true
  symm := by
    constructor
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [sourceAdj] at h ⊢
  loopless := by
    constructor
    intro u
    fin_cases u <;> simp [sourceAdj]

def target : SimpleGraph (Fin ${t.n}) where
  Adj u v := targetAdj u v = true
  symm := by
    constructor
    intro u v h
    fin_cases u <;> fin_cases v <;> simp [targetAdj] at h ⊢
  loopless := by
    constructor
    intro u
    fin_cases u <;> simp [targetAdj]`;}
function findBad(s,t,f){for(let u=0;u<s.n;u++)for(let v=0;v<s.n;v++)if(adj(s,u,v)&&!adj(t,f[u],f[v]))return {u,v,target:[f[u],f[v]]};return null;}
function positiveCode(base,s,t){return base+`
def witness : source →g target where
  toFun := mapPoint
  map_rel' := by
    intro u v h
    fin_cases u <;> fin_cases v <;>
      simp [source, target, sourceAdj, targetAdj, mapPoint] at h ⊢

theorem certificate (u v : Fin ${s.n}) (h : source.Reachable u v) :
    target.Reachable (mapPoint u) (mapPoint v) :=
  SimpleGraph.Reachable.map witness h

end GraphHomPilot

open Lean in
run_cmd do
  let some info := (← getEnv).find? \`GraphHomPilot.certificate | throwError "missing certificate"
  let some proof := info.value? true | throwError "missing proof"
  unless proof.getUsedConstantsAsSet.contains \`SimpleGraph.Reachable.map do
    throwError "source graph theorem not referenced"
  unless proof.getUsedConstantsAsSet.contains \`GraphHomPilot.witness do
    throwError "verified graph bridge not referenced"
`;}
function negativeCode(base,s,bad){return base+`
theorem refutes : ¬ (∀ u v : Fin ${s.n}, source.Adj u v → target.Adj (mapPoint u) (mapPoint v)) := by
  intro h
  have yes : source.Adj ${bad.u} ${bad.v} := by
    change sourceAdj ${bad.u} ${bad.v} = true
    decide
  have no : ¬ target.Adj (mapPoint ${bad.u}) (mapPoint ${bad.v}) := by
    change ¬ (targetAdj (mapPoint ${bad.u}) (mapPoint ${bad.v}) = true)
    decide
  exact no (h ${bad.u} ${bad.v} yes)
end GraphHomPilot
`;}
export function cases(){
 return specs.map(c=>{
   const s=c.source,t=c.target;
   const candidates=maps(s.n,t.n).map((f,i)=>{
      const id="map-"+i,bad=findBad(s,t,f),base=`import Mathlib
set_option maxHeartbeats 1000000
namespace GraphHomPilot
`+dataDefs(s,t)+"\n"+instances(s,t)+"\n"+candidateDefs(s,t,f)+"\n";
      return {id,mapping:f,oracle:{kind:bad?"finite-edge-counterexample":"exact-edge-preservation",mismatch:bad},
       checks:["GraphHomPilot.witness","GraphHomPilot.certificate"],code:positiveCode(base,s,t),
       refutation:bad?{id:id+"-refutation",checks:["GraphHomPilot.refutes"],code:negativeCode(base,s,bad)}:null};
   });
   assert.ok(candidates.some(x=>x.refutation)&&candidates.some(x=>!x.refutation));
   return {...c,family:"finite-simple-graph-homomorphism",split:"train",sourceTheorems:["SimpleGraph.Reachable.map"],sourceFile:"Mathlib/Combinatorics/SimpleGraph/Connectivity/Connected.lean",candidates};
 });
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
 const cc=cases();
 if(process.argv[2]==="--json")console.log(JSON.stringify(cc,null,2));
 else console.log(JSON.stringify(cc.map(c=>({id:c.id,candidates:c.candidates.length,positiveOracle:c.candidates.filter(x=>!x.refutation).length,negativeOracle:c.candidates.filter(x=>x.refutation).length})),null,2));
}

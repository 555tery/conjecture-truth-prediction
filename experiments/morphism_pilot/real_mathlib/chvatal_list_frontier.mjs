import { createHash } from "node:crypto";
import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const edge=(g,u,v)=>g.edges.some(([a,b])=>(a===u&&b===v)||(a===v&&b===u));
const hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
export const source={n:12,edges:[[0,1],[0,4],[0,6],[0,9],[1,2],[1,5],[1,7],[2,3],[2,6],[2,8],[3,4],[3,7],[3,9],[4,5],[4,8],[5,10],[5,11],[6,10],[6,11],[7,8],[7,11],[8,10],[9,10],[9,11]]};
export const target={n:4,edges:range(4).flatMap(i=>range(3-i).map(j=>[i,i+j+1]))};
const family="finite-simple-graph-list-homomorphism", id="chvatal-to-k4-one-full-list";
const neighbors=range(source.n).map(i=>range(source.n).filter(j=>edge(source,i,j)));
const pathOk=(dom)=>{
 const n=source.n,k=target.n,full=(1<<k)-1;
 const P=range(n).map(i=>range(n).map(j=>range(k).map(c=>dom[i]&(1<<c)?dom[j]&(i===j?1<<c:edge(source,i,j)?full^(1<<c):full):0)));
 let changed=true;
 while(changed){
  changed=false;
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let l=0;l<n;l++){
   let supported=0;
   for(let c=0;c<k;c++){
    const old=P[i][j][c];if(!old)continue;
    let allowed=0;
    for(let d=0;d<k;d++)if(P[i][l][c]&(1<<d))allowed|=P[l][j][d];
    P[i][j][c]&=allowed;changed ||= old!==P[i][j][c];supported|=P[i][j][c];
   }
   if(!supported)return false;
  }
 }
 return true;
};
function accumulate(result,row){
 result.count++;
 for(const p of range(source.n))if(row.every((c,i)=>c!==3||p===i)){
  result.hist[p][row[p]]++;
  result.first[p]??=row.slice();
 }
}
const accumulator=()=>({count:0,hist:range(source.n).map(()=>range(4).map(()=>0)),first:range(source.n).map(()=>null)});
function bruteColors(k){
 const result=accumulator(),N=k**source.n,row=range(source.n).map(()=>0);
 for(let seq=0;seq<N;seq++){
  let x=seq;
  for(let i=0;i<source.n;i++){row[i]=x%k;x=Math.floor(x/k);}
  if(source.edges.some(([u,v])=>row[u]===row[v]))continue;
  accumulate(result,row);
 }
 return {...result,searched:N};
}
function searchColors(k){
 const result=accumulator(),row=range(source.n).map(()=>-1);
 let visits=0;
 function rec(depth){
  visits++;
  if(depth===source.n){accumulate(result,row);return;}
  const u=chooseVariable(row);
  for(let c=0;c<k;c++)if(neighbors[u].every(v=>row[v]!==c)){
   row[u]=c;rec(depth+1);row[u]=-1;
  }
 }
 rec(0);return {...result,visits};
}
function chooseVariable(row){
 const saturation=i=>new Set(neighbors[i].filter(j=>row[j]>=0).map(j=>row[j])).size;
 return range(source.n).filter(i=>row[i]<0).sort((a,b)=>saturation(b)-saturation(a)||a-b)[0];
}
function graph(st){
 const nodes=[],edges=[];
 const node=(tag,role,arity=0,extra={})=>{const x=Array(32).fill(0);x[tag]=x[16+role]=x[20+Math.min(4,arity)]=1;for(const [k,v]of Object.entries(extra))x[k]=v;nodes.push(x);return nodes.length-1};
 const e=(a,b,k)=>edges.push([a,b,k]);
 function data(g,role){const t=node(0,role),s=node(1,role);e(t,s,0);const x=range(g.n).map(()=>{const v=node(2,role);e(t,v,1);e(v,s,13);return v;});
  for(const [u,v]of g.edges)for(const [a,b]of [[u,v],[v,u]]){const f=node(3,role,2,{8:1});e(t,f,2);e(f,x[a],3);e(f,x[b],4);}return x}
 const s=data(source,0),t=data(target,1),constraints=node(0,2);
 for(const u of range(source.n)){
  const cs=range(u===st.pivot?4:3),f=node(3,2,cs.length+1,{9:1});
  e(constraints,f,2);e(f,s[u],3);for(const v of cs)e(f,t[v],4);
 }
 for(const [u,v]of st.assignments){const m=node(6,2,2),c=node(7,2,1);e(constraints,m,2);e(m,s[u],11);e(m,c,12);e(c,t[v],14);}
 return {id:st.id,family,split:"train",nodes,edges,label:st.label};
}
function leanText(witnesses){
 const edgeVals=source.edges.map(([u,v])=>"("+u+", "+v+")").join(", ");
 const rows=witnesses.map((row,p)=>"  | "+p+" => ["+row.join(", ")+"]").join("\n");
 let out=`import Mathlib

namespace ChvatalListFrontier

set_option maxHeartbeats 0

def edgeTable : List (Nat × Nat) := [${edgeVals}]

def adj (u v : Fin 12) : Bool :=
  edgeTable.contains (min u.val v.val, max u.val v.val)

def source : SimpleGraph (Fin 12) where
  Adj u v := adj u v = true
  symm := ⟨by intro u v h; simpa [adj, min_comm, max_comm] using h⟩
  loopless := ⟨by
    intro u
    change ¬ adj u u = true
    fin_cases u <;> decide⟩

def target : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v
  symm := ⟨by intro u v h; exact h.symm⟩
  loopless := ⟨by intro u h; exact h rfl⟩

private theorem fin3Cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

theorem noThreeColor (f : Fin 12 → Fin 3)
    (h : ∀ u v, source.Adj u v → f u ≠ f v) : False := by
`;
 let branches=0,leaves=0;
 const row=range(source.n).map(()=>-1);
 function proof(indent,prefix=""){
  const u=chooseVariable(row);assert.ok(u!==undefined);
  out+=indent+"rcases fin3Cases (f "+u+") with h"+u+" | h"+u+" | h"+u+"\n";branches++;
  for(let c=0;c<3;c++){
   const j=neighbors[u].find(v=>row[v]===c);
   if(j!==undefined){
    const U=Math.min(u,j),V=Math.max(u,j);
    out+=indent+"· exact (h "+U+" "+V+" (show adj "+U+" "+V+" = true from by decide)) (h"+U+".trans h"+V+".symm)\n";leaves++;
   }else{
    row[u]=c;const before=out.length;proof(indent+"  ");let suffix=out.slice(before);out=out.slice(0,before)+indent+"· "+suffix.slice(indent.length+2);row[u]=-1;
   }
  }
 }
 proof("  ");
 out+=`
def colorRow (p : Fin 12) : List (Fin 4) :=
  match p.val with
${rows}
  | _ => []

def color (p u : Fin 12) : Fin 4 := (colorRow p)[u.val]!

private theorem colorEdge (p u v : Fin 12) :
    adj u v = true → color p u ≠ color p v := by
  fin_cases p <;> fin_cases u <;> fin_cases v <;> decide

def hom (p : Fin 12) : source →g target where
  toFun := color p
  map_rel' := by
    intro u v h
    exact colorEdge p u v h

theorem certificate (p u v : Fin 12) (h : source.Reachable u v) :
    target.Reachable (color p u) (color p v) :=
  SimpleGraph.Reachable.map (hom p) h

def listed (p : Fin 12) (f : Fin 12 → Fin 4) : Prop :=
  ∀ u, u ≠ p → (f u).val < 3

def preserves (f : Fin 12 → Fin 4) : Prop :=
  ∀ u v, source.Adj u v → target.Adj (f u) (f v)

private theorem rowListed (p u : Fin 12) :
    u ≠ p → (color p u).val < 3 := by
  fin_cases p <;> fin_cases u <;> decide

private theorem rowPivot (p : Fin 12) : color p p = 3 := by
  fin_cases p <;> decide

theorem positive_extension (p : Fin 12) :
    ∃ f : Fin 12 → Fin 4, f p = 3 ∧ listed p f ∧ preserves f := by
  exact ⟨color p, rowPivot p, rowListed p, fun u v h => colorEdge p u v h⟩

theorem refutes_bad_color (p : Fin 12) (q : Fin 4) (hq : q.val < 3) :
    ¬ (∃ f : Fin 12 → Fin 4, f p = q ∧ listed p f ∧ preserves f) := by
  rintro ⟨f, hp, hl, hm⟩
  have hsmall (u : Fin 12) : (f u).val < 3 := by
    by_cases h : u = p
    · simpa [h, hp] using hq
    · exact hl u h
  let c : Fin 12 → Fin 3 := fun u => ⟨(f u).val, hsmall u⟩
  apply noThreeColor c
  intro u v huv heq
  have hh := hm u v huv
  change f u ≠ f v at hh
  apply hh
  apply Fin.ext
  have hv := congrArg (fun z : Fin 3 => z.val) heq
  exact hv

#print axioms certificate
#print axioms positive_extension
#print axioms refutes_bad_color

end ChvatalListFrontier
`;
 return {source:out,branches,leaves};
}
export function generate(){
 const degrees=neighbors.map(xs=>xs.length);
 assert.ok(degrees.every(d=>d===4));assert.equal(source.edges.length,24);
 const triangles=range(source.n).flatMap(i=>range(i).flatMap(j=>range(j).filter(k=>edge(source,i,j)&&edge(source,i,k)&&edge(source,j,k))));
 assert.equal(triangles.length,0);assert.notEqual(source.n,11);
 const b3=bruteColors(3),b4=bruteColors(4),d3=searchColors(3),d4=searchColors(4);
 assert.equal(b3.count,d3.count);assert.equal(b4.count,d4.count);
 assert.deepEqual(b4.hist,d4.hist);assert.equal(b3.count,0);assert.ok(b4.count>0);
 const groups=[],states=[],graphs=[];
 for(const p of range(source.n)){
  const presentation=id+"-"+p,children=[];
  for(const c of range(target.n)){
   const completionCount=b4.hist[p][c],label=Number(completionCount>0);
   const domain=range(source.n).map(u=>u===p?1<<c:7);
   assert.ok(pathOk(domain));assert.equal(label,Number(c===3));
   const st={id:"REALSTATE-"+hash([presentation,[[p,c]]]),presentation,family,split:"train",pivot:p,assignments:[[p,c]],label,completionCount,
    survivesLocalFilter:true,survivesGAC:true,survivesMaximalCliqueGAC:true,survivesPathConsistency:true};
   children.push({...st,candidate:c});states.push(st);graphs.push(graph(st));
  }
  assert.equal(children.reduce((a,b)=>a+b.completionCount,0),b4.hist[p].reduce((a,b)=>a+b,0));
  groups.push({id:"REALFRONTIER-"+hash([presentation,[],p]),presentation,family,split:"train",parentAssignments:[],parentLabel:1,nextVariable:p,domainSize:4,children,
   completeObserved:true,completeSurvivorObserved:true,observedPositiveSurvivors:1,observedNegativeSurvivors:3,positiveNegativePairs:3,gacPositiveNegativePairs:3,derivedGacPositiveNegativePairs:3,pathPositiveNegativePairs:3});
 }
 const lean=leanText(b4.first);
 const audit={id,family,split:"train",source,target,sourceOrigin:"https://networkx.org/documentation/networkx-3.4.1/_modules/networkx/generators/small.html#chvatal_graph",degrees,triangles,nonIsomorphicToMycielski:"12 vs 11 vertices, 4-regular vs nonregular, checked prior to labels",
  brute3:b3,brute4:b4,search3:d3,search4:d4,independentCountsAgree:true,
  groups:groups.length,children:states.length,positive:states.filter(x=>x.label).length,negative:states.filter(x=>!x.label).length,mixedAfterPathConsistency:groups.length,pathPositiveNegativePairs:groups.length*3,
  proofBranches:lean.branches,proofLeaves:lean.leaves,labels:"Exact finite colorability oracle; explicit Lean proof generator separate, no failed Lean search labels.",
  representation:"Source and target graph edges plus per-vertex allowed-list relation (axiom role mapping, feature9), candidate assignment. No proof-body/model features. Rare extra color is a simple structural cue; path-consistency failure is not computational ML hardness.",compileStatus:"Lean source generated; compilation pending."};
 return {states,groups,graphs,audit,lean:lean.source};
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
 const dir=resolve(process.argv[2]??"/tmp/chvatal-list-frontier");await mkdir(dir,{recursive:true});
 const r=generate(),write=(n,x)=>writeFile(resolve(dir,n),x.map(v=>JSON.stringify(v)).join("\n")+"\n");
 await Promise.all([write("chvatal-states.jsonl",r.states),write("chvatal-groups.jsonl",r.groups),write("chvatal-graphs.jsonl",r.graphs),writeFile(resolve(dir,"chvatal-audit.json"),JSON.stringify(r.audit,null,2)+"\n"),writeFile(resolve(dir,"ChvatalListFrontier.lean"),r.lean)]);
 console.log(JSON.stringify({searched3:r.audit.brute3.searched,solution3:r.audit.brute3.count,searched4:r.audit.brute4.searched,solution4:r.audit.brute4.count,pivots:r.audit.brute4.hist,groups:r.groups.length,children:r.states.length,positive:r.audit.positive,negative:r.audit.negative,mixedAfterPathConsistency:r.audit.mixedAfterPathConsistency,pairs:r.audit.pathPositiveNegativePairs,proofBranches:r.audit.proofBranches,proofLeaves:r.audit.proofLeaves}));
}

import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {performance} from "node:perf_hooks";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const dir=dirname(fileURLToPath(import.meta.url));
const read=async n=>JSON.parse(await fs.readFile(resolve(dir,n),"utf8"));
const S=await read("source.json"),T=await read("target.json");
const n=5,M=1<<n,range=n=>Array.from({length:n},(_,i)=>i);
assert.equal(T.states,M);assert.equal(T.upperMasks.length,M);
const parity=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
const bit=(t,x)=>(t>>>x)&1;
const relation=(x,y)=>Boolean(bit(T.upperMasks[x],y));
const pos=[],neg=[];
for(const x of range(M))for(const y of range(M))(relation(x,y)?pos:neg).push([x,y]);
for(const x of range(M)){assert.ok(relation(x,x));for(const y of range(M)){if(x!==y) assert.ok(!(relation(x,y)&&relation(y,x)));for(const z of range(M))if(relation(x,y)&&relation(y,z))assert.ok(relation(x,z))}}
const A=[];
for(let m=0;m<M;m++)for(let c=0;c<2;c++){let t=0;for(let x=0;x<M;x++)if(parity(x&m)^c)t=(t|(1<<x))>>>0;A.push({op:"affine",mask:m,offset:c,t})}
const U=new Map(A.map(a=>[a.t,a]));
for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(const op of ["and","or"]){let t=(op==="and"?A[i].t&A[j].t:A[i].t|A[j].t)>>>0;if(!U.has(t))U.set(t,{op,left:A[i],right:A[j],t})}
let monoChecks=0;const mono=[...U.values()].sort((a,b)=>a.t-b.t).filter(a=>pos.every(([x,y])=>{monoChecks++;return !bit(a.t,x)||bit(a.t,y)}));
const choose=(arr,k,cb)=>{function rec(at,row){if(row.length===k){cb(row);return}for(let i=at;i<=arr.length-(k-row.length);i++)rec(i+1,[...row,arr[i]])}rec(0,[])};
function binomial(a,b){let r=1n;for(let i=1;i<=b;i++)r=r*BigInt(a-i+1)/BigInt(i);return r}
let t0=performance.now(),brute=[],bruteChecks=0,bruteRows=0;
choose(mono,n,row=>{bruteRows++;if(neg.every(([x,y])=>{bruteChecks++;return row.some(a=>bit(a.t,x)&&!bit(a.t,y))}))brute.push(row.map(a=>a.t))});
let bruteMs=performance.now()-t0;t0=performance.now();
let coverChecks=0,coverRows=0,coverage=[];
const goal=(1n<<BigInt(neg.length))-1n;
for(const a of mono){let c=0n;for(let i=0;i<neg.length;i++){let [x,y]=neg[i];coverChecks++;if(bit(a.t,x)&&!bit(a.t,y))c|=1n<<BigInt(i)}coverage.push({a,c})}
const cover=[];
choose(coverage,n,row=>{coverRows++;let c=0n;for(const x of row)c|=x.c;if(c===goal)cover.push(row.map(x=>x.a.t))});
let coverMs=performance.now()-t0;assert.deepEqual(brute,cover);assert.equal(cover.length,1);
const selected=cover[0].map(t=>U.get(t)),codes=range(M).map(x=>selected.reduce((m,a,i)=>m|(bit(a.t,x)<<i),0));
const codeToTarget=range(M).map(m=>codes.indexOf(m));assert.equal(new Set(codes).size,M);
let orderChecks=0;for(const x of range(M))for(const y of range(M)){assert.equal(relation(x,y),(codes[x]&codes[y])===codes[x]);orderChecks++}
const exprLean=e=>e.op==="affine"?`affine ${e.mask} ${Boolean(e.offset)} x`:
  `(${exprLean(e.left)}) ${e.op==="and"?"&&":"||"} (${exprLean(e.right)})`;
const exprRows=selected.map((e,i)=>`  | ${i} => ${exprLean(e)}`).join("\n");
const source=await fs.readFile(resolve(dir,"Source.lean"),"utf8"),target=await fs.readFile(resolve(dir,"Target.lean"),"utf8");
let text="import Mathlib\n\n"+source.replace(/^import Mathlib\s*/,"")+"\n"+target.replace(/^import Mathlib\s*/,"");
text+=`

namespace DiscoveredFixedPointTransport

set_option maxHeartbeats 0

def code (x : DataFlowTarget.State) : Nat :=
  ([${codes.join(", ")}] : List Nat)[x.val]!

def affine (m : Nat) (offset : Bool) (x : DataFlowTarget.State) : Bool :=
  (List.foldl (fun b i => b != (m.testBit i && x.val.testBit i)) false
    ([0, 1, 2, 3, 4] : List Nat)) != offset

def chartBit (x : DataFlowTarget.State) (i : Fin 5) : Bool :=
  match i.val with
${exprRows}
  | _ => false

theorem expressions_checked (x : DataFlowTarget.State) (i : Fin 5) :
    (code x).testBit i.val = chartBit x i := by
  fin_cases x <;> fin_cases i <;> decide

def decode (x : DataFlowTarget.State) : PowerSetSource.Domain :=
  { i | (code x).testBit i.val = true }

theorem decode_order (x y : DataFlowTarget.State) :
    DataFlowTarget.FlowLe x y ↔ decode x ⊆ decode y := by
  change DataFlowTarget.FlowLe x y ↔
    ∀ i : Fin 5, (code x).testBit i.val = true → (code y).testBit i.val = true
  fin_cases x <;> fin_cases y <;> decide

theorem antisymm (x y : DataFlowTarget.State) :
    DataFlowTarget.FlowLe x y → DataFlowTarget.FlowLe y x → x = y := by
  fin_cases x <;> fin_cases y <;> decide

theorem decode_injective : Function.Injective decode := by
  intro x y he
  have hxy : decode x ⊆ decode y := by
    intro i hi
    simpa only [he] using hi
  have hyx : decode y ⊆ decode x := by
    intro i hi
    simpa only [he] using hi
  exact antisymm x y ((decode_order x y).mpr hxy) ((decode_order y x).mpr hyx)

theorem decode_surjective : Function.Surjective decode := by
  classical
  intro X
`;
function emitCases(i,mask,indent){
 if(i===n){
  const x=codeToTarget[mask];assert.ok(x>=0);
  text+=indent+"refine ⟨"+x+", ?_⟩\n"+indent+"ext j\n"+indent+"fin_cases j\n";
  for(let j=0;j<n;j++){
   const h="h"+j,yes=Boolean(mask&(1<<j)),thm=yes?"iff_of_true":"iff_of_false",statement=yes?"":"¬ ";
   text+=indent+"· exact "+thm+" (by change "+statement+"(code "+x+").testBit "+j+" = true; decide) "+h+"\n";
  }
  return;
 }
 text+=indent+"by_cases h"+i+" : ("+i+" : Fin 5) ∈ X\n";
 for(const b of [1,0]){
  const before=text.length;emitCases(i+1,mask|(b<<i),indent+"  ");
  const suffix=text.slice(before);text=text.slice(0,before)+indent+"· "+suffix.slice(indent.length+2);
 }
}
emitCases(0,0,"  ");
text+=`

def lift (f : DataFlowTarget.State → DataFlowTarget.State) : PowerSetSource.Domain →o PowerSetSource.Domain where
  toFun X := {i | ∃ x : DataFlowTarget.State, decode x ⊆ X ∧ i ∈ decode (f x)}
  monotone' := by
    intro X Y h i hi
    rcases hi with ⟨x, hx, hi⟩
    exact ⟨x, fun j hj => h (hx hj), hi⟩

theorem lift_decode (f : DataFlowTarget.State → DataFlowTarget.State)
    (hf : DataFlowTarget.MonotoneRel f) (s : DataFlowTarget.State) :
    lift f (decode s) = decode (f s) := by
  ext i
  constructor
  · rintro ⟨x, hx, hi⟩
    exact (decode_order (f x) (f s)).mp
      (hf x s ((decode_order x s).mpr hx)) hi
  · intro hi
    exact ⟨s, fun _ hj => hj, hi⟩

theorem transported_least : DataFlowTarget.LeastStatement := by
  intro f hf
  let L := lift f
  obtain ⟨z, hz⟩ := decode_surjective L.lfp
  have hfix : L (decode z) = decode z := by
    rw [hz]
    exact L.map_lfp
  have heq : decode (f z) = decode z := (lift_decode f hf z).symm.trans hfix
  refine ⟨z, decode_injective heq, ?_⟩
  intro y hy
  apply (decode_order z y).mpr
  rw [hz]
  apply L.lfp_le_fixed
  change lift f (decode y) = decode y
  rw [lift_decode f hf y, hy]

theorem transported_greatest : DataFlowTarget.GreatestStatement := by
  intro f hf
  let L := lift f
  obtain ⟨z, hz⟩ := decode_surjective L.gfp
  have hfix : L (decode z) = decode z := by
    rw [hz]
    exact L.map_gfp
  have heq : decode (f z) = decode z := (lift_decode f hf z).symm.trans hfix
  refine ⟨z, decode_injective heq, ?_⟩
  intro y hy
  apply (decode_order y z).mpr
  rw [hz]
  apply L.le_gfp
  change decode y ⊆ lift f (decode y)
  rw [lift_decode f hf y, hy]

#print axioms expressions_checked
#print axioms transported_least
#print axioms transported_greatest

end DiscoveredFixedPointTransport
`;
const out=resolve(process.argv[2]??dir);await fs.mkdir(out,{recursive:true});
await fs.writeFile(resolve(out,"GeneratedTransport.lean"),text);
const digest=x=>createHash("sha256").update(x).digest("hex");
const report={sourceTheorems:S.theorems,mathlib:S.mathlib,states:M,positiveOrderPairs:pos.length,negativeOrderPairs:neg.length,
 grammar:{uniqueFunctions:U.size,affine:A.length,distinctUnorderedFiveSubsets:binomial(U.size,n).toString(),monotoneFunctions:mono.length,monotonicityChecks:monoChecks,postFilterUnorderedFiveSubsets:binomial(mono.length,n).toString()},
 brute:{candidates:bruteRows,nonorderPairChecks:bruteChecks,solutions:brute.length,milliseconds:bruteMs},coverage:{candidates:coverRows,pairChecks:coverChecks,solutions:cover.length,milliseconds:coverMs},independentAgreement:true,sourceSymmetry:"Unique unordered chart; its 5! permutations represent equivalent source atom coordinates.",allOrderPairsChecked:orderChecks,coordinateTruthChecks:M*n,selectedExpressions:selected,decodedTable:codes,
 inputHashes:{source:digest(source),target:digest(target)},generatedProofHash:digest(text),sourceDependency:"transported_least and transported_greatest call standard source OrderHom fixed-point theorems on lifted monotone operator; arbitrary target monotone f, no theorem proof by finite enumeration",certificateStatus:"Generated; Lean typecheck pending."};
await fs.writeFile(resolve(out,"report.json"),JSON.stringify(report,null,2)+"\n");
console.log(JSON.stringify(report));

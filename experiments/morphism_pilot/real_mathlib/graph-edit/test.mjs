import assert from "node:assert/strict";
import {graphEdit,permuteGraph,invariantDistance} from "./graph-edit.mjs";

const schema="lean-obligation-initial-state-v2";
const state={tag:"obligationState",role:"shared"};
const root={tag:"expressionRoot",role:"goal",localBinderCount:1,orientation:0,universeArity:0};
const forall={tag:"forall",role:"goal",binderInfo:"explicit"};
const binder={tag:"binder",role:"goal",binderInfo:"explicit"};
const sort={tag:"sort",role:"goal"};
const bvar={tag:"bvar",role:"goal",index:0};
const A={schema,nodes:[state,root,forall,binder,sort,bvar],root:0,rootIds:[1],symbols:[],edges:[
  {a:0,b:1,kind:"goalRoot"},{a:1,b:2,kind:"rootExpr"},{a:2,b:3,kind:"bind"},
  {a:2,b:4,kind:"binderType"},{a:2,b:5,kind:"body"},{a:5,b:3,kind:"binderRef"}
]};
const B={schema,nodes:[state,{...root,localBinderCount:0},sort],root:0,rootIds:[1],symbols:[],edges:[{a:0,b:1,kind:"goalRoot"},{a:1,b:2,kind:"rootExpr"}]};
const Z={schema,nodes:[state],root:0,rootIds:[],symbols:[],edges:[]};
const edit=graphEdit(A,B);
assert.ok(!edit.audit.terminal);
assert.ok(!edit.audit.global.zeroVector);
for(let i=1;i<=32;i++){
  const p=graphEdit(permuteGraph(A,i),permuteGraph(B,i+100));
  assert.ok(invariantDistance(edit,p)<1e-10,"permutation invariance");
  const renamed=graphEdit(permuteGraph(A,i+200,true),permuteGraph(B,i+300,true));
  assert.ok(invariantDistance(edit,renamed)<1e-10,"redacted alpha-name metadata invariance");
}
const identity=graphEdit(A,A);
assert.ok(identity.audit.global.zeroVector&&identity.audit.local.zeroVector);
assert.equal(identity.audit.global.addedMass,0);
assert.equal(identity.audit.global.removedMass,0);
const swapped={...A,edges:A.edges.map(e=>e.kind==="binderType"?{...e,kind:"body"}:e.kind==="body"?{...e,kind:"binderType"}:e)};
assert.ok(!graphEdit(A,swapped).audit.global.zeroVector,"oriented typed edges matter");
const shifted={...A,nodes:A.nodes.map((n,i)=>i===1?{...n,orientation:1}:n)};
assert.ok(!graphEdit(A,shifted).audit.global.zeroVector,"goal orientation matters");
const duplicate={...B,nodes:[...B.nodes,{...sort}],edges:[...B.edges,{a:1,b:3,kind:"rootExpr"}]};
const ambiguity=graphEdit(duplicate,duplicate).audit.alignment;
assert.ok(ambiguity.ambiguousCommonNodes>=2);
assert.equal(ambiguity.certifiedNodeCorrespondence,false);
const closeA=graphEdit(A,Z),closeB=graphEdit(B,Z);
assert.ok(closeA.audit.terminal&&closeB.audit.terminal);
assert.ok(invariantDistance(closeA,closeB)>0.01,"terminal must not collapse to a common flag");
for(const r of [closeA,closeB,edit])for(const p of ["global","local"]){
  const c=r.components[p];
  if(!r.audit[p].zeroVector)assert.ok(Math.abs(Math.hypot(...c.normalized)-1)<1e-10);
  for(let i=0;i<c.raw.length;i++)assert.ok(Math.abs(c.raw[i]-(c.added[i]-c.removed[i]))<1e-12);
}
console.log("typed graph-edit unit checks passed: permutation, ignored alpha metadata, identity, edge direction, goal orientation, ambiguous colors, terminal diversity and signed counts");

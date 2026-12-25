import assert from "node:assert/strict";
import { cases } from "./learning_cases.mjs";
import { solve, rack, v, app } from "./solver.mjs";
import { makeFeatures, makeSymbolicScore } from "./features.mjs";
import { train, predict } from "./mlp.mjs";

const xor = Array.from({length:256},(_,i)=>({features:[i%2,(i>>1)%2],label:(i%2)^((i>>1)%2)}));
const model = train(xor,{epochs:80});
assert.deepEqual(model,train(xor,{epochs:80}));
for (const row of xor) assert.equal(Number(predict(model,row.features)>0.5),row.label);

const names={act:"p",undo:"q"};
const rename=t=>"variable" in t ? v(t.variable) : app(names[t.symbol], ...t.args.map(rename));
const renamed={
  signature:rack.signature.map(s=>({...s,name:names[s.name]})).reverse(),
  axioms:rack.axioms.map(a=>({...a,left:rename(a.left),right:rename(a.right)})).reverse()
};
const mapped={act:[1,2,-1],undo:[-1,2,1]};
const a=makeFeatures(rack,{})(mapped);
const b=makeFeatures(renamed,{})({p:mapped.act,q:mapped.undo});
assert.equal(a.length,127);
assert.ok(a.every((x,i)=>Math.abs(x-b[i])<1e-12));
const splitByFamily=new Map(), splitByPresentation=new Map();
for(const c of cases()){
  for(const [key,map] of [[c.family,splitByFamily],[c.presentationId,splitByPresentation]]){
    assert.ok(!map.has(key)||map.get(key)===c.split);
    map.set(key,c.split);
  }
}
const canonical=s=>s.map(m=>JSON.stringify(Object.entries(m).sort())).sort();
const base=solve(rack);
const strong=solve(rack,{score:makeSymbolicScore(rack,{})});
assert.deepEqual(canonical(base.solutions),canonical(strong.solutions));
console.log("Learning tests passed: XOR, reproducibility, anonymous features, grouped splits, symbolic ordering coverage.");

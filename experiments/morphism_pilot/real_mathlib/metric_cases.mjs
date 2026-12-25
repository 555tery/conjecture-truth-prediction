import assert from "node:assert/strict";

const pre = "import Mathlib\n\nnamespace MorphismPilot\nnoncomputable section\n";
const post = "\nend\nend MorphismPilot\n";
const coords = [".1",".2.1",".2.2"];
const grid = [-1,0,1];
const points = grid.flatMap(a=>grid.flatMap(b=>grid.map(c=>[a,b,c])));
const at = (x,k) => x+coords[k];
const point = p => "("+p.map(a=>"("+a+" : ℝ)").join(", ")+")";
const atoms = coords.flatMap((_,i)=>["absdiff","abssum","oriented"].map(t=>({i,t})));
function ast(a,x,y){const u=at(x,a.i),v=at(y,a.i);return a.t==="absdiff"?`|${u} - ${v}|`:a.t==="abssum"?`|${u} + ${v}|`:`(${u} - ${v})`;}
function av(a,x,y){const u=x[a.i],v=y[a.i];return a.t==="absdiff"?Math.abs(u-v):a.t==="abssum"?Math.abs(u+v):u-v;}
function expr(c,x,y){const p=`(${c.weights[0]} : ℝ) * (${ast(c.atoms[0],x,y)})`;if(c.kind==="single")return p;const q=`(${c.weights[1]} : ℝ) * (${ast(c.atoms[1],x,y)})`;return c.kind==="add"?`(${p}) + (${q})`:`max (${p}) (${q})`;}
function ev(c,x,y){const p=c.weights[0]*av(c.atoms[0],x,y);if(c.kind==="single")return p;const q=c.weights[1]*av(c.atoms[1],x,y);return c.kind==="add"?p+q:Math.max(p,q);}
function counterexample(c){
  for(const x of points)if(ev(c,x,x)!==0)return {law:"self",points:[x]};
  for(const x of points)for(const y of points)if(ev(c,x,y)!==ev(c,y,x))return {law:"symm",points:[x,y]};
  for(const x of points)for(const y of points)for(const z of points)if(ev(c,x,z)>ev(c,x,y)+ev(c,y,z))return {law:"triangle",points:[x,y,z]};
  return null;
}
const zero=[0,0,0],unit=i=>zero.map((_,k)=>Number(k===i));
function renderBase(c){return pre+`abbrev Point := ℝ × ℝ × ℝ
def op (x y : Point) : ℝ := ${expr(c,"x","y")}
`;}
function refutation(c,bad,degenerate){
  if(bad){
    const law={self:"∀ x : Point, op x x = 0",symm:"∀ x y : Point, op x y = op y x",triangle:"∀ x y z : Point, op x z ≤ op x y + op y z"}[bad.law];
    return {id:c.id+"-refutation",checks:["MorphismPilot.refutes"],code:renderBase(c)+`theorem refutes : ¬ (${law}) := by
  intro h
  have bad := h ${bad.points.map(point).join(" ")}
  norm_num [op, max_def] at bad
`+post};
  }
  if(degenerate!==undefined)return {id:c.id+"-nondegeneracy-refutation",checks:["MorphismPilot.refutes"],code:renderBase(c)+`theorem refutes : ¬ (0 < op ${point(zero)} ${point(unit(degenerate))}) := by norm_num [op, max_def]
`+post};
  return null;
}
function makeCandidate(c){
  const bad=counterexample(c);
  const degenerate=c.atoms.map(a=>a.i).find(i=>ev(c,zero,unit(i))<=0);
  const closure=c.atoms.every(a=>a.t==="absdiff")&&c.weights.every(w=>w>0);
  const coverage=c.atoms.map(a=>a.i);
  const checks=coverage.map(i=>"MorphismPilot.feature"+i);
  return {id:c.id,grammar:c,oracle:{status:bad?"finite-counterexample":degenerate!==undefined?"fails-selected-observability":closure?"positive-closure":"unknown",counterexample:bad,degenerate},refutation:refutation(c,bad,degenerate),
    checks:["MorphismPilot.witness","MorphismPilot.certificate",...checks],
    code:renderBase(c)+`def witness : PseudoMetricSpace Point where
  dist := op
  dist_self x := by
    change op x x = 0
    simp [op]
  dist_comm x y := by
    change op x y = op y x
    simp [op, abs_sub_comm, add_comm]
  dist_triangle x y z := by
    change op x z ≤ op x y + op y z
    have h1 := abs_sub_le x.1 y.1 z.1
    have h2 := abs_sub_le x.2.1 y.2.1 z.2.1
    have h3 := abs_sub_le x.2.2 y.2.2 z.2.2
    simp only [op, max_def]
    first | linarith | (split_ifs <;> linarith)

theorem certificate (x y z : Point) : |op x z - op y z| ≤ op x y :=
  @abs_dist_sub_le Point witness x y z
`+coverage.map(i=>`theorem feature${i} : 0 < op ${point(zero)} ${point(unit(i))} := by norm_num [op, max_def]\n`).join("")+post+`open Lean in
run_cmd do
  let some info := (← getEnv).find? \`MorphismPilot.certificate | throwError "missing certificate"
  let some proof := info.value? true | throwError "missing proof"
  unless proof.getUsedConstantsAsSet.contains \`abs_dist_sub_le do
    throwError "source theorem not referenced"
  unless proof.getUsedConstantsAsSet.contains \`MorphismPilot.witness do
    throwError "recovered bridge not referenced"
`};
}
export function cases(){
  const cs=atoms.map(a=>({id:`single-${a.i}-${a.t}`,kind:"single",atoms:[a],weights:[1]}));
  const tab={"0,1":[[1,1],[1,2]],"0,2":[[-1,1],[2,1]],"1,2":[[1,-1],[-1,1]]};
  for(let i=0;i<atoms.length;i++)for(let j=i+1;j<atoms.length;j++){
    const a=atoms[i],b=atoms[j];if(a.i===b.i)continue;
    for(const kind of ["add","max"])cs.push({id:`${kind}-${a.i}-${a.t}-${b.i}-${b.t}`,kind,atoms:[a,b],weights:tab[[a.i,b.i].join(",")][kind==="max"?1:0]});
  }
  assert.equal(cs.length,63);
  return [{id:"three-coordinate-feature-metrics",family:"feature-metric-pullback",split:"development",sourceTheorem:"abs_dist_sub_le",candidates:cs.map(makeCandidate)}];
}

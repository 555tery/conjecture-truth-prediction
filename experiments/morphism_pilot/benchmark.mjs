import assert from "node:assert/strict";
import { solve } from "./solver.mjs";
import { cases } from "./learning_cases.mjs";
import { makeFeatures, makeSymbolicScore } from "./features.mjs";
import { train, predict } from "./mlp.mjs";

const clock = () => performance.now();
const median = xs => [...xs].sort((a,b)=>a-b)[Math.floor(xs.length/2)];
const canonical = solutions => solutions.map(m => JSON.stringify(Object.entries(m).sort())).sort();
function rng(seed) {
  return () => {
    seed = (Math.imul(1664525, seed) + 1013904223) >>> 0;
    return seed / 4294967296;
  };
}

function dataset(specs) {
  const seen = new Map();
  const ids = new Set();
  return specs.map(c => {
    assert.ok(!ids.has(c.id), "duplicate case ID");
    ids.add(c.id);
    assert.ok(["train", "validation", "test"].includes(c.split));
    assert.ok(!seen.has(c.family) || seen.get(c.family) === c.split, "family leakage");
    seen.set(c.family, c.split);
    const answer = solve(c.theory, c.options);
    assert.ok(answer.complete);
    const features = makeFeatures(c.theory, c.options);
    const samples = answer.states.filter(s => Object.keys(s.mapping).length).map(s => ({
      features: features(s.mapping), label: Number(s.exists)
    }));
    assert.ok(samples.every(s => s.features.every(Number.isFinite)));
    return { ...c, answer, samples };
  });
}

function auc(rows, model) {
  const scores = rows.map(r => ({ y: r.label, p: predict(model,r.features) })).sort((a,b)=>a.p-b.p);
  const positives = rows.filter(r=>r.label).length;
  const negatives = rows.length - positives;
  if (!positives || !negatives) return null;
  let sum = 0;
  for (let i=0; i<scores.length;) {
    let j=i+1;
    while (j<scores.length && scores[j].p===scores[i].p) j++;
    const rank=(i+1+j)/2;
    for (let k=i;k<j;k++) if(scores[k].y) sum+=rank;
    i=j;
  }
  return (sum-positives*(positives+1)/2)/(positives*negatives);
}

function measure(c, method, model, seed) {
  const t = clock();
  let score = null, ordering = "mrv";
  if (method === "lex") ordering = "lex";
  if (method === "symbolic") score = makeSymbolicScore(c.theory,c.options);
  if (method === "random") {
    const random = rng(seed);
    score = () => random();
  }
  if (method === "neural") {
    const features = makeFeatures(c.theory,c.options);
    score = m => predict(model,features(m));
  }
  let scoreCalls=0;
  const counted=score && (m=>{scoreCalls++;return score(m)});
  const answer = solve(c.theory, {...c.options,ordering,score:counted,firstOnly:true});
  const elapsedMs = clock()-t;
  assert.equal(answer.exists,c.answer.exists,c.id+" "+method);
  if (answer.exists) assert.ok(canonical(c.answer.solutions).includes(canonical(answer.solutions)[0]));
  else assert.ok(answer.complete);
  return { nodes: answer.stats.nodes, checks: answer.stats.checks, elapsedMs, scoreCalls, solved: answer.exists };
}

const methods = ["lex","mrv","symbolic","random","neural"];
const budgets = [10,25,50,100,250,1000];
const wallBudgetsMs = [0.1,0.5,1,5,10,50];
const seeds = [17,71,271];
const dataStart = clock();
const data = dataset(cases());
const datasetMs = clock()-dataStart;
const trainRows = data.filter(c=>c.split==="train").flatMap(c=>c.samples);
const validationRows = data.filter(c=>c.split==="validation").flatMap(c=>c.samples);
const testRows = data.filter(c=>c.split==="test").flatMap(c=>c.samples);
const heldOut = data.filter(c=>c.split==="test");
assert.ok(trainRows.some(r=>r.label===1) && trainRows.some(r=>r.label===0));
assert.ok(heldOut.length);

const partitions = Object.fromEntries(["train","validation","test"].map(split=>{
  const selected=data.filter(c=>c.split===split);
  const rows=selected.flatMap(c=>c.samples);
  return [split, { families:[...new Set(selected.map(c=>c.family))], cases:selected.length,
    positiveCases:selected.filter(c=>c.answer.exists).length, states:rows.length, positiveStates:rows.filter(r=>r.label).length }];
}));
const report={nodeVersion:process.version, platform:process.platform, arch:process.arch, datasetMs, partitions, budgets, wallBudgetsMs, runs:[]};

for (const seed of seeds) {
  const trainingStart=clock();
  const model=train(trainRows,{seed,epochs:16,hidden:24});
  const trainingMs=clock()-trainingStart;
  const records=[];
  for (const [index,c] of heldOut.entries()) {
    const feat=makeFeatures(c.theory,c.options);
    const ranked=solve(c.theory,{...c.options,score:m=>predict(model,feat(m))});
    assert.deepEqual(canonical(ranked.solutions),canonical(c.answer.solutions),c.id+" coverage");
    const samples=Object.fromEntries(methods.map(m=>[m,[]]));
    for(let repetition=0;repetition<5;repetition++) {
      const offset=(index+repetition)%methods.length;
      for (const method of [...methods.slice(offset),...methods.slice(0,offset)]) {
        const row=measure(c,method,model,seed+index);
        if (repetition>0) samples[method].push(row);
      }
    }
    const result=Object.fromEntries(methods.map(m=>{
      const rows=samples[m];
      return [m,{...rows[0],elapsedMs:median(rows.map(r=>r.elapsedMs))}];
    }));
    records.push({id:c.id,family:c.family,exists:c.answer.exists,solutionCount:c.answer.solutions.length,result});
  }
  const summary=Object.fromEntries(methods.map(m=>{
    const positive=records.filter(r=>r.exists);
    return [m,{
      positiveNodes:positive.reduce((s,r)=>s+r.result[m].nodes,0),
      allNodes:records.reduce((s,r)=>s+r.result[m].nodes,0),
      checks:records.reduce((s,r)=>s+r.result[m].checks,0),
      scoreCalls:records.reduce((s,r)=>s+r.result[m].scoreCalls,0),
      positiveMs:positive.reduce((s,r)=>s+r.result[m].elapsedMs,0),
      allMs:records.reduce((s,r)=>s+r.result[m].elapsedMs,0),
      solvedByNodeBudget:budgets.map(b=>positive.filter(r=>r.result[m].nodes<=b).length),
      solvedByWallBudget:wallBudgetsMs.map(b=>positive.filter(r=>r.result[m].elapsedMs<=b).length)
    }];
  }));
  report.runs.push({seed,trainingMs,validationAuc:auc(validationRows,model),testAuc:auc(testRows,model),summary,records});
}

console.log(JSON.stringify(report,null,2));


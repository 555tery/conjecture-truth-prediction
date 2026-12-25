import fs from 'node:fs';
import { trainLeanRanker, scoreLeanRanker } from './train_lean_ranker.mjs';
const rows=JSON.parse(fs.readFileSync(new URL('./train-only-168.json',import.meta.url)));
const frozen=JSON.parse(fs.readFileSync(new URL('./frozen-lean-ranker.json',import.meta.url)));
const trained=trainLeanRanker(rows);
for(const k of ['qW','qB','qV','qC']) if(JSON.stringify(trained[k])!==JSON.stringify(frozen[k])) throw new Error('frozen coefficient mismatch '+k);
for(const t of JSON.parse(fs.readFileSync(new URL('./score-parity.json',import.meta.url)))) if(scoreLeanRanker(frozen,t.features).toString()!==t.score) throw new Error('score parity');
console.log('Frozen train-only checkpoint reproduced, no hidden target data');

const lean=fs.readFileSync(new URL('../StrictLearnedRanker.lean',import.meta.url),'utf8');
const arr=a=>'#['+a.map(x=>typeof x==='number'?String(x):arr(x)).join(', ')+']';
for(const [name,ty,key] of [['weights','Array (Array Int)','qW'],['biases','Array Int','qB'],['outputWeights','Array Int','qV']]) if(!lean.includes('private def '+name+' : '+ty+' := '+arr(frozen[key]))) throw new Error('Lean weight mismatch '+name);
if(!lean.includes('private def outputBias : Int := '+frozen.qC)) throw new Error('Lean weight mismatch outputBias');


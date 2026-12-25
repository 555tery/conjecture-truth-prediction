import fs from 'node:fs';
import { trainLeanRanker, scoreLeanRanker } from './train_lean_ranker.mjs';
const rows=JSON.parse(fs.readFileSync(new URL('./train-only-168.json',import.meta.url)));
const frozen=JSON.parse(fs.readFileSync(new URL('./frozen-lean-ranker.json',import.meta.url)));
const trained=trainLeanRanker(rows);
for(const k of ['qW','qB','qV','qC']) if(JSON.stringify(trained[k])!==JSON.stringify(frozen[k])) throw new Error('frozen coefficient mismatch '+k);
for(const t of JSON.parse(fs.readFileSync(new URL('./score-parity.json',import.meta.url)))) if(scoreLeanRanker(frozen,t.features).toString()!==t.score) throw new Error('score parity');
console.log('Frozen train-only checkpoint reproduced, no hidden target data');


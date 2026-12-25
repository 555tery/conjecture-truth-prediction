import fs from 'node:fs';
import zlib from 'node:zlib';
import path from 'node:path';
import readline from 'node:readline';
import { once } from 'node:events';
const [base,out,mode='family']=process.argv.slice(2);
if(!base||!out||!['family','rotate1','rotate2','monoids'].includes(mode))throw Error('Usage: node equational-resplit.mjs INPUTDIR OUTDIR [family|rotate1|rotate2|monoids]');
const meta=JSON.parse(fs.readFileSync(path.join(base,'equational-graphs-metadata.json')));
const table=new Map();
for(let d of meta.problems){
 if(['family','rotate1','rotate2'].includes(mode)){const splits=['train','validation','test'];const i=({'equational-commutative-semiring':2,'equational-order-boolean':0,'equational-word-monoid':1})[d.family];const rotation=mode==='rotate1'?1:mode==='rotate2'?2:0;d.split=splits[(i+rotation)%3]}
 else if(d.target==='natural-semiring'||d.target==='commutative-semiring-no-one'){d.family='equational-semiring';d.split='test'}
 else if(d.family==='equational-order-boolean')d.split='validation';
 else{d.family='equational-monoid';d.split='train'}
 table.set(d.id,{family:d.family,split:d.split});
}
fs.mkdirSync(out,{recursive:true});
const input=fs.createReadStream(path.join(base,'equational-graphs.jsonl.gz')).pipe(zlib.createGunzip());
const output=zlib.createGzip();output.pipe(fs.createWriteStream(path.join(out,'equational-graphs.jsonl.gz')));
const totals={};
for await(let line of readline.createInterface({input})){
 const d=JSON.parse(line),m=table.get(d.id.slice(0,d.id.lastIndexOf('-')));
 if(!m)throw Error('missing problem '+d.id);
 Object.assign(d,m);totals[d.split]??={positive:0,negative:0,total:0,family:m.family};
 totals[d.split][d.label?'positive':'negative']++;totals[d.split].total++;
 if(!output.write(JSON.stringify(d)+'\n'))await once(output,'drain');
}
output.end();await once(output,'close');
for(const [split,stat] of Object.entries(totals))if(!stat.positive||!stat.negative)throw Error('unbalanced classes in '+split)
meta.splitMode=mode;meta.splitTotals=totals;
fs.writeFileSync(path.join(out,'equational-graphs-metadata.json'),JSON.stringify(meta,null,2));
console.log(JSON.stringify(totals,null,2));

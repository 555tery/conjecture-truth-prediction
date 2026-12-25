import { pathToFileURL } from 'node:url';
import {v,app,words,translate,solve} from './solver.mjs';
import {cases} from './learning_cases.mjs';
import {makeFeatures,makeSymbolicScore} from './features.mjs';
import {train,predict} from './mlp.mjs';
const rnd=seed=>()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
const pick=(r,a)=>a[Math.floor(r()*a.length)];
const canon=m=>JSON.stringify(Object.entries(m).sort(([a],[b])=>a.localeCompare(b)));
const refs=t=>'variable' in t?[]:[t.symbol,...t.args.flatMap(refs)];
const vars=t=>'variable' in t?[t.variable]:t.args.flatMap(vars);
function grammar(names){const vars=[v(0),v(1),v(2)],out=[...vars];for(const d of [1,2]){const prev=[...out];for(const n of names)for(const x of prev)for(const y of prev)out.push(app(n,x,y));}return [...new Map(out.map(t=>[JSON.stringify(t),t])).values()]}
function generated(seedBase=4100,seedStride=137){
 const all=[],failed=[];
 for(let i=0;i<16;i++){
  const seed=seedBase+seedStride*i,n=i<10?3:2,L=i<10?3:4,r=rnd(seed),names=Array.from({length:n},(_,i)=>'f'+i),domain=words(2,L),terms=grammar(names);
  const gold=Object.fromEntries(names.map(k=>[k,pick(r,domain)])),bucket=new Map();
  for(const t of terms){const k=translate(t,gold,false).join();if(!bucket.has(k))bucket.set(k,[]);bucket.get(k).push(t)}
  const candidates=[];
  for(const a of bucket.values())if(a.length>1)for(let j=0;j<Math.min(a.length,40);j++)for(let k=j+1;k<Math.min(a.length,40);k++){
    const x=a[j],y=a[k];if(new Set([...refs(x),...refs(y)]).size<2||new Set([...vars(x),...vars(y)]).size<2)continue;candidates.push([x,y]);
  }
  const whole=candidates.filter(([x,y])=>new Set([...refs(x),...refs(y)]).size===n),count=3+i%4;
  if(!whole.length||candidates.length<count){failed.push({seed,n,L,reason:'insufficient all-symbol collision clauses',candidates:candidates.length});continue}
  const a=[pick(r,whole)],seen=new Set(a.map(JSON.stringify));
  while(a.length<count){const p=pick(r,candidates),key=JSON.stringify(p);if(!seen.has(key)){seen.add(key);a.push(p)}}
  const axioms=a.map(([left,right],idx)=>({name:'a'+idx,variables:3,left,right}));
  if(!axioms.every(q=>translate(q.left,gold,false).join()===translate(q.right,gold,false).join()))throw Error('bad generation');
  const theory={signature:names.map(name=>({name,arity:2})),axioms};
  all.push({id:'c'+i,seed,n,L,theory,variant:'generated'});
  if(i<5){const j=i%axioms.length;const mutated=axioms.map((q,k)=>k===j?{...q,right:pick(r,terms)}:q);all.push({id:'m'+i,seed,n,L,theory:{...theory,axioms:mutated},variant:'mutation'});}
 }
 return {all,failed};
}
function exhaustive(theory,L){
 const solutions=[],domain=words(2,L),m={};let leaves=0;
 function rec(i){if(i===theory.signature.length){leaves++;if(theory.axioms.every(q=>translate(q.left,m,false).join()===translate(q.right,m,false).join()))solutions.push(canon(m));return}
  const name=theory.signature[i].name;for(const w of domain){m[name]=w;rec(i+1)}
 }
 rec(0);return {solutions:solutions.sort(),leaves};
}
function exactData(c){
 const t=performance.now(),a=solve(c.theory,{maxLength:c.L}),b=exhaustive(c.theory,c.L);
 if(!a.complete||JSON.stringify(a.solutions.map(canon).sort())!==JSON.stringify(b.solutions))throw Error('reference mismatch '+c.id);
 const prefixes=new Set();for(const m of a.solutions){const p=Object.entries(m);for(let mask=0;mask<2**p.length;mask++)prefixes.add(canon(Object.fromEntries(p.filter((_,i)=>mask&(1<<i)))))}
 for(const s of a.states)if(prefixes.has(canon(s.mapping))!==s.exists)throw Error('label mismatch '+c.id);
 return {truth:new Set(b.solutions),count:b.solutions.length,states:a.states.length,positiveStates:a.states.filter(s=>s.exists).length,leaves:b.leaves,oracleMs:performance.now()-t};
}
function bounded(c,method,model,nodeCap=4096){
 const t=performance.now(),ths=c.theory,d=words(2,c.L);
 const domain=method==='raw'?[...d].sort((a,b)=>a.join(',').localeCompare(b.join(','))):d;
 const symbolScore=(method.startsWith('symbolic')||method==='hybrid')?makeSymbolicScore(ths,{maxLength:c.L}):null;
 const feature=(method==='neural'||method==='hybrid')?makeFeatures(ths,{maxLength:c.L}):null;
 const constraints=ths.axioms.map(a=>({...a,refs:[...new Set([...refs(a.left),...refs(a.right)])]}));
 const map=Object.create(null),names=ths.signature.map(s=>s.name);let nodes=0,checks=0,scoreCalls=0,pruned=0,stop=false,win=null;
 function visit(pending,remaining){
  if(nodes>=nodeCap){stop=true;return false}
  nodes++;const next=[];
  for(const q of pending){
   if(!q.refs.every(k=>Object.hasOwn(map,k))){next.push(q);continue}
   checks++;if(translate(q.left,map,false).join()!==translate(q.right,map,false).join())return false;
  }
  if(!remaining.length){win=canon(map);return true;}
  const ordered=[...remaining].sort((a,b)=>method==='raw'?a.localeCompare(b):next.filter(q=>q.refs.includes(b)).length-next.filter(q=>q.refs.includes(a)).length||a.localeCompare(b));
  const name=ordered[0];let ds=domain;
  if(symbolScore||feature){ds=ds.map(w=>{
    const m={...map,[name]:w},sym=symbolScore?symbolScore(m):null;scoreCalls++;
    const reject=(method==='symbolic-filter'||method==='hybrid')&&sym<=-1e6;
    const p=reject?-1e6:(feature?predict(model,feature(m)):sym);
    return {w,p,reject};
  }).filter(x=>{if(x.reject){pruned++;return false}return true}).sort((a,b)=>b.p-a.p).map(x=>x.w)}
  for(const w of ds){map[name]=w;if(visit(next,ordered.slice(1)))return true;delete map[name];if(stop)return false}
  return false;
 }
 visit(constraints,names);
 return {method,nodes,checks,scoreCalls,pruned,ms:performance.now()-t,status:win?'found':stop?'unknown-budget':'exhausted',win};
}
function main(){
 const g=generated(),data=[],results=[];
 for(const c of g.all){const o=exactData(c);data.push({...c,...o})}
 const rows=[];for(const c of cases().filter(x=>x.split==='train')){
   const f=makeFeatures(c.theory,c.options);
   for(const s of solve(c.theory,c.options).states)if(Object.keys(s.mapping).length)rows.push({features:f(s.mapping),label:Number(s.exists)})
 }
 const methods=process.argv.includes('--hybrid')?['symbolic-filter','hybrid']:['raw','short','symbolic','symbolic-filter','neural'];
 for(const seed of [17,71,271]){
  const model=train(rows,{seed,epochs:16,hidden:24}),records=[];
  for(const c of data){
   const offset=(c.seed+seed)%methods.length;const rec={id:c.id,variant:c.variant,seed:c.seed,n:c.n,L:c.L,solutions:c.count,methods:[]};
   for(const method of [...methods.slice(offset),...methods.slice(0,offset)]){
    const x=bounded(c,method,model);
    if(x.win&&!c.truth.has(x.win))throw Error('false positive '+c.id);
    if(!x.win&&x.status==='exhausted'&&c.count>0)throw Error('false negative '+c.id);
    rec.methods.push({...x,win:undefined});
   }
   records.push(rec);
  }
  const summary=Object.fromEntries(methods.map(m=>{
    const rr=records.map(c=>({c,r:c.methods.find(t=>t.method===m)}));
    return [m,{found:rr.filter(({r})=>r.status==='found').length,exhausted:rr.filter(({r})=>r.status==='exhausted').length,unknown:rr.filter(({r})=>r.status==='unknown-budget').length,nodes:rr.reduce((s,{r})=>s+r.nodes,0),checks:rr.reduce((s,{r})=>s+r.checks,0),scoreCalls:rr.reduce((s,{r})=>s+r.scoreCalls,0),pruned:rr.reduce((s,{r})=>s+r.pruned,0),ms:rr.reduce((s,{r})=>s+r.ms,0)}]
  }));results.push({seed,summary,records});
 }
 return {frozen:{ids:g.all.map(c=>c.id),failed:g.failed,nodeCap:4096,trainRows:rows.length},oracle:data.map(c=>({id:c.id,variant:c.variant,seed:c.seed,n:c.n,L:c.L,count:c.count,states:c.states,positiveStates:c.positiveStates,leaves:c.leaves,oracleMs:c.oracleMs})),results};
}
export { generated };
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url)console.log(JSON.stringify(main(),null,2));

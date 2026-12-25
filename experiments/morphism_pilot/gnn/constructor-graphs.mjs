import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import {once} from 'node:events';

const v=(i,s)=>['v',i,s],a=(i,...t)=>['a',i,...t],k=x=>JSON.stringify(x),equal=(a,b)=>k(a)===k(b);
const rng=seed=>()=>{seed=(1664525*seed+1013904223)>>>0;return seed/2**32};
const r=rng(0xa41f09d3),shuffle=xs=>{xs=[...xs];for(let i=xs.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[xs[i],xs[j]]=[xs[j],xs[i]]}return xs};
const out=process.argv[2]||path.dirname(new URL(import.meta.url).pathname);fs.mkdirSync(out,{recursive:true});
const gz=zlib.createGzip();gz.pipe(fs.createWriteStream(path.join(out,'constructor-graphs.jsonl.gz')));
const profiles=[
 ['homogeneous','A','A'],
 ['heterogeneous','A','B'],
 ['left-deep',['A','A'],'A'],
 ['right-deep','A',['A','A']],
 ['mixed-left',['A','B'],'B'],
 ['mixed-right','B',['A','B']],
 ['balanced',['A','B'],['B','A']],
 ['asymmetric',['A',['B','A']],['A','B']]
];
function target([id,A,B]){
 let sorts=[],ops=[],axioms=[];
 function sort(T){let h=k(T);let i=sorts.findIndex(s=>k(s)===h);if(i>=0)return i;if(Array.isArray(T))T.forEach(sort);sorts.push(T);return sorts.length-1}
 const P=[A,B],sa=sort(A),sb=sort(B),sp=sort(P);
 const index=T=>sorts.findIndex(s=>k(s)===k(T));
 function add(kind,input,output){let i=ops.length;ops.push({kind,input,output});return i}
 for(let i=0;i<sorts.length;i++){
  const t=sorts[i];
  if(typeof t==='string'){add('constant',[],i);add('unary',[i],i);add('binary',[i,i],i)}
  else{
   let s=index(t[0]),u=index(t[1]),pair=add('pair',[s,u],i),fst=add('first',[i],s),snd=add('second',[i],u);
   let X=v(0,s),Y=v(1,u),Z=v(2,i);
   axioms.push([a(fst,a(pair,X,Y)),X],[a(snd,a(pair,X,Y)),Y],[a(pair,a(fst,Z),a(snd,Z)),Z])
  }
 }
 const ss=[{input:[sa,sb],output:sp},{input:[sp],output:sa},{input:[sp],output:sb},{input:[sp],output:sp},{input:[sa,sa],output:sa}];
 return {id,sorts,ops,axioms,ss,sa,sb,sp}
}
function fresh(T,s,id,p=''){let t=T.sorts[s];if(typeof t==='string')return ['var',id,p,s];return ['tuple',fresh(T,T.sorts.findIndex(q=>k(q)===k(t[0])),id,p+'0'),fresh(T,T.sorts.findIndex(q=>k(q)===k(t[1])),id,p+'1')]}
function apply(T,i,args){let op=T.ops[i];if(op.kind==='pair')return ['tuple',...args];if(op.kind==='first')return args[0][1];if(op.kind==='second')return args[0][2];return ['ctor',i,...args]}
function evalTarget(t,T,env){return t[0]==='v'?env[t[1]]:apply(T,t[1],t.slice(2).map(u=>evalTarget(u,T,env)))}
function vars(t,arr=[]){if(t[0]==='v')arr[t[1]]=t[2];else t.slice(2).forEach(q=>vars(q,arr));return arr}
function count(t){return t[0]==='v'?0:1+t.slice(2).reduce((n,q)=>n+count(q),0)}
function candidates(T,sig){
 let layers=[Array.from({length:T.sorts.length},()=>[])];
 sig.input.forEach((s,i)=>layers[0][s].push(v(i,s)));
 for(let size=1;size<=3;size++){
  let C=Array.from({length:T.sorts.length},()=>[]);
  for(let i=0;i<T.ops.length;i++){
   let op=T.ops[i],n=op.input.length;
   if(n===0&&size===1)C[op.output].push(a(i));
   if(n===1)for(let t of layers[size-1][op.input[0]])C[op.output].push(a(i,t));
   if(n===2)for(let j=0;j<size;j++)for(let left of layers[j][op.input[0]])for(let right of layers[size-j-1][op.input[1]])C[op.output].push(a(i,left,right));
  }layers.push(C)
 }
 let terms=layers.flatMap(C=>C[sig.output]).sort((a,b)=>count(a)-count(b)||k(a).localeCompare(k(b))),env=sig.input.map((s,i)=>fresh(T,s,i));
 let seen=new Set(),ans=[];
 for(let t of terms){let normal=evalTarget(t,T,env),h=k(normal);if(seen.has(h))continue;seen.add(h);ans.push(t);if(ans.length===12)break}
 return ans
}
function variableSupport(t,set=new Set()){if(t[0]==='var')set.add(t[1]);else if(t[0]==='tuple')t.slice(1).forEach(x=>variableSupport(x,set));else t.slice(2).forEach(x=>variableSupport(x,set));return set}
function sourceLaws(T){
 let {sa,sb,sp}=T,x=v(0,sa),y=v(1,sb),u=v(2,sa),w=v(3,sb),z=v(4,sp),h=v(5,sa),pool=[];
 const make=(x,y)=>a(0,x,y),left=z=>a(1,z),right=z=>a(2,z),f=z=>a(3,z),b=(x,y)=>a(4,x,y);
 const add=(l,r,kind)=>{if(!equal(l,r))pool.push({lhs:l,rhs:r,kind})};
 add(left(make(x,y)),x,'round-trip');add(right(make(x,y)),y,'round-trip');add(make(left(z),right(z)),z,'round-trip');
 add(f(f(z)),f(z),'transform');add(f(z),z,'transform');add(f(z),make(left(z),right(z)),'transform');
 add(left(f(z)),left(z),'transform');add(right(f(z)),right(z),'transform');
 add(f(make(x,y)),make(x,y),'transform');
 add(left(make(x,y)),left(make(x,w)),'left-independence');add(right(make(x,y)),right(make(u,y)),'right-independence');
 add(left(make(x,y)),left(make(u,y)),'left-independence');add(right(make(x,y)),right(make(x,w)),'right-independence');
 add(b(x,u),x,'combine');add(b(x,u),u,'combine');add(b(x,x),x,'combine');add(b(x,u),b(u,x),'combine');
 add(b(b(x,u),h),b(x,b(u,h)),'combine');
 add(left(make(b(x,u),y)),b(left(make(x,y)),u),'nested-combine');
 add(left(make(b(x,u),y)),b(left(make(x,y)),left(make(u,y))),'nested-combine');
 add(right(make(b(x,u),y)),right(make(x,y)),'nested-combine');
 add(left(f(make(x,y))),b(x,x),'nested-combine');
 add(f(make(x,y)),make(b(x,x),y),'nested-combine');
 add(b(left(z),left(f(z))),left(z),'nested-combine');
 add(b(x,u),left(make(x,y)),'mixed');
 add(left(make(x,y)),b(x,x),'mixed');
 if(sa===sb){
  add(f(make(x,y)),make(y,x),'swap');add(left(f(z)),right(z),'swap');add(right(f(z)),left(z),'swap');
  add(b(x,y),right(make(x,y)),'mixed');add(b(left(z),right(z)),left(f(z)),'mixed');
 }
 return [...new Map(pool.map(q=>[k([k(q.lhs),k(q.rhs)].sort()),q])).values()]
}
function evalSource(t,T,cands,map,env){
 if(t[0]==='v')return env[t[1]];
 return evalTarget(cands[t[1]][map[t[1]]],T,t.slice(2).map(q=>evalSource(q,T,cands,map,env)));
}
function used(t){return t[0]==='v'?[]:[t[1],...t.slice(2).flatMap(used)]}
function compile(q,T,cands){
 const ids=[...new Set([...used(q.lhs),...used(q.rhs)])].sort((a,b)=>a-b),env=vars(q.rhs,vars(q.lhs)).map((s,i)=>fresh(T,s,i));
 let projections=Array.from({length:1<<ids.length},()=>new Set()),map=Array(cands.length).fill(-1),accepted=0;
 function rec(i){if(i===ids.length){if(!equal(evalSource(q.lhs,T,cands,map,env),evalSource(q.rhs,T,cands,map,env)))return;accepted++;for(let m=0;m<projections.length;m++)projections[m].add(ids.filter((_,k)=>m&(1<<k)).map(k=>map[k]).join(','));return}let symbol=ids[i];for(let d=0;d<cands[symbol].length;d++){map[symbol]=d;rec(i+1)}}
 rec(0);
 return {ids,accepted,check(map){let mask=0,w=[];for(let j=0;j<ids.length;j++){let d=map[ids[j]];if(d>=0){mask|=1<<j;w.push(d)}}return projections[mask].has(w.join(','))}}
}
function solver(cands,nondeg,cs){
 let map=Array(cands.length).fill(-1),memo=new Map(),degrees=cands.map((_,i)=>cs.reduce((n,c)=>n+Number(c.ids.includes(i)),0));
 function search(){
  let h=map.join(',');if(memo.has(h))return memo.get(h);
  if(!cs.every(c=>c.check(map))){memo.set(h,false);return false}
  let toVisit=map.map((v,i)=>[v,i]).filter(([v])=>v<0).map(([,i])=>i);
  if(!toVisit.length){let ok=map.some((d,i)=>nondeg[i][d]);memo.set(h,ok);return ok}
  if(!map.some((d,i)=>d>=0&&nondeg[i][d])&&!toVisit.some(i=>nondeg[i].some(Boolean))){memo.set(h,false);return false}
  let best=-1,bestOpts=null;
  for(let i of toVisit){let opts=[];for(let d=0;d<cands[i].length;d++){map[i]=d;if(cs.every(c=>c.check(map)))opts.push(d)}map[i]=-1;if(!opts.length){memo.set(h,false);return false}
   if(bestOpts===null||opts.length<bestOpts.length||(opts.length===bestOpts.length&&degrees[i]>degrees[best])){best=i;bestOpts=opts}}
  for(let d of bestOpts){map[best]=d;if(search()){map[best]=-1;memo.set(h,true);return true}}
  map[best]=-1;memo.set(h,false);return false;
 }
 return {exists(partial=[]){map.fill(-1);for(let [i,d]of partial)map[i]=d;return search()}};
}
function graph(T,ax,cands,partial){
 let nodes=[],edges=[];
 function n(tag,side,ar=0,extra=[]){let f=Array(32).fill(0);f[tag]=1;f[16+side]=1;f[20+Math.min(4,ar)]=1;for(let i of extra)f[i]=1;nodes.push(f);return nodes.length-1}
 const e=(s,t,r)=>edges.push([s,t,r]);
 function theory(side,sig,lawset){
  let root=n(0,side),sorts=T.sorts.map(t=>{let q=n(1,side,0,Array.isArray(t)?[30]:[]);e(root,q,0);return q});
  for(let [i,t]of T.sorts.entries())if(Array.isArray(t))t.forEach((s,j)=>e(sorts[i],sorts[T.sorts.findIndex(q=>k(q)===k(s))],6+j));
  let symbols=sig.map(op=>{let q=n(2,side,op.input.length);e(root,q,1);e(q,sorts[op.output],13);op.input.forEach((s,i)=>e(q,sorts[s],6+i));return q});
  function term(t,ctx,binder){if(t[0]==='v'){let h=t[1]+':'+t[2];if(!ctx.has(h)){let q=n(5,side,0,[25+Math.min(3,t[1])]);ctx.set(h,q);e(q,binder,10);e(q,sorts[t[2]],13)}return ctx.get(h)}
   let q=n(4,side,t.length-2);e(q,symbols[t[1]],5);t.slice(2).forEach((z,i)=>e(q,term(z,ctx,binder),6+i));return q}
  for(let q of lawset){let b=n(3,side);e(root,b,2);let ctx=new Map();e(b,term(q[0],ctx,b),3);e(b,term(q[1],ctx,b),4)}
  return {sorts,symbols}
 }
 let S=theory(0,T.ss,ax.map(q=>[q.lhs,q.rhs])),D=theory(1,T.ops,T.axioms);
 S.sorts.forEach((s,i)=>{let q=n(6,2);e(q,s,11);e(q,D.sorts[i],12)});
 for(let [i,d]of partial){
  let q=n(6,2), root=n(7,2,T.ss[i].input.length);e(q,S.symbols[i],11);e(q,root,12);
  let ctx=new Map();function term(t){if(t[0]==='v'){if(!ctx.has(t[1])){let u=n(5,2,0,[25+t[1]]);ctx.set(t[1],u);e(u,root,10);e(root,u,15);e(u,D.sorts[t[2]],13)}return ctx.get(t[1])}let q=n(4,2,t.length-2);e(q,D.symbols[t[1]],5);t.slice(2).forEach((z,i)=>e(q,term(z),6+i));return q}
  e(root,term(cands[i][d]),6)
 }
 return {nodes,edges}
}
function samplePartials(cands,limit,seed){
 let states=new Map(),fixed=cands.map((cs,i)=>[cs,i]).filter(([cs])=>cs.length===1).map(([,i])=>[i,0]),free=cands.map((cs,i)=>[cs,i]).filter(([cs])=>cs.length>1).map(([,i])=>i);
 if(free.length<2)return [];
 function add(p){if(!p.length||p.length>=free.length)return;p=[...fixed,...p].sort(([i],[j])=>i-j);states.set(k(p),p)}
 for(let i of free)for(let d=0;d<cands[i].length;d++)add([[i,d]]);
 for(let j=0;j<limit;j++){const size=1+j%(free.length-1),ids=shuffle(free).slice(0,size);add(ids.map(i=>[i,Math.floor(r()*cands[i].length)]))}
 if(seed)for(let mask=1;mask<(1<<free.length)-1;mask++)add(free.map(i=>[i,seed[i]]).filter((_,j)=>mask&(1<<j)));
 return [...states.values()]
}

let counts={records:0,positive:0,negative:0,problems:0,profiles:{}},meta=[],seen=new Set(),sid=0;
for(let profile of profiles){
 let T=target(profile),cands=T.ss.map(sig=>candidates(T,sig)),nondeg=cands.map((cs,i)=>cs.map(c=>T.ss[i].input.length===2&&variableSupport(evalTarget(c,T,T.ss[i].input.map((s,j)=>fresh(T,s,j)))).size===2));
 if(cands.some(c=>!c.length)||!nondeg.some(a=>a.some(Boolean)))throw Error('empty grammar '+T.id);
 for(let [l,r]of T.axioms){let env=vars(r,vars(l)).map((s,i)=>fresh(T,s,i));if(!equal(evalTarget(l,T,env),evalTarget(r,T,env)))throw Error('invalid target axiom '+T.id)}
 let pool=sourceLaws(T),compiled=pool.map(q=>compile(q,T,cands)),stat={problems:0,records:0,positive:0,negative:0,candidateCounts:cands.map(a=>a.length)};
 let attempts=0;while(stat.problems<20&&attempts++<20000){
  let positive=stat.problems%3!==2,seed=cands.map(xs=>Math.floor(r()*xs.length));
  if(!seed.some((d,i)=>nondeg[i][d]))continue;
  let opts=pool.map((_,i)=>i).filter(i=>!positive||compiled[i].check(seed));
  if(opts.length<4)continue;
  let indexes=shuffle(opts).slice(0,Math.min(opts.length,4+Math.floor(r()*5))).sort((a,b)=>a-b);
  if(!indexes.some(i=>pool[i].kind==='round-trip')){let more=opts.filter(i=>pool[i].kind==='round-trip');if(!more.length)continue;indexes=[...new Set([...indexes,more[0]])].sort((a,b)=>a-b)}
  let ax=indexes.map(i=>pool[i]),canon=k([T.sorts,T.ss,ax.map(q=>[k(q.lhs),k(q.rhs)].sort()).sort()]);if(seen.has(canon))continue;
  let sol=solver(cands,nondeg,indexes.map(i=>compiled[i]));
  if(sol.exists()!==positive)continue;
  seen.add(canon);let id='PROD-'+T.id+'-'+String(sid++).padStart(3,'0'),pos=[],neg=[];
  for(let p of samplePartials(cands,400,positive?seed:null))(sol.exists(p)?pos:neg).push(p);
  let chosen=shuffle([...shuffle(pos).slice(0,120),...shuffle(neg).slice(0,120)]),states=[];
  for(let p of chosen){
   let label=Number(sol.exists(p)),rec={id:id+'-'+states.length,family:'equational-free-constructor-products',split:'train',...graph(T,ax,cands,p),label};
   if(!gz.write(JSON.stringify(rec)+'\n'))await once(gz,'drain');
   states.push({assignments:p,label});counts.records++;stat.records++;if(label){counts.positive++;stat.positive++}else{counts.negative++;stat.negative++}
  }
  stat.problems++;counts.problems++;meta.push({id,family:'equational-free-constructor-products',split:'train',target:T.id,sorts:T.sorts,targetOps:T.ops,targetAxioms:T.axioms,sourceOps:T.ss,sourceAxioms:ax,candidates:cands,forcedAssignments:cands.map((c,i)=>[c,i]).filter(([c])=>c.length===1).map(([,i])=>[i,0]),nondeg,rootLabel:Number(positive),states,localConstraintSizes:indexes.map(i=>({scope:compiled[i].ids,allowed:compiled[i].accepted}))});
 }
 counts.profiles[T.id]=stat;console.error(T.id,stat)
}
gz.end();await once(gz,'close');
fs.writeFileSync(path.join(out,'constructor-graphs-metadata.json'),JSON.stringify({seed:'0xa41f09d3',grammar:'Typed target terms with 0–3 operation occurrences, normalized free constructor/product trees, first 12 distinct normal forms by size/syntax, ≥1 binary mapped operation depends on both ordered inputs, exact finite local CSP; forced singleton maps present in every graph; >=1 assigned and >=1 unresolved branching symbols.',counts,problems:meta},null,2));
console.log(JSON.stringify(counts,null,2));

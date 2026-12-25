import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import { once } from 'node:events';

const v = i => ['v',i], a = (i,...xs)=>['a',i,...xs];
const x=v(0), y=v(1), z=v(2), w=v(3);
const id=t=>JSON.stringify(t), appcount=t=>t[0]==='v'?0:1+t.slice(2).reduce((s,c)=>s+appcount(c),0);
const vars=t=>t[0]==='v'?new Set([t[1]]):new Set(t.slice(2).flatMap(q=>[...vars(q)]));
function rng(seed){return ()=>{ seed=(1664525*seed+1013904223)>>>0;return seed/2**32 }}
function shuffle(xs,r){xs=[...xs];for(let i=xs.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[xs[i],xs[j]]=[xs[j],xs[i]]}return xs}
const srcSig=[2,2,2];
const laws=[];
const law=(lhs,rhs)=> {let p=[lhs,rhs];if(id(lhs)>id(rhs))p.reverse();laws.push(p)};
for(let i=0;i<3;i++){
  law(a(i,x,y),a(i,y,x));
  law(a(i,a(i,x,y),z),a(i,x,a(i,y,z)));
  law(a(i,x,x),x);
  law(a(i,a(i,x,y),a(i,z,w)),a(i,a(i,x,z),a(i,y,w)));
  law(a(i,a(i,x,y),y),a(i,x,y));
  law(a(i,x,a(i,x,y)),a(i,x,y));
  law(a(i,x,y),x);law(a(i,x,y),y);
}
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j){
  law(a(i,x,a(j,x,y)),x);
  law(a(i,a(j,x,y),z),a(j,x,a(i,y,z)));
  law(a(i,x,a(j,y,z)),a(j,a(i,x,y),a(i,x,z)));
  law(a(i,a(j,x,y),z),a(j,a(i,x,z),a(i,y,z)));
  law(a(i,a(j,x,y),a(j,z,w)),a(j,a(i,x,z),a(i,y,w)));
  if(i<j)law(a(i,x,y),a(j,x,y));
}
const pool=[...new Map(laws.map(q=>[id(q),q])).values()];
function poly(v){return new Map([[String(v),'1']])}
const polysort=p=>[...p.entries()].sort(([a],[b])=>a.localeCompare(b)).map(([k,v])=>k+':'+v).join(';');
const padd=(a,b)=>{let r=new Map(a);for(let[k,v]of b)r.set(k,String(BigInt(r.get(k)||0)+BigInt(v)));return r};
const pmul=(a,b)=>{let r=new Map();for(let[ka,va]of a)for(let[kb,vb]of b){let k=(ka+kb).split('').sort().join('');r.set(k,String(BigInt(r.get(k)||0)+BigInt(va)*BigInt(vb)))}return r};
const assoc=i=>[a(i,a(i,x,y),z),a(i,x,a(i,y,z))],comm=i=>[a(i,x,y),a(i,y,x)],idem=i=>[a(i,x,x),x],unit=(i,c)=>[[a(i,a(c),x),x],[a(i,x,a(c)),x]];
const abs=(i,j)=>[a(i,x,a(j,x,y)),x],dist=(i,j)=>[a(i,x,a(j,y,z)),a(j,a(i,x,y),a(i,x,z))];
const bits=[0xAAAA,0xCCCC,0xF0F0,0xFF00], mask=0xffff;
const boolOps={'and':(a,b)=>a&b,'or':(a,b)=>a|b,'not':a=>(~a)&mask,'xor':(a,b)=>a^b,'zero':()=>0,'one':()=>mask};
function lattice(id0,ops,ax){return {id:id0,family:'equational-order-boolean',sig:ops.map(k=>({and:2,or:2,xor:2,not:1,zero:0,one:0}[k])),axioms:ax,ops:ops.map(k=>boolOps[k]),fresh:bits,key:String}}
const la=[assoc(0),comm(0),idem(0),assoc(1),comm(1),idem(1),abs(0,1),abs(1,0),dist(0,1),dist(1,0)];
const targets=[
 lattice('dist-lattice',['and','or'],la),
 lattice('bounded-dist-lattice',['and','or','zero','one'],[...la,...unit(0,3),...unit(1,2),[a(0,x,a(2)),a(2)],[a(1,x,a(3)),a(3)]]),
 lattice('boolean-algebra',['and','or','not','zero','one'],[...la,...unit(0,4),...unit(1,3),[a(0,x,a(2,x)),a(3)],[a(1,x,a(2,x)),a(4)]]),
 lattice('boolean-ring',['xor','and','zero','one'],[assoc(0),comm(0),...unit(0,2),[a(0,x,x),a(2)],assoc(1),comm(1),idem(1),...unit(1,3),dist(1,0),[a(1,x,a(2)),a(2)]]),
 {id:'semilattice',family:'equational-order-boolean',sig:[2],axioms:[assoc(0),comm(0),idem(0)],ops:[(a,b)=>a|b],fresh:[1,2,4,8],key:String},
 {id:'semilattice-unit',family:'equational-order-boolean',sig:[2,0],axioms:[assoc(0),comm(0),idem(0),...unit(0,1)],ops:[(a,b)=>a|b,()=>0],fresh:[1,2,4,8],key:String},
 {id:'free-semigroup',family:'equational-word-monoid',sig:[2],axioms:[assoc(0)],ops:[(a,b)=>a+b],fresh:['A','B','C','D'],key:String},
 {id:'free-monoid',family:'equational-word-monoid',sig:[2,0],axioms:[assoc(0),...unit(0,1)],ops:[(a,b)=>a+b,()=>''],fresh:['A','B','C','D'],key:String},
 {id:'reversal-monoid',family:'equational-word-monoid',sig:[2,0,1],axioms:[assoc(0),...unit(0,1),[a(2,a(2,x)),x],[a(2,a(0,x,y)),a(0,a(2,y),a(2,x))],[a(2,a(1)),a(1)]],ops:[(a,b)=>a+b,()=>'',a=>a.split('').reverse().map(c=>c===c.toUpperCase()?c.toLowerCase():c.toUpperCase()).join('')],fresh:['A','B','C','D'],key:String},
 {id:'commutative-monoid',family:'equational-commutative-semiring',sig:[2,0],axioms:[assoc(0),comm(0),...unit(0,1)],ops:[(a,b)=>[...a,...b].sort().join(''),()=>''],fresh:['A','B','C','D'],key:String},
 {id:'natural-semiring',family:'equational-commutative-semiring',sig:[2,2,0,0],axioms:[assoc(0),comm(0),...unit(0,2),assoc(1),comm(1),...unit(1,3),dist(1,0),[a(1,x,a(2)),a(2)]],ops:[padd,pmul,()=>new Map(),()=>new Map([['','1']])],fresh:[0,1,2,3].map(poly),key:polysort},
 {id:'commutative-semiring-no-one',family:'equational-commutative-semiring',sig:[2,2,0],axioms:[assoc(0),comm(0),...unit(0,2),assoc(1),comm(1),dist(1,0),[a(1,x,a(2)),a(2)]],ops:[padd,pmul,()=>new Map()],fresh:[0,1,2,3].map(poly),key:polysort}
];
function val(t,ops,env){return t[0]==='v'?env[t[1]]:ops[t[1]](...t.slice(2).map(p=>val(p,ops,env)))}
function eq(q,ops,target){return target.key(val(q[0],ops,target.fresh))===target.key(val(q[1],ops,target.fresh))}
function allTerms(sig,n,maxcount){
 const layers=[[...Array(n)].map((_,i)=>v(i))];
 for(let k=1;k<=maxcount;k++){
  let cur=[];
  for(let i=0;i<sig.length;i++){
   let ar=sig[i];
   if(ar===0&&k===1)cur.push(a(i));
   if(ar===1)for(let c of layers[k-1])cur.push(a(i,c));
   if(ar===2)for(let s=0;s<k;s++)for(let c of layers[s])for(let d of layers[k-s-1])cur.push(a(i,c,d));
  }layers.push(cur)
 }return layers.flat();
}
const permutations=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
function rename(t,p){return t[0]==='v'?t:a(p[t[1]],...t.slice(2).map(q=>rename(q,p)))}
function canonical(axioms){
 return permutations.map(p=>axioms.map(q=>q.map(t=>id(rename(t,p))).sort().join('=')).sort().join('|')).sort()[0];
}
function graph(target,axioms,candidates,partial){
 let nodes=[],edges=[];
 const n=(tag,side,arity=0)=>{let f=Array(32).fill(0);f[tag]=1;f[16+side]=1;f[20+Math.min(4,arity)]=1;nodes.push(f);return nodes.length-1};
 const e=(s,t,r)=>edges.push([s,t,r]);
 function theory(sig,ax,side){
  let root=n(0,side), sort=n(1,side);e(root,sort,0);
  let syms=sig.map(k=>{let b=n(2,side,k);e(root,b,1);e(b,sort,13);return b});
  function term(t,ctx,binder){
   if(t[0]==='v'){
    if(!ctx.has(t[1])){ctx.set(t[1],n(5,side));nodes[ctx.get(t[1])][25+Math.min(3,t[1])]=1;e(ctx.get(t[1]),binder,10)}
    return ctx.get(t[1])
   }
   let k=n(4,side,t.length-2);e(k,syms[t[1]],5);t.slice(2).forEach((q,i)=>e(k,term(q,ctx,binder),6+i));return k;
  }
  for(let [lhs,rhs] of ax){let b=n(3,side);e(root,b,2);let ctx=new Map();e(b,term(lhs,ctx,b),3);e(b,term(rhs,ctx,b),4)}
  return syms;
 }
 const source=theory(srcSig,axioms,0),dst=theory(target.sig,target.axioms,1);
 for(let [s,m] of partial){
  let p=n(6,2), k=n(7,2,2);e(p,source[s],11);e(p,k,12);
  let ctx=new Map(), form=candidates[m];
  function term(t){
   if(t[0]==='v'){if(!ctx.has(t[1])){let u=n(5,2);nodes[u][25+Math.min(3,t[1])]=1;e(u,k,10);e(k,u,15);ctx.set(t[1],u)}return ctx.get(t[1])}
   let q=n(4,2,t.length-2);e(q,dst[t[1]],5);t.slice(2).forEach((u,i)=>e(q,term(u),6+i));return q
  }
  e(k,term(form),6);
 }
 return {nodes,edges}
}
function key(partial){return partial.map(([s,m])=>s+':'+m).join(',')}
function partialStates(n){
 let r=[];
 for(let i=0;i<3;i++)for(let v=0;v<n;v++)r.push([[i,v]]);
 for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let u=0;u<n;u++)for(let v=0;v<n;v++)r.push([[i,u],[j,v]]);
 return r;
}
const outDir=process.argv[2]||path.dirname(new URL(import.meta.url).pathname);
const splitMode=process.argv[3]||'full';
if(!['full','family','rotate1','rotate2','monoids'].includes(splitMode))throw Error('Usage: node equational-graphs.mjs OUTDIR [full|family|rotate1|rotate2|monoids]');
function groupAndSplit(target){
 if(splitMode==='full')return {family:target.family,split:'train'};
 if(['family','rotate1','rotate2'].includes(splitMode)){const splits=['train','validation','test'];const i=({'equational-commutative-semiring':2,'equational-order-boolean':0,'equational-word-monoid':1})[target.family];const rotation=splitMode==='rotate1'?1:splitMode==='rotate2'?2:0;return {family:target.family,split:splits[(i+rotation)%3]}};
 if(target.id==='natural-semiring'||target.id==='commutative-semiring-no-one')return {family:'equational-semiring',split:'test'};
 if(target.family==='equational-order-boolean')return {family:target.family,split:'validation'};
 return {family:'equational-monoid',split:'train'};
}
fs.mkdirSync(outDir,{recursive:true});
const stream=zlib.createGzip({level:6});stream.pipe(fs.createWriteStream(path.join(outDir,'equational-graphs.jsonl.gz')));
const metadata=[],seen=new Set();let counters={records:0,positive:0,negative:0,targets:{}};
const seed=0x9E3779B9,r=rng(seed);
for(let target of targets){
 if(!target.axioms.every(q=>eq(q,target.ops,target)))throw Error('Target axiom mismatch '+target.id);
 // Distinct functions, grammar explicitly truncated after sorting by operator-node count and term encoding.
 const terms=allTerms(target.sig,2,3).sort((a,b)=>appcount(a)-appcount(b)||id(a).localeCompare(id(b)));
 let seenTerms=new Set(), candidates=[];
 for(let t of terms){let h=target.key(val(t,target.ops,target.fresh));if(seenTerms.has(h))continue;seenTerms.add(h);candidates.push(t);if(candidates.length>=16)break}
 let N=candidates.length;
 const depBoth=candidates.map(t=>{
   let b=target.key(val(t,target.ops,[target.fresh[0],target.fresh[1]]));
   return b!==target.key(val(t,target.ops,[target.fresh[2],target.fresh[1]])) &&
          b!==target.key(val(t,target.ops,[target.fresh[0],target.fresh[2]]))
 });
 let maps=[], evaluations=[];
 for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let k=0;k<N;k++){
  let m=[i,j,k];if(!m.some(j=>depBoth[j]))continue;
  const op=m.map(c=>(...vs)=>val(candidates[c],target.ops,vs));
  let mask=0n;for(let p=0;p<pool.length;p++)if(eq(pool[p],op,target))mask|=1n<<BigInt(p);
  maps.push(m);evaluations.push(mask);
 }
 const available=partialStates(N);
 let stats={problems:0,records:0,positive:0,negative:0,candidates:N,completeMaps:maps.length};
 const limit=target.family==='equational-order-boolean'?16:24;
 let attempts=0;
 while(stats.problems<limit&&attempts++<2000){
  let ps=stats.problems, wantPositive=ps%3!==2;
  let chosen=wantPositive?maps[Math.floor(r()*maps.length)]:null;
  let idx=wantPositive?maps.findIndex(m=>m===chosen):-1;
  let options=pool.map((_,i)=>i).filter(i=>!wantPositive||((evaluations[idx]>>BigInt(i))&1n)===1n);
  let len=Math.min(options.length,4+Math.floor(r()*6));
  if(len<4)continue;
  const sel=shuffle(options,r).slice(0,len).sort((a,b)=>a-b);
  const ax=sel.map(i=>pool[i]);
  let signature=canonical(ax);
  if(seen.has(signature))continue;
  let mask=sel.reduce((n,i)=>n|(1n<<BigInt(i)),0n);
  let completions=maps.filter((_,i)=>(evaluations[i]&mask)===mask);
  if(Boolean(completions.length)!==wantPositive)continue;
  seen.add(signature);
  let validPrefixes=new Set();
  for(let m of completions){
   for(let i=0;i<3;i++){validPrefixes.add(key([[i,m[i]]]));
    for(let j=i+1;j<3;j++)validPrefixes.add(key([[i,m[i]],[j,m[j]]]));}
  }
  // Sample positives and negatives separately to obtain usable signal, never encode label/sampling status.
  let positives=shuffle(available.filter(p=>validPrefixes.has(key(p))),r);
  let negatives=shuffle(available.filter(p=>!validPrefixes.has(key(p))),r);
  let selected=[...positives.slice(0,125),...negatives.slice(0,125)];
  selected=shuffle(selected,r);
  let problem='EQ-'+target.id+'-'+String(ps).padStart(3,'0');
  metadata.push({id:problem,...groupAndSplit(target),target:target.id,sourceAxioms:ax,targetSignature:target.sig,targetAxioms:target.axioms,candidates,completeMapCount:maps.length,successfulCompletionCount:completions.length,partialUniverse:available.length,sampledStates:selected.length,rootLabel:Number(completions.length>0),states:selected.map(p=>({assignments:p,label:Number(validPrefixes.has(key(p)))}))});
  stats.problems++;
  for(let i=0;i<selected.length;i++){
   let p=selected[i],label=Number(validPrefixes.has(key(p)));
   let g=graph(target,ax,candidates,p);
   let rec={id:problem+'-'+String(i).padStart(3,'0'),...groupAndSplit(target),...g,label};
   if(!stream.write(JSON.stringify(rec)+'\n'))await once(stream,'drain');
   counters.records++;stats.records++;if(label){counters.positive++;stats.positive++}else{counters.negative++;stats.negative++}
  }
 }
 counters.targets[target.id]=stats;console.error(target.id,stats);
}
stream.end();await once(stream,'close');
fs.writeFileSync(path.join(outDir,'equational-graphs-metadata.json'),JSON.stringify({seed,splitMode,grammar:'0–3 target operation occurrences, binary input vars, deduplicated by exact theory normal form; first 16 by size+syntax; admissible complete map has at least one operation semantically depending on both input variables',counters,problems:metadata},null,2));
console.log(JSON.stringify(counters,null,2));

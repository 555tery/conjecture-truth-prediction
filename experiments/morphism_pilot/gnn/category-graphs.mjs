import fs from 'node:fs';
import path from 'node:path';
import zlib from 'node:zlib';
import {once} from 'node:events';

const v=(i,s)=>['v',i,s], k=(i)=>['k',i], a=(i,...t)=>['a',i,...t];
const key=x=>JSON.stringify(x), eq=(x,y)=>key(x)===key(y);
const rng=seed=>()=>{seed=(1664525*seed+1013904223)>>>0;return seed/2**32};
const r=rng(0xa217cf41), sh=xs=>{xs=[...xs];for(let i=xs.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[xs[i],xs[j]]=[xs[j],xs[i]]}return xs};
const out=process.argv[2]||path.dirname(new URL(import.meta.url).pathname);
fs.mkdirSync(out,{recursive:true});
const gz=zlib.createGzip();gz.pipe(fs.createWriteStream(path.join(out,'category-graphs.jsonl.gz')));
const diagrams=[
 ['chain4',4,[[0,1],[1,2],[2,3]]],
 ['parallel4',4,[[0,1],[0,1],[1,2],[1,2],[2,3],[2,3]]],
 ['shortcut4',4,[[0,1],[1,2],[2,3],[0,2],[1,3],[0,3]]],
 ['chain5',5,[[0,1],[1,2],[2,3],[3,4]]],
 ['shortcut5',5,[[0,1],[1,2],[2,3],[3,4],[0,2],[1,3],[2,4],[0,4]]],
 ['diamond5',5,[[0,1],[0,2],[1,3],[2,3],[3,4]]],
 ['fork5',5,[[0,1],[1,2],[2,3],[0,4],[1,4],[2,4]]],
 ['diamond6',6,[[0,1],[0,2],[1,3],[2,3],[3,4],[4,5]]],
 ['two-path6',6,[[0,1],[1,2],[2,5],[0,3],[3,4],[4,5]]],
 ['parallel-branch6',6,[[0,1],[0,1],[1,2],[2,3],[2,4],[3,5],[4,5],[0,5]]]
];
function structure([name,n,edges]){
 let paths=new Map();
 function walk(i,j){let ans=[];function go(at,word){if(at===j){ans.push(word);return}for(let e=0;e<edges.length;e++)if(edges[e][0]===at&&edges[e][1]<=j)go(edges[e][1],[...word,e])}go(i,[]);return ans.sort((a,b)=>a.length-b.length||key(a).localeCompare(key(b)))}
 let sorts=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let p=walk(i,j);if(p.length){paths.set(i+':'+j,p);sorts.push([i,j])}}
 const sortIndex=(i,j)=>sorts.findIndex(([a,b])=>a===i&&b===j);
 let triples=[];
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++)if(sortIndex(i,j)>=0&&sortIndex(j,l)>=0)triples.push({vertices:[i,j,l],inputs:[sortIndex(i,j),sortIndex(j,l)],output:sortIndex(i,l)});
 let quads=[];
 const op=(i,j,k)=>triples.findIndex(t=>key(t.vertices)===key([i,j,k]));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let l=j+1;l<n;l++)for(let h=l+1;h<n;h++)if(op(i,j,l)>=0&&op(j,l,h)>=0)quads.push([i,j,l,h])
 const markers=[];
 for(let s=0;s<sorts.length;s++){
  let ps=paths.get(sorts[s].join(':'));
  markers.push({sort:s,path:ps[0],color:0});
  if(ps.length>1)markers.push({sort:s,path:ps[1],color:1})
 }
 const mark=(s,c)=>{let ix=markers.findIndex(m=>m.sort===s&&m.color===c);return ix<0?markers.findIndex(m=>m.sort===s):ix};
 // Typed grammar: every path of primitive arrows plus the two variable arrows, with max 4 segments.
 function candidates(t){
  let [i,j,l]=t.vertices;
  let es=edges.map(([a,b],idx)=>({a,b,k:'e'+idx}));es.push({a:i,b:j,k:'x'},{a:j,b:l,k:'y'});
  let terms=[];function go(at,p){if(at===l){terms.push(p);return}if(p.length===4)return;for(let e of es)if(e.a===at&&e.b<=l)go(e.b,[...p,e.k])}go(i,[]);
  terms.sort((a,b)=>a.length-b.length||key(a).localeCompare(key(b)));
  // Typed true composition + at least one alternative allowed, deterministic first-8 after force-retaining both-variable candidate
  let full=['x','y'];return [full,...terms.filter(t=>!eq(t,full))].slice(0,8);
 }
 return {name,n,edges,sorts,triples,quads,markers,mark,sortIndex,op,candidates}
}
function sourcePresentation(T,ops){
 const ix=global=>ops.indexOf(global);
 const inv=local=>T.triples[ops[local]];
 let pool=[];
 const law=(lhs,rhs,kind)=>{if(!eq(lhs,rhs))pool.push({lhs,rhs,kind})};
 for(let [i,j,l,h] of T.quads){
  let o=[T.op(i,j,l),T.op(i,l,h),T.op(j,l,h),T.op(i,j,h)].map(ix);
  if(o.some(n=>n<0))continue;
  let x=v(0,T.sortIndex(i,j)),y=v(1,T.sortIndex(j,l)),z=v(2,T.sortIndex(l,h));
  law(a(o[1],a(o[0],x,y),z),a(o[3],x,a(o[2],y,z)),'associativity');
 }
 for(let q=0;q<ops.length;q++){
  let t=inv(q),[s1,s2]=t.inputs,o=t.output;
  let x=v(0,s1),y=v(1,s2),xp=v(2,s1),yp=v(3,s2);
  let u0=k(T.mark(s1,0)),u1=k(T.mark(s1,1)),v0=k(T.mark(s2,0)),v1=k(T.mark(s2,1)),w0=k(T.mark(o,0)),w1=k(T.mark(o,1));
  law(a(q,u0,v0),w0,'marked-composition');
  law(a(q,u1,v1),w1,'marked-composition');
  law(a(q,u0,v1),w1,'mixed-marks');
  law(a(q,u1,v0),w0,'mixed-marks');
  law(a(q,x,v0),w0,'right-anchor');
  law(a(q,u0,y),w0,'left-anchor');
  law(a(q,x,y),a(q,xp,y),'left-independence');
  law(a(q,x,y),a(q,x,yp),'right-independence');
  law(a(q,x,v0),a(q,x,v1),'parallel-right-agreement');
  law(a(q,u0,y),a(q,u1,y),'parallel-left-agreement');
 }
 const unique=[...new Map(pool.map(l=>[key([l.lhs,l.rhs].map(key).sort()),l])).values()];
 return unique;
}
function evalTerm(t,map,T,cands){
 if(t[0]==='v')return ['V'+t[1]+'S'+t[2]];
 if(t[0]==='k')return T.markers[t[1]].path.map(i=>'e'+i);
 return cands[t[1]][map[t[1]]].flatMap(e=>e==='x'?evalTerm(t[2],map,T,cands):e==='y'?evalTerm(t[3],map,T,cands):[e]);
}
const used=t=>t[0]==='a'?[t[1],...t.slice(2).flatMap(used)]:[];
function compile(law,T,cands){
 let ids=[...new Set([...used(law.lhs),...used(law.rhs)])].sort((a,b)=>a-b);
 let projections=Array.from({length:1<<ids.length},()=>new Set()),map=Array(cands.length).fill(-1),accepted=0;
 function rec(i){if(i===ids.length){if(!eq(evalTerm(law.lhs,map,T,cands),evalTerm(law.rhs,map,T,cands)))return;accepted++;for(let m=0;m<projections.length;m++)projections[m].add(ids.filter((_,k)=>m&(1<<k)).map(k=>map[k]).join(','));return}let q=ids[i];for(let d=0;d<cands[q].length;d++){map[q]=d;rec(i+1)}}
 rec(0);
 return {ids,accepted,check(map){let m=0,v=[];for(let j=0;j<ids.length;j++){let d=map[ids[j]];if(d>=0){m|=1<<j;v.push(d)}}return projections[m].has(v.join(','))}};
}
function solver(cands,cs){
 let map=Array(cands.length).fill(-1),memo=new Map(),degrees=cands.map((_,i)=>cs.reduce((n,c)=>n+Number(c.ids.includes(i)),0));
 function search(){
  let h=map.join(',');if(memo.has(h))return memo.get(h);
  if(!cs.every(c=>c.check(map))){memo.set(h,false);return false}
  let toVisit=map.map((v,i)=>[v,i]).filter(([v])=>v<0).map(([,i])=>i);
  if(!toVisit.length){let ok=map.some(v=>v===0);memo.set(h,ok);return ok}
  let best=-1,bestOpts=null;
  for(let i of toVisit){let opts=[];for(let d=0;d<cands[i].length;d++){map[i]=d;if(cs.every(c=>c.check(map)))opts.push(d)}map[i]=-1;if(!opts.length){memo.set(h,false);return false}
   if(bestOpts===null||opts.length<bestOpts.length||(opts.length===bestOpts.length&&degrees[i]>degrees[best])){best=i;bestOpts=opts}}
  for(let d of bestOpts){map[best]=d;if(search()){map[best]=-1;memo.set(h,true);return true}}
  map[best]=-1;memo.set(h,false);return false;
 }
 return {exists(partial=[]){map.fill(-1);for(let [i,d]of partial)map[i]=d;return search()},memo};
}
function buildGraph(T,ops,axioms,cands,partial){
 let nodes=[],edges=[];
 function n(tag,side,ar=0,extra=[]){let f=Array(32).fill(0);f[tag]=1;f[16+side]=1;f[20+Math.min(4,ar)]=1;for(let i of extra)f[i]=1;nodes.push(f);return nodes.length-1}
 const e=(s,t,r)=>edges.push([s,t,r]);
 function theory(side, triples, includeTarget){
  let root=n(0,side),objs=Array.from({length:T.n},()=>{let q=n(1,side,0,[29]);e(root,q,0);return q});
  let sorts=T.sorts.map(([i,j])=>{let q=n(1,side);e(root,q,0);e(q,objs[i],6);e(q,objs[j],7);return q});
  const sym=(arity,inputs,out)=>{let q=n(2,side,arity);e(root,q,1);e(q,sorts[out],13);inputs.forEach((s,i)=>e(q,sorts[s],6+i));return q};
  let symbols=triples.map(i=>{let q=T.triples[i];return sym(2,q.inputs,q.output)}),markers=T.markers.map(m=>sym(0,[],m.sort));
  const primitives=includeTarget?T.edges.map(([i,j])=>sym(0,[],T.sortIndex(i,j))):[];
  function term(t,ctx,binder){
   if(t[0]==='v'){let h=t[1]+':'+t[2];if(!ctx.has(h)){let q=n(5,side,0,[25+Math.min(3,t[1])]);ctx.set(h,q);e(q,binder,10);e(q,sorts[t[2]],13)}return ctx.get(h)}
   if(t[0]==='k'){let q=n(4,side);e(q,markers[t[1]],5);return q}
   if(t[0]==='e'){let q=n(4,side);e(q,primitives[t[1]],5);return q}
   let q=n(4,side,t.length-2);e(q,symbols[t[1]],5);t.slice(2).forEach((z,i)=>e(q,term(z,ctx,binder),6+i));return q
  }
  function ax(lhs,rhs){let b=n(3,side);e(root,b,2);let ctx=new Map();e(b,term(lhs,ctx,b),3);e(b,term(rhs,ctx,b),4)}
  if(includeTarget){
   for(let [i,j,l,h]of T.quads){let x=v(0,T.sortIndex(i,j)),y=v(1,T.sortIndex(j,l)),z=v(2,T.sortIndex(l,h));
    ax(a(T.op(i,l,h),a(T.op(i,j,l),x,y),z),a(T.op(i,j,h),x,a(T.op(j,l,h),y,z)))}
   for(let i=0;i<T.markers.length;i++){
    let p=T.markers[i].path;let term0=['e',p[0]],start=T.edges[p[0]][0],end=T.edges[p[0]][1];
    for(let edge of p.slice(1)){let nend=T.edges[edge][1];term0=a(T.op(start,end,nend),term0,['e',edge]);end=nend}ax(k(i),term0)
   }
  }else for(let q of axioms)ax(q.lhs,q.rhs);
  return {objs,sorts,symbols,markers,primitives};
 }
 let S=theory(0,ops,false),D=theory(1,T.triples.map((_,i)=>i),true);
 for(let [src,dst]of [...S.objs.map((s,i)=>[s,D.objs[i]]),...S.sorts.map((s,i)=>[s,D.sorts[i]]),...S.markers.map((s,i)=>[s,D.markers[i]])]){
  let q=n(6,2);e(q,src,11);e(q,dst,12)
 }
 for(let [i,d]of partial){
  let q=n(6,2), root=n(7,2,2);e(q,S.symbols[i],11);e(q,root,12);
  let t=T.triples[ops[i]],word=cands[i][d],fragments=[];
  for(let token of word){
   if(token==='x'||token==='y'){let j=token==='x'?0:1,u=n(5,2,0,[25+j]);e(u,root,10);e(root,u,15);e(u,D.sorts[t.inputs[j]],13);fragments.push({node:u,sort:t.inputs[j]})}
   else{let j=Number(token.slice(1)),u=n(4,2);e(u,D.primitives[j],5);fragments.push({node:u,sort:T.sortIndex(...T.edges[j])})}
  }
  let f=fragments[0];
  for(let g of fragments.slice(1)){
   let [s,m]=T.sorts[f.sort],[_,j]=T.sorts[g.sort];let u=n(4,2,2);e(u,D.symbols[T.op(s,m,j)],5);e(u,f.node,6);e(u,g.node,7);f={node:u,sort:T.sortIndex(s,j)}
  }
  e(root,f.node,6)
 }
 return {nodes,edges}
}
function samplePartials(cands,limit){
 let states=new Map();
 function add(p){p=p.sort(([i],[j])=>i-j);states.set(key(p),p)}
 for(let i=0;i<cands.length;i++)for(let d=0;d<cands[i].length;d++)add([[i,d]]);
 for(let j=0;j<limit;j++){
  const size=2+j%Math.min(3,cands.length-2),ids=sh(cands.map((_,i)=>i)).slice(0,size);
  add(ids.map(i=>[i,Math.floor(r()*cands[i].length)]))
 }
 return [...states.values()]
}
const counts={records:0,positive:0,negative:0,problems:0,diagrams:{}};
let meta=[],problems=new Set(),sid=0;
for(let D0 of diagrams){
 const T=structure(D0),stat={problems:0,records:0,positive:0,negative:0};
 if(!T.quads.length)continue;
 for(let attempt=0;stat.problems<14&&attempt<400;attempt++){
  let [i,j,l,h]=T.quads[Math.floor(r()*T.quads.length)],required=[T.op(i,j,l),T.op(i,l,h),T.op(j,l,h),T.op(i,j,h)],ops=[...new Set([...required,...sh(T.triples.map((_,i)=>i).filter(i=>!required.includes(i))).slice(0,attempt%3)])].sort((a,b)=>a-b);
  let cands=ops.map(i=>T.candidates(T.triples[i])),pool=sourcePresentation(T,ops),compiled=pool.map(q=>compile(q,T,cands));
  let seed=cands.map(xs=>Math.floor(r()*xs.length));if(!seed.includes(0))seed[Math.floor(r()*seed.length)]=0;
  let positive=stat.problems%3!==2;
  let options=pool.map((_,i)=>i).filter(i=>!positive||compiled[i].check(seed));
  if(options.length<3)continue;
  let indexes=sh(options).slice(0,Math.min(options.length,4+Math.floor(r()*6))).sort((a,b)=>a-b);
  // A true typed associativity constraint must occur; choose one applicable to planted map for positive.
  if(!indexes.some(i=>pool[i].kind==='associativity')){let more=options.filter(i=>pool[i].kind==='associativity');if(!more.length)continue;indexes=[...new Set([...indexes,more[0]])].sort((a,b)=>a-b)}
  let ax=indexes.map(i=>pool[i]),canon=key([T.n,T.edges,ops,ax.map(q=>[q.lhs,q.rhs].map(key).sort()).sort()]);if(problems.has(canon))continue;
  const check=solver(cands,indexes.map(i=>compiled[i]));
  if(check.exists()!==positive)continue;
  problems.add(canon);let id='CAT-'+T.name+'-'+String(sid++).padStart(3,'0');
  let sample=samplePartials(cands,350),pos=[],neg=[];
  for(let p of sample)(check.exists(p)?pos:neg).push(p);
  let chosen=sh([...sh(pos).slice(0,120),...sh(neg).slice(0,120)]);
  const states=[];
  for(let p of chosen){
   let label=Number(check.exists(p)),rec={id:id+'-'+states.length,family:'equational-acyclic-category',split:'train',...buildGraph(T,ops,ax,cands,p),label};
   if(!gz.write(JSON.stringify(rec)+'\n'))await once(gz,'drain');
   states.push({assignments:p,label});counts.records++;stat.records++;if(label){counts.positive++;stat.positive++}else{counts.negative++;stat.negative++}
  }
  stat.problems++;counts.problems++;meta.push({id,family:'equational-acyclic-category',split:'train',diagram:T.name,objects:T.n,primitiveArrows:T.edges,sorts:T.sorts,sourceOps:ops.map(i=>T.triples[i]),sourceAxioms:ax,markers:T.markers,candidates:cands,rootLabel:Number(positive),states,localConstraintSizes:indexes.map(i=>({scope:compiled[i].ids,allowed:compiled[i].accepted}))});
 }
 counts.diagrams[T.name]=stat;console.error(T.name,stat)
}
gz.end();await once(gz,'close');
fs.writeFileSync(path.join(out,'category-graphs-metadata.json'),JSON.stringify({seed:'0xa217cf41',grammar:'Directed acyclic paths up to 4 edges (two ordered variables/primitive arrows), 8 terms max, both-variable composition retained; one or more truly binary candidate required; exact finite local constraint projection and backtracking.',counts,problems:meta},null,2));
console.log(JSON.stringify(counts,null,2));

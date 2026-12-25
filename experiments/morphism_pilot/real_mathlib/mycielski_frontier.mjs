import { createHash } from "node:crypto";
import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";
const range=n=>Array.from({length:n},(_,i)=>i);
const edge=(g,u,v)=>g.edges.some(([a,b])=>(a===u&&b===v)||(a===v&&b===u));
const clique=(n,k=0)=>range(n).flatMap(i=>range(n-i-1).map(j=>[k+i,k+i+j+1]));
const hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
export const source={n:11,edges:[
  ...range(5).map(i=>[i,(i+1)%5]),
  ...range(5).flatMap(i=>[[i+5,(i+4)%5],[i+5,(i+1)%5]]),
  ...range(5).map(i=>[10,i+5])
]};
export const target={n:7,edges:[...clique(4),...clique(3,4)]};
const id="graph-mycielskian-c5-to-disjoint-k4-k3",family="finite-simple-graph-homomorphism";
function bfs(g,root){const seen=new Set([root]),q=[root];while(q.length){const u=q.shift();for(const v of range(g.n))if(edge(g,u,v)&&!seen.has(v)){seen.add(v);q.push(v);}}return [...seen].sort((a,b)=>a-b);}
function maximalCliques(g){
 const cs=[];for(let mask=1;mask<(1<<g.n);mask++){
   const vs=range(g.n).filter(i=>mask&(1<<i));
   if(!vs.every((u,i)=>vs.slice(i+1).every(v=>edge(g,u,v))))continue;
   if(range(g.n).some(x=>!vs.includes(x)&&vs.every(v=>edge(g,x,v))))continue;
   cs.push(vs);
 }return cs;
}
function bruteColors(k) {
 const N=k**source.n,hist=range(source.n).map(()=>range(k).map(()=>0));
 let count=0,first=null;
 for(let seq=0;seq<N;seq++){
   let x=seq;const row=[];for(let i=0;i<source.n;i++){row.push(x%k);x=Math.floor(x/k);}
   if(source.edges.some(([u,v])=>row[u]===row[v]))continue;
   count++;if(!first)first=row.slice();
   row.forEach((v,i)=>hist[i][v]++);
 }
 return {searched:N,count,hist,first};
}
function searchColors(k) {
 const neighbors=range(source.n).map(i=>range(source.n).filter(j=>edge(source,i,j)));
 const order=range(source.n).sort((a,b)=>neighbors[b].length-neighbors[a].length||a-b);
 const hist=range(source.n).map(()=>range(k).map(()=>0)),row=range(source.n).map(()=>-1);
 let count=0,visits=0;
 function rec(depth){
   visits++;
   if(depth===order.length){count++;row.forEach((v,i)=>hist[i][v]++);return;}
   const u=order[depth];
   for(let c=0;c<k;c++)if(neighbors[u].every(v=>row[v]!==c)){row[u]=c;rec(depth+1);row[u]=-1;}
 }
 rec(0);return {count,hist,visits};
}
function gacRoot(variable,candidate) {
 const ds=range(source.n).map(i=>i===variable?[candidate]:range(target.n));
 let changed=true;
 while(changed){
  changed=false;
  for(const [u,v] of source.edges)for(const [a,b] of [[u,v],[v,u]]){
    const keep=ds[a].filter(x=>ds[b].some(y=>edge(target,x,y)));
    if(!keep.length)return false;
    changed ||= keep.length!==ds[a].length;ds[a]=keep;
  }
 }
 return true;
}
function graph(st) {
 const nodes=[],edges=[];
 const node=(tag,role,arity=0,extra={})=>{const x=Array(32).fill(0);x[tag]=x[16+role]=x[20+Math.min(4,arity)]=1;for(const [k,v] of Object.entries(extra))x[k]=v;nodes.push(x);return nodes.length-1;};
 const e=(a,b,k)=>edges.push([a,b,k]);
 function data(g,role){const t=node(0,role),s=node(1,role);e(t,s,0);const x=range(g.n).map(()=>{const v=node(2,role);e(t,v,1);e(v,s,13);return v;});
 for(const [u,v] of g.edges)for(const [a,b] of [[u,v],[v,u]]){const f=node(3,role,2,{8:1});e(t,f,2);e(f,x[a],3);e(f,x[b],4);}return x;}
 const s=data(source,0),t=data(target,1);
 for(const [u,v] of st.assignments){const m=node(6,2,2),c=node(7,2,1);e(m,s[u],11);e(m,c,12);e(c,t[v],14);}
 return {id:st.id,family,split:"train",nodes,edges,label:st.label};
}
export function generate(){
 assert.equal(bfs(source,0).length,11);
 assert.deepEqual(bfs(target,0),[0,1,2,3]);assert.deepEqual(bfs(target,4),[4,5,6]);
 const cliques=maximalCliques(source);assert.ok(cliques.every(c=>c.length<=2));
 const b3=bruteColors(3),b4=bruteColors(4),s3=searchColors(3),s4=searchColors(4);
 assert.equal(b3.count,s3.count);assert.equal(b4.count,s4.count);
 assert.deepEqual(b3.hist,s3.hist);assert.deepEqual(b4.hist,s4.hist);
 assert.equal(b3.count,0);assert.ok(b4.count>0);
 const states=[],groups=[],graphs=[];
 for(const u of range(source.n)){
   const children=[];
   for(const v of range(target.n)){
     const completionCount=v<4?b4.hist[u][v]:b3.hist[u][v-4];
     const survivesGAC=gacRoot(u,v);assert.ok(survivesGAC,"unexpected local rejection");
     const st={id:"REALSTATE-"+hash([id,[[u,v]]]),presentation:id,family,split:"train",assignments:[[u,v]],label:Number(completionCount>0),completionCount,
       survivesLocalFilter:true,survivesGAC:true,survivesMaximalCliqueGAC:true};
     assert.ok(st.label===Number(v<4));
     children.push({...st,candidate:v});states.push(st);graphs.push(graph(st));
   }
   assert.equal(children.reduce((a,b)=>a+b.completionCount,0),b4.count+b3.count);
   groups.push({id:"REALFRONTIER-"+hash([id,[],u]),presentation:id,family,split:"train",parentAssignments:[],parentLabel:1,nextVariable:u,domainSize:7,children,
     completeObserved:true,completeSurvivorObserved:true,observedPositiveSurvivors:4,observedNegativeSurvivors:3,
     positiveNegativePairs:12,gacPositiveNegativePairs:12,derivedGacPositiveNegativePairs:12});
 }
 return {states,groups,graphs,audit:{id,family,split:"train",source,target,connectedComponentReduction:"A homomorphism sends the connected source into one connected target component; each component is complete, hence proper colorings with 3 or 4 colors. Checked source/target connectivity by BFS.",
   brute3:b3,brute4:b4,search3:s3,search4:s4,independentCountsAgree:true,
   maximalSourceCliques:cliques,allRootChildren:states.length,groups:groups.length,
   positive:states.filter(x=>x.label).length,negative:states.filter(x=>!x.label).length,
   mixedAfterDerivedGAC:groups.length,positiveNegativePairs:groups.length*12,
   labels:"Exact finite colorability oracle, never from failed Lean search. Semantic graph representation; structural Lean module separate."}};
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
 const dir=resolve(process.argv[2]??"/tmp/mycielski-frontier");await mkdir(dir,{recursive:true});
 const r=generate(),write=(n,x)=>writeFile(resolve(dir,n),x.map(v=>JSON.stringify(v)).join("\n")+"\n");
 await Promise.all([write("mycielski-states.jsonl",r.states),write("mycielski-groups.jsonl",r.groups),write("mycielski-graphs.jsonl",r.graphs),writeFile(resolve(dir,"mycielski-audit.json"),JSON.stringify(r.audit,null,2)+"\n")]);
 console.log(JSON.stringify({searched3:r.audit.brute3.searched,solution3:r.audit.brute3.count,searched4:r.audit.brute4.searched,solution4:r.audit.brute4.count,
   firstColoring:r.audit.brute4.first,groups:r.groups.length,children:r.states.length,positive:r.audit.positive,negative:r.audit.negative,mixedAfterDerivedGAC:r.audit.mixedAfterDerivedGAC,pairs:r.audit.positiveNegativePairs},null,2));
}

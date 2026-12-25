import { createHash } from "node:crypto";
import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";
import { cases as dfa } from "./dfa_cases.mjs";
import { cases as graph } from "./graph_hom_cases.mjs";

// These are concrete finite structure maps. No group, rack, brace, Burnside,
// marker, action or torsor data are read. Finite exact labels are not inferred
// from Lean's success or failure to search.
const values=n=>Array.from({length:n},(_,i)=>i);
const assignments=ds=>ds.reduce((rows,d)=>rows.flatMap(row=>d.map(x=>[...row,x])),[[]]);
const digest=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const key=x=>x.join(",");
const extendsState=(full,part)=>part.every((x,i)=>x===-1||x===full[i]);
const completeEdges=(n,start=0)=>values(n).flatMap(i=>values(n-i-1).map(j=>[start+i,start+i+j+1]));
const edge=(g,u,v)=>g.edges.some(([a,b])=>(a===u&&b===v)||(a===v&&b===u));
const relation=(ds,scope,law,predicate)=>{
  const vars=[...new Set(scope)].sort((a,b)=>a-b);
  const tuples=assignments(vars.map(i=>ds[i])).filter(t=>{
    const f=Object.fromEntries(vars.map((v,i)=>[v,t[i]]));return predicate(f);
  });
  return {scope:vars,law,tuples};
};

function dfaProblem(c) {
  const s=c.source,t=c.target,na=t.step[0].length,ns=s.step.length;
  const stateDomains=values(ns).map(i=>{
    const all=values(t.step.length);
    return c.restrictUnary?all.filter(j=>(i===s.start)===(j===t.start)&&s.accept.includes(i)===t.accept.includes(j)):all;
  });
  const domains=[...values(na).map(()=>values(s.step[0].length)),...stateDomains];
  const p=i=>na+i, cs=[];
  cs.push(relation(domains,[p(s.start)],"start",m=>m[p(s.start)]===t.start));
  for(let u=0;u<ns;u++) {
    cs.push(relation(domains,[p(u)],"accept",m=>s.accept.includes(u)===t.accept.includes(m[p(u)])));
    for(let v=u+1;v<ns;v++)cs.push(relation(domains,[p(u),p(v)],"bijection-injective",m=>m[p(u)]!==m[p(v)]));
    for(let a=0;a<na;a++){
      const possibleDestinations=[...new Set(s.step[u])];
      cs.push(relation(domains,[a,p(u),...possibleDestinations.map(p)],"transition",
        m=>t.step[m[p(u)]][a]===m[p(s.step[u][m[a]])]));
    }
  }
  // Independent direct definition using full arrays, not generated constraint tables.
  function direct(full){
    const amap=full.slice(0,na),state=full.slice(na);
    if(new Set(state).size!==ns||state[s.start]!==t.start)return false;
    for(let x=0;x<ns;x++){
      if(s.accept.includes(x)!==t.accept.includes(state[x]))return false;
      for(let a=0;a<na;a++)if(t.step[state[x]][a]!==state[s.step[x][amap[a]]])return false;
    }
    return true;
  }
  return {id:c.id,family:"finite-dfa-interpretation",split:"train",kind:"dfa",s,t,domains,cs,direct,na,
    sourceTheorems:["DFA.accepts_comap","DFA.accepts_reindex"],restrictUnary:Boolean(c.restrictUnary)};
}

function graphProblem(c) {
  const s=c.source,t=c.target,domains=values(s.n).map(()=>values(t.n));
  const cs=s.edges.map(([u,v])=>relation(domains,[u,v],"edge-preservation",m=>edge(t,m[u],m[v])));
  // Independent full-matrix test rather than reusing the relation construction.
  const adjacencyMatrix=(g)=>values(g.n).map(u=>values(g.n).map(v=>Number(edge(g,u,v))));
  const sm=adjacencyMatrix(s),tm=adjacencyMatrix(t);
  const direct=f=>sm.every((row,u)=>row.every((vflag,v)=>vflag===0||tm[f[u]][f[v]]===1));
  return {id:c.id,family:"finite-simple-graph-homomorphism",split:"train",kind:"graph",s,t,domains,cs,direct,
    sourceTheorems:["SimpleGraph.Reachable.map"]};
}
function localSupport(c,part) {
  return c.tuples.some(t=>c.scope.every((v,i)=>part[v]===-1||part[v]===t[i]));
}
function gac(cs,base,part) {
  const d=base.map((dom,i)=>part[i]<0?[...dom]:[part[i]]);
  let changed=true;
  while(changed) {
    changed=false;
    for(const c of cs) {
      const support=c.tuples.filter(t=>c.scope.every((v,i)=>d[v].includes(t[i])));
      if(!support.length)return {survives:false,domains:d};
      for(let j=0;j<c.scope.length;j++){
        const v=c.scope[j],keep=d[v].filter(val=>support.some(t=>t[j]===val));
        if(!keep.length)return {survives:false,domains:d};
        if(keep.length!==d[v].length){changed=true;d[v]=keep;}
      }
    }
  }
  return {survives:true,domains:d};
}

function perms(xs){if(!xs.length)return [[]];return xs.flatMap((v,i)=>perms(xs.filter((_,j)=>i!==j)).map(t=>[v,...t]));}
function auditProblem(p) {
 const all=assignments(p.domains);
 const directSolutions=all.filter(p.direct);
 const tableSolutions=all.filter(x=>p.cs.every(c=>localSupport(c,x)));
 assert.deepEqual(directSolutions,tableSolutions,"direct/full CSP mismatch: "+p.id);
 if(p.restrictUnary) {
   const unrestricted=assignments(values(p.na).map(()=>values(p.s.step[0].length))).flatMap(a=>perms(values(p.s.step.length)).map(st=>[...a,...st])).filter(p.direct);
   assert.deepEqual(new Set(unrestricted.map(key)),new Set(directSolutions.map(key)),"unary restrictions changed exact solutions");
 }
 const partialDomains=p.domains.map(d=>d.length===1?d:[-1,...d]);
 // Independently enumerate completions for every partial assignment by matching
 // direct and separately table-derived solution lists. No sampled negatives.
 const states=[],lookup=new Map(),stats={fullAssignments:all.length,fullSolutions:directSolutions.length,partialStates:0,
   positive:0,negative:0,localSurvivors:0,localHardNegatives:0,gacSurvivors:0,gacHardNegatives:0};
 for(const a of assignments(partialDomains)) {
   const n=directSolutions.filter(x=>extendsState(x,a)).length;
   const independent=tableSolutions.filter(x=>extendsState(x,a)).length;
   assert.equal(n,independent);
   const id="REALSTATE-"+digest([p.id,a]);
   const survivesLocal=p.cs.every(c=>localSupport(c,a));
   const strong=gac(p.cs,p.domains,a);
   assert.ok(n===0||survivesLocal&&strong.survives,"unsound pruning "+p.id+key(a));
   assert.ok(!strong.survives||survivesLocal);
   for(const full of directSolutions)if(extendsState(full,a))
     assert.ok(full.every((v,i)=>strong.domains[i].includes(v)),"GAC pruned genuine solution");
   const st={id,presentation:p.id,family:p.family,split:p.split,assignments:a.map((x,i)=>[i,x]).filter(([_,x])=>x>=0),
     label:Number(n>0),completionCount:n,survivesLocalFilter:survivesLocal,survivesGAC:strong.survives,
     propagatedDomains:strong.survives?strong.domains:null};
   states.push(st);lookup.set(key(a),st);
   stats.partialStates++;stats.positive+=st.label;stats.negative+=1-st.label;
   stats.localSurvivors+=Number(survivesLocal);stats.localHardNegatives+=Number(survivesLocal&&!st.label);
   stats.gacSurvivors+=Number(strong.survives);stats.gacHardNegatives+=Number(strong.survives&&!st.label);
 }
 const groups=[],mixed=new Set(),strongMixed=new Set();
 const gs={groups:0,mixedLocal:0,mixedGAC:0,localPairCount:0,gacPairCount:0};
 for(const a of assignments(partialDomains)) {
   const parent=lookup.get(key(a));
   for(let v=0;v<a.length;v++) {
     if(a[v]>=0)continue;
     const children=p.domains[v].map(val=>{
       const b=[...a];b[v]=val;
       const s=lookup.get(key(b));
       return {id:s.id,candidate:val,label:s.label,completionCount:s.completionCount,
         survivesLocalFilter:s.survivesLocalFilter,survivesGAC:s.survivesGAC};
     });
     assert.equal(children.reduce((sum,c)=>sum+c.completionCount,0),parent.completionCount,"children must partition parent completions");
     const pairCount=k=>{
       const pos=children.filter(x=>x[k]&&x.label===1).length;
       const neg=children.filter(x=>x[k]&&x.label===0).length;
       return pos*neg;
     };
     const lp=pairCount("survivesLocalFilter"),gp=pairCount("survivesGAC");
     const id="REALFRONTIER-"+digest([p.id,a,v]);gs.groups++;
     if(lp){gs.mixedLocal++;gs.localPairCount+=lp;children.filter(x=>x.survivesLocalFilter).forEach(x=>mixed.add(x.id));}
     if(gp){gs.mixedGAC++;gs.gacPairCount+=gp;children.filter(x=>x.survivesGAC).forEach(x=>strongMixed.add(x.id));}
     if(lp||gp)groups.push({id,presentation:p.id,family:p.family,split:p.split,parentAssignments:parent.assignments,
       parentId:parent.id,parentLabel:parent.label,nextVariable:v,domainSize:p.domains[v].length,
       children,completeObserved:true,completeSurvivorObserved:true,positiveNegativePairs:lp,gacPositiveNegativePairs:gp});
   }
 }
 const groupIds=new Map();
 for(const g of groups)for(const child of g.children)if(child.survivesLocalFilter) {
   if(!groupIds.has(child.id))groupIds.set(child.id,[]);groupIds.get(child.id).push(g.id);
 }
 return {states,groups,stats,groupStats:{...gs,uniqueMixedLocalChildren:mixed.size,uniqueMixedGACChildren:strongMixed.size},mixed,strongMixed,groupIds,
   solutions:directSolutions};
}

// Same 32-node/16-edge ABI. This representation is semantic finite-table
// structure derived from the exact endpoints, NOT an elaborated Lean Expr DAG.
// It never stores integer state IDs as node features; state/letter co-reference
// is carried by edges, and map orientation is explicit for contravariant alphabet maps.
function semanticGraph(p,st){
 const nodes=[],edges=[];
 function node(tag,role,arity=0,extra={}){const a=Array(32).fill(0);a[tag]=1;a[16+role]=1;a[20+Math.min(4,arity)]=1;for(const [k,v] of Object.entries(extra))a[Number(k)]=v;nodes.push(a);return nodes.length-1;}
 const e=(a,b,k)=>edges.push([a,b,k]);
 function data(g,role) {
   const theory=node(0,role),sort=node(1,role);e(theory,sort,0);
   const elements=values(p.kind==="dfa"?g.step.length:g.n).map(()=>{
     const x=node(2,role,0);e(theory,x,1);e(x,sort,13);return x;
   });
   if(p.kind==="graph"){
     for(const [u,v] of g.edges)for(const [a,b] of [[u,v],[v,u]]){
       const ax=node(3,role,2,{8:1});e(theory,ax,2);e(ax,elements[a],3);e(ax,elements[b],4);
     }
     return {elements};
   }
   const alphabetSort=node(1,role,0,{19:1});e(theory,alphabetSort,0);
   const letters=values(g.step[0].length).map(()=>{
     const x=node(2,role,0,{19:1});e(theory,x,1);e(x,alphabetSort,13);return x;
   });
   const op=node(2,role,2,{8:1});e(theory,op,1);
   const startFact=node(3,role,1,{9:1});e(theory,startFact,2);e(startFact,elements[g.start],3);
   for(let i=0;i<g.step.length;i++){
     const acceptFact=node(3,role,1,{10:1});e(theory,acceptFact,2);e(acceptFact,elements[i],3);
     const boolean=node(1,role,0,{[g.accept.includes(i)?30:29]:1});e(acceptFact,boolean,4);
     for(let j=0;j<g.step[i].length;j++){
       const ax=node(3,role,2,{8:1}),app=node(4,role,2);
       e(theory,ax,2);e(ax,app,3);e(app,op,5);e(app,elements[i],6);e(app,letters[j],7);e(ax,elements[g.step[i][j]],4);
     }
   }
   return {elements,letters};
 }
 const s=data(p.s,0),t=data(p.t,1);
 for(const [v,x] of st.assignments){
   const contra=p.kind==="dfa"&&v<p.na;
   const source=contra?t.letters[v]:s.elements[p.kind==="dfa"?v-p.na:v];
   const target=contra?s.letters[x]:t.elements[x];
   const map=node(6,2,2,{19:Number(contra)}),cand=node(7,2,1);
   e(map,source,11);e(map,cand,12);e(cand,target,14);
 }
 return {id:st.id,family:p.family,split:p.split,nodes,edges,label:st.label};
}
export function generate(){
 const problems=[...dfa().map(dfaProblem),...graph().map(graphProblem)];
 // A finite automaton with an observable two-state language and a separate
 // four-state transition component. A mismatched cycle structure can make
 // the full typed state-map obligations inconsistent despite local support.
 const hardSource={step:[[0,0,1],[1,1,1],[3,3,2],[4,2,2],[5,5,4],[2,4,4]],start:0,accept:[1]};
 const hiddenAlphabet=[0,2],hiddenState=[0,1,3,2,5,4],inv=hiddenState.map((_,i)=>hiddenState.indexOf(i));
 const hardTarget={step:inv.map(x=>hiddenAlphabet.map(a=>hiddenState[hardSource.step[x][a]])),start:0,accept:[1]};
 problems.push(dfaProblem({id:"dfa-two-component-cycle-reset",source:hardSource,target:hardTarget,restrictUnary:true}));
 // Additional hard case: finite graph homomorphism, independently specified.
 // K4 maps to K4 component, but mapping a vertex into K3 leaves an AC-consistent
 // impossible 2-colouring of the remaining triangle.
 problems.push(graphProblem({id:"graph-k4-to-disjoint-k4-k3",source:{n:4,edges:completeEdges(4)},
   target:{n:7,edges:[...completeEdges(4),...completeEdges(3,4)]}}));
 assert.ok(problems.every(p=>p.split==="train"&&["finite-dfa-interpretation","finite-simple-graph-homomorphism"].includes(p.family)));
 return problems.map(p=>({p,...auditProblem(p)}));
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url){
 const dir=resolve(process.argv[2]??"/tmp/real-frontiers");await mkdir(dir,{recursive:true});
 const results=generate();
 const stateRows=[],groupRows=[],graphs=[],gacGraphs=[],audit=[];
 for(const a of results){
   stateRows.push(...a.states);groupRows.push(...a.groups);
   for(const st of a.states){
     if(a.mixed.has(st.id))graphs.push(semanticGraph(a.p,st));
     if(a.strongMixed.has(st.id))gacGraphs.push(semanticGraph(a.p,st));
   }
   audit.push({id:a.p.id,family:a.p.family,split:a.p.split,sourceTheorems:a.p.sourceTheorems,
     constraintSizes:a.p.cs.map(c=>({law:c.law,scope:c.scope,allowed:c.tuples.length})),
     stats:a.stats,groups:a.groupStats,solutionsSha256:digest(a.solutions),
     independentFullEnumerationMatches:true});
 }
 function unique(xs){assert.equal(new Set(xs.map(x=>x.id)).size,xs.length);}
 unique(stateRows);unique(groupRows);unique(graphs);unique(gacGraphs);
 const write=(f,xs)=>writeFile(resolve(dir,f),xs.map(x=>JSON.stringify(x)).join("\n")+"\n");
 await Promise.all([write("real-partial-states.jsonl",stateRows),write("real-sibling-frontiers.jsonl",groupRows),
   write("real-mixed-local-graphs.jsonl",graphs),write("real-mixed-gac-graphs.jsonl",gacGraphs),
   writeFile(resolve(dir,"real-frontier-audit.json"),JSON.stringify({scope:"Finite explicit structure map CSP. Exact Boolean existence in declared finite grammar, independently audited. No labels from Lean proof search. Graph representation semantic finite tables, not Lean Expr DAG.",presentations:audit,
     stats:{allStates:stateRows.length,mixedGroups:groupRows.length,localUniqueGraphs:graphs.length,gacUniqueGraphs:gacGraphs.length}},null,2)+"\n")]);
 console.log(JSON.stringify(audit.map(x=>({id:x.id,...x.stats,...x.groups})),null,2));
 console.log("mixed unique local",graphs.length,"strong GAC",gacGraphs.length,"groups",groupRows.length);
}

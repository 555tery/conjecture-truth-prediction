import { generate } from "./real_frontiers.mjs";
const range=n=>Array.from({length:n},(_,i)=>i);
const assignments=ds=>ds.reduce((rows,d)=>rows.flatMap(r=>d.map(x=>[...r,x])),[[]]);
function constraint(dom,scope,test) {
  return {scope,tuples:assignments(scope.map(i=>dom[i])).filter(t=>test(Object.fromEntries(scope.map((v,i)=>[v,t[i]]))))};
}
const adj=(g,u,v)=>g.edges.some(([a,b])=>(a===u&&b===v)||(a===v&&b===u));
function derive(p) {
 const out=[];
 if(p.kind==="dfa"){
   // A bijective step-preserving interpretation preserves the property
   // of a state being fixed by two applications of a selected letter.
   for(let a=0;a<p.na;a++)for(let x=0;x<p.s.step.length;x++){
     const v=p.na+x;
     out.push(constraint(p.domains,[a,v],m=>{
       const y=m[v],l=m[a];
       return (p.s.step[p.s.step[x][l]][l]===x)===(p.t.step[p.t.step[y][a]][a]===y);
     }));
   }
 }else{
   // Every source clique must map injectively into a target clique.
   // Keep maximal source cliques of size >=3 as redundant extensional constraints.
   const n=p.s.n,cliques=[];
   for(let mask=1;mask<(1<<n);mask++){
     const vs=range(n).filter(i=>mask&(1<<i));
     if(vs.length<3||!vs.every((u,i)=>vs.slice(i+1).every(v=>adj(p.s,u,v))))continue;
     if(range(n).some(x=>!vs.includes(x)&&vs.every(v=>adj(p.s,x,v))))continue;
     cliques.push(vs);
   }
   for(const vs of cliques)out.push(constraint(p.domains,vs,m=>vs.every((u,i)=>vs.slice(i+1).every(v=>adj(p.t,m[u],m[v])))));
 }
 return out;
}
function filter(dom,cs,part) {
 const d=dom.map((x,i)=>part.has(i)?[part.get(i)]:[...x]);
 let changed=true;
 while(changed){
  changed=false;
  for(const c of cs){
   const supported=c.tuples.filter(t=>c.scope.every((v,i)=>d[v].includes(t[i])));
   if(!supported.length)return false;
   for(let i=0;i<c.scope.length;i++){
    const v=c.scope[i],d2=d[v].filter(x=>supported.some(t=>t[i]===x));
    if(!d2.length)return false;
    changed ||= d2.length!==d[v].length;d[v]=d2;
   }
  }
 }
 return true;
}
let report=[];
for(const a of generate()){
 const p=a.p,extra=derive(p),all=[...p.cs,...extra];
 // Confirm every exact full solution satisfies every new constraint.
 for(const s of a.solutions)for(const c of extra)
   if(!c.tuples.some(t=>c.scope.every((v,i)=>s[v]===t[i])))throw Error("unsound derived constraint");
 let previousHard=0,remainingHard=0,mixedStrong=0;
 const kept=new Map;
 for(const st of a.states.filter(x=>x.survivesGAC)){
   const ok=filter(p.domains,all,new Map(st.assignments));kept.set(st.id,ok);
   if(st.label&&!ok)throw Error("unsound derived filter");
   if(!st.label){previousHard++;remainingHard+=Number(ok);}
 }
 for(const g of a.groups){
   const xs=g.children.filter(c=>c.survivesGAC&&kept.get(c.id));
   if(xs.some(c=>c.label)&&xs.some(c=>!c.label))mixedStrong++;
 }
 report.push({id:p.id,derivedConstraints:extra.length,previousHard,remainingHard,mixedAfterDerivedGAC:mixedStrong});
}
console.log(JSON.stringify({scope:"Label-independent two-step fixedpoint preservation and maximal-clique support. All exact solutions satisfy every redundant constraint.",presentations:report},null,2));

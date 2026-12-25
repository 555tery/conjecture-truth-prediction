import assert from "node:assert/strict";
import {v,app,solve} from "./solver.mjs";
import {cases} from "./learning_cases.mjs";
import {makeFeatures} from "./features.mjs";
import {train,predict} from "./mlp.mjs";

const red=w=>{const s=[];for(const x of w){if(s.at(-1)===-x)s.pop();else s.push(x)}return s};
const inv=w=>[...w].reverse().map(x=>-x);
const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const order=(a,b)=>a.length-b.length||a.join(",").localeCompare(b.join(","));
function words(m,n){const out=[];function visit(w){out.push(w);if(w.length===n)return;for(let i=1;i<=m;i++)for(const x of [i,-i])if(w.at(-1)!==-x)visit([...w,x]);}visit([]);return out.sort(order)}
function sub(w,vs){return red(w.flatMap(x=>x>0?vs[x-1]:inv(vs[-x-1])))}
const x=[1],y=[2],z=[3];
function action(w){return eq(sub(w,[[],z]),z)&&eq(sub(w,[[1,2],z]),sub(w,[x,sub(w,[y,z])]))}
function regular(w){return eq(w,[1,2])||eq(w,[2,-1])}
function tupleChoices(ds){if(!ds.length)return [[]];return ds[0].flatMap(a=>tupleChoices(ds.slice(1)).map(t=>[a,...t]))}
function markerWitness(p,carrier){
  const seedOptions=[-1,...carrier.map((c,i)=>c==="G"?i:-1).filter(i=>i>=0)];
  return seedOptions.map(i=>{const val=sub(p,carrier.map((c,j)=>c==="X"||j===i?[1]:[]));return {activeGroup:i,sign:eq(val,[1])?1:eq(val,[-1])?-1:0}}).filter(x=>x.sign!==0)
}
function validate(c){
  const carrier=[...c.carrier],coord=carrier.map((_,i)=>[i+2]);
  const image=c.a.map((w,i)=>w===null?coord[i]:sub(w,[[1],coord[i]]));
  if(!eq(sub(c.p,image),red([1,...sub(c.p,coord),-1])))return {equivariant:false};
  if(!c.a.some(w=>w!==null&&regular(w)))return {equivariant:true,regularCertified:false};
  const witnesses=markerWitness(c.p,carrier);
  const markerGeneratesG=witnesses.length>0;
  const markedSeedGeneration=markerGeneratesG&&carrier.filter(x=>x==="X").length===1&&carrier.filter(x=>x==="G").length===1&&witnesses.some(w=>w.activeGroup===-1);
  return {equivariant:true,regularCertified:true,markerGeneratesG,markedSeedGeneration,witnesses}
}
function graphTheory(carrier){
  const signature=[{name:"mul",arity:2},{name:"inv",arity:1},{name:"one",arity:0},{name:"p",arity:carrier.length}],axioms=[];
  const law=(name,variables,left,right)=>({name,variables,left,right});
  const m=(a,b)=>app("mul",a,b),iv=a=>app("inv",a),e=app("one");
  const coord=[...carrier].map((_,i)=>v(i+1));
  const image=coord.map((z,i)=>{
    if(carrier[i]!=="G")return z;
    const name="a"+i;signature.push({name,arity:2});
    const a=(x,y)=>app(name,x,y);
    axioms.push(law("unit",1,a(e,v(0)),v(0)),law("action",3,a(m(v(0),v(1)),v(2)),a(v(0),a(v(1),v(2)))));
    return a(v(0),z)
  });
  const p=(args)=>app("p",...args);
  axioms.push(law("equivariance",carrier.length+1,p(image),m(m(v(0),p(coord)),iv(v(0)))));
  return {signature,axioms};
}
function mapping(c){
  const out={mul:[1,2],inv:[-1],one:[],p:c.p};
  c.a.forEach((w,i)=>{if(w!==null)out["a"+i]=w});
  return out;
}
const exponent=(w,i)=>w.reduce((n,x)=>n+(Math.abs(x)===i?Math.sign(x):0),0);
function necessaryBalance(c){return c.a.reduce((n,a,i)=>n+(a?exponent(c.p,i+1)*exponent(a,1):0),0)===0}
const size=c=>c.carrier.length+c.p.length+c.a.reduce((s,a)=>s+(a?.length??0),0);
const key=c=>JSON.stringify([c.carrier,c.a,c.p]);
const short=(a,b)=>size(a)-size(b)||key(a).localeCompare(key(b));
const prepStart=performance.now();
const carriers=["G","X","GG","GX","XG","XX"];
const actions=words(2,3).filter(action),pool=[];
for(const carrier of carriers)for(const a of tupleChoices([...carrier].map(c=>c==="X"?[null]:actions)))for(const p of words(carrier.length,3))pool.push({carrier,a,p});
const prepMs=performance.now()-prepStart;
assert.equal(pool.length,1360);
const evaluated=pool.map(c=>({...c,certificate:validate(c)}));
for(const c of evaluated)if(c.certificate.equivariant)assert.ok(necessaryBalance(c));
const expected=evaluated.filter(c=>c.certificate.markerGeneratesG);
assert.equal(expected.length,32);
const seedGenerated=expected.filter(c=>c.certificate.markedSeedGeneration);
assert.equal(seedGenerated.length,8);
const rows=[];
for(const c of cases().filter(c=>c.split==="train")){
  assert.ok(!/rack|quandle|brace|ybe|burnside|torsor/i.test(c.family));
  const f=makeFeatures(c.theory,c.options);
  for(const s of solve(c.theory,c.options).states)if(Object.keys(s.mapping).length)rows.push({features:f(s.mapping),label:Number(s.exists)});
}
const methods=["raw","short","balance","neural","balance-neural"];
const median=a=>[...a].sort((x,y)=>x-y)[Math.floor(a.length/2)];
const reports=[];
for(const seed of [17,71,271]){
  const model=train(rows,{seed,epochs:16,hidden:24});
  function measure(method){
    const start=performance.now();
    let p=[...pool];
    if(method==="short")p.sort(short);
    if(method==="balance"||method==="balance-neural")p=p.filter(necessaryBalance);
    if(method==="balance")p.sort(short);
    if(method.includes("neural")){
      const features=new Map(carriers.map(c=>[c,makeFeatures(graphTheory(c),{maxLength:3})]));
      p=p.map(c=>({c,score:predict(model,features.get(c.carrier)(mapping(c)))})).sort((a,b)=>b.score-a.score||short(a.c,b.c)).map(x=>x.c);
    }
    const rankMs=performance.now()-start;
    let first=null,firstSeed=null,visited=0,count=0;
    for(const c of p){
      visited++;const r=validate(c);
      if(!r.markerGeneratesG)continue;
      count++;
      if(!first)first={visited,ms:performance.now()-start};
      if(r.markedSeedGeneration&&!firstSeed)firstSeed={visited,ms:performance.now()-start};
      if(count>=10&&firstSeed)break;
    }
    assert.ok(first&&firstSeed&&count>=10);
    const totalMs=performance.now()-start;
    assert.deepEqual(p.filter(c=>validate(c).markerGeneratesG).map(key).sort(),expected.map(key).sort());
    return {method,rankMs,first,firstSeed,visited,count,totalMs,pool:p.length};
  }
  const samples=Object.fromEntries(methods.map(m=>[m,[]]));
  for(let i=0;i<5;i++)for(const m of [...methods.slice(i%methods.length),...methods.slice(0,i%methods.length)]){
    const r=measure(m);if(i>0)samples[m].push(r);
  }
  reports.push({seed,methods:methods.map(m=>{const a=samples[m];return {...a[0],rankMs:median(a.map(r=>r.rankMs)),first:{...a[0].first,ms:median(a.map(r=>r.first.ms))},firstSeed:{...a[0].firstSeed,ms:median(a.map(r=>r.firstSeed.ms))},totalMs:median(a.map(r=>r.totalMs))}})});
}
console.log(JSON.stringify({node:process.version,bound:3,prepMs,actions,trainingStates:rows.length,counts:carriers.map(carrier=>{const a=evaluated.filter(c=>c.carrier===carrier);return {carrier,attempts:a.length,equivariant:a.filter(c=>c.certificate.equivariant).length,regularCertified:a.filter(c=>c.certificate.regularCertified).length,markerGeneratesG:a.filter(c=>c.certificate.markerGeneratesG).length,markedSeedGeneration:a.filter(c=>c.certificate.markedSeedGeneration).length}}),reports,matches:expected},null,2));

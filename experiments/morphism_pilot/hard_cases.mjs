import assert from 'node:assert/strict';
import { v, app, solve } from './solver.mjs';
import { cases } from './learning_cases.mjs';
import { makeFeatures } from './features.mjs';
import { train, predict } from './mlp.mjs';

const red=w=>{let s=[];for(const x of w){if(s.at(-1)===-x)s.pop();else s.push(x)}return s};
const inv=w=>[...w].reverse().map(x=>-x),eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
function allWords(n){const a=[];function r(w){if(w.length)a.push(w);if(w.length===n)return;for(const x of [1,-1,2,-2])if(w.at(-1)!==-x)r([...w,x]);}r([]);return a}
function sub(w,a,b){return red(w.flatMap(x=>x===1?a:x===-1?inv(a):x===2?b:inv(b)))}
function ybe(f,g){const x=[1],y=[2],z=[3];const a=sub(f,x,y),b=sub(g,x,y),c=sub(f,b,z),d=sub(g,b,z),e=sub(f,y,z),h=sub(g,y,z),i=sub(f,x,e),j=sub(g,x,e);return eq(sub(f,a,c),i)&&eq(sub(g,a,c),sub(f,j,h))&&eq(d,sub(g,j,h))}
const prof=w=>[w.filter(x=>x===1).length-w.filter(x=>x===-1).length,w.filter(x=>x===2).length-w.filter(x=>x===-2).length];
function necessary([a,b],[c,d]){return Math.abs(a*d-b*c)===1&&a*a+a*b*c===a&&a*b*d===0&&a*c*d===0&&a*d*(d-a)===0&&d*d+b*c*d===d}
function inversePair(f,g,ww){const x=[1],y=[2];const h=ww.find(w=>eq(sub(w,f,g),x));const k=ww.find(w=>eq(sub(w,f,g),y));if(!h||!k)return null;return eq(sub(f,h,k),x)&&eq(sub(g,h,k),y)?[h,k]:null}
function pool(n){const ww=allWords(n),groups=new Map();for(const w of ww){const p=prof(w),key=p.join();if(!groups.has(key))groups.set(key,{p,ws:[]});groups.get(key).ws.push(w)}const pairs=[];for(const x of groups.values())for(const y of groups.values())if(necessary(x.p,y.p))for(const f of x.ws)for(const g of y.ws)if(f.length>1||g.length>1)pairs.push({f,g});return {ww,pairs}}
const x=v(0),y=v(1),z=v(2);
const F=(a,b)=>app('f',a,b),G=(a,b)=>app('g',a,b);
const T={signature:[{name:'f',arity:2},{name:'g',arity:2}],axioms:[
{name:'braid1',variables:3,left:F(F(x,y),F(G(x,y),z)),right:F(x,F(y,z))},
{name:'braid2',variables:3,left:G(F(x,y),F(G(x,y),z)),right:F(G(x,F(y,z)),G(y,z))},
{name:'braid3',variables:3,left:G(G(x,y),z),right:G(G(x,F(y,z)),G(y,z))}
]};
function exact(p,ww){return ybe(p.f,p.g)&&!!inversePair(p.f,p.g,ww)}
const key=p=>JSON.stringify([p.f,p.g]);
const short=(a,b)=>a.f.length+a.g.length-b.f.length-b.g.length||key(a).localeCompare(key(b));
const med=values=>[...values].sort((a,b)=>a-b)[Math.floor(values.length/2)];
const matrices=(a,b,c,d)=>[[[a,b,0],[c,d,0],[0,0,1]],[[1,0,0],[0,a,b],[0,c,d]]];
function mul(a,b){return a.map(r=>b[0].map((_,i)=>r.reduce((s,x,j)=>s+x*b[j][i],0)))}
for(let a=-4;a<=4;a++)for(let b=-4;b<=4;b++)for(let c=-4;c<=4;c++)for(let d=-4;d<=4;d++){
  const [p,q]=matrices(a,b,c,d);
  assert.equal(necessary([a,b],[c,d]),Math.abs(a*d-b*c)===1&&JSON.stringify(mul(mul(p,q),p))===JSON.stringify(mul(mul(q,p),q)));
}
const methods=['raw','short','neural'];
function run(n,model,k=10){
  const t0=performance.now(),{ww,pairs}=pool(n),prepMs=performance.now()-t0;
  const oracleStart=performance.now(),truth=new Set(pairs.filter(p=>exact(p,ww)).map(key)),oracleMs=performance.now()-oracleStart;
  assert.equal(new Set(pairs.map(key)).size,pairs.length);
  const features=makeFeatures(T,{maxLength:n});
  function measure(method){
    const start=performance.now();
    let ordered;
    if(method==='short') ordered=[...pairs].sort(short);
    else if(method==='raw') ordered=[...pairs];
    else ordered=pairs.map(p=>[p,predict(model,features(p))]).sort((a,b)=>b[1]-a[1]||short(a[0],b[0])).map(x=>x[0]);
    const rankMs=performance.now()-start;
    let first=null,found=0,visited=0;
    for(const p of ordered){
      visited++;
      if(!exact(p,ww))continue;
      assert.ok(truth.has(key(p)));
      found++;
      if(first===null)first={visited,ms:performance.now()-start};
      if(found===Math.min(k,truth.size))break;
    }
    assert.equal(found,Math.min(k,truth.size));
    return {method,rankMs,first,found,visited,totalMs:performance.now()-start};
  }
  const samples=Object.fromEntries(methods.map(m=>[m,[]]));
  for(let i=0;i<5;i++)for(const m of [...methods.slice(i%3),...methods.slice(0,i%3)]){
    const row=measure(m);
    if(i>0)samples[m].push(row);
  }
  return {n,words:ww.length,rawPairs:ww.length**2,necessaryPairs:pairs.length,positivePairs:truth.size,
    prepMs,oracleMs,methods:methods.map(m=>{const a=samples[m];return {...a[0],rankMs:med(a.map(r=>r.rankMs)),first:{...a[0].first,ms:med(a.map(r=>r.first.ms))},totalMs:med(a.map(r=>r.totalMs))}})};
}
const rows=[];
for(const c of cases().filter(x=>x.split==='train')){const f=makeFeatures(c.theory,c.options);for(const s of solve(c.theory,c.options).states)if(Object.keys(s.mapping).length)rows.push({features:f(s.mapping),label:Number(s.exists)})}
const runs=[];
for(const seed of [17,71,271]){const model=train(rows,{seed,epochs:16,hidden:24});runs.push({seed,bounds:[4,5,6].map(n=>run(n,model))})}
console.log(JSON.stringify({node:process.version,notes:'Related YBE extension, not new held-out family; exact free group braid and two-sided inverse words in bound; no Lean certification; pool prep reported separately and common.',runs},null,2));

import assert from "node:assert/strict";

const inv=w=>w.slice().reverse().map(x=>-x);
const mul=(...ws)=>{let r=[];for(const w of ws)for(const x of w)if(r.at(-1)===-x)r.pop();else r.push(x);return r;};
const X=i=>({i,w:[]});
const rk=(p,q,e)=>({i:q.i,w:mul(p.w,[e*p.i],inv(p.w),q.w)});
const key=p=>[p.i,...p.w].join(",");
const eq=(a,b)=>key(a)===key(b);
const tupleEq=(a,b)=>a.every((x,j)=>eq(x,b[j]));
const subst=(p,ps)=>({i:ps[p.i-1].i,w:mul(...p.w.map(k=>{const a=ps[Math.abs(k)-1];return mul(a.w,[Math.sign(k)*a.i],inv(a.w));}),ps[p.i-1].w)});
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const terms=d=>{let m=new Map([["1",{...X(1),s:"x",n:0}],["2",{...X(2),s:"y",n:0}]]);for(let j=1;j<=d;j++){let p=[...m.values()];for(let a of p)for(let b of p)for(let e of [1,-1]){let z={...rk(a,b,e),s:"("+a.s+(e===1?" ▷ ":" ▷⁻¹ ")+b.s+")",n:a.n+b.n+1};let k=key(z);if(!m.has(k)||m.get(k).n>z.n)m.set(k,z);}}return [...m.values()].sort((a,b)=>a.n-b.n||a.s.localeCompare(b.s));};
function run(d){
  const t0=performance.now(),ts=terms(d),vars=[X(1),X(2)],triple=[...vars,X(3)];
  const at=(f,g,ps,i)=>{const a=ps.slice();[a[i],a[i+1]]=[subst(f,a.slice(i,i+2)),subst(g,a.slice(i,i+2))];return a;};
  const ybe=(f,g)=>tupleEq(at(f,g,at(f,g,at(f,g,triple,0),1),0),at(f,g,at(f,g,at(f,g,triple,1),0),1));
  const bi=(f,g)=>vars.map(v=>ts.find(h=>eq(subst(h,[f,g]),v)));
  const local=(f,g)=>[ts.find(h=>eq(subst(h,[vars[0],f]),vars[1])&&eq(subst(f,[vars[0],h]),vars[1])),ts.find(h=>eq(subst(h,[g,vars[1]]),vars[0])&&eq(subst(g,[h,vars[1]]),vars[0]))];
  let nYbe=0,nInv=0,nND=0,res=[];
  for(const f of ts)for(const g of ts)if(ybe(f,g)){
    nYbe++;let [fi,gi]=bi(f,g);
    if(!fi||!gi||!tupleEq([subst(f,[fi,gi]),subst(g,[fi,gi])],vars))continue;
    nInv++;const [lf,lg]=local(f,g);if(!lf||!lg)continue;nND++;
    const preservesInnerGroup=f.i===2&&g.i===1&&f.w.every(i=>Math.abs(i)===1)&&g.w.every(i=>Math.abs(i)===2)&&gcd(f.w.reduce((s,i)=>s+Math.sign(i),0),g.w.reduce((s,i)=>s+Math.sign(i),0))===1;
    res.push({f:f.s,g:g.s,fi:fi.s,gi:gi.s,lfi:lf.s,lgi:lg.s,n:f.n+g.n,fkey:key(f),gkey:key(g),preservesInnerGroup});
  }
  return {depth:d,uniqueTerms:ts.length,orderedPairs:ts.length**2,nYbe,nInv,nND,timeMs:performance.now()-t0,results:res};
}
function recover(rStats){
  const ts=terms(rStats.depth),byName=new Map(ts.map(t=>[t.s,t])),v1=X(1),v2=X(2),needed=[rk(v1,v2,1),rk(v1,v2,-1)];
  let counts={},results=[];
  for(let q of rStats.results){
    const ops=[q.f,q.g,q.lfi,q.lgi].map(x=>byName.get(x));
    const map=new Map([["1",{...v1,s:"x",n:0}],["2",{...v2,s:"y",n:0}]]);
    for(let depth=1;depth<=2;depth++){
      const prev=[...map.values()];
      for(let a of prev)for(let b of prev)for(let j=0;j<ops.length;j++){
        const z={...subst(ops[j],[a,b]),s:["f","g","fInv","gInv"][j]+"("+a.s+","+b.s+")",n:a.n+b.n+1};
        const h=key(z);if(!map.has(h)||map.get(h).n>z.n)map.set(h,z);
      }
      const p=needed.map(x=>map.get(key(x)));
      if(p.every(x=>x)){counts[depth]=(counts[depth]??0)+1;results.push({f:q.f,g:q.g,depth,ops:p.map(x=>x.s)});break;}
    }
  }
  return {counts,results};
}
const report=[1,2].map(d=>{const r=run(d);return {...r,recoverability:recover(r),innerPreserving:r.results.filter(x=>x.preservesInnerGroup)};});
assert.equal(report[1].nND,105);
assert.equal(report[1].recoverability.results.length,36);
assert.equal(report[1].innerPreserving.length,4);
console.log(JSON.stringify(report,null,2));

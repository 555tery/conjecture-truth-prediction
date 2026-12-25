export function trainLeanRanker(rows) {
  const N=rows.length,D=14,H=8,E=600,lr=.05,l2=.001,seed=6841,scale=1000000;
  if (N!==168 || rows.filter(r=>r.label===1).length!==5 || rows.some(r=>r.features.length!==D || ![0,1].includes(r.label))) throw Error("unexpected frozen train-only input");
  const p=rows.reduce((s,r)=>s+r.label,0),n=N-p;
  const mu=Array.from({length:D},(_,i)=>rows.reduce((s,r)=>s+r.features[i],0)/N);
  const sd=mu.map((m,i)=>Math.sqrt(rows.reduce((s,r)=>s+(r.features[i]-m)**2,0)/N)||1);
  const X=rows.map(r=>r.features.map((v,i)=>(v-mu[i])/sd[i]));
  let state=seed>>>0;
  function rand(){state=(Math.imul(1664525,state)+1013904223)>>>0;return state/4294967296;}
  const W=Array.from({length:H},()=>Array.from({length:D},()=>.2*(rand()-.5)));
  const b=Array(H).fill(0),v=Array.from({length:H},()=>.2*(rand()-.5));
  let c=0;
  function sig(z){return z>=0 ? 1/(1+Math.exp(-z)) : Math.exp(z)/(1+Math.exp(z));}
  for(let epoch=0;epoch<E;epoch++){
    const dW=Array.from({length:H},()=>Array(D).fill(0)),db=Array(H).fill(0),dv=Array(H).fill(0);let dc=0;
    for(let k=0;k<N;k++){
      const x=X[k],y=rows[k].label,w=y?1/(2*p):1/(2*n);
      const z=W.map((a,j)=>a.reduce((s,w,i)=>s+w*x[i],b[j]));
      const h=z.map(a=>Math.max(0,a));
      const gz=w*(sig(h.reduce((s,a,j)=>s+a*v[j],c))-y);
      dc+=gz;
      for(let j=0;j<H;j++){
        dv[j]+=gz*h[j];const g=z[j]>0?gz*v[j]:0;db[j]+=g;
        for(let i=0;i<D;i++)dW[j][i]+=g*x[i];
      }
    }
    for(let j=0;j<H;j++){
      v[j]-=lr*(dv[j]+l2*v[j]);b[j]-=lr*db[j];
      for(let i=0;i<D;i++)W[j][i]-=lr*(dW[j][i]+l2*W[j][i]);
    }
    c-=lr*dc;
  }
  const rawW=W.map(a=>a.map((w,i)=>w/sd[i]));
  const rawB=b.map((v,j)=>v-rawW[j].reduce((s,w,i)=>s+w*mu[i],0));
  const qW=rawW.map(a=>a.map(w=>Math.round(w*scale)));
  const qB=rawB.map(w=>Math.round(w*scale));
  const qV=v.map(w=>Math.round(w*scale));
  const qC=Math.round(c*scale*scale);
  if([...qW.flat(),...qB,...qV,qC].some(x=>!Number.isSafeInteger(x)))throw Error("quantization overflow");
  const model={schema:"lean-proof-candidate-14x8-relu-int-v1",N,D,H,E,lr,l2,seed,scale,positive:p,negative:n,mu,sd,W,b,v,c,qW,qB,qV,qC};
  return model;
}
export function scoreLeanRanker(m,features){
 if(features.length!==m.D)throw Error("incompatible feature length");
 return BigInt(m.qC)+m.qV.reduce((s,w,j)=>{let z=BigInt(m.qB[j]);for(let i=0;i<m.D;i++)z+=BigInt(m.qW[j][i])*BigInt(features[i]);return s+BigInt(w)*(z>0n?z:0n)},0n);
}


import { pathToFileURL } from 'node:url';
import {v,app,words,translate,solve} from './solver.mjs';
import {makeFeatures,makeSymbolicScore} from './features.mjs';
import {predict} from './mlp.mjs';
const refs=t=>'variable' in t?[]:[t.symbol,...t.args.flatMap(refs)];
const vars=t=>'variable' in t?[t.variable]:t.args.flatMap(vars);
const canon=m=>JSON.stringify(Object.entries(m).sort(([a],[b])=>a.localeCompare(b)));
function expandedCases(){
 const [x,y,z,u,vv,w]=Array.from({length:6},(_,i)=>v(i)),F=(a,b)=>app('f',a,b),H=(a,b,c)=>app('h',a,b,c),U=a=>app('u',a);
 const B=[['f',2]],T=[['h',3]],UB=[['u',1],['f',2]],UT=[['u',1],['h',3]];
 const eq=(name,left,right)=>({name,left,right,variables:1+Math.max(...vars(left),...vars(right))});
 const entries=[]; const add=(family,split,id,signature,axioms)=>entries.push({family,split,id,signature,axioms});
 const fl=eq('flex',F(F(x,y),x),F(x,F(y,x))),la=eq('left-alt',F(F(x,x),y),F(x,F(x,y))),ra=eq('right-alt',F(F(y,x),x),F(y,F(x,x)));
 add('flex-alt','train','flex',B,[fl]);add('flex-alt','train','left-alt',B,[la]);add('flex-alt','train','right-alt',B,[ra]);add('flex-alt','train','both-alt',B,[la,ra]);add('flex-alt','train','flex-alt',B,[fl,la,ra]);
 const md=eq('medial',F(F(x,y),F(z,u)),F(F(x,z),F(y,u))),pm=eq('paramedial',F(F(x,y),F(z,u)),F(F(u,y),F(z,x)));
 add('entropic','train','medial',B,[md]);add('entropic','train','paramedial',B,[pm]);add('entropic','train','medial-paramedial',B,[md,pm]);
 const li=eq('left-invertive',F(F(x,y),z),F(F(z,y),x)),ri=eq('right-invertive',F(x,F(y,z)),F(z,F(y,x)));
 add('invertive','train','left-invertive',B,[li]);add('invertive','train','right-invertive',B,[ri]);add('invertive','train','both-invertive',B,[li,ri]);
 const jo=eq('jordan',F(F(F(x,x),y),x),F(F(x,x),F(y,x))),pw=eq('power4',F(F(x,x),F(x,x)),F(F(F(x,x),x),x));
 add('power-jordan','train','jordan',B,[jo]);add('power-jordan','train','power4',B,[pw]);add('power-jordan','train','jordan-power4',B,[jo,pw]);
 const t1=eq('diag1',H(x,x,y),H(y,x,x)),t2=eq('diag2',H(x,y,x),H(x,x,y)),t3=eq('diag3',H(x,y,y),H(x,y,x));
 add('ternary-diagonal','train','diag12',T,[t1,t2]);add('ternary-diagonal','train','diag13',T,[t1,t3]);add('ternary-diagonal','train','diag1',T,[t1]);
 const ex1=eq('nested-ex1',H(H(x,y,z),u,vv),H(H(x,u,z),y,vv)); const ex2=eq('nested-ex2',H(x,H(y,z,u),vv),H(y,H(x,z,u),vv)); const ex3=eq('nested-ex3',H(x,y,H(z,u,vv)),H(x,u,H(z,y,vv)));
 add('ternary-exchange','train','nested-ex1',T,[ex1]);add('ternary-exchange','train','nested-ex2',T,[ex2]);add('ternary-exchange','train','nested-ex13',T,[ex1,ex3]);
 const sq=eq('square-transport',U(F(x,x)),F(U(x),U(x))),sq2=eq('square-balance',F(U(x),x),F(x,U(x))),sq3=eq('square-pre',U(F(U(x),x)),F(U(x),U(x)));
 add('diag-transport','train','square-transport',UB,[sq]);add('diag-transport','train','square-balance',UB,[sq2]);add('diag-transport','train','square-combined',UB,[sq,sq2,sq3]);
 const sd1=eq('left-side',U(F(x,y)),F(U(x),y)),sd2=eq('right-side',U(F(x,y)),F(x,U(y))),sd3=eq('swapped-image',F(U(x),y),F(x,U(y)));
 add('side-transport','train','left-side',UB,[sd1]);add('side-transport','train','right-side',UB,[sd2]);add('side-transport','train','side-balance',UB,[sd3]);
 const cy1=eq('left-cyclic',F(F(x,y),z),F(F(y,z),x)),cy2=eq('right-cyclic',F(x,F(y,z)),F(y,F(z,x)));
 add('binary-cyclic','validation','left-cyclic',B,[cy1]);add('binary-cyclic','validation','right-cyclic',B,[cy2]);add('binary-cyclic','validation','both-cyclic',B,[cy1,cy2]);
 const tr1=eq('ternary-u1',U(H(x,y,z)),H(U(x),y,z)),tr2=eq('ternary-u2',U(H(x,y,z)),H(x,U(y),z)),tr3=eq('ternary-diag-u',U(H(x,x,x)),H(U(x),U(x),U(x)));
 add('ternary-unary','test','ternary-u1',UT,[tr1]);add('ternary-unary','test','ternary-u12',UT,[tr1,tr2]);add('ternary-unary','test','ternary-diag-u',UT,[tr3]);
 const tc1=eq('ternary-cycle',H(H(x,y,z),u,vv),H(H(y,z,x),u,vv)),tc2=eq('ternary-cross',H(H(x,y,z),u,vv),H(H(u,z,x),y,vv)),tc3=eq('ternary-cycle2',H(x,H(y,z,u),vv),H(x,H(u,y,z),vv));
 add('ternary-cyclic','test','ternary-cycle',T,[tc1]);add('ternary-cyclic','test','ternary-cross',T,[tc2]);add('ternary-cyclic','test','ternary-cycle2',T,[tc3]);
 return entries.flatMap(c=>[2,3,4,5,6].map(L=>({family:c.family,split:c.split,id:c.id+':'+L,presentationId:c.id,theory:{signature:c.signature.map(([name,arity])=>({name,arity})),axioms:c.axioms},options:{maxLength:L,abelian:false}})));
}
const mixedGroups=g=>g.filter(x=>x.rows.some(r=>r.label)&&x.rows.some(r=>!r.label));
function expandedGroupData(c,cap=0,brute=false){
 const s=solve(c.theory,c.options),sym=makeSymbolicScore(c.theory,c.options),feat=makeFeatures(c.theory,c.options),groups=new Map(),prefixes=new Set();const truth=new Set();
 if(!s.complete)throw Error('incomplete oracle '+c.id);
 for(const z of s.solutions){truth.add(canon(z));const p=Object.entries(z);for(let mask=0;mask<2**p.length;mask++)prefixes.add(canon(Object.fromEntries(p.filter((_,i)=>mask&(1<<i)))))}
 if(brute){const ds=c.theory.signature.map(a=>[a.name,words(a.arity,c.options.maxLength)]),m={},check=new Set();function rec(i){if(i===ds.length){if(c.theory.axioms.every(q=>translate(q.left,m,false).join()===translate(q.right,m,false).join()))check.add(canon(m));return}const [name,dd]=ds[i];for(const d of dd){m[name]=d;rec(i+1)}}rec(0);if(check.size!==truth.size||[...check].some(k=>!truth.has(k)))throw Error('oracle mismatch '+c.id)}
 for(const z of s.states){const keys=Object.keys(z.mapping);if(z.exists!==prefixes.has(canon(z.mapping)))throw Error('bad label '+c.id);if(!keys.length)continue;const val=sym(z.mapping);if(val<=-1e6){if(z.exists)throw Error('bad filter');continue}const r={mapping:z.mapping,label:Number(z.exists),symbolic:val};const next=keys.pop(),par=Object.fromEntries(keys.map(k=>[k,z.mapping[k]])),key=canon(par)+':'+next;if(!groups.has(key))groups.set(key,[]);groups.get(key).push(r)}
 function hash(s){let h=2166136261;for(let i=0;i<s.length;i++)h=Math.imul(h^s.charCodeAt(i),16777619)>>>0;return h}
 let a=[...groups.values()].map((rows,i)=>({caseId:c.id,id:i,rows}));
 if(cap){a=mixedGroups(a);for(const g of a){const select=l=>g.rows.filter(r=>r.label===l).sort((a,b)=>hash(c.id+'|'+g.id+'|'+canon(a.mapping))-hash(c.id+'|'+g.id+'|'+canon(b.mapping))).slice(0,cap);const p=select(1),n=select(0);g.rows=[...p,...n]}}
 if(!cap)for(const g of a){if(!g.rows.some(r=>r.label)||!g.rows.some(r=>!r.label))g.rows=g.rows.slice(0,1)}
 for(const g of a)g.rows=g.rows.map(r=>({features:feat(r.mapping),label:r.label,symbolic:r.symbolic}));
 return {groups:a,truth,prefixes,count:truth.size,L:c.options.maxLength,id:c.id,theory:c.theory};
}
function rankTrain(groups,{seed=17,epochs=16,hidden=24,loss='pair'}={}){
 const rows=groups.flatMap(g=>g.rows),n=rows.length,d=rows[0].features.length;const mean=new Float64Array(d),m2=new Float64Array(d);
 for(let i=0;i<n;i++)for(let j=0;j<d;j++){const v=rows[i].features[j],delta=v-mean[j];mean[j]+=delta/(i+1);m2[j]+=delta*(v-mean[j])}
 const scale=Array.from(m2,v=>Math.max(Math.sqrt(Math.max(0,v/n)),1e-8));
 const x=Float64Array.from(rows.flatMap(r=>r.features.map((v,j)=>Math.max(-8,Math.min(8,(v-mean[j])/scale[j])))));
 let aseed=seed>>>0;const random=()=>{aseed=(aseed+0x6d2b79f5)>>>0;let t=Math.imul(aseed^(aseed>>>15),aseed|1);t^=t+Math.imul(t^(t>>>7),t|61);return ((t^(t>>>14))>>>0)/4294967296};
 const stride=d+1,output=hidden*stride,size=output+hidden+1,p=new Float64Array(size),grad=new Float64Array(size),aa=new Float64Array(size),bb=new Float64Array(size),act=new Float64Array(n*hidden),z=new Float64Array(n),dz=new Float64Array(n);
 const s1=Math.sqrt(6/(d+hidden)),s2=Math.sqrt(6/(hidden+1));
 for(let k=0;k<hidden;k++){for(let j=0;j<d;j++)p[k*stride+j]=(2*random()-1)*s1;p[k*stride+d]=(2*random()-1)*0.1;p[output+k]=(2*random()-1)*s2}
 let at=0;const gs=groups.map(g=>{const a=g.rows.map((r,j)=>[at+j,r.label]);at+=a.length;return {pos:a.filter(x=>x[1]).map(x=>x[0]),neg:a.filter(x=>!x[1]).map(x=>x[0]),all:a.map(x=>x[0])}});
 let decay1=1,decay2=1;
 for(let epoch=0;epoch<epochs;epoch++){
  grad.fill(0);dz.fill(0);
  for(let i=0;i<n;i++){let q=p[output+hidden];for(let k=0;k<hidden;k++){let h=p[k*stride+d];for(let j=0;j<d;j++)h+=p[k*stride+j]*x[i*d+j];h=Math.max(0,h);act[i*hidden+k]=h;q+=h*p[output+k]}z[i]=q}
  for(const g of gs){
   if(loss==='bce'){
    for(const i of g.pos){const t=z[i],d=t>=0?-Math.exp(-t)/(1+Math.exp(-t)):-1/(1+Math.exp(t));dz[i]+=d/(2*gs.length*g.pos.length)}
    for(const i of g.neg){const t=z[i],d=t>=0?1/(1+Math.exp(-t)):Math.exp(t)/(1+Math.exp(t));dz[i]+=d/(2*gs.length*g.neg.length)}
   }else if(loss==='pair'){
    const weight=1/(gs.length*g.pos.length*g.neg.length);for(const i of g.pos)for(const j of g.neg){const t=z[i]-z[j],gij=t>=0?Math.exp(-t)/(1+Math.exp(-t)):1/(1+Math.exp(t));dz[i]-=weight*gij;dz[j]+=weight*gij}
   }else if(loss==='list'){
    const allMax=Math.max(...g.all.map(i=>z[i])),posMax=Math.max(...g.pos.map(i=>z[i]));
    const allSum=g.all.reduce((s,i)=>s+Math.exp(z[i]-allMax),0),posSum=g.pos.reduce((s,i)=>s+Math.exp(z[i]-posMax),0);
    for(const i of g.all)dz[i]+=Math.exp(z[i]-allMax)/allSum/gs.length;
    for(const i of g.pos)dz[i]-=Math.exp(z[i]-posMax)/posSum/gs.length;
   }else throw Error('loss');
  }
  for(let i=0;i<n;i++){const dd=dz[i];grad[output+hidden]+=dd;for(let k=0;k<hidden;k++){const h=act[i*hidden+k];grad[output+k]+=dd*h;if(!h)continue;const dh=dd*p[output+k],off=k*stride;grad[off+d]+=dh;for(let j=0;j<d;j++)grad[off+j]+=dh*x[i*d+j]}}
  decay1*=0.9;decay2*=0.999;const factor=.015*Math.sqrt(1-decay2)/(1-decay1);
  for(let q=0;q<size;q++){const g=grad[q];aa[q]=.9*aa[q]+.1*g;bb[q]=.999*bb[q]+.001*g*g;p[q]-=factor*aa[q]/(Math.sqrt(bb[q])+1e-8)}
 }
 return {version:1,kind:'mlp',input:d,hidden,mean:Array.from(mean),scale,parameters:Array.from(p),score:loss};
}
function expandedBound(c,method,model,nodeCap=4096){
 const t=performance.now(),ths=c.theory,domains=Object.fromEntries(ths.signature.map(q=>[q.name,words(q.arity,c.L)]));const sym=makeSymbolicScore(ths,{maxLength:c.L});const feat=method.startsWith('model')?makeFeatures(ths,{maxLength:c.L}):null;
 const constraints=ths.axioms.map(a=>({...a,refs:[...new Set([...refs(a.left),...refs(a.right)])]}));
 const map=Object.create(null),names=ths.signature.map(s=>s.name);let nodes=0,checks=0,scoreCalls=0,pruned=0,stop=false,win=null;
 function visit(pending,remaining){
  if(nodes>=nodeCap){stop=true;return false}
  nodes++;const next=[];
  for(const q of pending){if(!q.refs.every(k=>Object.hasOwn(map,k))){next.push(q);continue}checks++;if(translate(q.left,map,false).join()!==translate(q.right,map,false).join())return false}
  if(!remaining.length){win=canon(map);return true;}
  const order=[...remaining].sort((a,b)=>domains[a].length-domains[b].length||next.filter(q=>q.refs.includes(b)).length-next.filter(q=>q.refs.includes(a)).length||a.localeCompare(b));
  const name=order[0];const ds=domains[name].flatMap((w,i)=>{const m={...map,[name]:w},v=sym(m);scoreCalls++;if(v<=-1e6){pruned++;return []}const p=method==='oracle'?Number(c.prefixes.has(canon(m))):method==='short'?0:feat?predict(model,feat(m)):v;return [{w,p,i}]}).sort((a,b)=>b.p-a.p||a.i-b.i).map(q=>q.w);
  for(const w of ds){map[name]=w;if(visit(next,order.slice(1)))return true;delete map[name];if(stop)return false}return false;
 }
 visit(constraints,names);
 return {method,nodes,checks,scoreCalls,pruned,ms:performance.now()-t,status:win?'found':stop?'unknown-budget':'exhausted',win};
}
function rankMetrics(groups,method,model){
 let aucSum=0,nMixed=0,correct=0,pairs=0,mrr=0,top1=0,nPos=0;
 for(const g of groups){
  const q=g.rows.map((r,i)=>({label:r.label,i,score:method==='oracle'?r.label:method==='short'?0:method==='symbolic'?r.symbolic:predict(model,r.features)}));
  const pos=q.filter(x=>x.label),neg=q.filter(x=>!x.label);
  if(pos.length){
    nPos++;const sorted=q.slice().sort((a,b)=>b.score-a.score||a.i-b.i);const rank=1+sorted.findIndex(x=>x.label);mrr+=1/rank;top1+=Number(rank===1);
  }
  if(pos.length&&neg.length){
    nMixed++;let wins=0;
    for(const p of pos)for(const n of neg)wins+=p.score>n.score?1:p.score===n.score?0.5:0;
    const count=pos.length*neg.length;aucSum+=wins/count;correct+=wins;pairs+=count;
  }
 }
 return {mixedGroups:nMixed,pairs,positiveGroups:nPos,macroAUC:nMixed?aucSum/nMixed:null,microAUC:pairs?correct/pairs:null,MRR:nPos?mrr/nPos:null,top1:nPos?top1/nPos:null};
}
function main(){
 const train=[],val=[],test=[],cases=expandedCases();
 for(const c of cases){const g=expandedGroupData(c,c.split==='train'?32:0,c.split==='test');if(c.split==='train')train.push(...g.groups);else if(c.split==='validation')val.push(...g.groups);else test.push(g)}
 const rows=train.flatMap(g=>g.rows);
 const held=test.flatMap(g=>g.groups),results=[];
 for(const seed of [17,71,271]){
  const models={},fitMs={};for(const loss of ['bce','pair','list']){const t=performance.now();models['model-'+loss]=rankTrain(train,{seed,loss});fitMs[loss]=performance.now()-t}
  const methods=['short','symbolic','model-bce','model-pair','model-list','oracle'];
  const records=[];
  for(const [i,c] of test.entries()){
    const rec={id:c.id,solutions:c.count,methods:[]};const offset=(i+seed)%methods.length;
    for(const method of [...methods.slice(offset),...methods.slice(0,offset)]){
      const x=expandedBound(c,method,models[method]);if(x.win&&!c.truth.has(x.win))throw Error('bad witness '+c.id);if(x.status==='exhausted'&&c.count>0)throw Error('bad exhaustion '+c.id);
      rec.methods.push({...x,win:undefined});
    }
    records.push(rec);
  }
  const summaries=Object.fromEntries(methods.map(m=>{
    const rr=records.map(c=>c.methods.find(r=>r.method===m));
    return [m,{found:rr.filter(r=>r.status==='found').length,exhausted:rr.filter(r=>r.status==='exhausted').length,unknown:rr.filter(r=>r.status==='unknown-budget').length,...Object.fromEntries(['nodes','checks','scoreCalls','pruned','ms'].map(k=>[k,rr.reduce((s,r)=>s+r[k],0)])),validation:rankMetrics(val,m,models[m]),test:rankMetrics(held,m,models[m])}];
  }));
  results.push({seed,fitMs,summaries,records});
 }
 return {trainGroups:train.length,trainRows:rows.length,trainPositives:rows.filter(r=>r.label).length,trainPairs:train.reduce((s,g)=>s+g.rows.filter(r=>r.label).length*g.rows.filter(r=>!r.label).length,0),testCases:test.map(c=>({id:c.id,solutions:c.count})),results};
}
export { expandedCases };
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url)console.log(JSON.stringify(main(),null,2));

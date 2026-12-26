const result = (function main() {
 const reduce = w => { const r=[]; for(const a of w) { if(r.at(-1)===-a) r.pop(); else r.push(a) } return r }
 const inv = w => w.slice().reverse().map(x=>-x)
 const sub = (w,s) => reduce(w.flatMap(a=>a>0?s[a]:inv(s[-a])))
 const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b)
 const words = (k,d) => { const out=[[]]; let layer=[[]]; for(let i=0;i<d;i++){ const next=[]; for(const w of layer)for(let j=1;j<=k;j++)for(const a of [j,-j])if(w.at(-1)!==-a)next.push([...w,a]); out.push(...next);layer=next } return out }
 const grammar={actionMaxLength:3,labelMaxLength:2,maxTags:2,maxCoordDepth:1}
 const actions=words(2,grammar.actionMaxLength), labels=words(1,grammar.labelMaxLength)
 const accepted=[], reject={unit:0,composition:0,equivariance:0}
 for(const a of actions)for(const l of labels){
   if(!eq(sub(a,{1:[1],2:[]}),[1])) {reject.unit++;continue}
   if(!eq(sub(a,{1:sub(a,{1:[1],2:[2]}),2:[3]}),sub(a,{1:[1],2:[2,3]}))) {reject.composition++;continue}
   if(!eq(sub(l,{1:sub(a,{1:[1],2:[2]})}),reduce([-2,...l,2]))) {reject.equivariance++;continue}
   const faithful=[1,2].some(s=>eq(sub(a,{1:[],2:[2]}),[s===1?2:-2]))
   const onto=l.length===1
   accepted.push({a,l,faithful,onto})
 }
 let carrier=null, carrierChecks=[]
 for(let k=1;k<=grammar.maxTags;k++){
   let count=0; let winners=[]
   const rec=(xs,i)=>{if(i===k){count++;if(xs.some(t=>t.faithful)&&xs.some(t=>t.onto))winners.push(xs);return}
   for(let j=0;j<accepted.length;j++)rec([...xs,accepted[j]],i+1)}
   rec([],0)
   carrierChecks.push({k,count,winners:winners.length})
   if(winners.length){carrier=winners[0];break}
 }
 if(!carrier)throw Error("carrier failure")
 const value=(tag,w)=>({tag,w})
 const A=(x,y,sign)=>{const t=carrier[x.tag], label=sub(carrier[y.tag].l,{1:y.w});return value(x.tag,sub(t.a,{1:x.w,2:sign===1?label:inv(label)}))}
 const ev=(term,x,y)=>term==='x'?x:term==='y'?y:A(term[1]==='x'?x:y,term[1]==='x'?y:x,term[0]==='+'?1:-1)
 const terms=['x','y','+x','-x','+y','-y']
 const samples=[]
 for(let i=0;i<carrier.length;i++)for(let j=0;j<carrier.length;j++)for(let k=0;k<carrier.length;k++)samples.push([value(i,[1]),value(j,[2]),value(k,[3])])
 const r=(p,xy)=>p.map(t=>ev(t,...xy))
 const braid=(p,xyz,seq)=>{const a=xyz.slice();for(const i of seq)a.splice(i,2,...r(p,a.slice(i,i+2)));return a}
 const stats={pairs:0,coordinateBijections:0,nontrivialTranslation:0,braid:0,pairInverse:0}, solutions=[]
 for(const f of terms)for(const g of terms){
   stats.pairs++;
   const p=[f,g]
   if(!['y','+y','-y'].includes(f)||!['x','+x','-x'].includes(g))continue
   stats.coordinateBijections++;
   if(f==='y'&&g==='x')continue
   stats.nontrivialTranslation++;
   if(!samples.every(xyz=>eq(braid(p,xyz,[0,1,0]),braid(p,xyz,[1,0,1]))))continue
   stats.braid++;
   const inverses=[]
   for(const u of terms)for(const v of terms){
      const q=[u,v]
      if(samples.every(xyz=>eq(r(q,r(p,xyz.slice(0,2))),xyz.slice(0,2))&&eq(r(p,r(q,xyz.slice(0,2))),xyz.slice(0,2))))inverses.push(q)
   }
   if(inverses.length===0)continue;
   stats.pairInverse++;
   solutions.push({r:p,inverse:inverses[0],lawCoordinate:f==='y'?2:1,lawAction:f==='y'?g:f})
 }
 const selected=solutions[0]
 if(!selected)throw Error("solution failure")
 const result={grammar,actionWords:actions.length,labelWords:labels.length,pairsChecked:actions.length*labels.length,reject,accepted,carrierChecks,carrier,stats,solutions,selected}
 return result
})();
console.log(JSON.stringify(result,null,2));

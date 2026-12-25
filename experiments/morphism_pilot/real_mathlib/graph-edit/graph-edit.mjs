import {createHash} from "node:crypto";

const ATTRS=["tag","role","kind","binderInfo","index","value","redacted","nondep","position","depth","universeArity","localBinderCount","orientation"];
const ROUNDS=2;
const EPS=1e-12;
const digest=x=>createHash("sha256").update(typeof x==="string"?x:JSON.stringify(x)).digest("hex");
const key=x=>JSON.stringify(x);

function baseLabel(node,position){
  const a=ATTRS.filter(k=>node[k]!==undefined).map(k=>[k,node[k]]);
  if(position!==undefined)a.push(["focusPosition",position]);
  return digest(a);
}

function graphFeatures(g){
  if(g.schema!=="lean-obligation-initial-state-v2"||!Array.isArray(g.nodes)||!Array.isArray(g.edges)||!Array.isArray(g.rootIds))throw Error("invalid scoped graph");
  const n=g.nodes.length, pos=new Map(g.rootIds.map((id,i)=>[id,i]));
  if(pos.size!==g.rootIds.length||g.rootIds.some(id=>!Number.isInteger(id)||id<0||id>=n||g.nodes[id].tag!=="expressionRoot"))throw Error("invalid ordered goal roots");
  const adj=Array.from({length:n},()=>[]);
  for(const e of g.edges){
    if(!Number.isInteger(e.a)||!Number.isInteger(e.b)||e.a<0||e.a>=n||e.b<0||e.b>=n||typeof e.kind!=="string")throw Error("invalid typed edge");
    adj[e.a].push({dir:"out",kind:e.kind,index:e.index??null,to:e.b});
    adj[e.b].push({dir:"in",kind:e.kind,index:e.index??null,to:e.a});
  }
  const colors=[g.nodes.map((v,i)=>baseLabel(v,pos.get(i)))];
  for(let r=1;r<=ROUNDS;r++){
    const prev=colors[r-1];
    colors.push(g.nodes.map((_,i)=>{
      const nb=adj[i].map(e=>key([e.dir,e.kind,e.index,prev[e.to]])).sort();
      return digest([prev[i],nb]);
    }));
  }
  const distance=Array(n).fill(Infinity), queue=[...g.rootIds];
  for(const id of queue)distance[id]=0;
  for(let j=0;j<queue.length;j++){
    const v=queue[j];
    for(const e of adj[v]){
      if(e.kind==="goalRoot"||e.kind==="candidateRoot"||distance[e.to]!==Infinity)continue;
      distance[e.to]=distance[v]+1;
      queue.push(e.to);
    }
  }
  const maxColor=colors[ROUNDS];
  const multiplicity=new Map();
  for(const h of maxColor)multiplicity.set(h,(multiplicity.get(h)??0)+1);
  return {g,colors,adj,distance,maxColor,multiplicity};
}

function alignment(a,b){
  let uniqueCanonicalCandidates=0,ambiguousColorClasses=0,ambiguousCommonNodes=0,unmatchedBefore=0,unmatchedAfter=0,commonNodes=0;
  const hashes=new Set([...a.multiplicity.keys(),...b.multiplicity.keys()]);
  for(const h of hashes){
    const ac=a.multiplicity.get(h)??0,bc=b.multiplicity.get(h)??0,m=Math.min(ac,bc);
    commonNodes+=m;
    unmatchedBefore+=ac-m;unmatchedAfter+=bc-m;
    if(ac===1&&bc===1)uniqueCanonicalCandidates++;
    else if(m){ambiguousColorClasses++;ambiguousCommonNodes+=m}
  }
  return {radius:ROUNDS,commonNodes,uniqueCanonicalCandidates,ambiguousColorClasses,ambiguousCommonNodes,unmatchedBefore,unmatchedAfter,certifiedNodeCorrespondence:false};
}

function localWeights(a,b){
  const residual=a.maxColor.map(h=>{
    const n=a.multiplicity.get(h);
    return Math.max(0,n-(b.multiplicity.get(h)??0))/n;
  });
  return a.g.nodes.map((v,i)=>{
    const d=a.distance[i];
    if(!Number.isFinite(d)||v.tag==="obligationState")return 0;
    if(v.role==="goal"||v.role==="candidate")return residual[i]/(1+0.1*Math.min(d,10));
    if(d<=2)return 0.5*residual[i]/(1+d);
    return 0;
  });
}

function motifs(a,weights){
  const bags=new Map();
  const put=(m,w)=>{
    if(w<=EPS)return;
    const k=key(m);
    let acc=bags.get(k);
    if(!acc){acc=[];bags.set(k,acc)}
    acc.push(w);
  };
  for(let r=0;r<=ROUNDS;r++){
    const color=a.colors[r];
    for(let i=0;i<a.g.nodes.length;i++){
      if(a.g.nodes[i].tag==="obligationState")continue;
      put(["node",r,color[i]],weights?weights[i]:1);
    }
    for(const e of a.g.edges){
      const w=weights?Math.max(weights[e.a],weights[e.b]):1;
      put(["edge",r,e.kind,e.index??null,color[e.a],color[e.b]],w);
    }
  }
  const result=new Map();
  for(const [k,ws] of bags){
    ws.sort((x,y)=>x-y);
    result.set(k,ws.reduce((s,w)=>s+w,0));
  }
  return result;
}

function vectorize(before,after,dimension){
  const keys=[...new Set([...before.keys(),...after.keys()])].sort();
  const added=Array(dimension).fill(0),removed=Array(dimension).fill(0),bins=new Map(),exact=[];
  let addedMass=0,removedMass=0,addedMotifs=0,removedMotifs=0;
  for(const k of keys){
    const d=(after.get(k)??0)-(before.get(k)??0);
    if(Math.abs(d)<=EPS)continue;
    const bin=parseInt(digest(k).slice(0,8),16)%dimension;
    bins.set(bin,(bins.get(bin)??0)+1);
    exact.push([k,Number(d.toFixed(12))]);
    if(d>0){added[bin]+=d;addedMass+=d;addedMotifs++}
    else {removed[bin]-=d;removedMass-=d;removedMotifs++}
  }
  const raw=added.map((a,i)=>a-removed[i]);
  const norm=Math.hypot(...raw);
  const normalized=norm>EPS?raw.map(x=>x/norm):raw.map(()=>0);
  const occupied=bins.size;
  const collisions=[...bins.values()].reduce((s,n)=>s+Math.max(0,n-1),0);
  return {
    vectors:{raw,normalized,added,removed},
    audit:{addedMass,removedMass,addedMotifs,removedMotifs,occupiedBins:occupied,hashCollisions:collisions,
      zeroVector:norm<=EPS,exactMotifZero:exact.length===0,editDigest:digest(exact),
      vectorDigest:digest(raw.map(x=>Number(x.toFixed(10))))}
  };
}

export function graphEdit(before,after,dimension=256){
  if(!Number.isInteger(dimension)||dimension<16||dimension>4096)throw Error("dimension out of range");
  const b=graphFeatures(before),a=graphFeatures(after);
  if(before.rootIds.length===0)throw Error("no active before-state goals");
  const global=vectorize(motifs(b),motifs(a),dimension);
  const bw=localWeights(b,a),aw=localWeights(a,b);
  const local=vectorize(motifs(b,bw),motifs(a,aw),dimension);
  return {
    components:{global:global.vectors,local:local.vectors},
    audit:{
      terminal:after.rootIds.length===0,beforeGoalCount:before.rootIds.length,afterGoalCount:after.rootIds.length,
      beforeNodes:before.nodes.length,afterNodes:after.nodes.length,beforeEdges:before.edges.length,afterEdges:after.edges.length,
      alignment:alignment(b,a),global:global.audit,local:local.audit,
      localBeforeWeight:bw.reduce((s,w)=>s+w,0),localAfterWeight:aw.reduce((s,w)=>s+w,0)
    }
  };
}

export function permuteGraph(g,seed=1,rename=false){
  let x=seed>>>0;
  const next=()=>{x^=x<<13;x^=x>>>17;x^=x<<5;return x>>>0};
  const order=g.nodes.map((_,i)=>i);
  for(let i=order.length-1;i>0;i--){const j=next()%(i+1);[order[i],order[j]]=[order[j],order[i]]}
  const remap=Array(order.length);
  order.forEach((v,i)=>{remap[v]=i});
  const nodes=order.map((v,i)=>rename?{...g.nodes[v],name:"alpha"+next(),identifier:"private"+i}:{...g.nodes[v]});
  const edges=g.edges.map(e=>({...e,a:remap[e.a],b:remap[e.b]}));
  for(let i=edges.length-1;i>0;i--){const j=next()%(i+1);[edges[i],edges[j]]=[edges[j],edges[i]]}
  return {...g,nodes,edges,root:remap[g.root],rootIds:g.rootIds.map(id=>remap[id]),symbols:(g.symbols??[]).map(id=>remap[id])};
}

export function invariantDistance(a,b){
  let max=0;
  for(const part of ["global","local"])for(const kind of ["raw","normalized","added","removed"]){
    const av=a.components[part][kind],bv=b.components[part][kind];
    if(av.length!==bv.length)throw Error("vector dimension mismatch");
    for(let i=0;i<av.length;i++)max=Math.max(max,Math.abs(av[i]-bv[i]));
  }
  return max;
}

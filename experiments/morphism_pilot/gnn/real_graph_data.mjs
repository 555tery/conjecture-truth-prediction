import { readFile, writeFile } from "node:fs/promises";
import { dirname, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import assert from "node:assert/strict";

/*
Evaluator manifest, paths relative to manifest file:
{ records: [{
  id, family, split, familyGroup?, lineage?: [string,...],
  source: {file, metadata?, roots:[root positions in DAG.roots]},
  target: {file, metadata?, roots:[root positions in DAG.roots]},
  maps: [{source:sourceRootPosition,target:targetRootPosition,value?:true}],
  evidence: {
    kind:"kernel-positive"|"kernel-refutation",
    file:"report.json", at:["lattice",0,"labels",0], required:[declarationNames...]
  }
}]}
For kernel-positive, use a report generated after checking the actual witness,
the transported theorem, source theorem dependency, and target alignment.
For kernel-refutation, independently check the explicit counterexample or failed
required admissibility property (never failed/timed-out proof search).
Root positions and evidence live only in the evaluator manifest. Neither names
nor evidence, IDs, paths, proof code or solver outcomes become model features.
value=true exposes only the mapped candidate's own operation definition body;
never request witness/certificate/proof declarations as values.
*/

const TAG = {theory:0,sort:1,symbol:2,axiom:3,apply:4,variable:5,map:6,candidate:7};
const SIDE = {source:16,target:17,mapping:18};
const BLOCK = /group.?action|mulaction|addaction|torsor|quandle|\brack\b|rack[-_A-Z]|rackbridge|self.?distrib|brace|yang.?baxter|\bybe\b|burnside|schreier|orbit.series|augmented.?rack|conjugation.?quandle/i;
const BAD_BODY = /witness|certificate|refut|counterexample|proof|theorem|_lemma/i;
const KIND = new Set(["axiom","definition","theorem","opaque","quotient","inductive","constructor","recursor",null]);
const SHAPES = new Map([["const",8],["app",9],["lam",10],["forall",11],["let",12],["proj",13],["nat",14],["string",14],["levelZero",15],["levelSucc",15],["levelMax",15],["levelIMax",15],["levelParam",15]]);
const path = (base,p)=>resolve(base,p);
const json = async p=>JSON.parse(await readFile(p,"utf8"));
const asInt = (x,what,max=Infinity)=>{
  if(!Number.isInteger(x)||x<0||x>=max)throw new Error("invalid "+what);
  return x;
};
function graphBuilder(maxNodes=100000) {
  const nodes=[], edges=[], edgeSet=new Set();
  function node(tag, side, arity=0, extras={}) {
    if(nodes.length>=maxNodes)throw new Error("graph resource limit");
    if(!(tag in TAG)||!(side in SIDE))throw new Error("invalid node tag/role");
    const a=Array(32).fill(0);
    a[TAG[tag]]=1; a[SIDE[side]]=1;
    a[20+Math.min(4,Math.max(0,arity))]=1;
    for(const [k,v] of Object.entries(extras)) {
      const i=Number(k); if(i<8||i>31||[16,17,18,20,21,22,23,24].includes(i))throw new Error("reserved feature");
      if(!Number.isFinite(v))throw new Error("nonfinite feature");
      a[i]=v;
    }
    nodes.push(a);return nodes.length-1;
  }
  function edge(a,b,k) {
    asInt(a,"edge source",nodes.length);asInt(b,"edge target",nodes.length);asInt(k,"edge kind",16);
    const key=[a,b,k].join(",");
    if(!edgeSet.has(key)){edgeSet.add(key);edges.push([a,b,k]);}
  }
  return {nodes,edges,node,edge};
}
function rootId(side,k) {
  if(!side.roots.includes(k))throw new Error("map names a nonselected root position");
  return side.dag.roots[asInt(k,"root position",side.dag.roots.length)];
}
async function loadSide(spec,base,requireMetadata) {
  if(!spec||!Array.isArray(spec.roots)||!spec.roots.length||!spec.file)throw new Error("missing graph side");
  const dag=await json(path(base,spec.file));
  if(dag.schema!=="lean-expr-dag-v1"||!Array.isArray(dag.nodes)||!Array.isArray(dag.symbols)||!Array.isArray(dag.roots))throw new Error("bad anonymous DAG");
  for(const k of spec.roots)asInt(k,"root position",dag.roots.length);
  for(const k of dag.roots)asInt(k,"root symbol",dag.symbols.length);
  if(new Set(spec.roots).size!==spec.roots.length)throw new Error("duplicate root selection");
  for(const x of dag.symbols)if(!KIND.has(x.kind))throw new Error("unexpected declaration kind");
  const meta=spec.metadata?await json(path(base,spec.metadata)):null;
  if(requireMetadata&&!meta)throw new Error("training/candidate-body construction requires evaluator-only metadata");
  if(meta&&(meta.schema!=="lean-expr-dag-metadata-v1"||!Array.isArray(meta.symbolNames)||meta.symbolNames.length!==dag.symbols.length))throw new Error("bad evaluator metadata");
  return {...spec,dag,meta};
}
function arityOf(dag,id) {
  let n=0; const seen=new Set();
  while(id!==null&&id!==undefined&&dag.nodes[id]?.[0]==="forall") {
    if(seen.has(id))throw new Error("cyclic type DAG");seen.add(id);n++;id=dag.nodes[id][3];
  }
  return n;
}
function makeSide(side,role,B) {
  const {dag}=side, symbolNodes=new Map(), exprMemo=new Map(), active=new Set();
  const theory=B.node("theory",role,side.roots.length);
  function symbol(id) {
    asInt(id,"symbol id",dag.symbols.length);
    if(symbolNodes.has(id))return symbolNodes.get(id);
    const d=dag.symbols[id];
    const ax=d.kind==="axiom"||d.kind==="theorem";
    const n=B.node(ax?"axiom":"symbol",role,arityOf(dag,d.type));
    symbolNodes.set(id,n);
    if(d.type!==null&&d.type!==undefined) {
      // Symbol->type, or theorem->its entire proposition (no fictitious equation RHS).
      B.edge(n,expr(d.type,[],id,false),ax?3:13);
    }
    return n;
  }
  function expr(id,binders,owner,inValue) {
    asInt(id,"expression id",dag.nodes.length);
    // Extractor interns de Bruijn expressions across binders: clone in binding context.
    // Include owner to disambiguate declaration-local universe parameters.
    const key=[owner,inValue?1:0,id,binders.join(".")].join("/");
    if(active.has(key))throw new Error("cyclic expression input");
    if(exprMemo.has(key))return exprMemo.get(key);
    active.add(key);
    const e=dag.nodes[id]; if(!Array.isArray(e))throw new Error("bad expression");
    const [tag,a,b,c,d]=e;
    let n;
    const ex=SHAPES.has(tag)?{[SHAPES.get(tag)]:1}:{};
    const make=(k,arity,extra={})=>{
      const v=B.node(k,role,arity,{...ex,...extra});exprMemo.set(key,v);return v;
    };
    const child=(v,x,k=6,env=binders)=>{
      B.edge(v,expr(x,env,owner,inValue),k);
    };
    if(tag==="bvar") {
      const i=asInt(a,"de Bruijn index",binders.length);
      n=make("variable",0,{[25+Math.min(i,3)]:1});
      const binder=binders[binders.length-1-i];
      B.edge(n,binder,10); B.edge(binder,n,15);
    } else if(tag==="sort") {
      n=make("sort",1);child(n,a);
    } else if(tag==="const") {
      asInt(a,"constant id",dag.symbols.length);
      if(inValue&&["theorem","axiom"].includes(dag.symbols[a].kind))
        throw new Error("candidate body contains proof declaration reference");
      if(!Array.isArray(b))throw new Error("bad levels");
      n=make("apply",b.length); B.edge(n,symbol(a),5);
      b.forEach((v,j)=>child(n,v,6+Math.min(j,3)));
    } else if(tag==="app") {
      n=make("apply",2);child(n,a,6);child(n,b,7);
    } else if(tag==="forall"||tag==="lam") {
      const binder={explicit:0,implicit:1,strictImplicit:2,instanceImplicit:3}[a];
      if(binder===undefined)throw new Error("bad binder class");
      n=make("apply",2,{31:binder/3});
      child(n,b,6);
      // The abstraction itself is the binder node (distinct per lexical scope).
      child(n,c,7,[...binders,n]);
    } else if(tag==="let") {
      if(typeof a!=="boolean")throw new Error("bad let flag");
      n=make("apply",3,{19:Number(a)});
      child(n,b,6);child(n,c,7);child(n,d,8,[...binders,n]);
    } else if(tag==="proj") {
      asInt(a,"projection type",dag.symbols.length);
      asInt(b,"projection field");
      n=make("apply",1,{31:Math.min(b,8)/8});
      B.edge(n,symbol(a),5);child(n,c);
    } else if(tag==="nat") {
      asInt(a,"natural literal");n=make("apply",0,{29:Number(a===0),30:Number(a===1),31:Math.min(Math.log2(a+1),8)/8});
    } else if(tag==="string") {
      asInt(a,"anonymous string index");
      // Do not expose string content or anonymous IDs.
      n=make("apply",0);
    } else if(tag==="levelZero") {
      n=make("sort",0,{29:1});
    } else if(tag==="levelSucc") {
      n=make("sort",1);child(n,a);
    } else if(tag==="levelMax"||tag==="levelIMax") {
      n=make("sort",2,{19:Number(tag==="levelIMax")});child(n,a,6);child(n,b,7);
    } else if(tag==="levelParam") {
      asInt(a,"universe binder index");n=make("sort",0,{31:Math.min(a,8)/8});
    } else throw new Error("unsupported expression tag: "+tag);
    active.delete(key);return n;
  }
  for(const p of side.roots) {
    const id=rootId(side,p), n=symbol(id), d=dag.symbols[id];
    const k=d.kind==="axiom"||d.kind==="theorem"?2:1;
    B.edge(theory,n,k);
  }
  function selected(p){return symbol(rootId(side,p));}
  function body(p) {
    const id=rootId(side,p),d=dag.symbols[id];
    if(!side.meta||BAD_BODY.test(side.meta.symbolNames[id]))
      throw new Error("proof/witness/certificate body not allowed");
    if(d.kind!=="definition"||d.value===null||d.value===undefined)
      throw new Error("candidate body missing; use --definitions on operation root");
    return expr(d.value,[],id,true);
  }
  return {theory,selected,body};
}
function blockedTraining(r,s,t) {
  if(r.split!=="train")return false;
  const roots=side=>side.roots.map(p=>side.meta?.symbolNames[side.dag.roots[p]]??"");
  return [r.family,r.familyGroup??"",...(r.lineage??[]),...roots(s),...roots(t)].some(v=>BLOCK.test(String(v))||/\bgroup[-_ ]?word\b|free[-_ ]?group/i.test(String(v)));
}
function getAt(doc,keys) {
  let x=doc;
  for(const k of keys??[]) {
    if(!(typeof k==="string"||Number.isInteger(k))||["__proto__","constructor","prototype"].includes(k)||!Object.hasOwn(x??{},k))throw new Error("invalid evidence selector");
    x=x[k];
  }
  return x;
}
async function verifyEvidence(ev,base) {
  if(!ev||!["kernel-positive","kernel-refutation"].includes(ev.kind)||!ev.file)return {skip:"no-certified-label"};
  const r=getAt(await json(path(base,ev.file)),ev.at);
  if(r.status!=="success"||r.timedOut===true||r.code!==undefined&&r.code!==0||r.audit?.complete!==true||
     !Array.isArray(r.audit?.forbidden)||r.audit.forbidden.length!==0||
     !/^[a-f0-9]{64}$/i.test(r.sha256??""))return {skip:"kernel-audit-not-success"};
  if(!Array.isArray(ev.required)||!ev.required.length)throw new Error("evidence requires explicit audited declarations");
  const decls=r.audit.declarations??{};
  if(!ev.required.every(k=>Object.hasOwn(decls,k)))return {skip:"incomplete-declaration-audit"};
  if(Object.values(decls).some(v=>!Array.isArray(v)||v.some(a=>!["propext","Classical.choice","Quot.sound"].includes(a))))return {skip:"untrusted-axiom"};
  if(ev.kind==="kernel-positive"&&(!ev.required.some(k=>/witness|bridge/i.test(k))||!ev.required.some(k=>/certificate|transport/i.test(k))))
    throw new Error("positive evidence must audit bridge and transported theorem");
  if(ev.kind==="kernel-refutation"&&!ev.required.some(k=>/refut|counterexample|negative|exclude|inadmissible/i.test(k)))
    throw new Error("negative evidence must audit explicit refutation");
  return {label:ev.kind==="kernel-positive"?1:0};
}
export function buildAnonymousGraph(r,s,t,opts={}) {
  const B=graphBuilder(opts.maxNodes);
  const a=makeSide(s,"source",B),b=makeSide(t,"target",B);
  const canonicalMaps=new Set(), mappedSources=new Set();
  for(const m of r.maps??[]) {
    const k=JSON.stringify([m.source,m.target,Boolean(m.value)]);
    if(canonicalMaps.has(k)||mappedSources.has(m.source))throw new Error("duplicate/conflicting mapping");
    canonicalMaps.add(k); mappedSources.add(m.source);
    const mn=B.node("map","mapping",2), cn=B.node("candidate","mapping",m.value?2:1);
    B.edge(mn,a.selected(m.source),11);
    B.edge(mn,cn,12);
    B.edge(cn,b.selected(m.target),14);
    if(m.value)B.edge(cn,b.body(m.target),6);
  }
  return {nodes:B.nodes,edges:B.edges};
}
export async function makeDataset(manifestPath,output,opts={}) {
  const base=dirname(resolve(manifestPath)),manifest=await json(manifestPath);
  const records=Array.isArray(manifest)?manifest:manifest.records;
  if(!Array.isArray(records))throw new Error("missing records");
  const out=[],skipped=[],seen=new Set(),splits=new Map();
  for(const r of records) {
    if(!r.id||!r.family||!["train","validation","test"].includes(r.split)||seen.has(r.id))
      throw new Error("record id/family/split invalid or duplicate");
    seen.add(r.id);
    const famKey=r.familyGroup??r.family;
    if(splits.has(famKey)&&splits.get(famKey)!==r.split)throw new Error("family leakage: "+famKey);
    splits.set(famKey,r.split);
    const evidence=await verifyEvidence(r.evidence,base);
    if(evidence.skip){skipped.push({id:r.id,reason:evidence.skip});continue;}
    const source=await loadSide(r.source,base,true);
    const target=await loadSide(r.target,base,true);
    for(const side of [source,target])for(const pos of side.roots) {
      const rootName=side.meta.symbolNames[side.dag.roots[pos]];
      if(/(?:^|\.)MorphismPilot\.(?:witness|certificate|refutes|nontrivial|feature\d+)(?:$|\.)/i.test(rootName))throw new Error("evaluator-only result declaration selected as model input");
    }
    if(blockedTraining(r,source,target)){skipped.push({id:r.id,reason:"forbidden-training-family"});continue;}
    const {nodes,edges}=buildAnonymousGraph(r,source,target,opts);
    out.push({id:r.id,family:r.family,split:r.split,nodes,edges,label:evidence.label});
  }
  if(output)await writeFile(output,out.map(x=>JSON.stringify(x)).join("\n")+(out.length?"\n":""),"utf8");
  return {records:out,skipped};
}
function selftest() {
  // Mock anonymous Lean DAG, not training data, no evidence or fabricated labels.
  // forall x : Sort 0, (fun y : Sort 0 => y) x. Distinct scopes share raw bvar 0.
  const dag={schema:"lean-expr-dag-v1",roots:[0,1],symbols:[
    {type:5,kind:"theorem",value:null},{type:1,kind:"definition",value:3}
  ],nodes:[["levelZero"],["sort",0],["bvar",0],["lam","explicit",1,2],["app",3,2],["forall","explicit",1,4]]};
  const source={dag,roots:[0],meta:{symbolNames:["T","op"]}};
  const target={dag,roots:[1],meta:{symbolNames:["T","op"]}};
  const r={maps:[{source:0,target:1,value:true}]};
  const g=buildAnonymousGraph(r,source,target),g2=buildAnonymousGraph(r,source,target);
  assert.deepEqual(g,g2);
  assert.ok(g.nodes.every(n=>n.length===32&&n.slice(16,19).reduce((a,b)=>a+b)===1));
  assert.ok(g.edges.every(([a,b,k])=>a>=0&&a<g.nodes.length&&b>=0&&b<g.nodes.length&&k>=0&&k<16));
  const binders=g.edges.filter(e=>e[2]===10);
  assert.equal(new Set(binders.map(e=>e[1])).size,3);
  assert.equal(g.edges.filter(e=>e[2]===11).length,1);
  assert.equal(g.edges.filter(e=>e[2]===14).length,1);
  assert.ok(!JSON.stringify(g).includes("symbolNames"));
  console.log("anonymous loader self-test passed",g.nodes.length,"nodes",g.edges.length,"edges");
}
if(process.argv[1]&&pathToFileURL(resolve(process.argv[1])).href===import.meta.url) {
  if(process.argv[2]==="--self-test")selftest();
  else {
    const [manifest,output]=process.argv.slice(2);
    if(!manifest||!output)throw new Error("usage: node real_graph_data.mjs manifest.json output.jsonl");
    const built=await makeDataset(manifest,output);
    console.log(JSON.stringify({emitted:built.records.length,skipped:built.skipped},null,2));
  }
}

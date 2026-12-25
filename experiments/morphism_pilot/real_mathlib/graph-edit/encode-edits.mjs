import fs from "node:fs";
import path from "node:path";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
import {encodeObligationDAG} from "../graph-v2/encode-obligation-dag.mjs";
import {graphEdit,permuteGraph,invariantDistance} from "./graph-edit.mjs";

const [input,output,d="256"]=process.argv.slice(2);
if(!input||!output)throw Error("usage: node encode-edits.mjs INPUT_DIR OUTPUT_DIR [DIM=256]");
const dimension=Number(d),parts=["global","local"];
if(!Number.isInteger(dimension)||dimension<16||dimension>4096)throw Error("dimension out of range");
fs.mkdirSync(output,{recursive:true});
const hash=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex");
const seen=new Set(),summary={dimension,rounds:2,representation:"direct-typed-graph-motif-edit-v1",training:false,reserveRead:false,splits:{}};

function summarize(rows,stratum,part){
  const data=rows.filter(r=>stratum==="all"||r.audit.terminal===(stratum==="terminal"));
  const vectors=new Map(),exact=new Map();
  let zeros=0,exactZeros=0,hashCollisions=0,addedMass=0,removedMass=0,ambiguous=0;
  for(const r of data){
    const a=r.audit[part];
    zeros+=Number(a.zeroVector);exactZeros+=Number(a.exactMotifZero);
    hashCollisions+=a.hashCollisions;addedMass+=a.addedMass;removedMass+=a.removedMass;
    ambiguous+=Number(r.audit.alignment.ambiguousColorClasses>0);
    if(!vectors.has(a.vectorDigest))vectors.set(a.vectorDigest,new Set());
    vectors.get(a.vectorDigest).add(a.editDigest);
    exact.set(a.editDigest,(exact.get(a.editDigest)??0)+1);
  }
  let vectorCollisionClasses=0,distinctEditsLostToHash=0;
  for(const motifs of vectors.values())if(motifs.size>1){vectorCollisionClasses++;distinctEditsLostToHash+=motifs.size-1}
  return {rows:data.length,zeroVectors:zeros,exactMotifZero:exactZeros,distinctExactEdits:exact.size,
    repeatedExactEditRows:data.length-exact.size,distinctRawVectors:vectors.size,
    vectorCollisionClasses,distinctEditsLostToHash,withinEditMotifHashCollisions:hashCollisions,
    ambiguousAlignmentRows:ambiguous,addedMass,removedMass};
}

for(const split of ["train","validation"]){
  const file=path.join(input,"trace-"+split+".jsonl");
  const source=fs.readFileSync(file,"utf8");
  const rows=source.trim().split("\n").filter(Boolean).map(JSON.parse);
  if(!rows.length)throw Error("empty split");
  const outputRows=[];
  let maxPermutationError=0,maxAlphaMetadataError=0;
  for(let i=0;i<rows.length;i++){
    const r=rows[i];
    if(Object.keys(r).sort().join(",")!=="after,before,id"||typeof r.id!=="string"||seen.has(r.id))throw Error("unexpected row metadata");
    seen.add(r.id);
    for(const g of [r.before,r.after]){
      if(g.schema!=="lean-proof-state-dag-v1"||g.definitionValues!==false||g.symbols.some(s=>s.value!==null))throw Error("proof or definition values forbidden");
    }
    const before=encodeObligationDAG(r.before),after=encodeObligationDAG(r.after);
    const e=graphEdit(before,after,dimension);
    const p=graphEdit(permuteGraph(before,101+i),permuteGraph(after,201+i),dimension);
    const renamed=graphEdit(permuteGraph(before,301+i,true),permuteGraph(after,401+i,true),dimension);
    maxPermutationError=Math.max(maxPermutationError,invariantDistance(e,p));
    maxAlphaMetadataError=Math.max(maxAlphaMetadataError,invariantDistance(e,renamed));
    outputRows.push({id:r.id,components:e.components,audit:e.audit});
  }
  assert.ok(maxPermutationError<1e-10,split+" node/edge permutation invariance");
  assert.ok(maxAlphaMetadataError<1e-10,split+" ignored identifier metadata invariance");
  fs.writeFileSync(path.join(output,"edit-"+split+".jsonl"),outputRows.map(r=>JSON.stringify(r)).join("\n")+"\n");
  summary.splits[split]={
    rows:outputRows.length,sourceSha256:createHash("sha256").update(source).digest("hex"),
    terminal:outputRows.filter(r=>r.audit.terminal).length,nonterminal:outputRows.filter(r=>!r.audit.terminal).length,
    permutationChecks:outputRows.length,alphaMetadataChecks:outputRows.length,maxPermutationError,maxAlphaMetadataError,
    alignment:{uniqueCanonicalCandidates:outputRows.reduce((s,r)=>s+r.audit.alignment.uniqueCanonicalCandidates,0),
      ambiguousCommonNodes:outputRows.reduce((s,r)=>s+r.audit.alignment.ambiguousCommonNodes,0),
      unmatchedBefore:outputRows.reduce((s,r)=>s+r.audit.alignment.unmatchedBefore,0),
      unmatchedAfter:outputRows.reduce((s,r)=>s+r.audit.alignment.unmatchedAfter,0),
      certifiedNodeCorrespondence:false},
    metrics:Object.fromEntries(parts.map(p=>[p,Object.fromEntries(["all","terminal","nonterminal"].map(st=>[st,summarize(outputRows,st,p)]))]))
  };
}
fs.writeFileSync(path.join(output,"edit-audit.json"),JSON.stringify(summary,null,2)+"\n");
console.log(JSON.stringify(summary));

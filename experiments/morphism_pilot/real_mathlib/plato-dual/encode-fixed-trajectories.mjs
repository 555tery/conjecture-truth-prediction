import fs from "node:fs";
import path from "node:path";
import {encodeObligationDAG} from "../graph-v2/encode-obligation-dag.mjs";

const [input,output]=process.argv.slice(2);
if(!input||!output)throw Error("usage: node encode-fixed-trajectories.mjs INPUT_DIR OUTPUT_DIR");
fs.mkdirSync(output,{recursive:true});
const used=new Set();
for(const [split,count] of [["train",104],["validation",33],["trace-train",105],["trace-validation",33]]){
 const rows=fs.readFileSync(path.join(input,split+".jsonl"),"utf8").trim().split("\n").map(JSON.parse);
 if(rows.length!==count)throw Error("unexpected locked corpus count");
 const result=rows.map(r=>{
  if(Object.keys(r).sort().join(",")!=="after,before,id"||used.has(r.id))throw Error("unexpected graph record metadata");
  used.add(r.id);
  for(const g of [r.before,r.after]){
   if(g.schema!=="lean-proof-state-dag-v1"||g.definitionValues!==false||g.symbols.some(s=>s.value!==null))throw Error("bad proof state or proof values");
  }
  if(!r.before.rootRecords.length)throw Error("empty before");
  const before=encodeObligationDAG(r.before),after=encodeObligationDAG(r.after);
  if(before.rootIds.length!==r.before.rootRecords.length||after.rootIds.length!==r.after.rootRecords.length)throw Error("root count mismatch");
  return {id:r.id,before,after};
 });
 fs.writeFileSync(path.join(output,split+".jsonl"),result.map(r=>JSON.stringify(r)).join("\n")+"\n");
 console.log(split,"records",result.length,"nodes",result.reduce((s,r)=>s+r.before.nodes.length+r.after.nodes.length,0));
}

import fs from "node:fs";
import path from "node:path";
import {encodeObligationDAG} from "../graph-v2/encode-obligation-dag.mjs";

const [input,output]=process.argv.slice(2);
if(!input||!output)throw Error("usage: node encode-shape-traces.mjs INPUT OUTPUT");
fs.mkdirSync(output,{recursive:true});
const seen=new Set();
for(const split of ["train","validation"]){
 const filename="trace-"+split+".jsonl";
 const rows=fs.readFileSync(path.join(input,filename),"utf8").trim().split("\n").map(JSON.parse);
 if(!rows.length)throw Error("empty split");
 const result=rows.map(r=>{
  if(Object.keys(r).sort().join(",")!=="after,before,id"||seen.has(r.id))throw Error("bad record metadata");
  seen.add(r.id);
  for(const g of [r.before,r.after]){
   if(g.schema!=="lean-proof-state-dag-v1"||g.definitionValues!==false||g.symbols.some(s=>s.value!==null))throw Error("bad schema or proof values");
  }
  const before=encodeObligationDAG(r.before),after=encodeObligationDAG(r.after);
  if(!before.rootIds.length||before.rootIds.length!==r.before.rootRecords.length||after.rootIds.length!==r.after.rootRecords.length)throw Error("root mismatch");
  return {id:r.id,before,after};
 });
 fs.writeFileSync(path.join(output,filename),result.map(r=>JSON.stringify(r)).join("\n")+"\n");
 console.log(split,"raw accepted transitions",result.length,"nodes",result.reduce((s,r)=>s+r.before.nodes.length+r.after.nodes.length,0));
}

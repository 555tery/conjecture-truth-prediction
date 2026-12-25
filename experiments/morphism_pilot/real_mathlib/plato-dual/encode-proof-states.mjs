import fs from "node:fs";
import {encodeObligationDAG} from "../graph-v2/encode-obligation-dag.mjs";
const [input,out]=process.argv.slice(2);
const rows=fs.readFileSync(input,"utf8").trim().split("\n").map(JSON.parse);
if(rows.length!==26)throw Error("need 18 prescribed and 8 terminal records");
const keys=new Set(),result=[],metadata=[];
let terminal=0,prescribed=0;
for(const r of rows){
 const k=[r.pair,r.side,r.step].join(":");if(keys.has(k))throw Error("duplicate "+k);keys.add(k);
 if(r.phase==="prescribed")prescribed++;else if(r.phase==="terminal")terminal++;else throw Error("bad phase");
 for(const p of ["before","after"]){
  const raw=r[p],scope=r[p+"Scope"];
  if(raw.rootRecords.length!==scope.goalCount||scope.focusedClosed!==(scope.goalCount===0)||scope.localContextSlots.length!==scope.goalCount)throw Error("scope mismatch");
  raw.rootRecords.forEach((root,i)=>{if(root.localBinderCount!==scope.localContextSlots[i].length)throw Error("local telescope mismatch")});
  if(raw.symbols.some(s=>s.value!==null))throw Error("proof value leak");
 }
 if(r.phase==="terminal"&&!r.afterScope.focusedClosed)throw Error("terminal not closed");
 const before=encodeObligationDAG(r.before),after=encodeObligationDAG(r.after);
 if(!before.rootIds.length)throw Error("empty before");
 result.push({pair:r.pair,side:r.side,step:r.step,actionKind:r.actionFamily,before,after});
 metadata.push({pair:r.pair,side:r.side,step:r.step,phase:r.phase,actionKind:r.actionKind,actionFamily:r.actionFamily,beforeScope:r.beforeScope,afterScope:r.afterScope});
}
if(prescribed!==18||terminal!==8)throw Error("bad transition counts");
for(const r of rows)if(!keys.has([r.pair,r.side==="source"?"target":"source",r.step].join(":")))throw Error("unpaired");
const manifest=[
 {pair:"mono",family:"monotone",module:"manual.probe.monotone",split:"train"},
 {pair:"congr_left",family:"congr",module:"manual.probe.congr",split:"train"},
 {pair:"congr_right",family:"congr",module:"manual.probe.congr",split:"train"},
 {pair:"bound",family:"bound",module:"manual.probe.bound",split:"validation"}
];
const write=(name,rs)=>fs.writeFileSync(out+"/"+name,rs.map(x=>JSON.stringify(x)).join("\n")+"\n");
write("transitions.jsonl",result);
write("evaluator-only.jsonl",metadata);
fs.writeFileSync(out+"/manifest.json",JSON.stringify(manifest,null,2));
const stats={prescribed,terminal,paired:rows.length/2,graphs:rows.length*2,nodes:result.reduce((s,r)=>s+r.before.nodes.length+r.after.nodes.length,0),scope:"focused tactic goal lists, prescribed known pair actions, inspected families, not blind"};
fs.writeFileSync(out+"/audit.json",JSON.stringify(stats,null,2));console.log(stats);

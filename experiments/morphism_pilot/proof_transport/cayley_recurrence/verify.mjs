import fs from "node:fs/promises";
import {resolve} from "node:path";
import {spawnSync} from "node:child_process";
import {performance} from "node:perf_hooks";
const out=resolve(process.argv[2]??".");
const rows=(await fs.readFile(resolve(out,"kernel-manifest-evaluator.jsonl"),"utf8")).trim().split("\n").map(JSON.parse);
const logs=resolve(out,"lean-logs");await fs.mkdir(logs,{recursive:true});
const result=[];
for(const x of rows){
 const t0=performance.now();
 const r=spawnSync("lake",["env","lean",resolve(out,"certificates",x.file)],{encoding:"utf8",timeout:120_000,maxBuffer:16*1024*1024});
 const elapsedMs=performance.now()-t0,outText=(r.stdout??"")+(r.stderr??"");
 const clean=/depends on axioms:/.test(outText)&&!(/sorryAx|declaration uses .sorry.|Lean\.trustCompiler/.test(outText));
 const userHeartbeats=[...outText.matchAll(/Used ([0-9]+) heartbeats/g)].map(m=>Number(m[1]));
 let status="unknown";
 if(r.status===0&&clean)status="kernel-certified";
 await fs.writeFile(resolve(logs,x.file+".log"),outText);
 const row={...x,status,exitCode:r.status,elapsedMs,userHeartbeats,signal:r.signal,error:r.error?.message};result.push(row);console.log(JSON.stringify(row));
}
const report={rows:result,certified:result.filter(x=>x.status==="kernel-certified").length,unknown:result.filter(x=>x.status!=="kernel-certified").length,heartbeatUnit:"Mathlib count_heartbeats user-facing floor(raw/1000); no Meta action raw heartbeat comparison."};
await fs.writeFile(resolve(out,"lean-report.json"),JSON.stringify(report,null,2)+"\n");
if(report.unknown)process.exitCode=1;

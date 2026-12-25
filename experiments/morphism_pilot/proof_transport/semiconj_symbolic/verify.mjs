import fs from "node:fs/promises";
import {resolve} from "node:path";
import {spawnSync} from "node:child_process";
import {performance} from "node:perf_hooks";
const out=resolve(process.argv[2]??".");
const read=async n=>(await fs.readFile(resolve(out,n),"utf8")).trim().split("\n").filter(Boolean).map(JSON.parse);
const sample=await read("kernel-sample-evaluator.jsonl"),baseline=await read("baseline-sample-evaluator.jsonl");
const files=[...sample.map(x=>({id:x.id,caseId:x.caseId,kind:x.label?"transport":"refutation",file:x.certificate})),...baseline.map(x=>({id:x.id,caseId:x.caseId,kind:"stock",file:x.file}))];
const logDir=resolve(out,"lean-logs");await fs.mkdir(logDir,{recursive:true});
const rows=[];
for(const x of files){
 const t0=performance.now();
 const r=spawnSync("lake",["env","lean",resolve(out,"certificates",x.file)],{encoding:"utf8",timeout:120_000,maxBuffer:16*1024*1024});
 const elapsedMs=performance.now()-t0,outText=(r.stdout??"")+(r.stderr??"");
 const clean=/depends on axioms:/.test(outText)&&!(/sorryAx|declaration uses .sorry.|Lean\.trustCompiler/.test(outText));
 let status="unknown";
 if(r.status===0&&clean)status="kernel-certified";
 await fs.writeFile(resolve(logDir,x.file+".log"),outText);
 const heartbeats=[...outText.matchAll(/Used ([0-9]+) heartbeats/g)].map(m=>Number(m[1]));
 const row={...x,status,exitCode:r.status,elapsedMs,heartbeats,signal:r.signal,error:r.error?.message};rows.push(row);console.log(JSON.stringify(row));
}
const report={rows,certified:rows.filter(x=>x.status==="kernel-certified").length,unknown:rows.filter(x=>x.status!=="kernel-certified").length,
 transport:rows.filter(x=>x.kind==="transport"&&x.status==="kernel-certified").length,refutation:rows.filter(x=>x.kind==="refutation"&&x.status==="kernel-certified").length,stock:rows.filter(x=>x.kind==="stock"&&x.status==="kernel-certified").length};
await fs.writeFile(resolve(out,"lean-report.json"),JSON.stringify(report,null,2)+"\n");
if(report.unknown)process.exitCode=1;

import fs from "node:fs/promises";
import {resolve} from "node:path";
import {spawnSync} from "node:child_process";
import {performance} from "node:perf_hooks";
import assert from "node:assert/strict";
const out=resolve(process.argv[2]??".");
const fixture=JSON.parse(await fs.readFile(resolve(out,"report.json"),"utf8"));
const names=[{name:"StockBaseline",kind:"baseline",file:resolve(out,"StockBaseline.lean")},...fixture.rows.map(x=>({name:x.name,kind:x.kind,file:resolve(out,"certificates",x.name+".lean")}))];
const logs=resolve(out,"lean-logs");await fs.mkdir(logs,{recursive:true});
const rows=[];
for(const x of names){
 const t0=performance.now();
 const r=spawnSync("lake",["env","lean",x.file],{encoding:"utf8",timeout:120_000,maxBuffer:16*1024*1024});
 const elapsedMs=performance.now()-t0,outText=(r.stdout??"")+(r.stderr??"");
 const standard=/depends on axioms:/.test(outText)&&!(/sorryAx|declaration uses .sorry.|Lean\.trustCompiler/.test(outText));
 let status="unknown";
 if(r.status===0&&standard)status="kernel-certified";
 await fs.writeFile(resolve(logs,x.name+".log"),outText);
 const row={...x,status,exitCode:r.status,elapsedMs,signal:r.signal,error:r.error?.message};
 rows.push(row);console.log(JSON.stringify(row));
}
const summary={rows,certified:rows.filter(x=>x.status==="kernel-certified").length,unknown:rows.filter(x=>x.status!=="kernel-certified").length,baseline:rows[0],positive:rows.filter(x=>x.kind==="positive"&&x.status==="kernel-certified").length,negative:rows.filter(x=>x.kind==="negative"&&x.status==="kernel-certified").length};
await fs.writeFile(resolve(out,"lean-report.json"),JSON.stringify(summary,null,2)+"\n");
if(summary.unknown)process.exitCode=1;

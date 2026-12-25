import { readFile,writeFile } from "node:fs/promises";
import { resolve,dirname,relative } from "node:path";
import { makeDataset } from "./real_graph_data.mjs";
const dir=resolve(process.argv[2]??"/tmp/real-training-corpus");
const output=resolve(process.argv[3]??dir+"/real-training-graphs.jsonl");
const manifest=resolve(dir,"training-manifest.json");
const read=async n=>JSON.parse(await readFile(resolve(dir,n),"utf8"));
const [index,dag,meta,labels]=await Promise.all(["training-index.json","training-graph.json","training-metadata.json","training-report.json"].map(read));
const rootByName=new Map(dag.roots.map((x,i)=>[meta.symbolNames[x],i]));
const symByName=new Map(meta.symbolNames.map((x,i)=>[x,i]));
const reports=new Map(labels.rows.map((r,i)=>[r.caseId+"/"+r.id,{r,i}]));
const records=[],skipped=[];
const root=n=>{if(!rootByName.has(n))throw Error("unextracted root "+n);return rootByName.get(n);};
const symbol=n=>{if(!symByName.has(n))throw Error("unextracted symbol "+n);return symByName.get(n);};
for(const c of index){
  const id=c.caseId+"/"+c.id,report=reports.get(id);
  if(!report||report.r.label===null){skipped.push({id,reason:"unverified"});continue;}
  const {r,i}=report,positive=r.label===1,key=positive?"actual":"refutation";
  if(c.family!==r.family||c.split!=="train"||r.split!=="train"||r[key]?.status!=="success"||![0,1].includes(r.label))throw Error("invalid training report alignment "+id);
  const prefix=c.family==="finite-dfa-interpretation"?"DfaPilot":"GraphHomPilot";
  const ss=c.maps.filter(m=>m.sourceSymbol).map(m=>symbol(m.sourceSymbol));
  records.push({id,family:c.family,split:"train",source:{file:"training-graph.json",metadata:"training-metadata.json",roots:c.sourceRoots.map(root),values:c.sourceValues.map(root),symbols:ss},
    target:{file:"training-graph.json",metadata:"training-metadata.json",roots:c.targetRoots.map(root),values:c.targetValues.map(root)},
    maps:c.maps.map(m=>({...m.sourceBinder?{sourceBinder:{root:root(m.sourceBinder.name),explicit:m.sourceBinder.explicit}}:{sourceSymbol:symbol(m.sourceSymbol)},
      target:root(m.target),value:true,targetExtras:(m.targetExtras??[]).map(root)})),
    evidence:{kind:positive?"kernel-positive":"kernel-refutation",file:"training-report.json",at:["rows",i,key],
      required:positive?[prefix+".witness",prefix+".certificate"]:[prefix+".refutes"]}});
}
await writeFile(manifest,JSON.stringify({records},null,2)+"\n");
const result=await makeDataset(manifest,output);
console.log(JSON.stringify({emitted:result.records.length,positive:result.records.filter(x=>x.label===1).length,
  negative:result.records.filter(x=>x.label===0).length,unverified:skipped.length,skipped:result.skipped},null,2));

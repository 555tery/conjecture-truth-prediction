import fs from "node:fs/promises";
import {resolve} from "node:path";
const out=resolve(process.argv[2]??".");
const contexts=JSON.parse(await fs.readFile(resolve(out,"contexts.json"),"utf8"));
const read=async n=>(await fs.readFile(resolve(out,n),"utf8")).trim().split("\n").filter(Boolean).map(JSON.parse);
const C=new Map(contexts.map(x=>[x.id,x]));
const degree=terms=>Math.max(0,...terms.map(([x,y])=>x+y));
const scalarDegree=s=>Math.max(0,...s.flatMap((c,i)=>c?[i]:[]));
const bits=x=>Math.ceil(Math.log2(Math.abs(x)+1));
function features(ctx,v){
 const tx=ctx.targetX.length,ty=ctx.targetY.length,sg=scalarDegree(ctx.scalar);
 const nonzero=v.map(c=>Number(c!==null&&c!==0)),uncertain=v.map(c=>Number(c===null));
 const termCount=nonzero.reduce((s,x)=>s+x,0),unassigned=uncertain.reduce((s,x)=>s+x,0);
 const maxDegree=Math.max(0,...nonzero.flatMap((c,i)=>c?[i===0?1:i-1]:[]));
 const upperDegree=Math.max(maxDegree,...uncertain.flatMap((c,i)=>c?[i===0?1:i-1]:[]));
 function left(q){return (q[0]?tx:0)+q.slice(1).reduce((s,c,i)=>s+(c?ty**i:0),0)}
 function right(t){return ctx.scalar.reduce((s,c,i)=>s+(c?(i===0?1:t**i):0),0)}
 const knownLeft=left(nonzero),upperLeft=left(nonzero.map((x,i)=>x||uncertain[i]));
 const knownRight=right(termCount),upperRight=right(termCount+unassigned);
 return {targetXTerms:tx,targetYTerms:ty,targetXDegree:degree(ctx.targetX),targetYDegree:degree(ctx.targetY),
  scalarDegree:sg,scalarTerms:ctx.scalar.filter(Boolean).length,chartAssignedNonzero:termCount,chartUnassigned:unassigned,
  chartDegreeLower:maxDegree,chartDegreeUpper:upperDegree,chartCoefficientBits:v.reduce((s,c)=>s+(c===null?0:bits(c)),0),
  chartNegativeAssigned:v.filter(c=>c!==null&&c<0).length,
  leftExpansionTermsLower:knownLeft,leftExpansionTermsUpper:upperLeft,rightExpansionTermsLower:knownRight,rightExpansionTermsUpper:upperRight,
  naiveNormalizationCostLower:knownLeft+knownRight,naiveNormalizationCostUpper:upperLeft+upperRight};
}
for(const [input,output,partial] of [["candidate-inputs.jsonl","candidate-syntax-cost-inputs.jsonl",false],["frontier-inputs.jsonl","frontier-syntax-cost-inputs.jsonl",true]]){
 const rows=await read(input),res=rows.map(r=>{const v=partial?[...r.prefix,r.candidate,...Array(5-r.nextCoefficient).fill(null)]:r.coefficients;return {id:r.id,caseId:r.caseId,...features(C.get(r.caseId),v)}});
 await fs.writeFile(resolve(out,output),res.map(JSON.stringify).join("\n")+"\n");
 console.log(JSON.stringify({input,output,rows:res.length}));
}

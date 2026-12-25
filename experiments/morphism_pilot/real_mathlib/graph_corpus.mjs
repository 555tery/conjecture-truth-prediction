import { writeFile, mkdir } from "node:fs/promises";
import { resolve } from "node:path";
import { cases as group } from "./torsor_cases.mjs";
import { cases as lattice } from "./lattice_cases.mjs";
import { cases as metric } from "./metric_cases.mjs";

const dir=resolve(process.argv[2]??"/tmp/mathlib-morphism-report");
await mkdir(dir,{recursive:true});
const sourceRoots={
 "group-action":["MulAction.mk"],
 "group-torsor":["Torsor.mk"],
 "bool-implication-inf":["SemilatticeInf.mk"],
 "bool-implication-sup":["SemilatticeSup.mk"],
 "set-inclusion-inf":["SemilatticeInf.mk"],
 "set-inclusion-sup":["SemilatticeSup.mk"],
 "nat-divisibility-inf":["SemilatticeInf.mk"],
 "nat-divisibility-sup":["SemilatticeSup.mk"],
 "set-boolean-ring":["BooleanRing.mk"],
 "three-coordinate-feature-metrics":["PseudoMetricSpace.mk"]
};
const family=c=>c.id.includes("bool-implication")||c.id.includes("set-inclusion")||c.id==="set-boolean-ring"?"boolean-set-algebra":c.family;
function renderWord(w){return w.map(i=>i>0?i===1?"x":"y":i===-1?"x⁻¹":"y⁻¹").reduce((a,b)=>"("+a+" * "+b+")")}
const report=[];
let declarations="import Mathlib\n\nnoncomputable section\nopen Classical\n";
for(const c of [...group(),...lattice(),...metric()]){
  for(const cand of c.candidates){
    const ns="PilotCandidate.C"+report.length;
    let defs=[],names=[];
    if(cand.mapping){
      for(const name of ["action","division"]){
        if(!cand.mapping[name])continue;
        defs.push(`def ${name} {G : Type*} [Group G] (x y : G) : G := ${renderWord(cand.mapping[name])}`);
        names.push(name);
      }
    }else{
      for(const line of cand.code.split("\n")){
        if(/^abbrev Point\b/.test(line))defs.push(line);
        const m=line.match(/^def (op|plus|times)\b/);
        if(m){names.push(m[1]);defs.push(line);}
      }
    }
    if(!names.length)throw Error("missing candidate operations "+c.id+" "+cand.id);
    declarations+=`\nnamespace ${ns}\n${defs.join("\n")}\nend ${ns}\n`;
    report.push({caseId:c.id,id:cand.id,family:family(c),candidateRoots:names.map(n=>ns+"."+n),sourceRoots:sourceRoots[c.id]});
  }
}
declarations+="\nend\n";
const roots=[...new Set(report.flatMap(r=>[...r.candidateRoots,...r.sourceRoots]))];
await writeFile(resolve(dir,"CandidateGraphDefs.lean"),declarations);
await writeFile(resolve(dir,"corpus-index.json"),JSON.stringify(report,null,2)+"\n");
await writeFile(resolve(dir,"corpus-roots.txt"),roots.join("\n")+"\n");
console.log("Candidate operation definitions",report.length,"roots",roots.length);

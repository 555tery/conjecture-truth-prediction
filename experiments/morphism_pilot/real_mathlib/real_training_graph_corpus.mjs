import { mkdir, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { cases as dfa, machineDefs, candidateDefs as dfaDefs } from "./dfa_cases.mjs";
import { cases as graph, dataDefs, candidateDefs as graphDefs } from "./graph_hom_cases.mjs";
const dir=resolve(process.argv[2]??"/tmp/real-training-corpus");
await mkdir(dir,{recursive:true});
const records=[];
let declarations="import Mathlib\n\n";
const DFA_CONTEXT=["DFA","DFA.step","DFA.start","DFA.accept","DFA.evalFrom","DFA.evalFrom_cons",
  "DFA.evalFrom_of_append","DFA.eval","DFA.accepts","DFA.mem_accepts","List.map","List.foldl"];
const GRAPH_CONTEXT=["SimpleGraph","SimpleGraph.Adj","SimpleGraph.Reachable","SimpleGraph.Reachable.refl",
  "SimpleGraph.Reachable.trans","SimpleGraph.Hom","SimpleGraph.Hom.map_adj","RelHom.toFun","RelHom.map_rel'"];
let caseNo=0;
for(const c of [...dfa(),...graph()]) {
  const d=c.family==="finite-dfa-interpretation",ns="TrainingData.C"+caseNo++;
  // Only pure finite table/function data. No actual witness, certificate or refutation declarations.
  declarations+=`namespace ${ns}\n${d?machineDefs(c.source,c.target):dataDefs(c.source,c.target)}\nend ${ns}\n\n`;
  const sourceValues=(d?["sourceStep","sourceAccept","source"]:["sourceAdj"]).map(x=>ns+"."+x);
  const targetData=(d?["targetStep","targetAccept","target"]:["targetAdj"]).map(x=>ns+"."+x);
  const sourceRoots=[...new Set([...sourceValues,...(d?DFA_CONTEXT:GRAPH_CONTEXT),
    ...c.sourceTheorems,...(d?["DFA.comap","DFA.reindex"]:[])])];
  for(const [i,cand] of c.candidates.entries()) {
    const cn=ns+".Candidate"+i;
    declarations+=`namespace ${cn}\n${d?dfaDefs(cand.alphabet,cand.state):graphDefs(c.source,c.target,cand.mapping)}\nend ${cn}\n\n`;
    const maps=d?[
      {sourceBinder:{name:"DFA.comap",explicit:0},target:cn+".alphabetMap"},
      {sourceBinder:{name:"DFA.reindex",explicit:0},target:cn+".stateMap",targetExtras:[cn+".stateInv"]}
    ]:[{sourceSymbol:"RelHom.toFun",target:cn+".mapPoint"}];
    const targetValues=[...targetData,...(d?[cn+".stateInv"]:[])];
    const targetRoots=[...new Set([...targetValues,...maps.map(m=>m.target),...(d?DFA_CONTEXT:GRAPH_CONTEXT)])];
    records.push({caseId:c.id,id:cand.id,family:c.family,split:c.split,sourceRoots,sourceValues,targetRoots,targetValues,maps});
  }
}
const roots=[...new Set(records.flatMap(r=>[...r.sourceRoots,...r.targetRoots]))];
const valueRoots=[...new Set(records.flatMap(r=>[...r.sourceValues,...r.targetValues,...r.maps.map(m=>m.target)]))];
await writeFile(resolve(dir,"TrainingGraphDefs.lean"),declarations);
await writeFile(resolve(dir,"training-index.json"),JSON.stringify(records,null,2)+"\n");
await writeFile(resolve(dir,"training-roots.txt"),roots.join("\n")+"\n");
await writeFile(resolve(dir,"training-value-roots.txt"),valueRoots.join("\n")+"\n");
console.log("training rows",records.length,"roots",roots.length,"pure data values",valueRoots.length);

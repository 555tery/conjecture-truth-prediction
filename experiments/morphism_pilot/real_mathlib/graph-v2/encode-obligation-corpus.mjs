import fs from "node:fs";
import {encodeObligationDAG as encode} from "./encode-obligation-dag.mjs";
for(const path of process.argv.slice(2)){
  if(!path.endsWith(".jsonl"))throw Error("expected JSONL");
  const out=path.replace(/\.jsonl$/, ".encoded.jsonl");
  const rows=fs.readFileSync(path,"utf8").trim().split("\n").filter(Boolean).map(x=>JSON.stringify(encode(JSON.parse(x))));
  fs.writeFileSync(out,rows.join("\n")+"\n");
}

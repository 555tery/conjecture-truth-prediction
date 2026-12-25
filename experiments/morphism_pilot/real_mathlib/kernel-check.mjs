import { spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdir, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { resolve, join } from "node:path";
import { performance } from "node:perf_hooks";

const trustedAxioms = new Set(["propext", "Classical.choice", "Quot.sound"]);
const defaults = ["rfl", "intros; rfl", "intros; simp", "intros; aesop",
  "intros; omega", "intros; ring", "intros; group", "intros; abel",
  "intros; grind", "exact?"];
const safeId = /^[A-Za-z][A-Za-z0-9_]*$/;

function run(command, args, cwd, timeoutMs) {
  return new Promise(resolveResult => {
    const start = performance.now();
    const child = spawn(command, args, {cwd, detached: process.platform !== "win32",
      stdio:["ignore","pipe","pipe"]});
    let stdout = "", stderr = "", timedOut = false, finished = false;
    child.stdout.on("data", chunk => {stdout += chunk;});
    child.stderr.on("data", chunk => {stderr += chunk;});
    const result = (code, signal, error) => {
      if (finished) return;
      finished = true; clearTimeout(timer);
      resolveResult({code, signal, error, timedOut, stdout, stderr,
        elapsedMs:performance.now()-start});
    };
    const timer = setTimeout(() => {
      timedOut = true;
      try {
        if (process.platform !== "win32") process.kill(-child.pid, "SIGKILL");
        else child.kill("SIGKILL");
      } catch {}
    }, timeoutMs);
    child.on("error", err => result(null, null, err.message));
    child.on("close", (code, signal) => result(code, signal, null));
  });
}

function snippet(s) {
  if (typeof s !== "string" || !s.trim()) throw new Error("empty Lean fragment");
  if (/\b(sorry|admit|sorryAx)\b/u.test(s)) throw new Error("forbidden proof placeholder");
  return s;
}

function term(s) { return "(" + snippet(s) + ")"; }

function proofs(tactics) {
  if (!tactics.length) throw new Error("no tactics");
  return "by\n  first\n" + tactics.map(t =>
    "  | (" + snippet(t) + "; done)").join("\n");
}

export function renderRequest(request) {
  if (typeof request.code === "string") {
    const source = snippet(request.code).trim();
    const checks = request.checks ?? ["MorphismPilot.certificate"];
    if (!checks.length || checks.some(x=>!/^\w+(?:\.\w+)*$/.test(x)))
      throw new Error("invalid certificate names");
    return {source:source+"\n\n"+checks.map(n=>"#print axioms "+n).join("\n")+"\n", checks};
  }
  const carrier = term(request.carrier);
  const binders = request.binders ? snippet(request.binders) : "";
  const decls = [];
  const checks = [];
  const names = new Set();
  const reserve = name => {
    if (!safeId.test(name) || names.has(name)) throw new Error("bad or duplicate identifier: " + name);
    names.add(name); return name;
  };
  for (const op of request.operations ?? []) {
    const name = reserve(op.name);
    const type = op.type ? snippet(op.type).replaceAll("$carrier", carrier) :
      carrier + " → " + carrier + " → " + carrier;
    decls.push("def " + name + " " + binders + " : " + type + " := " +
      term(op.term).replaceAll("$carrier", carrier));
    checks.push(name);
  }
  for (const law of request.laws ?? []) {
    const name = reserve(law.name);
    const goal = snippet(law.statement).replaceAll("$carrier", carrier);
    const tacticList = law.tactics ?? request.tactics ?? defaults;
    const proof = law.proof ? snippet(law.proof) : proofs(tacticList);
    decls.push("theorem " + name + " " + binders + " : " + goal + " := " + proof);
    checks.push(name);
  }
  for (const witness of request.structures ?? []) {
    const name = reserve(witness.name);
    decls.push("def " + name + " " + binders + " : " +
      snippet(witness.type).replaceAll("$carrier", carrier) + " := " +
      snippet(witness.term).replaceAll("$carrier", carrier));
    checks.push(name);
  }
  if (!(request.laws?.length || request.structures?.length)) throw new Error("no obligations");
  const imports = request.imports ?? ["Mathlib"];
  if (imports.some(s=>!/^\w+(?:\.\w+)*$/.test(s))) throw new Error("invalid import");
  const options = request.heartbeats ?? 300000;
  if (!Number.isInteger(options) || options < 1) throw new Error("invalid heartbeats");
  return {
    source: imports.map(s=>"import "+s).join("\n")+"\n\n"+
      "set_option warningAsError true\nset_option maxHeartbeats "+options+
      "\n\nnamespace MorphismPilot\n\n"+decls.join("\n\n")+
      "\n\nend MorphismPilot\n\n"+checks.map(n=>"#print axioms MorphismPilot."+n).join("\n")+"\n",
    checks: checks.map(n=>"MorphismPilot."+n)
  };
}

function axiomAudit(output, checks) {
  const rows = new Map();
  for (const line of output.split(/\r?\n/)) {
    const m = line.match(/['`]?([A-Za-z][A-Za-z0-9_.]*)['`]? (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)/);
    if (m) rows.set(m[1],
      m[2] ? m[2].split(",").map(a=>a.trim()) : []);
  }
  return {complete:checks.every(n=>rows.has(n)),
    forbidden:[...new Set([...rows.values()].flat())].filter(a=>!trustedAxioms.has(a)),
    declarations:Object.fromEntries(rows)};
}

export async function checkCandidate(request, {project=".", certificates="./certificates",
  timeoutMs=12000, expectedToolchain="4.37.0", skipVersionCheck=false}={}) {
  const cwd = resolve(project);
  const {source,checks} = renderRequest(request);
  const sha256 = createHash("sha256").update(source).digest("hex");
  let toolchain, version;
  if (!skipVersionCheck) {
    toolchain = (await readFile(join(cwd,"lean-toolchain"),"utf8")).trim();
    if (toolchain !== "leanprover/lean4:v"+expectedToolchain)
      throw new Error("project toolchain mismatch: "+toolchain);
    const result = await run("lake",["env","lean","--version"],cwd,timeoutMs);
    version = result.stdout.trim();
    if (result.code !== 0 || !version.includes("version "+expectedToolchain+","))
      throw new Error("Lean version mismatch: "+version+" "+result.stderr);
  }
  const temp = await mkdtemp(join(tmpdir(),"morphism-candidate-"));
  const file = join(temp,"Candidate.lean");
  try {
    await writeFile(file, source, "utf8");
    const result = await run("lake",["env","lean",file],cwd,timeoutMs);
    const output = result.stdout+"\n"+result.stderr;
    const audit = axiomAudit(output,checks);
    const explicitBad = /\b(sorryAx|declaration uses 'sorry')\b/.test(output);
    const success = result.code===0 && !result.timedOut && audit.complete &&
      !audit.forbidden.length && !explicitBad;
    let certificate = null;
    if (success) {
      const dir = resolve(certificates);
      await mkdir(dir,{recursive:true});
      certificate = join(dir,sha256+".lean");
      await writeFile(certificate,source,"utf8");
      await writeFile(join(dir,sha256+".json"),JSON.stringify({sha256,toolchain,version,
        checks,audit,elapsedMs:result.elapsedMs},null,2)+"\n","utf8");
    }
    return {id:request.id??sha256,status:success?"success":"unknown",
      reason:success?null:result.timedOut?"timeout":result.code!==0?"lean-failed":
        !audit.complete?"missing-axiom-audit":"untrusted-axiom",
      sha256,certificate,toolchain,version,audit,...result};
  } finally {await rm(temp,{recursive:true,force:true});}
}

if(process.argv[1] && resolve(process.argv[1])===new URL(import.meta.url).pathname){
  const [file, project=".", certificates="./certificates", expectedToolchain="4.37.0"] = process.argv.slice(2);
  if (!file) throw new Error("usage: node kernel-check.mjs request.json [lake-project] [certificates] [version]");
  const request = JSON.parse(await readFile(file,"utf8"));
  const results = [];
  for (const item of Array.isArray(request)?request:[request]) {
    if (item.candidates) {
      for (const candidate of item.candidates)
        results.push({caseId:item.id,family:item.family,split:item.split,
          ...await checkCandidate(candidate,{project,certificates,expectedToolchain})});
    } else results.push(await checkCandidate(item,{project,certificates,expectedToolchain}));
  }
  console.log(JSON.stringify(Array.isArray(request)?results:results[0],null,2));
}


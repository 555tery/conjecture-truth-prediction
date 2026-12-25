import { readFile, writeFile } from "node:fs/promises";
import { resolve } from "node:path";
import { createHash } from "node:crypto";

function word(xs, args) {
  if (!Array.isArray(xs) || xs.some(i => !Number.isInteger(i) || i === 0 || Math.abs(i) > args.length))
    throw new Error("invalid signed word");
  if (!xs.length) return "(1 : G)";
  return xs.map(i => i > 0 ? "(" + args[i - 1] + ")" : "(" + args[-i - 1] + ")⁻¹")
    .reduce((a,b) => "(" + a + " * " + b + ")");
}

function same(a,b) { return JSON.stringify(a) === JSON.stringify(b); }
function pair(a) { return "(" + a.join(", ") + ")"; }
function branch(left,right) {
  return "      change " + left + " = " + right + "\n      first | rfl | group";
}

export function renderCandidate(carrier, match, witness, name) {
  if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(name)) throw new Error("invalid namespace");
  if (!["XG","GX"].includes(carrier)) throw new Error("unsupported carrier, not a negative result");
  const sorts = [...carrier], j = sorts.indexOf("G"), i = 1-j;
  if (!Array.isArray(match.a) || match.a.length !== 2 || match.a[i] !== null)
    throw new Error("invalid fixed label-coordinate action");
  const direction = same(match.a[j],[1,2]) ? "left" :
    same(match.a[j],[2,-1]) ? "right" : null;
  if (!direction) throw new Error("no supported regular coordinate witness");
  if (!witness || ![-1,j].includes(witness.activeGroup) || ![-1,1].includes(witness.sign))
    throw new Error("invalid seed witness");
  const act = (k,z) => sorts.map((s,idx)=>s === "X" ? z[idx] : word(match.a[idx],[k,z[idx]]));
  const marker = z => word(match.p,z.map((x,idx)=>sorts[idx] === "X" ? "mark ("+x+")" : x));
  const base = ["z.1","z.2"], actionOne = act("(1 : G)",base);
  const actionMul = act("(g * h)",base), actionNested = act("g",act("h",base));
  const actionG = act("g",base);
  const seed = sorts.map((s,idx)=>s==="X"?"x":(idx===witness.activeGroup?"mark x":"(1 : G)"));
  const coord = z => direction==="left"?z[j]:"("+z[j]+")⁻¹";
  const seedGoal = witness.sign===1?"mark x":"(mark x)⁻¹";
  const finalGeneration = witness.sign===1?"  exact hm":
    "  change mark x ∈ Subgroup.closure (Set.range (marker mark))\n  have hmInv := (Subgroup.closure (Set.range (marker mark))).inv_mem hm\n  rw [inv_inv] at hmInv\n  exact hmInv";
  const oneFields = [0,1].map(k=>"    ·\n"+branch(actionOne[k],base[k])).join("\n");
  const mulFields = [0,1].map(k=>"    ·\n"+branch(actionMul[k],actionNested[k])).join("\n");
  return `namespace ${name}

variable {G X : Type*} [Group G]

abbrev Carrier (X G : Type*) := ${sorts.join(" × ")}

def recoveredAction : MulAction G (Carrier X G) where
  smul g z := ${pair(actionG)}
  one_smul := by
    intro z
    apply Prod.ext
${oneFields}
  mul_smul := by
    intro g h z
    apply Prod.ext
${mulFields}

local instance : MulAction G (Carrier X G) := recoveredAction

def marker (mark : X → G) (z : Carrier X G) : G :=
  ${marker(base)}

theorem markerEquivariant (mark : X → G) (g : G) (z : Carrier X G) :
    marker mark (g • z) = g * marker mark z * g⁻¹ := by
  change ${marker(actionG)} = (g * ${marker(base)} * g⁻¹)
  first | rfl | group

def coord (z : Carrier X G) : G := ${coord(base)}

theorem coordEquiv (g : G) (z : Carrier X G) : coord (g • z) = g * coord z := by
  change ${coord(actionG)} = g * ${coord(base)}
  first | rfl | group

def seed (mark : X → G) (x : X) : Carrier X G := ${pair(seed)}

theorem seedMarker (mark : X → G) (x : X) : marker mark (seed mark x) = ${seedGoal} := by
  change ${marker(seed)} = ${seedGoal}
  first | rfl | group

theorem markerGenerates (mark : X → G) (hgen : Subgroup.closure (Set.range mark) = ⊤) :
    Subgroup.closure (Set.range (marker mark)) = ⊤ := by
  apply top_unique
  rw [← hgen]
  apply (Subgroup.closure_le _).2
  rintro g ⟨x, rfl⟩
  have hm : marker mark (seed mark x) ∈ Subgroup.closure (Set.range (marker mark)) :=
    Subgroup.subset_closure ⟨seed mark x, rfl⟩
  rw [seedMarker mark x] at hm
${finalGeneration}

def certifiedRack (mark : X → G) : Rack (Carrier X G) :=
  AugmentedRack.rackOf (marker mark) (markerEquivariant mark)

noncomputable def certificate [Nonempty X] (mark : X → G)
    (hgen : Subgroup.closure (Set.range mark) = ⊤) :
    G ≃* ↥(Subgroup.closure (Set.range (@Rack.act' (Carrier X G) (certifiedRack mark)))) := by
  letI : Nonempty (Carrier X G) := ⟨seed mark (Classical.choice (inferInstance : Nonempty X))⟩
  letI : FaithfulSMul G (Carrier X G) := AugmentedRack.faithfulOfCoord coord coordEquiv
  exact AugmentedRack.innerIso (marker mark) (markerEquivariant mark) (markerGenerates mark hgen)

theorem powerCertificate (mark : X → G) (n : ℕ) (hn : ∀ g : G, g ^ n = 1)
    (z : Carrier X G) : (@Rack.act' (Carrier X G) (certifiedRack mark) z)^n = 1 :=
  AugmentedRack.translation_pow (marker mark) (markerEquivariant mark) z n (hn (marker mark z))

end ${name}
`;
}

function normalizeRecord(record) {
  if (Array.isArray(record.matches)) {
    const rows = record.matches.map((m, index) => {
      const cert = m.certificate;
      if (!cert || !Array.isArray(cert.witnesses) || typeof cert.markedSeedGeneration !== "boolean")
        throw new Error("malformed flat certificate at match " + index);
      if (cert.markedSeedGeneration && (!cert.equivariant || !cert.regularCertified ||
          !cert.markerGeneratesG || !cert.witnesses.length))
        throw new Error("inconsistent positive certificate at match " + index);
      const {witnesses, ...flags} = cert;
      return {carrier:m.carrier, match:m, witnesses, flags, sourceIndex:index,
        eligible:cert.markedSeedGeneration, namePrefix:"BurnsideCandidate_flat_"+index};
    });
    if (record.counts !== undefined) {
      if (!Array.isArray(record.counts)) throw new Error("invalid carrier counts");
      const seen = new Set();
      for (const c of record.counts) {
        if (seen.has(c.carrier)) throw new Error("duplicate carrier count: "+c.carrier);
        seen.add(c.carrier);
        const here=rows.filter(r=>r.carrier===c.carrier);
        if (here.filter(r=>r.eligible).length !== c.markedSeedGeneration ||
            here.filter(r=>r.flags.markerGeneratesG).length !== c.markerGeneratesG)
          throw new Error("carrier count mismatch: "+c.carrier);
      }
      if (rows.some(r=>!seen.has(r.carrier))) throw new Error("unlisted carrier in matches");
    }
    return {format:"flat-certificate",rows,counts:record.counts??null};
  }
  if (Array.isArray(record.cases)) {
    const rows=[];
    for (const [ci,c] of record.cases.entries())
      for (const [mi,m] of (c.matches??[]).entries())
        rows.push({carrier:c.carrier,match:m,witnesses:m.witnesses??m.certificate?.witnesses??[],
          flags:m.certificate??null,sourceIndex:[ci,mi],
          eligible:m.certificate?.markedSeedGeneration!==false,namePrefix:"BurnsideCandidate_"+ci+"_"+mi});
    return {format:"legacy-grouped",rows,counts:record.counts??null};
  }
  throw new Error("invalid enumeration record");
}

export function emitCertificates(record) {
  const {format,rows,counts}=normalizeRecord(record);
  const accepted=[], unsupported=[];
  const summary={matches:rows.length,witnesses:0,eligibleMatches:0,
    eligibleWitnesses:0,emitted:0,unsupported:0};
  for (const r of rows) {
    summary.witnesses+=r.witnesses.length;
    if(r.eligible){summary.eligibleMatches++;summary.eligibleWitnesses+=r.witnesses.length;}
    for(const [wi,w] of r.witnesses.entries()) {
      const name=r.namePrefix+"_"+wi;
      const meta={name,carrier:r.carrier,action:r.match.a,marker:r.match.p,witness:w,
        sourceIndex:r.sourceIndex,witnessIndex:wi,certificateFlags:r.flags};
      if (!r.eligible) {
        unsupported.push({...meta,reason:"enumerator did not certify marked-seed generation"});
        continue;
      }
      try {
        const code=renderCandidate(r.carrier,r.match,w,name);
        accepted.push({...meta,sourceHash:createHash("sha256").update(code).digest("hex"),
          checks:["recoveredAction","markerEquivariant","coordEquiv","seedMarker","markerGenerates",
            "certifiedRack","certificate","powerCertificate"].map(s=>name+"."+s),code});
      } catch(e) { unsupported.push({...meta,reason:e.message}); }
    }
  }
  summary.emitted=accepted.length; summary.unsupported=unsupported.length;
  return {format,counts,summary,accepted,unsupported};
}

if (process.argv[1] && resolve(process.argv[1])===new URL(import.meta.url).pathname) {
  const [enumFile, verifierFile, outputFile] = process.argv.slice(2);
  if (!enumFile || !verifierFile || !outputFile)
    throw new Error("usage: node emit-burnside-certs.mjs enumeration.json AugmentedRackExtended.lean output.lean");
  const record=JSON.parse(await readFile(enumFile,"utf8"));
  const {format,counts,summary,accepted,unsupported}=emitCertificates(record);
  const prefix=await readFile(verifierFile,"utf8");
  const body=accepted.map(x=>x.code+"\n"+x.checks.map(n=>"#print axioms "+n).join("\n")+"\n").join("\n");
  await writeFile(outputFile,prefix+"\n"+body,"utf8");
  await writeFile(outputFile+".json",JSON.stringify({
    enumerationHash:createHash("sha256").update(await readFile(enumFile)).digest("hex"),
    format,counts,summary,accepted:accepted.map(({code,...rest})=>rest),unsupported
  },null,2)+"\n","utf8");
  console.log(JSON.stringify({format,...summary}));
}

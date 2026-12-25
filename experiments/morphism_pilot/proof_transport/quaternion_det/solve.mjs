import fs from "node:fs/promises";
import assert from "node:assert/strict";
import {performance} from "node:perf_hooks";
import {dirname,resolve} from "node:path";
import {fileURLToPath} from "node:url";
import {createHash} from "node:crypto";
const dir=dirname(fileURLToPath(import.meta.url));
const read=async n=>JSON.parse(await fs.readFile(resolve(dir,n),"utf8"));
const S=await read("source.json"),T=await read("target.json");
const range=n=>Array.from({length:n},(_,i)=>i);
const entry=[];
for(const i of range(4))for(const j of range(4))if(i!==j)for(const s of [-1,1])for(const t of [-1,1])entry.push({i,j,s,t});
const zero=[0,0],one=[1,0],equal=(u,v)=>u[0]===v[0]&&u[1]===v[1];
const cmul=(u,v)=>[u[0]*v[0]-u[1]*v[1],u[0]*v[1]+u[1]*v[0]];
const cadd=(u,v)=>[u[0]+v[0],u[1]+v[1]],csub=(u,v)=>[u[0]-v[0],u[1]-v[1]];
const cscale=(s,u)=>[s*u[0],s*u[1]];
const basis=i=>range(4).map(j=>Number(i===j));
const evalEntry=(e,x)=>[e.s*x[e.i],e.t*x[e.j]];
const repr=(xs,x)=>xs.map(e=>evalEntry(e,x));
const det=A=>csub(cmul(A[0],A[3]),cmul(A[1],A[2]));
const mmul=(A,B)=>range(2).flatMap(i=>range(2).map(j=>cadd(cmul(A[i*2],B[j]),cmul(A[i*2+1],B[j+2]))));
const pprod=(x,y)=>{const u=range(4).map(()=>0);for(let i=0;i<4;i++)for(let j=0;j<4;j++){const [k,s]=T.basisProducts[i][j];u[k]+=s*x[i]*y[j]}return u};
const diagonal=entry.filter(e=>equal(evalEntry(e,basis(0)),one)),off=entry.filter(e=>equal(evalEntry(e,basis(0)),zero));
const targetNorm=x=>x.reduce((s,v,i)=>s+T.normSquaredCoefficients[i]*v*v,0);
const accepted=[],rejected=[],afterDet=[];let checksD=0,checksH=0,afterUnit=0;
const t0=performance.now();
for(const a of diagonal)for(const b of off)for(const c of off)for(const d of diagonal){
 const xs=[a,b,c,d],B=range(4).map(i=>repr(xs,basis(i)));afterUnit++;
 let ok=true;
 for(let i=0;i<4&&ok;i++)for(let j=i;j<4&&ok;j++){
  checksD++;
  let v=csub(cmul(B[i][0],B[j][3]),cmul(B[i][1],B[j][2]));
  if(i!==j)v=cadd(v,csub(cmul(B[j][0],B[i][3]),cmul(B[j][1],B[i][2])));
  if(!equal(v,[i===j?T.normSquaredCoefficients[i]:0,0]))ok=false;
 }
 if(!ok)continue;
 afterDet.push(xs);
 let counter=null,localChecks=0;
 for(let i=0;i<4&&!counter;i++)for(let j=0;j<4&&!counter;j++){
  const [k,s]=T.basisProducts[i][j],left=B[k].map(v=>cscale(s,v)),right=mmul(B[i],B[j]);
  for(let z=0;z<4;z++){
   checksH++;localChecks++;
   if(!equal(left[z],right[z])){counter={x:i,y:j,row:z>>1,column:z&1,projection:left[z][0]!==right[z][0]?"re":"im",left:left[z],right:right[z]};break}
  }
 }
 if(counter)rejected.push({xs,counter,localChecks});else accepted.push({xs,localChecks});
}
const primaryMs=performance.now()-t0;
let independentDet=[],independentHom=[],auditChecks=0;
const detPoints=[...range(4).map(basis),...range(4).flatMap(i=>range(4).filter(j=>j>i).map(j=>range(4).map(k=>Number(k===i||k===j))))];
const basisPoints=range(4).map(basis);
for(const a of diagonal)for(const b of off)for(const c of off)for(const d of diagonal){
 const xs=[a,b,c,d];
 if(!detPoints.every(x=>{auditChecks++;return equal(det(repr(xs,x)),[targetNorm(x),0])}))continue;
 independentDet.push(xs);
 if(basisPoints.every(x=>basisPoints.every(y=>{auditChecks++;const A=repr(xs,pprod(x,y)),B=mmul(repr(xs,x),repr(xs,y));return A.every((v,i)=>equal(v,B[i]))})))independentHom.push(xs);
}
assert.deepEqual(afterDet,independentDet);assert.deepEqual(accepted.map(x=>x.xs),independentHom);
assert.equal(accepted.length,24);assert.equal(rejected.length,24);
const antiGood=rejected.filter(x=>basisPoints.every(u=>basisPoints.every(v=>{
  const A=repr(x.xs,pprod(u,v)),B=mmul(repr(x.xs,v),repr(x.xs,u));
  return A.every((z,i)=>equal(z,B[i]));
})));
assert.equal(antiGood.length,rejected.length);

const source=await fs.readFile(resolve(dir,"Source.lean"),"utf8"),target=await fs.readFile(resolve(dir,"Target.lean"),"utf8");
const pre="import Mathlib\n\n"+source.replace(/^import Mathlib\s*/,"")+"\n"+target.replace(/^import Mathlib\s*/,"");
const base=resolve(process.argv[2]??dir);await fs.mkdir(base,{recursive:true});
const certDir=resolve(base,"certificates");await fs.mkdir(certDir,{recursive:true});
const coord=["a","b","c","d"];
const expr=(e,v)=>"⟨"+(e.s===-1?"-":"")+v+"."+coord[e.i]+", "+(e.t===-1?"-":"")+v+"."+coord[e.j]+"⟩";
function reprLean(xs){
 return `def repr (x : FourSquareTarget.Point) : MatrixSource.Domain :=
  fun i j =>
    if i = 0 then
      if j = 0 then ${expr(xs[0],"x")} else ${expr(xs[1],"x")}
    else
      if j = 0 then ${expr(xs[2],"x")} else ${expr(xs[3],"x")}

`;
}
const simpMul="repr, FourSquareTarget.product, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im";
const simpDet="repr, FourSquareTarget.normSq, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im";
const rows=[];let id=0;
for(const a of accepted){
 const name="Positive"+String(++id).padStart(2,"0");
 const text=pre+"\nnamespace "+name+"\n\n"+reprLean(a.xs)+`theorem repr_mul (x y : FourSquareTarget.Point) :
    repr (FourSquareTarget.product x y) = repr x * repr y := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [${simpMul}] <;> ring

theorem repr_det (x : FourSquareTarget.Point) :
    Matrix.det (repr x) = (FourSquareTarget.normSq x : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [${simpDet}] <;> ring

theorem transported : FourSquareTarget.NormLaw := by
  intro x y
  apply Complex.ofReal_injective
  calc
    (FourSquareTarget.normSq (FourSquareTarget.product x y) : ℂ) =
        Matrix.det (repr (FourSquareTarget.product x y)) := (repr_det _).symm
    _ = Matrix.det (repr x * repr y) := congrArg Matrix.det (repr_mul x y)
    _ = Matrix.det (repr x) * Matrix.det (repr y) := Matrix.det_mul _ _
    _ = (FourSquareTarget.normSq x : ℂ) * (FourSquareTarget.normSq y : ℂ) := by simp only [repr_det]
    _ = ((FourSquareTarget.normSq x * FourSquareTarget.normSq y : ℝ) : ℂ) := by push_cast <;> ring

#print axioms transported

end ${name}
`;
 await fs.writeFile(resolve(certDir,name+".lean"),text);
 rows.push({name,kind:"positive",sourceTheorem:S.theorem,expressions:a.xs,coefficientChecks:a.localChecks});
}
id=0;
for(const a of rejected){
 const name="Negative"+String(++id).padStart(2,"0"),ct=a.counter;
 const p=i=>"⟨"+basis(i).join(", ")+"⟩";
 const text=pre+"\nnamespace "+name+"\n\n"+reprLean(a.xs)+`theorem repr_det (x : FourSquareTarget.Point) :
    Matrix.det (repr x) = (FourSquareTarget.normSq x : ℂ) := by
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    simp [${simpDet}] <;> ring

theorem refutation :
    ¬ (∀ x y : FourSquareTarget.Point,
      repr (FourSquareTarget.product x y) = repr x * repr y) := by
  intro h
  have he := congrArg (fun M : MatrixSource.Domain => (M ${ct.row} ${ct.column}).${ct.projection})
    (h ${p(ct.x)} ${p(ct.y)})
  norm_num [${simpMul}] at he

theorem repr_anti_mul (x y : FourSquareTarget.Point) :
    repr (FourSquareTarget.product x y) = repr y * repr x := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [${simpMul}] <;> ring

theorem transported_anti : FourSquareTarget.NormLaw := by
  intro x y
  apply Complex.ofReal_injective
  calc
    (FourSquareTarget.normSq (FourSquareTarget.product x y) : ℂ) =
        Matrix.det (repr (FourSquareTarget.product x y)) := (repr_det _).symm
    _ = Matrix.det (repr y * repr x) := congrArg Matrix.det (repr_anti_mul x y)
    _ = Matrix.det (repr y) * Matrix.det (repr x) := Matrix.det_mul _ _
    _ = (FourSquareTarget.normSq y : ℂ) * (FourSquareTarget.normSq x : ℂ) := by simp only [repr_det]
    _ = ((FourSquareTarget.normSq x * FourSquareTarget.normSq y : ℝ) : ℂ) := by push_cast <;> ring

#print axioms repr_det
#print axioms refutation
#print axioms repr_anti_mul
#print axioms transported_anti

end ${name}
`;
 await fs.writeFile(resolve(certDir,name+".lean"),text);
 rows.push({name,kind:"negative",strictHom:false,antiHom:true,normTransportViaOpposite:true,expressions:a.xs,counterexample:ct,coefficientChecks:a.localChecks});
}
const baseline=pre+`
namespace StockBaseline
theorem baseline : FourSquareTarget.NormLaw := by
  intro x y
  simp [FourSquareTarget.normSq, FourSquareTarget.product] <;> ring
#print axioms baseline
end StockBaseline
`;
await fs.writeFile(resolve(base,"StockBaseline.lean"),baseline);
const manifest={sourceTheorem:S.theorem,mathlib:S.mathlib,grammar:{entries:entry.length,completeMaps:(entry.length**4),unitalSurvivors:afterUnit,determinantSurvivors:afterDet.length},exactSymbolicOracle:{determinantCoefficientChecks:checksD,multiplicationMatrixCoefficientChecks:checksH,certifiedPositiveCandidates:accepted.length,refutedInGrammar:rejected.length,antiHomCandidates:antiGood.length,normTransportViaDirectOrOpposite:accepted.length+antiGood.length,milliseconds:primaryMs},independentSeparatingEvaluationAudit:{checks:auditChecks,determinantSurvivors:independentDet.length,multiplicationSurvivors:independentHom.length,agree:true},rows,sourceDependency:"Every positive transported proof explicitly calls Matrix.det_mul after an independent universally quantified repr_mul and repr_det symbolic algebra certificate.",leanCertificateStatus:"Generated; pending CI, candidate exact symbolic checks are distinct from Lean kernel status."};
await fs.writeFile(resolve(base,"report.json"),JSON.stringify(manifest,null,2)+"\n");
console.log(JSON.stringify({...manifest,rows:undefined}));

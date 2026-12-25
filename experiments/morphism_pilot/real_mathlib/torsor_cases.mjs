import { v, app, translate } from "../solver.mjs";
const x=v(0), y=v(1), z=v(2);
const f=(a,b)=>app("action",a,b), d=(a,b)=>app("division",a,b), m=(a,b)=>app("mul",a,b), e=app("one");
const law=(name,variables,left,right)=>({name,variables,left,right});
const sig=[{name:"action",arity:2},{name:"mul",arity:2},{name:"one",arity:0}];
const action={signature:sig,axioms:[law("one_smul",1,f(e,x),x),law("mul_smul",3,f(m(x,y),z),f(x,f(y,z)))]};
const torsor={signature:[...sig,{name:"division",arity:2}],axioms:[...action.axioms,law("sdiv_smul",2,f(d(x,y),y),x),law("smul_sdiv",2,d(f(x,y),y),x)]};
const actionWords=[[1,2], [2,-1], [1,2,-1], [-1,2]];
const divisionWords=[[1,-2], [-1,2], [-2,1], [2,-1]];
const fixed={mul:[1,2],one:[]};
function term(word,args) {
  return word.map(i=>i>0?args[i-1]:"("+args[-i-1]+")⁻¹").reduce((a,b)=>"("+a+" * "+b+")");
}
function check(th,mapping) {
  return th.axioms.every(a=>JSON.stringify(translate(a.left,mapping,false))===JSON.stringify(translate(a.right,mapping,false)));
}
function render(mapping,isTorsor){
  const a=(x,y)=>term(mapping.action,[x,y]);
  const q=(x,y)=>term(mapping.division,[x,y]);
  const type=isTorsor?"Torsor":"MulAction";
  const source=isTorsor?"sdiv_mul_sdiv_cancel":"inv_smul_smul";
  const result=isTorsor?`theorem certificate (p q r : G) :
    ${q("p","q")} * ${q("q","r")} = ${q("p","r")} :=
  @sdiv_mul_sdiv_cancel G G _ recovered p q r`:`theorem certificate (g p : G) :
    ${a("g⁻¹",a("g","p"))} = p :=
  @inv_smul_smul G G _ recovered g p`;
  return `import Mathlib.Algebra.Torsor.Defs
import Mathlib.Tactic.Group

namespace MorphismPilot
variable {G : Type*} [Group G]
def recovered : ${type} G G where
  smul := fun g p => ${a("g","p")}
  one_smul := by
    intro p
    change ${a("(1 : G)","p")} = p
    first | rfl | group
  mul_smul := by
    intro g h p
    change ${a("(g * h)","p")} = ${a("g",a("h","p"))}
    first | rfl | group${isTorsor?`
  nonempty := ⟨(1 : G)⟩
  sdiv := fun p q => ${q("p","q")}
  sdiv_smul' := by
    intro p r
    change ${a(q("p","r"),"r")} = p
    first | rfl | group
  smul_sdiv' := by
    intro g p
    change ${q(a("g","p"),"p")} = g
    first | rfl | group`:""}

${result}
end MorphismPilot
open Lean in
run_cmd do
  let some info := (← getEnv).find? \`MorphismPilot.certificate | throwError "missing certificate"
  let some proof := info.value? true | throwError "missing proof"
  unless proof.getUsedConstantsAsSet.contains \`${source} do
    throwError "source theorem not referenced"
  unless proof.getUsedConstantsAsSet.contains \`MorphismPilot.recovered do
    throwError "recovered bridge not referenced"
`;
}
function make(isTorsor) {
  const theory=isTorsor?torsor:action, candidates=[];
  for(const [i,act] of actionWords.entries()){
    for(const [j,div] of (isTorsor?divisionWords:[null]).entries()){
      const mapping={...fixed,action:act,...(div?{division:div}:{})};
      candidates.push({id:`a${i}-d${j}`,mapping,exactLabel:Number(check(theory,mapping)),checks:["MorphismPilot.recovered","MorphismPilot.certificate"],code:render(mapping,isTorsor)});
    }
  }
  return {id:isTorsor?"group-torsor":"group-action",family:"action-torsor",split:"held-out-extension",theory,options:{fixed,maxLength:3,abelian:false},candidates};
}
export function cases(){return [make(false),make(true)];}


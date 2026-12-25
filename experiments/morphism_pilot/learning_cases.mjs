import { v, app, rack, quandle, semigroup, commutativeSemigroup } from "./solver.mjs";

const [x, y, z, w, t] = Array.from({length: 5}, (_, i) => v(i));
const F = (a,b) => app("f",a,b);
const G = (a,b) => app("g",a,b);
const U = a => app("u",a);
const V = a => app("v",a);
const H = (a,b,c) => app("h",a,b,c);
const law = (name, variables, left,right) => ({name,variables,left,right});
const theory = (symbols, axioms) => ({signature:symbols.map(([name,arity])=>({name,arity})),axioms});
const one = [["f",2]];
const two = [["f",2],["g",2]];
const unary = [["u",1],["v",1]];
const mixed = [["f",2],["u",1]];
const ternary = [["h",3]];
const assoc = law("assoc",3,F(F(x,y),z),F(x,F(y,z)));
const comm = law("comm",2,F(x,y),F(y,x));
const idem = law("idem",1,F(x,x),x);
const gAssoc = law("g_assoc",3,G(G(x,y),z),G(x,G(y,z)));
const invol = law("invol",1,U(U(x)),x);
const endo = law("endo",2,U(F(x,y)),F(U(x),U(y)));
const anti = law("anti",2,U(F(x,y)),F(U(y),U(x)));
const interchange = law("interchange",4,F(G(x,y),G(z,w)),G(F(x,z),F(y,w)));
const matching = law("equal_ops",2,F(x,y),G(x,y));
const crossAssoc = law("cross_assoc",3,F(G(x,y),z),G(x,F(y,z)));
const unitLike = law("absorb",2,F(x,G(x,y)),x);
const heapLeft = law("heap_left",2,H(x,x,y),y);
const heapRight = law("heap_right",2,H(x,y,y),x);
const para = law("para_assoc",5,H(H(x,y,z),w,t),H(x,y,H(z,w,t)));
const heapSym = law("heap_sym",3,H(x,y,z),H(z,y,x));
const heapSwap = law("heap_swap",3,H(x,y,z),H(y,x,z));
const div1 = law("left_division",2,G(x,F(x,y)),y);
const div2 = law("left_division_inverse",2,F(x,G(x,y)),y);
const actComm = law("comm",2,app("act",x,y),app("act",y,x));

function permute(th, reverseArgs = false) {
  const aliases = new Map(th.signature.map(({name},i) => [name, "s"+(th.signature.length-i)]));
  const transform = node => {
    if ("variable" in node) return v(node.variable);
    const args = node.args.map(transform);
    return app(aliases.get(node.symbol), ...(reverseArgs ? args.slice().reverse() : args));
  };
  return {
    signature: th.signature.map(({name,arity})=>({name:aliases.get(name),arity})).reverse(),
    axioms: th.axioms.map((a,i)=>({...a,name:"a"+i,left:transform(a.left),right:transform(a.right)}))
  };
}

function cases() {
  const out=[];
  function add(id, family, split, th, abelianModes=[false,true], lengths=[3], augment=false) {
    for(const abelian of abelianModes) for(const maxLength of lengths) {
      const baseId=id+":"+(abelian?"abelian":"group")+":"+maxLength;
      out.push({id:baseId,baseId,presentationId:id,family,split,theory:th,options:{abelian,maxLength}});
      if(augment) out.push({id:baseId+":renamed-opposite",baseId,presentationId:id,family,split,theory:permute(th,true),options:{abelian,maxLength}});
    }
  }
  add("semigroup","semigroup","train",semigroup,[false,true],[3],true);
  add("commutative-semigroup","semigroup","train",commutativeSemigroup);
  add("band","semigroup","train",theory(one,[assoc,idem]));
  add("commutative-band","semigroup","train",theory(one,[assoc,comm,idem]));
  add("idempotent-magma","semigroup","train",theory(one,[idem]));
  add("unary-commute","unary-composition","train",theory(unary,[law("commute",1,U(V(x)),V(U(x)))]));
  add("unary-inverses","unary-composition","train",theory(unary,[law("left",1,U(V(x)),x),law("right",1,V(U(x)),x)]));
  add("unary-idempotents","unary-composition","train",theory(unary,[law("idem_u",1,U(U(x)),U(x)),law("idem_v",1,V(V(x)),V(x))]));
  add("involutive-endomorphism","unary-binary","train",theory(mixed,[invol,endo]));
  add("involutive-antimorphism","unary-binary","train",theory(mixed,[invol,anti]));
  add("involutive-endo-and-anti","unary-binary","train",theory(mixed,[invol,endo,anti,assoc]));
  add("involutive-idempotent-magma","unary-binary","train",theory(mixed,[invol,endo,idem]));
  add("interchange","interchange","validation",theory(two,[interchange]));
  add("same-op","interchange","validation",theory(two,[interchange,matching]));
  add("mixed-associative","interchange","validation",theory(two,[crossAssoc]));
  add("absorbing-interchange","interchange","validation",theory(two,[interchange,unitLike]));
  add("rack","rack-quandle-division","test",rack,[false,true],[3],true);
  add("quandle","rack-quandle-division","test",quandle);
  add("commutative-quandle","rack-quandle-division","test",{...quandle,axioms:[...quandle.axioms,actComm]});
  add("left-division-magma","rack-quandle-division","test",theory(two,[div1,div2]),[false,true],[3],true);
  add("idempotent-division","rack-quandle-division","test",theory(two,[div1,div2,idem]));
  add("commutative-idempotent-division","rack-quandle-division","test",theory(two,[div1,div2,idem,comm]));
  add("heap","heap","test",theory(ternary,[heapLeft,heapRight,para]),[false,true],[3,4],true);
  add("symmetric-heap","heap","test",theory(ternary,[heapLeft,heapRight,para,heapSym]));
  add("fully-symmetric-heap","heap","test",theory(ternary,[heapLeft,heapRight,para,heapSym,heapSwap]));
  return out;
}

export { cases };


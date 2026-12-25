import { words } from "./solver.mjs";

const own = (o, k) => Object.hasOwn(o, k);
const log = x => Math.log1p(x);
const sum = a => a.reduce((s, x) => s + x, 0);
const mean = a => a.length ? sum(a) / a.length : 0;
const max = a => a.length ? Math.max(...a) : 0;
const frac = (x, n) => n ? x / n : 0;
function pool(rows, n) {
  return [...Array.from({ length: n }, (_, j) => mean(rows.map(r => r[j]))),
          ...Array.from({ length: n }, (_, j) => max(rows.map(r => r[j])))];
}

function analyze(theory) {
  const ops = theory.signature.map(s => ({ ...s, occ: 0, depth: [], root: 0,
    first: 0, last: 0, self: 0, other: 0, repeatedVars: 0, ax: 0, imbalance: 0 }));
  const byName = new Map(ops.map(s => [s.name, s]));
  const pairs = [];
  const co = new Map(ops.map(s => [s.name, new Map()]));
  const axioms = theory.axioms.map(a => {
    function side(t) {
      const refs = new Map(), vars = new Map();
      let n = 0, depth = 0, apps = 0, repeat = 0;
      function visit(t, d, p, j) {
        n++; depth = Math.max(depth, d);
        if ("variable" in t) {
          vars.set(t.variable, (vars.get(t.variable) || 0) + 1);
          return;
        }
        apps++;
        const s = byName.get(t.symbol);
        refs.set(t.symbol, (refs.get(t.symbol) || 0) + 1);
        s.occ++; s.depth.push(d);
        if (!p) s.root++;
        else {
          if (j === 0) s.first++;
          if (j === p.args.length - 1) s.last++;
          if (p.symbol === t.symbol) s.self++; else s.other++;
        }
        const directVars = t.args.filter(c => "variable" in c).map(c => c.variable);
        const reps = directVars.length - new Set(directVars).size;
        s.repeatedVars += reps; repeat += reps;
        t.args.forEach((c, i) => visit(c, d + 1, t, i));
      }
      visit(t, 0, null, 0);
      return { refs, vars, n, depth, apps, repeat };
    }
    const l = side(a.left), r = side(a.right);
    const refs = [...new Set([...l.refs.keys(), ...r.refs.keys()])];
    for (const k of refs) {
      const s = byName.get(k);
      s.ax++; s.imbalance += Math.abs((l.refs.get(k) || 0) - (r.refs.get(k) || 0));
      for (const j of refs) {
        if (j !== k) co.get(k).set(j, (co.get(k).get(j) || 0) + 1);
      }
    }
    return { refs, features: [log(a.variables), log(l.n + r.n), log(Math.abs(l.n-r.n)),
      log(l.depth+r.depth), log(Math.abs(l.depth-r.depth)), log(l.apps+r.apps),
      log(refs.length), log([...l.refs.keys()].filter(k=>r.refs.has(k)).length),
      log(new Set([...l.vars.keys(),...r.vars.keys()]).size),
      log([...l.vars.keys()].filter(k=>r.vars.has(k)).length),
      log(sum([...new Set([...l.vars.keys(), ...r.vars.keys()])].map(k=>Math.abs((l.vars.get(k)||0)-(r.vars.get(k)||0))))),
      log(l.repeat+r.repeat)] };
  });
  for (let i=0;i<ops.length;i++) for (let j=i+1;j<ops.length;j++) {
    const n = co.get(ops[i].name).get(ops[j].name) || 0;
    if (n) pairs.push([ops[i],ops[j],n]);
  }
  return { ops, axioms, pairs };
}

function wordStats(w, arity) {
  const n = w.length, ex = exponent(w, arity);
  const a = w.map(Math.abs), signs = w.map(Math.sign);
  return [log(n), frac(signs.filter(s=>s>0).length,n),
    frac(new Set(a).size,arity), frac(a.filter(x=>x===1).length,n),
    frac(a.filter(x=>x===arity).length,n), frac(a[0]||0,arity), frac(a.at(-1)||0,arity),
    signs[0]||0, signs.at(-1)||0, Number(a[0]===a.at(-1)&&n>0),
    frac(signs.filter((s,i)=>i>0&&s!==signs[i-1]).length,n-1),
    frac(a.filter((x,i)=>i>0&&x===a[i-1]).length,n-1),
    log(sum(ex.map(Math.abs))), log(max(ex.map(Math.abs))), sum(ex),
    ex[0]||0, ex.at(-1)||0, frac(ex.filter(x=>x===0).length,arity)];
}
function exponent(w,a) {
  const x = Array(a).fill(0);
  for (const v of w) x[Math.abs(v)-1] += Math.sign(v);
  return x;
}

export function makeFeatures(theory, options = {}) {
  const {ops, axioms, pairs}=analyze(theory);
  const shape=pool(axioms.map(a=>a.features),12);
  const contexts=pool(ops.map(s=>[log(s.arity),log(s.occ),log(s.ax),log(s.imbalance),
    log(mean(s.depth)),log(max(s.depth)),frac(s.root,s.occ),frac(s.first,s.occ),
    frac(s.last,s.occ),frac(s.self,s.occ),frac(s.other,s.occ),frac(s.repeatedVars,s.occ)]),12);
  const base=[Number(!!options.abelian),log(options.maxLength??3),log(ops.length),log(axioms.length)];
  return mapping => {
    const assigned = ops.filter(s=>own(mapping,s.name));
    const stats = new Map(assigned.map(s=>[s.name,wordStats(mapping[s.name],s.arity)]));
    const dynamic=pool(assigned.map(s=>[log(s.arity),...stats.get(s.name)]),19);
    const relational=pool(pairs.map(([a,b,n])=>{
      const x=stats.get(a.name),y=stats.get(b.name);
      return [log(n),Number(!!x)+Number(!!y),Number(!!x&&!!y),
        x&&y?Math.abs(x[0]-y[0]):0,x&&y?Math.abs(x[1]-y[1]):0,
        x&&y?Math.abs(x[12]-y[12]):0,x&&y?Math.abs(x[14]-y[14]):0,
        x&&y?Number(x[7]===y[7]):0,x&&y?Number(x[8]===y[8]):0,
        frac(Math.min(a.occ,b.occ),Math.max(a.occ,b.occ))];
    }),10);
    const coverage=pool(ops.map(s=>{
      const w=stats.get(s.name);
      return [Number(!!w),w?log(s.occ):0,w?log(s.ax):0,w?log(s.imbalance):0,
        w?w[0]*frac(s.root,s.occ):0,w?w[1]*frac(s.self,s.occ):0,
        w?w[12]*frac(s.first,s.occ):0,w?w[13]*frac(s.last,s.occ):0];
    }),8);
    return [...base,frac(assigned.length,ops.length),...shape,...contexts,...dynamic,...relational,...coverage];
  };
}

function balanced(axiom, profiles) {
  const n=axiom.variables;
  function coeff(t) {
    if ("variable" in t) {
      const c=Array(n).fill(0); c[t.variable]=1; return c;
    }
    const m=profiles.get(t.symbol);
    const c=Array(n).fill(0);
    t.args.forEach((arg,i)=>{
      const x=coeff(arg);
      for(let j=0;j<n;j++) c[j]+=m[i]*x[j];
    });
    return c;
  }
  const a=coeff(axiom.left), b=coeff(axiom.right);
  return a.every((v,i)=>v===b[i]);
}

export function makeSymbolicScore(theory, options = {}) {
  const {maxLength=3,abelian=false,fixed={}}=options;
  const {ops,axioms}=analyze(theory);
  const arities=new Map(ops.map(s=>[s.name,s.arity]));
  const domain=new Map(ops.map(s=>{
    const ww=own(fixed,s.name)?[fixed[s.name]]:words(s.arity,maxLength,abelian);
    return [s.name,[...new Map(ww.map(w=>{
      const p=exponent(w,s.arity); return [p.join(","),p];
    })).values()]];
  }));
  const tables=axioms.map(({refs},i)=>{
    const axiom=theory.axioms[i];
    const sizes=refs.map(k=>domain.get(k).length);
    const count=sizes.reduce((a,b)=>a*b,1);
    if(refs.length>10||count>4096||count*2**refs.length>65536) return {refs,axiom,table:null};
    const table=Array.from({length:2**refs.length},()=>new Map());
    const profiles=new Map(), key=[];
    function enumerate(j) {
      if(j===refs.length) {
        if(!balanced(axiom,profiles)) return;
        for(let mask=0;mask<table.length;mask++) {
          const k=key.filter((_,idx)=>mask&(1<<idx)).join(";");
          table[mask].set(k,(table[mask].get(k)||0)+1);
        }
        return;
      }
      for(const p of domain.get(refs[j])) {
        profiles.set(refs[j],p); key[j]=p.join(",");
        enumerate(j+1);
      }
    }
    enumerate(0);
    return {refs,axiom,table,sizes};
  });
  return mapping=>{
    const profiles=new Map(Object.entries(mapping).map(([k,w])=>[k,exponent(w,arities.get(k))]));
    let bad=0, support=0;
    for(const {refs,axiom,table,sizes} of tables) {
      if(!table) {
        if(refs.every(k=>profiles.has(k))) {
          if(!balanced(axiom,profiles)) bad++;
        }
        continue;
      }
      let mask=0, key=[], denom=1;
      refs.forEach((k,i)=>{
        if(profiles.has(k)) { mask|=1<<i; key.push(profiles.get(k).join(",")); }
        else denom*=sizes[i];
      });
      const n=table[mask].get(key.join(";"))||0;
      if(!n) bad++;
      else support+=Math.log(n/denom);
    }
    return -1000000*bad+support-Math.log1p(sum(Object.values(mapping).map(w=>w.length)))*1e-3;
  };
}


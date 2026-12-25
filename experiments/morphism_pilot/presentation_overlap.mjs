import {cases} from './learning_cases.mjs';
import {generated} from './coupled_benchmark.mjs';
import {expandedCases} from './expanded_sibling_benchmark.mjs';
import {regretCases} from './regret-fixtures.mjs';
const perms=a=>a.length===0?[[]]:a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(t=>[x,...t]));
function forms(th,argPerms){
 const sig=[...th.signature].sort((a,b)=>a.arity-b.arity||a.name.localeCompare(b.name));
 const n=sig.length, allowed=perms([...Array(n).keys()]).filter(p=>p.every((x,i)=>sig[x].arity===sig[i].arity));
 const forms=[];
 for(const names of allowed){
   const transform=new Map();
   const visit=(i)=>{
     if(i===n){
       function law(q,rev){let vs=new Map();function walk(t){if('variable' in t){if(!vs.has(t.variable))vs.set(t.variable,vs.size);return ['v',vs.get(t.variable)]}const [name,p]=transform.get(t.symbol);return [name,...p.map(i=>walk(t.args[i]))]}
         const a=walk(rev?q.right:q.left),b=walk(rev?q.left:q.right);return JSON.stringify([a,b]);}
       const laws=th.axioms.map(q=>[law(q,false),law(q,true)].sort()[0]).sort();
       forms.push(JSON.stringify([sig.map(s=>s.arity),[...new Set(laws)]]));
       return;
     }
     const a=sig[i].arity,p=Array.from({length:a},(_,j)=>j);
     for(const q of argPerms?perms(p):[p]){transform.set(sig[i].name,['op'+names[i],q]);visit(i+1)}
   };visit(0);
 }
 return [...new Set(forms)].sort();
}
function audit(train,test){
 const results={trainCount:train.length,testCount:test.length,alpha:[],argumentPermutation:[]};
 for(const args of [false,true]){
   const key=args?'argumentPermutation':'alpha',by=new Map();
   for(const t of train){let k=forms(t.theory,args)[0];if(!by.has(k))by.set(k,[]);by.get(k).push(t.id)}
   for(const t of test){const k=forms(t.theory,args)[0];if(by.has(k))results[key].push({test:t.id,train:by.get(k)})}
 }
 return results;
}
const old=cases(),exp=expandedCases(),reg=regretCases();
const convert=c=>({...c,options:{abelian:false,maxLength:c.L}});
let a=generated().all.map(convert);
// The second coupled corpus uses identical generator and fresh deterministic seeds.
const b=generated(9100,173).all.map(convert);
const out={
 original:audit(old.filter(c=>c.split==='train'),old.filter(c=>c.split==='test')),
 coupled:audit(old.filter(c=>c.split==='train'),a),
 coupledNew:audit(old.filter(c=>c.split==='train'),b),
 expanded:audit(exp.filter(c=>c.split==='train'),exp.filter(c=>c.split==='test')),
 regret:audit(reg.filter(c=>c.split==='train'),reg.filter(c=>c.split==='test'))
};
console.log(JSON.stringify(out,null,2));

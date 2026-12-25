import fs from 'node:fs';
import crypto from 'node:crypto';
import {encodeDeclarationDAG} from './encode-declaration-dag.mjs';
import {encodeObligationDAG} from './encode-obligation-dag.mjs';
function shuffle(a,r){for(let i=a.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}
let seed=58291;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)|0;return(seed>>>0)/4294967296};
function alias(d){
 const no=shuffle(d.nodes.map((_,i)=>i),rnd),so=shuffle(d.symbols.map((_,i)=>i),rnd);
 const nm=no.reduce((x,k,i)=>(x[k]=i,x),[]),sm=so.reduce((x,k,i)=>(x[k]=i,x),[]);
 const mapN=(n)=>{let [t,...a]=n;let f=j=>a[j]=nm[a[j]];
 switch(t){case 'sort':case 'levelSucc':f(0);break;case 'app':case 'levelMax':case 'levelIMax':f(0);f(1);break;
 case 'lam':case 'forall':f(1);f(2);break;case 'let':f(1);f(2);f(3);break;
 case 'const':a[0]=sm[a[0]];a[1]=a[1].map(x=>nm[x]);break;case 'proj':a[0]=sm[a[0]];f(2);break}
 return[t,...a]};
 const r=d.schema==='lean-expr-dag-v1'?{roots:shuffle(d.roots.map(i=>sm[i]),rnd)}:{rootRecords:shuffle(d.rootRecords.map(r=>({...r,expr:nm[r.expr]})),rnd)};
 return [{...d,...r,nodes:no.map(i=>mapN(d.nodes[i])),symbols:so.map(i=>({...d.symbols[i],type:d.symbols[i].type==null?null:nm[d.symbols[i].type],value:d.symbols[i].value==null?null:nm[d.symbols[i].value]}))},sm];
}
const edgeKey=e=>e.kind+':'+(e.index??'');
function iso(a,b,sm){
 const map=new Map(),rev=new Map(),todo=[];
 const adj=g=>{let q=Array.from({length:g.nodes.length},()=>[]);for(let e of g.edges)q[e.a].push(e);return q};
 const aa=adj(a),bb=adj(b);
 function put(x,y){if(map.has(x)){if(map.get(x)!==y)throw Error('sharing mismatch');return}if(rev.has(y))throw Error('noninjective');map.set(x,y);rev.set(y,x);todo.push([x,y])}
 put(a.root,b.root);for(let i=0;i<sm.length;i++)put(a.symbols[i],b.symbols[sm[i]]);
 if(a.rootIds)for(const n of a.rootIds)put(n,b.rootIds.find(m=>a.nodes[n].role===b.nodes[m].role));
 while(todo.length){const[x,y]=todo.pop();if(JSON.stringify(a.nodes[x])!==JSON.stringify(b.nodes[y]))throw Error('node attrs');const ae=aa[x],be=bb[y];
 if(ae.length!==be.length)throw Error('degree');
 for(let e of ae){let c=be.filter(z=>edgeKey(z)===edgeKey(e));if(map.has(e.b))c=c.filter(z=>z.b===map.get(e.b));if(c.length!==1)throw Error('ambiguous iso');put(e.b,c[0].b)}
 }
 if(map.size!==a.nodes.length||map.size!==b.nodes.length)throw Error('unmapped');
 const bag=arr=>{const m=new Map();for(const x of arr)m.set(x,(m.get(x)??0)+1);return m};
 const A=bag(a.edges.map(e=>JSON.stringify([map.get(e.a),map.get(e.b),edgeKey(e)]))),B=bag(b.edges.map(e=>JSON.stringify([e.a,e.b,edgeKey(e)])));
 if(A.size!==B.size||[...A].some(([k,v])=>B.get(k)!==v))throw Error('edge multiset mismatch');
}
for(const path of process.argv.slice(2)){
 const raw=fs.readFileSync(path);const inputs=path.endsWith('.jsonl')?raw.toString().trim().split('\n').filter(Boolean).map(JSON.parse):[JSON.parse(raw)];
 if(!inputs.length)throw Error('empty real graph fixture');
 const out={file:path,sha256:crypto.createHash('sha256').update(raw).digest('hex'),records:inputs.length,rawNodes:0,encodedNodes:0,edges:0,aliases:0,sharedConstants:0};
 for(const d of inputs){const dec=d.schema==='lean-expr-dag-v1',build=x=>dec?encodeDeclarationDAG(x,'source'):encodeObligationDAG(x),a=build(d);
  out.rawNodes+=d.nodes.length;out.encodedNodes+=a.nodes.length;out.edges+=a.edges.length;
  if(!dec){let g=new Set(a.edges.filter(e=>e.kind==='constantRef'&&a.nodes[e.a].role==='goal').map(e=>e.b));let c=new Set(a.edges.filter(e=>e.kind==='constantRef'&&a.nodes[e.a].role==='candidate').map(e=>e.b));out.sharedConstants+=[...g].filter(x=>c.has(x)).length;}
  for(let k=0;k<(dec?50:5);k++){let [p,sm]=alias(d);iso(a,build(p),sm);out.aliases++}
 }
 console.log(JSON.stringify(out));
}

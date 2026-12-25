import {encodeDeclarationDAG} from "./encode-declaration-dag.mjs";
const D={schema:"lean-expr-dag-v1",maxDepth:1,definitionValues:false,roots:[0,1,2],symbols:[
{type:5,value:null,depth:0,kind:"theorem",universeArity:1},
{type:7,value:null,depth:0,kind:"theorem",universeArity:1},
{type:9,value:null,depth:0,kind:"theorem",universeArity:1}
],nodes:[
["levelParam",0],["sort",0],["bvar",0],["bvar",1],["forall","explicit",2,3],["forall","explicit",1,4],
["forall","implicit",2,3],["forall","explicit",1,6],["const",0,[0]],["app",8,5]
]};
const build=(d)=>encodeDeclarationDAG(d,"source"),A=build(D);
const bvar0=A.nodes.map((n,i)=>[n,i]).filter(([n,i])=>n.tag==="bvar"&&n.index===0);
const bRefs=bvar0.map(([n,i])=>A.edges.find(e=>e.a===i&&e.kind==="binderRef").b);
if(new Set(bRefs).size<2)throw Error("binder conflation");
const univRefs=A.edges.filter(e=>e.kind==="universeRef").map(e=>e.b);
if(new Set(univRefs).size!==3)throw Error("universe scope conflation");
function shuffle(a,r){for(let i=a.length-1;i>0;i--){let j=Math.floor(r()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}
let seed=58291;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)|0;return(seed>>>0)/4294967296};
function alias(d){
 const no=shuffle(d.nodes.map((_,i)=>i),rnd),so=shuffle(d.symbols.map((_,i)=>i),rnd);const nm=no.reduce((x,k,i)=>(x[k]=i,x),[]),sm=so.reduce((x,k,i)=>(x[k]=i,x),[]);
 const mapN=(n)=>{let [t,...a]=n;let f=j=>a[j]=nm[a[j]];
 switch(t){case "sort":case "levelSucc":f(0);break;case "app":case "levelMax":case "levelIMax":f(0);f(1);break;
 case "lam":case "forall":f(1);f(2);break;case "let":f(1);f(2);f(3);break;
 case "const":a[0]=sm[a[0]];a[1]=a[1].map(x=>nm[x]);break;case "proj":a[0]=sm[a[0]];f(2);break}
 return[t,...a]};
 return [{...d,roots:shuffle(d.roots.map(i=>sm[i]),rnd),nodes:no.map(i=>mapN(d.nodes[i])),symbols:so.map(i=>({...d.symbols[i],type:nm[d.symbols[i].type]}))},sm];
}
const edgeKey=e=>e.kind+":"+(e.index??"");
function iso(a,b,sm){
 const map=new Map(),rev=new Map(),todo=[];
 function put(x,y){if(map.has(x)){if(map.get(x)!==y)throw Error("sharing mismatch");return}if(rev.has(y))throw Error("noninjective");map.set(x,y);rev.set(y,x);todo.push([x,y])}
 put(a.root,b.root);for(let i=0;i<sm.length;i++)put(a.symbols[i],b.symbols[sm[i]]);
 while(todo.length){const[x,y]=todo.pop();if(JSON.stringify(a.nodes[x])!==JSON.stringify(b.nodes[y]))throw Error("node attrs");const ae=a.edges.filter(e=>e.a===x),be=b.edges.filter(e=>e.a===y);
 if(ae.length!==be.length)throw Error("degree");
 for(let e of ae){let c=be.filter(z=>edgeKey(z)===edgeKey(e));if(map.has(e.b))c=c.filter(z=>z.b===map.get(e.b));if(c.length!==1)throw Error("ambiguous iso");put(e.b,c[0].b)}
 }
 if(map.size!==a.nodes.length||map.size!==b.nodes.length)throw Error("unmapped");
 const M=new Set(a.edges.map(e=>JSON.stringify([map.get(e.a),map.get(e.b),edgeKey(e)])));const B=new Set(b.edges.map(e=>JSON.stringify([e.a,e.b,edgeKey(e)])));
 if(M.size!==B.size||[...M].some(x=>!B.has(x)))throw Error("edge mismatch");
}
for(let k=0;k<100;k++){let [d,sm]=alias(D);iso(A,build(d),sm)}
let rejected=0;try{build({...D,symbols:[{type:2,kind:"theorem",universeArity:0}],roots:[0]})}catch(e){rejected++}
try{build({...D,symbols:D.symbols.map((s,i)=>i===0?{...s,value:5}:s)})}catch(e){rejected++}
if(rejected!==2)throw Error("scope/value guard");
console.log(JSON.stringify({aliases:100,exactGraphIso:100,nodes:A.nodes.length,edges:A.edges.length,distinctBvarBinders:new Set(bRefs).size,distinctUniverseBinders:new Set(univRefs).size,rejected,heldoutRead:false,training:false}));

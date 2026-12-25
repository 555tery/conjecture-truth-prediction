export function encodeDeclarationDAG(dag,role) {
 if(dag.schema!=="lean-expr-dag-v1"||!["source","target","context","candidate"].includes(role))throw Error("bad schema/role");
 const nodes=[],edges=[],memo=new Map(),symbols=[],universe=[];
 const add=(tag,attrs={})=>{let i=nodes.length;nodes.push({tag,role,...attrs});return i};
 const edge=(a,b,kind,index=undefined)=>edges.push(index===undefined?{a,b,kind}:{a,b,kind,index});
 const root=add("theory");
 for(const decl of dag.symbols){
  const k=add("declaration",{kind:decl.kind??"external",universeArity:decl.universeArity??0,depth:decl.depth});
  symbols.push(k);
  const us=[];for(let j=0;j<(decl.universeArity??0);j++){let u=add("universeParameter",{position:j});edge(k,u,"declUniverse",j);us.push(u)}universe.push(us);
 }
 dag.roots.forEach(i=>edge(root,symbols[i],"rootDeclaration"));
 function go(id,env,us){
  const key=JSON.stringify([id,env,us]);if(memo.has(key))return memo.get(key);
  const [tag,...a]=dag.nodes[id]??[];
  if(!tag)throw Error("bad Expr node");
  let attrs={};
  if(tag==="bvar")attrs.index=a[0];
  else if(tag==="nat")attrs.value=String(a[0]);
  else if(tag==="string")attrs.redacted=true;
  else if(tag==="proj")attrs.index=a[1];
  else if(tag==="lam"||tag==="forall")attrs.binderInfo=a[0];
  else if(tag==="let")attrs.nondep=!!a[0];
  const n=add(tag,attrs);memo.set(key,n);
  const e=(child,kind,index)=>edge(n,go(child,env,us),kind,index);
  switch(tag){
   case "bvar":if(!Number.isInteger(a[0])||a[0]<0||a[0]>=env.length)throw Error("out-of-scope bound variable");edge(n,env[env.length-1-a[0]],"binderRef");break;
   case "levelParam":if(!Number.isInteger(a[0])||a[0]<0||a[0]>=us.length)throw Error("out-of-scope universe parameter");edge(n,us[a[0]],"universeRef");break;
   case "sort":e(a[0],"sortLevel");break;
   case "const":if(symbols[a[0]]===undefined)throw Error("bad symbol ref");edge(n,symbols[a[0]],"constantRef");a[1].forEach((q,j)=>e(q,"constUniverse",j));break;
   case "app":e(a[0],"function");e(a[1],"argument");break;
   case "lam":case "forall":{
    const b=add("binder",{binderInfo:a[0]});edge(n,b,"bind");e(a[1],"binderType");edge(n,go(a[2],[...env,b],us),"body");break;
   }
   case "let":{
    const b=add("binder",{binderInfo:"let"});edge(n,b,"bind");e(a[1],"binderType");e(a[2],"letValue");edge(n,go(a[3],[...env,b],us),"body");break;
   }
   case "proj":if(symbols[a[0]]===undefined)throw Error("bad projection symbol");edge(n,symbols[a[0]],"projectionDecl");e(a[2],"projectionObject");break;
   case "levelSucc":e(a[0],"universeArgument",0);break;
   case "levelMax":case "levelIMax":e(a[0],"universeArgument",0);e(a[1],"universeArgument",1);break;
   case "levelZero":case "nat":case "string":break;
   default:throw Error("unsupported Expr tag "+tag);
  }
  return n;
 }
 for(let i=0;i<dag.symbols.length;i++){
  const decl=dag.symbols[i],n=symbols[i],us=universe[i];
  if(decl.type!==null&&decl.type!==undefined)edge(n,go(decl.type,[],us),"declarationType");
  if(decl.value!==null&&decl.value!==undefined){
   if(decl.kind!=="definition"||dag.definitionValues!==true)throw Error("non-definitional value forbidden");
   edge(n,go(decl.value,[],us),"definitionValue");
  }
 }
 return {schema:"lean-obligation-closed-declaration-v2",nodes,edges,root,symbols};
}

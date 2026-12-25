export function encodeObligationDAG(dag) {
 const proofState=dag.schema==="lean-proof-state-dag-v1";
 if((!proofState&&dag.schema!=="lean-obligation-dag-v1")||dag.definitionValues!==false)throw Error("bad obligation schema");
 if(!Array.isArray(dag.rootRecords))throw Error("need root records");
 if(proofState){
  if(dag.rootRecords.some(r=>r.role!=="goal"||r.orientation!==0))throw Error("bad proof-state roots");
 }else{
  if(dag.rootRecords.length!==2)throw Error("need goal and candidate roots");
  if(new Set(dag.rootRecords.map(r=>r.role)).size!==2||!dag.rootRecords.some(r=>r.role==="goal")||!dag.rootRecords.some(r=>r.role==="candidate"))throw Error("bad root roles");
 }
 const nodes=[],edges=[],memo=new Map(),symbols=[],universe=[],rootIds=[],strings=new Map();
 const add=(tag,role,attrs={})=>{let i=nodes.length;nodes.push({tag,role,...attrs});return i};
 const edge=(a,b,kind,index=undefined)=>edges.push(index===undefined?{a,b,kind}:{a,b,kind,index});
 const root=add("obligationState","shared");
 function params(owner,arity,role,kind){
  if(!Number.isInteger(arity)||arity<0)throw Error("bad universe arity");
  const us=[];for(let j=0;j<arity;j++){let u=add("universeParameter",role,{position:j});edge(owner,u,kind,j);us.push(u)}return us;
 }
 for(const decl of dag.symbols){
  if(decl.value!==null&&decl.value!==undefined)throw Error("definition/proof values forbidden");
  const k=add("declaration","shared",{kind:decl.kind??"external",universeArity:decl.universeArity??0,depth:decl.depth});
  symbols.push(k);universe.push(params(k,decl.universeArity??0,"shared","declUniverse"));
 }
 function go(id,env,us,role){
  const key=JSON.stringify([id,env,us,role]);if(memo.has(key))return memo.get(key);
  const [tag,...a]=dag.nodes[id]??[];if(!tag)throw Error("bad Expr node");
  let attrs={};
  if(tag==="bvar")attrs.index=a[0];
  else if(tag==="nat")attrs.value=String(a[0]);
  else if(tag==="string")attrs.redacted=true;
  else if(tag==="proj")attrs.index=a[1];
  else if(tag==="lam"||tag==="forall")attrs.binderInfo=a[0];
  else if(tag==="let")attrs.nondep=!!a[0];
  const n=add(tag,role,attrs);memo.set(key,n);
  const e=(child,kind,index)=>edge(n,go(child,env,us,role),kind,index);
  switch(tag){
   case "bvar":if(!Number.isInteger(a[0])||a[0]<0||a[0]>=env.length)throw Error("out-of-scope bound variable");edge(n,env[env.length-1-a[0]],"binderRef");break;
   case "levelParam":if(!Number.isInteger(a[0])||a[0]<0||a[0]>=us.length)throw Error("out-of-scope universe parameter");edge(n,us[a[0]],"universeRef");break;
   case "sort":e(a[0],"sortLevel");break;
   case "const":if(symbols[a[0]]===undefined)throw Error("bad symbol ref");edge(n,symbols[a[0]],"constantRef");a[1].forEach((q,j)=>e(q,"constUniverse",j));break;
   case "app":e(a[0],"function");e(a[1],"argument");break;
   case "lam":case "forall":{
    const b=add("binder",role,{binderInfo:a[0]});edge(n,b,"bind");e(a[1],"binderType");edge(n,go(a[2],[...env,b],us,role),"body");break;
   }
   case "let":{
    const b=add("binder",role,{binderInfo:"let"});edge(n,b,"bind");e(a[1],"binderType");e(a[2],"letValue");edge(n,go(a[3],[...env,b],us,role),"body");break;
   }
   case "proj":if(symbols[a[0]]===undefined)throw Error("bad projection symbol");edge(n,symbols[a[0]],"projectionDecl");e(a[2],"projectionObject");break;
   case "levelSucc":e(a[0],"universeArgument",0);break;
   case "levelMax":case "levelIMax":e(a[0],"universeArgument",0);e(a[1],"universeArgument",1);break;
   case "string":{
    if(!strings.has(a[0]))strings.set(a[0],add("anonymousString","shared"));
    edge(n,strings.get(a[0]),"literalRef");break;
   }
   case "levelZero":case "nat":break;
   default:throw Error("unsupported Expr tag "+tag);
  }return n;
 }
 for(let i=0;i<dag.symbols.length;i++){
  const decl=dag.symbols[i],n=symbols[i],us=universe[i];
  if(decl.type!==null&&decl.type!==undefined)edge(n,go(decl.type,[],us,"shared"),"declarationType");
 }
 for(const r of dag.rootRecords){
  if(proofState)memo.clear();
  if(!Number.isInteger(r.localBinderCount)||r.localBinderCount<0||![0,1,2].includes(r.orientation))throw Error("bad root attrs");
  let t=r.expr;for(let j=0;j<r.localBinderCount;j++){
   const node=dag.nodes[t];if(!node||!["forall","let"].includes(node[0]))throw Error("missing advertised local telescope");t=node[0]==="forall"?node[3]:node[4];
  }
  const n=add("expressionRoot",r.role,{localBinderCount:r.localBinderCount,orientation:r.orientation,universeArity:r.universeArity});
  const us=params(n,r.universeArity,r.role,"rootUniverse");edge(root,n,r.role+"Root");edge(n,go(r.expr,[],us,r.role),"rootExpr");rootIds.push(n);
 }
 return {schema:"lean-obligation-initial-state-v2",nodes,edges,root,symbols,rootIds};
}

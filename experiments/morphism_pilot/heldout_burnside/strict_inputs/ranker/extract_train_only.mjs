import fs from 'node:fs';
const raw=fs.readFileSync(process.argv[2],'utf8').trim().split('\n').map(JSON.parse);
if(raw.some(r=>!['train','val'].includes(r.split))) throw Error('Refuse any manifest containing a hidden split');
const rows=raw.filter(x=>x.split==='train'&&x.repeat===0).sort((a,b)=>a.targetId<b.targetId?-1:a.targetId>b.targetId?1:a.position-b.position).map(r=>({targetId:r.targetId,candidateId:r.candidateId,position:r.position,features:r.features,label:Number(r.status==='certified'&&r.verified),status:r.status}));
if(rows.length!==168||new Set(rows.map(r=>r.targetId+'|'+r.candidateId)).size!==168||rows.reduce((s,r)=>s+r.label,0)!==5)throw Error('wrong source trace');
fs.writeFileSync(process.argv[3],JSON.stringify(rows,null,2)+'\n');


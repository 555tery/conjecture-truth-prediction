import collections, json, re, sys, zipfile, pathlib
def read(p):
    z=zipfile.ZipFile(p)
    out={}
    for s in ("train","validation","test"):
        rows=[json.loads(line) for line in z.read(s+".jsonl").decode().splitlines()]
        out[s]={"names":{r["full_name"] for r in rows},"name_path":{(r["full_name"],r["file_path"]) for r in rows},"state":{re.sub(r"\s+"," ",r["state_before"]).strip() for r in rows}}
    return out
a,b=read(sys.argv[1]),read(sys.argv[2])
res={}
for sa,aa in a.items():
    for sb,bb in b.items():
        res[sa+"->"+sb]={k:{"source_unique":len(aa[k]),"target_unique":len(bb[k]),"intersection":len(aa[k]&bb[k])} for k in aa}
print(json.dumps(res,indent=2))
pathlib.Path(sys.argv[3]).write_text(json.dumps(res,indent=2))
with zipfile.ZipFile(sys.argv[2]) as z:
    if "metadata.json" in z.namelist():
        m=json.loads(z.read("metadata.json"))["metadata"]
        print("V3_LICENSE_METADATA",json.dumps(m.get("rights",m.get("license"))))

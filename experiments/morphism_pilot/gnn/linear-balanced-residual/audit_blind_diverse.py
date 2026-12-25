
import argparse,collections,functools,gzip,hashlib,itertools,json,math,random
from pathlib import Path
import occurrence_graph

ARCHIVE_COMMIT="21a3c9a82cd884ba1b463059bca2236c69d3bca2"
VALIDATION_COMMIT="ff2dcd442b3cce6ddfb663cc2f593f4703e6a051"
PRELABEL_COMMIT="b9f5035077b7b074da9c324b8d4bf1bb6f32d744"
ARCHIVE_SHA="24bd44446d2c8a3991584ad25c95c0a835456ae2a0e39b6de6add4ed1efa938c"
VALIDATION_SHA="57ee3a85358d113515f39bb68c3200c35d74eee5f1da7bd9e90df193ce1c4bc0"
ORIGINAL_AUDITOR_SHA="45ff9d97ce95e822fe1356eccf3bd40614c8b7d391b71c5e7bbaffb1badb31ef"
ENCODER_SHA="e79779bb3f5ea2950d62cf575e174e2f4b5a7ed7e6e1d11556ae19b530eb0ff6"
PAIR_ENCODER_SHA="3c32953bf5ddc673f60c92043774517d9e0c38bffe165c7428b6b212d96afc69"
PRELABELS={"test-a":"db2f56b1d7305ce404e09e019219a55c99324219748d7584af80c8223078152c",
           "test-b":"c9e224547b99ac07cfdd4b2d85e2cb0c22e24ec7b990fb5aee7aed95313a892b"}
FAMILY="twisted-two-color-pattern4"

def sha(p):
    q=hashlib.sha256()
    with open(p,"rb") as f:
        for b in iter(lambda:f.read(1<<20),b""):q.update(b)
    return q.hexdigest()

def verify_gate(model_proof,prelabel_proof,archive_lock,validation_lock):
    assert sha(archive_lock)==ARCHIVE_SHA and sha(validation_lock)==VALIDATION_SHA
    archive=json.loads(archive_lock.read_text())
    archives=archive["archives"]
    assert archive["testPrelabel"]==list(PRELABELS.values())
    assert len(archives)==21 and len({(x[0],x[1]) for x in archives})==21
    M=json.loads(model_proof.read_text())
    assert M["lockCommit"]==ARCHIVE_COMMIT and M["validationCommit"]==VALIDATION_COMMIT
    assert M["lockSha256"]==ARCHIVE_SHA and M["validationSha256"]==VALIDATION_SHA
    assert M["modelCount"]==21 and M["allCheckpointSchemasVerified"] is True
    checks=M["archiveChecks"]
    assert len(checks)==21
    # Exact tuple equality prevents a receipt from swapping an archive ID/digest between names.
    assert {tuple(x) for x in archives}=={(x["name"],x["id"],x["archiveSha256"]) for x in checks}
    validation=json.loads(validation_lock.read_text())
    assert validation["rowFields"][:4]==["variant","seed","modelSha256","protocolSha256"]
    expected_models={"diverse-model-"+r[0]+"-"+str(r[1]):(r[2],r[3]) for r in validation["rows"]}
    assert len(expected_models)==21
    assert {x["name"]:(x["modelSha256"],x["protocolSha256"]) for x in checks}==expected_models
    src=M["sourceHashes"]
    assert ENCODER_SHA in src.values() and PAIR_ENCODER_SHA in src.values()
    assert {v["global"] for v in validation["hashes"]}=={M["trainGlobal"]}
    assert {v["pairAudit"] for v in validation["hashes"]}=={M["pairAudit"]}
    P=json.loads(prelabel_proof.read_text())
    assert P["modelProofSha256"]==sha(model_proof)
    assert set(P["testPrelabels"])==set(PRELABELS)
    for c,h in PRELABELS.items():
        assert P["testPrelabels"][c]["prelabel"]==h
        assert len(P["testPrelabels"][c]["ledger"])==64
    return M,P

def old_check(root,cohort):
    p=Path(__file__).with_name("linear-labeled-audit.py")
    assert sha(p)==ORIGINAL_AUDITOR_SHA
    s=p.read_text()
    old="assert M['split'] in ('train','validation')"
    assert s.count(old)==1
    # Restore exactly tested independent set-GAC and eager DFS source; only access guard changes.
    s=s.replace(old,"assert M['split'] == 'test'")
    env={"__name__":"postlock_test_only","__file__":str(p)}
    exec(compile(s,str(p),"exec"),env)
    return env["check"](root,cohort)

def exact_solutions(ds,T):
    # Independent direct relation-membership enumeration, different variable order.
    # Reject only when a fully assigned source factor fails; never call GAC or a learned model.
    degree=collections.Counter(i for s,R in T for i in s)
    order=sorted(range(len(ds)),key=lambda i:(-degree[i],-i))
    pos={i:j for j,i in enumerate(order)}
    at=collections.defaultdict(list)
    for s,R in T:
        at[max(pos[i]for i in s)].append((s,frozenset(R)))
    a=[-1]*len(ds);sol=[];counts=collections.Counter()
    def dfs(j):
        if j==len(order):
            sol.append(tuple(a));return
        i=order[j]
        for x in range(ds[i]):
            a[i]=x;counts["directPartialAttempts"]+=1
            ok=True
            for s,R in at[j]:
                counts["directMembershipChecks"]+=1
                if tuple(a[k]for k in s)not in R:ok=False;break
            if ok:dfs(j+1)
        a[i]=-1
    dfs(0);return sol,counts

def direct_label_audit(root,cohort):
    P=root/cohort;M=json.loads((P/"LINEAR_LABEL_MANIFEST.json").read_text())
    pre=json.loads((P/"LINEAR_PRELABEL.json").read_text())
    assert M["split"]==pre["split"]=="test" and M["cohort"]==pre["cohort"]==cohort
    assert len(pre["presentations"])==len(M["presentations"])==32
    assert all(v["family"]==FAMILY and v["split"]=="test" for v in pre["presentations"])
    solutions={};stat=collections.Counter()
    for a,b in zip(pre["presentations"],M["presentations"]):
        assert all(a[k]==b[k]for k in a)
        ds=tuple(a["domainSizes"]);assert ds==(3,)*12
        T=tuple((tuple(t["scope"]),tuple(map(tuple,t["allowedRows"])))for t in a["tables"])
        sol,ct=exact_solutions(ds,T);assert len(sol)==b["fullSolutions"]
        solutions[a["id"]]=sol;stat.update(ct);stat["presentations"]+=1
        stat["potentialCompleteAssignments"]+=math.prod(ds)
        stat["solutions"]+=len(sol);stat["satisfiablePresentations"]+=bool(sol)
    seen=set()
    with gzip.open(P/"linear-frontiers.jsonl.gz","rt")as f:
        for line in f:
            g=json.loads(line);assert g["split"]=="test" and g["family"]==FAMILY
            sol=solutions[g["presentation"]];A=tuple(map(tuple,g["parentAssignments"]))
            remaining=[x for x in sol if all(x[i]==v for i,v in A)]
            if g.get("rootFiltered"):
                assert not remaining
            elif g.get("terminalWitness"):
                assert remaining
            for ch in g["children"]:
                assert ch["id"]not in seen;seen.add(ch["id"])
                B=tuple(map(tuple,ch["assignments"]));D=ch["propagatedDomains"]
                by_assignment=any(all(x[i]==v for i,v in B)for x in sol)
                by_domain=any(all(mask>>x[i]&1 for i,mask in enumerate(D))for x in sol)
                assert by_assignment==by_domain==bool(ch["h"])==bool(ch["label"])
                stat["childDirectLabelChecks"]+=1;stat["positive"]+=by_domain;stat["negative"]+=not by_domain
            stat["parentDirectChecks"]+=1
    assert stat["childDirectLabelChecks"]==M["counts"]["graphs"]
    assert stat["positive"]==M["counts"].get("positive",0) and stat["negative"]==M["counts"].get("negative",0)
    return dict(stat)

def run(root,model_proof,prelabel_proof,archive_lock,validation_lock,out):
    # Gate markers MUST verify before touching test corpus inputs or labels.
    M,P=verify_gate(model_proof,prelabel_proof,archive_lock,validation_lock)
    assert sha(Path(occurrence_graph.__file__))==ENCODER_SHA
    reports={}
    for cohort,h in PRELABELS.items():
        p=root/cohort/"LINEAR_PRELABEL.json";q=root/cohort/"PRELABEL_HASHES.json"
        assert sha(p)==h and sha(q)==P["testPrelabels"][cohort]["ledger"]
        assert json.loads(q.read_text())["prelabelSha256"]==h
        reconstruct=old_check(root,cohort)
        direct=direct_label_audit(root,cohort)
        assert reconstruct["graphs"]==direct["childDirectLabelChecks"]
        reports[cohort]={"prelabelSha256":h,"ledgerSha256":sha(q),
            "labelManifestSha256":sha(root/cohort/"LINEAR_LABEL_MANIFEST.json"),"setGacDfsGraphAudit":reconstruct,"directMembershipAudit":direct}
        print(cohort,reports[cohort],flush=True)
    report={"scope":"Blind post-lock test-a/test-b only. No training/validation or fitting/selection. Model archive proof and test prelabel proof verified before test reads. Independent set-GAC, canonical eager DFS exact expansions/calls/probes, all complete survivor frontiers and v2 graph rows; independent differently ordered direct membership enumeration confirms all source solution counts and observed h.",
        "archiveLockCommit":ARCHIVE_COMMIT,"archiveLockSha256":ARCHIVE_SHA,"validationLockCommit":VALIDATION_COMMIT,"validationLockSha256":VALIDATION_SHA,
        "prelabelCommit":PRELABEL_COMMIT,"modelProofSha256":sha(model_proof),"prelabelProofSha256":sha(prelabel_proof),
        "originalAuditorSha256":ORIGINAL_AUDITOR_SHA,"wrapperSha256":sha(Path(__file__)),"occurrenceEncodingSha256":ENCODER_SHA,"cohorts":reports,"pass":True}
    out.parent.mkdir(parents=True,exist_ok=True);out.write_text(json.dumps(report,indent=2)+"\n")
    print("INDEPENDENT BLIND AUDIT PASS",sha(out),flush=True)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--root",type=Path,required=True)
    a.add_argument("--model-proof",type=Path,default=Path("/tmp/blind-model-proof.json"))
    a.add_argument("--prelabel-proof",type=Path,required=True)
    a.add_argument("--archive-lock",type=Path,required=True)
    a.add_argument("--validation-lock",type=Path,required=True)
    a.add_argument("--out",type=Path,required=True)
    q=a.parse_args();run(q.root,q.model_proof,q.prelabel_proof,q.archive_lock,q.validation_lock,q.out)


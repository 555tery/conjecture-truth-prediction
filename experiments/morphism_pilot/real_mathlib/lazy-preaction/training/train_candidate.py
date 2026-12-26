import json
import math
import sys
from pathlib import Path

ACTIONS = 12
FEATURES = 12

def read_rows(path):
    rows = []
    for line in Path(path).read_text().splitlines():
        if not line.startswith("PREACTION_TRAIN "):
            continue
        _, state, action, xs, app, close, second, count, cost = line.split()
        x = [int(v) for v in xs.split(",")]
        assert len(x) == FEATURES and set(x) <= {0, 1}
        y = app == "true"
        z = close == "true" or second == "true"
        assert not z or y
        rows.append(dict(state=state, action=int(action), x=x, applicable=int(y),
                         bounded=int(z), continuation=int(count), hb=int(cost)))
    assert rows
    states = sorted(set(r["state"] for r in rows))
    for state in states:
        rs = [r for r in rows if r["state"] == state]
        assert sorted(r["action"] for r in rs) == list(range(ACTIONS))
        assert len({tuple(r["x"]) for r in rs}) == 1
    return rows

def sigmoid(z):
    return 1 / (1 + math.exp(-max(-30, min(30, z))))

def fit(rows, label):
    result = []
    for action in range(ACTIONS):
        data = [r for r in rows if r["action"] == action]
        assert data
        w = [0.] * (FEATURES + 1)
        for _ in range(500):
            grad = [0.] * len(w)
            for r in data:
                x = [1] + r["x"]
                e = sigmoid(sum(a*b for a, b in zip(w, x))) - r[label]
                for i, v in enumerate(x):
                    grad[i] += e*v
            w = [a - .25*(g/len(data) + .025*a) for a, g in zip(w, grad)]
        result.append([round(10*v) for v in w])
    return result

def report(rows, weights, label):
    states = sorted(set(r["state"] for r in rows))
    hits = oracle = 0
    for state in states:
        rs = [r for r in rows if r["state"] == state]
        ordered = sorted(rs, key=lambda r: (-sum(a*b for a,b in zip(weights[r["action"]], [1]+r["x"])), r["action"]))
        hits += ordered[0][label]
        oracle += any(r[label] for r in rs)
    return dict(states=len(states), top1_success=hits, oracle_success=oracle)


def symbolic(r, lr_tie=False):
    f = r["x"]
    return [85*f[0],80*f[1]+18*f[3],60*f[2],(60 if lr_tie else 59)*f[2],100*f[4]+10,75*f[3],32*f[3],9,55*f[5],49*f[6],36*f[7],37*f[8]][r["action"]]

def pairs(rows):
    groups = {}
    for r in rows:
        groups.setdefault(r["state"], []).append(r)
    out = []
    for rs in groups.values():
        for a in rs:
            for b in rs:
                if a["action"] >= b["action"] or symbolic(a, True) != symbolic(b, True):
                    continue
                u = (a["bounded"], a["applicable"])
                v = (b["bounded"], b["applicable"])
                if u != v:
                    out.append((a,b,1 if u > v else -1))
    return out

def fit_pair(rows):
    data = pairs(rows)
    w = [[0.] * (FEATURES+1) for _ in range(ACTIONS)]
    if not data:
        return w
    for _ in range(500):
        g = [[0.] * (FEATURES+1) for _ in range(ACTIONS)]
        for a,b,y in data:
            x = [1]+a["x"]
            i,j = a["action"],b["action"]
            d = sum((u-v)*t for u,v,t in zip(w[i],w[j],x))
            e = -y*sigmoid(-y*d)
            for k,t in enumerate(x):
                g[i][k] += e*t
                g[j][k] -= e*t
        w = [[v-.4*(q/len(data)+.01*v) for v,q in zip(ws,gs)] for ws,gs in zip(w,g)]
    return [[round(10*v) for v in ws] for ws in w]

def pair_report(rows,w):
    data = pairs(rows)
    groups = {}
    for a,b,y in data:
        x = [1]+a["x"]
        d = sum((u-v)*t for u,v,t in zip(w[a["action"]],w[b["action"]],x))
        k = "left_right" if (a["action"],b["action"]) == (2,3) else "zero_fallback"
        s = groups.setdefault(k,dict(count=0,learned_correct=0,learned_ties=0,bank_correct=0,cheap_correct=0,cheap_ties=0))
        s["count"] += 1
        s["learned_correct"] += d*y>0
        s["learned_ties"] += d==0
        s["bank_correct"] += y>0
        cheap = (a["x"][10]-a["x"][11]) if (a["action"],b["action"])==(2,3) else 0
        s["cheap_correct"] += cheap*y>0
        s["cheap_ties"] += cheap==0
    conflicts = {}
    for a,b,y in data:
        conflicts.setdefault((a["action"],b["action"],tuple(a["x"])),set()).add(y)
    return {"groups":groups, "feature_pair_patterns":len(conflicts),
            "conflicting_patterns":sum(len(v)>1 for v in conflicts.values())}

def main():
    rows = read_rows(sys.argv[1])
    out = Path(sys.argv[2])
    out.mkdir(parents=True, exist_ok=True)
    report_json = {"rows": len(rows), "states": len({r["state"] for r in rows}),
                   "first_applicable": sum(r["applicable"] for r in rows),
                   "bounded_two_step_closed": sum(r["bounded"] for r in rows),
                   "offline_continuation_checks": sum(r["continuation"] for r in rows),
                   "charged_collection_heartbeats": sum(r["hb"] for r in rows),
                   "diagnostics": {}, "family_counts": {}}
    family = lambda r: r["state"].split("_")[0].split("/")[0]
    families = sorted(set(family(r) for r in rows))
    for f in families:
        report_json["family_counts"][f] = sum(family(r) == f for r in rows)
    for label, filename in [("applicable", "applicability_weights.json"), ("bounded", "weights.json")]:
        w = fit(rows, label)
        assert len(w) == ACTIONS and all(len(v) == FEATURES+1 for v in w)
        (out / filename).write_text(json.dumps(w, indent=2)+"\n")
        folds = {}
        for f in families:
            train = [r for r in rows if family(r) != f]
            val = [r for r in rows if family(r) == f]
            folds[f] = report(val, fit(train, label), label)
        report_json["diagnostics"][label] = {"train": report(rows, w, label), "leave_family_out": folds}
    pair_w = fit_pair(rows)
    (out/"sibling_weights.json").write_text(json.dumps(pair_w, indent=2)+"\n")
    report_json["sibling"] = {"train": pair_report(rows,pair_w),
        "leave_family_out": {f: pair_report([r for r in rows if family(r)==f],
            fit_pair([r for r in rows if family(r)!=f])) for f in families}}
    (out/"rows.json").write_text(json.dumps(rows, indent=2)+"\n")
    print(json.dumps(report_json, indent=2))

if __name__ == "__main__":
    main()

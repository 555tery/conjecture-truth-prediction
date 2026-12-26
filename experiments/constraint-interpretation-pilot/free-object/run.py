from itertools import permutations, product, combinations
from functools import lru_cache
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
SIZES = tuple(range(4))
TARGET_SIZES = tuple(range(1, 5))
CARRIERS = ("ordered", "parity", "collapsed", "support")


def norm(kind, xs):
    if kind == "support":
        return tuple(sorted(set(xs)))
    if kind == "ordered":
        return tuple(dict.fromkeys(xs))
    if kind == "parity":
        return tuple(sorted(x for x in set(xs) if xs.count(x) % 2))
    if kind == "collapsed":
        return ()
    raise ValueError(kind)


@lru_cache(None)
def carrier(kind, n):
    return tuple(sorted({norm(kind, w) for k in range(n + 1)
                         for w in permutations(range(n), k)}))


@lru_cache(None)
def list_terms(n, leaves):
    if n == 1:
        return tuple((x,) for x in leaves if x != "atom")
    out = []
    if n == 2 and "atom" in leaves:
        out.append(("single", ("atom",)))
    for x in list_terms(n - 1, leaves):
        for op in ("reverse", "tail", "head"):
            out.append((op, x))
    for k in range(1, n - 1):
        for a, b in product(list_terms(k, leaves),
                            list_terms(n - 1 - k, leaves)):
            out.append(("append", a, b))
    return tuple(out)


def list_grammar(leaves, max_nodes=3):
    return tuple(t for k in range(1, max_nodes + 1)
                 for t in list_terms(k, leaves) if t != ("atom",))


def eval_list(t, env):
    op = t[0]
    if op == "empty":
        return ()
    if len(t) == 1:
        return env[op]
    if op == "single":
        return (env["atom"],)
    a = eval_list(t[1], env)
    if op == "reverse":
        return a[::-1]
    if op == "tail":
        return a[1:]
    if op == "head":
        return a[:1]
    if op == "append":
        return a + eval_list(t[2], env)
    raise ValueError(t)


def targets(n):
    pairs = tuple(combinations(range(1, n), 2))
    for entries in product(range(n), repeat=len(pairs)):
        tab = [[max(i, j) if i == 0 or j == 0 else i if i == j else -1
                for j in range(n)] for i in range(n)]
        for (i, j), v in zip(pairs, entries):
            tab[i][j] = tab[j][i] = v
        if all(tab[tab[i][j]][k] == tab[i][tab[j][k]]
               for i, j, k in product(range(n), repeat=3)):
            yield tuple(tuple(r) for r in tab)


MODELS = tuple(tab for n in TARGET_SIZES for tab in targets(n))
FOLD_TERMS = tuple((x,) for x in ("val", "acc", "bot")) + tuple(
    ("join", (a,), (b,)) for a, b in product(("val", "acc", "bot"), repeat=2))


def eval_fold_term(t, acc, v, tab):
    if len(t) == 1:
        return {"acc": acc, "val": v, "bot": 0}[t[0]]
    return tab[eval_fold_term(t[1], acc, v, tab)][eval_fold_term(t[2], acc, v, tab)]


@lru_cache(None)
def fold_word(word, f, tab, step):
    r = 0
    for a in reversed(word):
        r = eval_fold_term(step, r, f[a], tab)
    return r


def quotient_grammar(kind, role):
    leaves = {"op": ("x", "y", "empty"), "gen": ("empty", "atom"),
              "bot": ("empty",)}[role]
    terms = list_grammar(leaves)
    unique = {}
    for t in terms:
        if role == "op":
            values = tuple(norm(kind, eval_list(t, {"x": x, "y": y}))
                           for n in SIZES for x, y in product(carrier(kind, n), repeat=2))
        elif role == "gen":
            values = tuple(norm(kind, eval_list(t, {"atom": a}))
                           for n in SIZES for a in range(n))
        else:
            values = tuple(norm(kind, eval_list(t, {})) for n in SIZES)
        unique.setdefault(values, t)
    return tuple(unique.values()), len(terms)


def fold_grammar():
    unique = {}
    for t in FOLD_TERMS:
        sig = tuple(eval_fold_term(t, a, b, tab) for tab in MODELS
                    for a, b in product(range(len(tab)), repeat=2))
        unique.setdefault(sig, t)
    return tuple(unique.values())


@lru_cache(None)
def structure(kind, n, op, bot):
    xs = carrier(kind, n)
    ids = {x: i for i, x in enumerate(xs)}
    b = ids[norm(kind, eval_list(bot, {}))]
    tab = tuple(tuple(ids[norm(kind, eval_list(op, {"x": x, "y": y}))]
                      for y in xs) for x in xs)
    return xs, ids, b, tab


@lru_cache(None)
def laws(kind, op, bot):
    for n in SIZES:
        xs, _, b, tab = structure(kind, n, op, bot)
        I = range(len(xs))
        if not all(tab[b][i] == i == tab[i][b] == tab[i][i] for i in I):
            return False
        if not all(tab[i][j] == tab[j][i] for i, j in product(I, repeat=2)):
            return False
        if not all(tab[tab[i][j]][k] == tab[i][tab[j][k]]
                   for i, j, k in product(I, repeat=3)):
            return False
    return True


@lru_cache(None)
def generators(kind, n, gen, op, bot):
    _, ids, _, _ = structure(kind, n, op, bot)
    return tuple(ids[norm(kind, eval_list(gen, {"atom": a}))] for a in range(n))


@lru_cache(None)
def generation(kind, op, bot, gen):
    for n in SIZES:
        xs, _, b, tab = structure(kind, n, op, bot)
        gs = generators(kind, n, gen, op, bot)
        if len(set(gs)) != n:
            return False
        closure = {b, *gs}
        while True:
            new = closure | {tab[i][j] for i, j in product(closure, repeat=2)}
            if new == closure:
                break
            closure = new
        if len(closure) != len(xs):
            return False
    return True


def preserves(src, bot, tgt, h):
    return h[bot] == 0 and all(h[src[i][j]] == tgt[h[i]][h[j]]
                               for i, j in product(range(len(src)), repeat=2))


@lru_cache(None)
def extension(kind, op, bot, gen, step):
    count = 0
    for n in SIZES:
        xs, _, b, tab = structure(kind, n, op, bot)
        gs = generators(kind, n, gen, op, bot)
        for target in MODELS:
            for f in product(range(len(target)), repeat=n):
                h = tuple(fold_word(x, f, target, step) for x in xs)
                count += 1
                if any(h[g] != fa for g, fa in zip(gs, f)) or not preserves(tab, b, target, h):
                    return False, count
    return True, count


def search(guided):
    found = []
    counts = dict(configurations=0, law_calls=0, gen_calls=0, extension_calls=0)
    spaces = {}
    fold = fold_grammar()
    for c in CARRIERS:
        ops, raw_op = quotient_grammar(c, "op")
        bots, raw_bot = quotient_grammar(c, "bot")
        gens, raw_gen = quotient_grammar(c, "gen")
        spaces[c] = dict(op_raw=raw_op, op_classes=len(ops),
                         bot_raw=raw_bot, bot_classes=len(bots),
                         gen_raw=raw_gen, gen_classes=len(gens),
                         fold_raw=len(FOLD_TERMS), fold_classes=len(fold))
        for op, bot in product(ops, bots):
            if guided:
                counts["law_calls"] += 1
                if not laws(c, op, bot):
                    continue
            for gen in gens:
                if guided:
                    counts["gen_calls"] += 1
                    if not generation(c, op, bot, gen):
                        continue
                for step in fold:
                    counts["configurations"] += 1
                    if not guided:
                        counts["law_calls"] += 1
                        if not laws(c, op, bot):
                            continue
                        counts["gen_calls"] += 1
                        if not generation(c, op, bot, gen):
                            continue
                    counts["extension_calls"] += 1
                    ok, tests = extension(c, op, bot, gen, step)
                    if ok:
                        found.append(dict(carrier=c, op=op, bot=bot, gen=gen,
                                          fold=step, finite_extension_tests=tests))
    return found, counts, spaces


def brute_uniqueness(candidate):
    c, op, bot, gen = (candidate[k] for k in ("carrier", "op", "bot", "gen"))
    hom_count = assignments = 0
    for n in range(3):
        xs, _, b, src = structure(c, n, op, bot)
        gs = generators(c, n, gen, op, bot)
        for tgt in MODELS:
            by_generators = {}
            for h in product(range(len(tgt)), repeat=len(xs)):
                if preserves(src, b, tgt, h):
                    key = tuple(h[g] for g in gs)
                    by_generators[key] = by_generators.get(key, 0) + 1
                    hom_count += 1
            for f in product(range(len(tgt)), repeat=n):
                assert by_generators.get(f, 0) == 1
                assignments += 1
    return dict(homomorphisms=hom_count, generator_assignments=assignments)


def lean_list(t):
    if t[0] == "empty":
        return "[]"
    if len(t) == 1:
        return {"atom": "a", "x": "x", "y": "y"}[t[0]]
    op, a = t[0], lean_list(t[1])
    if op == "single":
        return f"[{a}]"
    if op == "append":
        return f"({a} ++ {lean_list(t[2])})"
    if op == "reverse":
        return f"({a}).reverse"
    if op == "tail":
        return f"({a}).tail"
    if op == "head":
        return f"({a}).take 1"
    raise ValueError(t)


def lean_fold(t):
    if len(t) == 1:
        return {"val": "(f a)", "acc": "(eval J f as)", "bot": "J.bot"}[t[0]]
    return f"(J.join {lean_fold(t[1])} {lean_fold(t[2])})"


def render(candidate):
    if candidate["carrier"] != "support":
        raise ValueError("the discovered quotient is outside this certificate renderer")
    template = (ROOT / "Certificate.lean.in").read_text()
    template = template.replace("@@GEN@@", lean_list(candidate["gen"])).replace(
        "@@BOT@@", lean_list(candidate["bot"])).replace("@@FOLD@@", lean_fold(candidate["fold"]))
    positive = template.replace("@@JOIN@@", lean_list(candidate["op"]))
    negative = template.replace("@@JOIN@@", "x")
    (ROOT / "Generated.lean").write_text(positive)
    (ROOT / "GeneratedCorrupt.lean").write_text(negative)


def main():
    naive, ncounts, spaces = search(False)
    guided, gcounts, _ = search(True)
    assert naive == guided and len(guided) == 1
    result = dict(scope="finite quotient/word representations, source 0–3 generators, all 1–4 element pointed join-semilattices with prescribed bottom 0; membership quotient universally certified separately",
                  targets_by_size={str(n): sum(len(tab) == n for tab in MODELS) for n in TARGET_SIZES},
                  candidate_spaces=spaces, exhaustive=ncounts, guided=gcounts,
                  solutions=guided, brute_uniqueness=brute_uniqueness(guided[0]),
                  metric_note="logical candidate configurations and constraint queries, not wall-clock speed; both algorithms use memoized tests; finite observation equivalence used to deduplicate grammar")
    render(guided[0])
    (ROOT / "report.json").write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

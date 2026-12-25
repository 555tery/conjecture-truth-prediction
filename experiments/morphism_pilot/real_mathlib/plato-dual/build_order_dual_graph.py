import re
import sys
from pathlib import Path

PAIRS = {"Mono": "mono", "CongrLeft": "congr_left", "CongrRight": "congr_right", "Bound": "bound"}
FAMILY = {"mono": ["sup_le"], "congr_left": ["le_antisymm", "sup_le", "sup_le"],
          "congr_right": ["le_antisymm", "sup_le", "sup_le"], "bound": ["exists_witness", "le_of_lt"]}
TERMINAL = {"mono": "monotone_right", "congr_left": "assumption",
            "congr_right": "le_sup_right", "bound": "assumption"}
KEY = re.compile(r'^(\s*(?:· )?)(key_step "([^"]+)" "([^"]+)" (\d+) \((.*)\))$')

def strip_import(s, name):
    assert s.startswith("import " + name + "\n")
    return s.split("\n", 1)[1]

def assemble(extract, exporter, proof):
    extract = strip_import(extract, "Lean").split("\ndef main ", 1)[0]
    proof = strip_import(proof, "Mathlib")
    proof = proof.replace("set_option maxHeartbeats 1000000", "set_option maxHeartbeats 10000000", 1)
    start = proof.index("\ntheorem sourceMono")
    header = proof[:start]
    body, suffix = proof[start:].split("\n#check ", 1)
    blocks = []
    keys = set()
    terminals = set()
    for block in body.split("\ntheorem ")[1:]:
        lines = block.rstrip().splitlines()
        decl = lines[0].split()[0]
        side = "source" if decl.startswith("source") else "target"
        pair = PAIRS[decl[len(side):]]
        out = []
        for line in lines:
            m = KEY.match(line)
            if m:
                prefix, tactic, p, s, step0, action = m.groups()
                step = int(step0)
                assert (p, s) == (pair, side)
                assert (p, s, step) not in keys
                keys.add((p, s, step))
                kind = action.split()[0]
                assert kind in {"apply", "refine"}
                out.append(f'{prefix}key_graph "{p}" "{s}" {step} "prescribed" "{kind}" "{FAMILY[p][step]}" ({tactic})')
            else:
                out.append(line)
        m = re.match(r'^(\s*(?:· )?)(exact .*)$', out[-1])
        assert m, decl
        prefix, action = m.groups()
        out[-1] = f'{prefix}key_graph "{pair}" "{side}" 100 "terminal" "exact" "{TERMINAL[pair]}" ({action})'
        assert (pair, side) not in terminals
        terminals.add((pair, side))
        blocks.append("\ntheorem " + "\n".join(out))
    expected = {(p, s, i) for p, acts in FAMILY.items() for s in ("source", "target") for i in range(len(acts))}
    assert keys == expected and len(keys) == 18
    assert terminals == {(p, s) for p in FAMILY for s in ("source", "target")}
    return "import Mathlib\n" + extract + "\n" + exporter + "\n" + header + "\n".join(blocks) + "\n#check " + suffix

if __name__ == "__main__":
    root = Path(__file__).resolve().parent.parent
    out = Path(sys.argv[1])
    out.write_text(assemble((root / "ExtractGraph.lean").read_text(),
                            (root / "plato-dual/ProofStateGraph.tail.lean").read_text(),
                            (root / "OrderDualProofStepTransport.lean").read_text()))

import json, pathlib, re, sys

candidate = pathlib.Path(__file__).parent
home = candidate.parent / "runner"
weights = json.loads(pathlib.Path(sys.argv[1]).read_text())
assert len(weights) == 12 and all(len(row) == 13 and all(type(x) is int and abs(x) <= 100000 for x in row) for row in weights)
line = "def modelWeights : Array (Array Int) := #[" + ",".join("#[" + ",".join(str(x) for x in row) + "]" for row in weights) + "]"
tail, n = re.subn(r"^def modelWeights : Array \(Array Int\) := .*$", lambda _: line, (home / "Search.tail.lean").read_text(), flags=re.M)
assert n == 1

def patch(old, new):
    global tail
    assert tail.count(old) == 1, old
    tail = tail.replace(old, new)

patch("def order (mode", """def sideMatch (f : Array Int) (i : Nat) : Int :=
  match i with
  | 2 => f[10]!
  | 3 => f[11]!
  | _ => 0

def order (mode""")
patch("let score := if mode == 4 then", "let score := if mode == 4 || mode == 5 then")
patch("if mode == 3 || mode == 4 then indices.mergeSort", "if mode == 3 || mode == 4 || mode == 5 then indices.mergeSort")
patch("let sa := 101 * score a + residual f a\n    let sb := 101 * score b + residual f b", "let sa := 101 * score a + (if mode == 5 then sideMatch f a else residual f a)\n    let sb := 101 * score b + (if mode == 5 then sideMatch f b else residual f b)")
patch("for mask in [:1024]", "for mask in [:4096]")
patch("(List.range 10).toArray.map", "(List.range 12).toArray.map")
patch('  IO.println "LAZY_PREACTION_STRATUM_CHECK 1024 ok"', '''    let matched := order 5 f 12
    if matched.length != 12 || (List.range 12).any (fun i => !matched.contains i) ||
       matched.map (typedScore f) != symbolic.map (typedScore f) then
      throw (IO.userError s!"invalid side match tier order at {mask}")
  IO.println "LAZY_PREACTION_STRATUM_CHECK 4096 ok"''')
patch("let f ← features", "let f ← if mode ≤ 1 then features else candidateFeatures")
patch("then [0,1,2,3,4] else [4,3,2,1,0]", "then [0,1,2,3,4,5] else [5,4,3,2,1,0]")
fixture = pathlib.Path(sys.argv[2]).read_text()
print((home / "Features.lean").read_text() + "\nnamespace LazyPreaction\n" + (candidate / "CandidateFeatures.lean").read_text() + "\nend LazyPreaction\n" + tail + fixture)

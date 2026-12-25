from pathlib import Path
p=Path('real_mathlib/ExtractGraph.lean')
src=p.read_text()
marker='\ndef main (args : List String) : IO UInt32 := do'
assert src.count(marker)==1 and src.startswith('import Lean\n')
src=src.split(marker)[0][len('import Lean\n'):]
old='''          | _ => pure ()
    i := i + 1'''
new='''          | .thmInfo tv =>
            modify fun st => { st with exprMemo := {} }
            let valRoot ← encodeExpr ci.levelParams depth tv.value
            modify fun st => { st with valueRoots := st.valueRoots.insert i valRoot }
          | _ => throw "Proof corpus roots must be theorems"
    i := i + 1'''
assert src.count(old)==1
src=src.replace(old,new)
src=src.replace('''          | .defnInfo dv =>
            modify fun st => { st with exprMemo := {} }
            let valRoot ← encodeExpr ci.levelParams depth dv.value
            modify fun st => { st with valueRoots := st.valueRoots.insert i valRoot }
''','')
src=src.replace('toJson "lean-expr-dag-v1"','toJson "lean-proof-expr-dag-v1"')
src=src.replace('("definitionValues", toJson includeDefinitions)','("proofValues", toJson includeDefinitions)')
tail=Path('real_mathlib/plato-dual/ProofCorpus.tail.lean').read_text()
Path('/tmp/ActualProofCorpus.lean').write_text('import Mathlib\nimport Mathlib.Tactic.Translate.ToDual\n'+src+'\n'+tail)

# Independently kernel-certified Mathlib finite interpretation corpus

Run [51752129591](https://github.com/555tery/conjecture-truth-prediction/actions/runs/51752129591), commit fd8bda7d67978784338c9c0d906cefad00979217. Artifact **17835434658**, Lean 4.37.0. Corrected four positive DFA proof scripts (explicit rewrites), no unknowns. Exact concrete finite maps or explicit refutations certified in Lean:

| Family | Positive | Negative | Unknown |
|---|---:|---:|---:|
| DFA language transport | 4 | 158 | 0 |
| SimpleGraph reachability transfer | 22 | 102 | 0 |
| Total | 26 | 260 | 0 |

Assembled 286 distinct anonymous graph records (about 51 MiB, node count 1477–2589); no exact serialized graph-payload collision or conflicting labels. Raw corpus, certificate files and report retained in CI artifact, not committed. All records from independent finite automata/simple graph families, not Burnside/Jespers; complete maps to concrete finite endpoints, not unrestricted interpretations. These are heavily imbalanced train-only candidate certificates, not a complete-frontier model evaluation. Further partial-state labels require independently enumerated exact finite continuation sets and must not treat failed Lean search as a negative. Source proof bodies and certificate labels are not included in model-visible input. Separate hard frontier fixtures continue in independent checks.

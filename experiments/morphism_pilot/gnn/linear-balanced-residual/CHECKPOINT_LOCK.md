# Model checkpoint lock before test labels

Frozen 45 checkpoints, sizes 30/60/120/480/1200 × three architectures × seeds17/71/271. SHA256 checkpoint ledger 28c9f1d94de96e3c5ca7e414caa8e2b9fe4ee0ec5261a2105e1e87baa1926432. Test labels not generated at this lock. Policy code and prelabel input hashes frozen in prior commits; no test fitting, selection or disabling any seed.

Original validation40 zero mixed; additional validation48 only one mixed frontier/two comparisons exact symbolic correctly ordered. No informative validation for model selection; report both as feasibility failure. Training-size 1200: 12,272 states, 7,867 groups, 1,241 nonzero regret pairs; training local replay grammar136756, scalar136519, strong pair134080, residual/linear137113, derived MLP137317. More data alone did not improve this training objective's work metric. Per-group normalized loss cancels absolute regret when a binary group has one pair; future absolute work-weighted objective and pair-conditioned features must be separately preregistered, not retrofit this test.

After this commit the first frozen test labels can be generated and all frozen policies evaluated once. No claim of general Lean search advantage.

def candidateFeatures : TacticM (Array Int) := do
  let fs ← LazyPreaction.features
  let gs ← getUnsolvedGoals
  if gs.isEmpty then return fs ++ #[0,0]
  gs.head!.withContext do
    let t ← instantiateMVars (← gs.head!.getType)
    if LazyPreaction.headName t != `Or then return fs ++ #[0,0]
    let args := t.getAppArgs
    let l := args[0]!
    let r := args[1]!
    let mut hasL := false
    let mut hasR := false
    for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      hasL := hasL || ty == l
      hasR := hasR || ty == r
    return fs ++ #[if hasL then 1 else 0, if hasR then 1 else 0]

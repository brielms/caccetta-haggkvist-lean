import Aesop

declare_aesop_rule_sets [CHGraphFamilies]

namespace LeanCH.BR.CHForwardCatalog
open Lean Meta Elab Tactic Aesop
open Batteries (BinomialHeap)

/-- Select rules whose individual matches are reported by a timed comparison. -/
initialize catalogTraceRules : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun names n => names.insert n
    addImportedFn := fun modules => Id.run do
      let mut names := {}
      for entries in modules do
        for n in entries do names := names.insert n
      return names
    asyncMode := .sync
  }

/-- Reducible-head bucket key for fast `withReducible (isDefEq ...)` deduplication. -/
inductive HeadKey where
  | const (n : Name) (arg0? : Option Name)
  | forallE
  | other
  deriving BEq, Hashable

/-- Persistent forward-chaining state carried across worklist rounds and split
children so already-indexed hypotheses are never re-indexed or re-joined from
scratch when a goal grows monotonically. -/
structure CachedForwardState where
  fs : ForwardState
  indexed : Std.HashMap FVarId Expr
  targetType : Expr
  unproved : Array ForwardRuleMatch := #[]
  knownByHead : Std.HashMap HeadKey (Array Expr) := {}

private abbrev Queue := BinomialHeap ForwardRuleMatch ForwardRuleMatch.le

private def headKeyOf (e : Expr) : MetaM HeadKey :=
  withNewMCtxDepth <| withReducible do
    let e ← whnf e
    if e.isForall then
      return .forallE
    match e.getAppFn with
    | .const n _ =>
      if n == ``Not then
        return .forallE
      let args := e.getAppArgs
      if args.size > 0 && (n == ``LE.le || n == ``LT.lt || n == ``Eq || n == ``Dvd.dvd) then
        let a0 ← whnf args[0]!
        return .const n a0.getAppFn.constName?
      else
        return .const n none
    | _ => return .other

private def insertHeadKey (m : Std.HashMap HeadKey (Array Expr)) (k : HeadKey) (e : Expr) :
    Std.HashMap HeadKey (Array Expr) :=
  match m[k]? with
  | some arr => m.insert k (arr.push e)
  | none => m.insert k #[e]

private def isHypRedundantFast (type : Expr)
    (knownByHead : Std.HashMap HeadKey (Array Expr)) : MetaM Bool :=
  withNewMCtxDepth <| withReducible do
    let key ← headKeyOf type
    let checkBucket (k : HeadKey) : MetaM Bool :=
      match knownByHead[k]? with
      | none => pure false
      | some arr => arr.anyM (isDefEq type ·)
    if ← checkBucket key then return true
    match key with
    | .const n (some _) =>
      if ← checkBucket (.const n none) then return true
      checkBucket .other
    | .const _ none => checkBucket .other
    | .forallE => checkBucket .other
    | .other =>
      for (_, arr) in knownByHead do
        if ← arr.anyM (isDefEq type ·) then return true
      return false

/-- Update only those rules in `dirty` that received new hypotheses or pattern
substitutions since the last flush, instead of re-elaborating all ~600 rules. -/
private def updateDirty (goal : MVarId) (fs : ForwardState)
    (dirty : Std.HashSet RuleName) : BaseM (ForwardState × Array ForwardRuleMatch) := do
  let mut ruleStates := fs.ruleStates
  let mut ms := #[]
  for rule in dirty do
    if let some rs := ruleStates.find? rule then
      let (rs, ms') ← rs.update goal
      ruleStates := ruleStates.insert rule rs
      ms := ms ++ ms'
  return ({ fs with ruleStates }, ms)

/-- Work done by one saturation, reported with CH_REPLAY_TIMING. -/
private structure Tally where
  visited : Nat := 0
  remembered : Nat := 0
  verbatim : Nat := 0
  reducible : Nat := 0
  added : Nat := 0
  proofMs : Nat := 0
  compareMs : Nat := 0
  stateMs : Nat := 0

/-- A complete match is a rule with its instantiation. Its conclusion is a
function of those two, so the statement found once is the statement found
on every later visit to the same match. -/
private abbrev MatchKey := Name × Array (Option Expr) × Array (Option Level)

initialize conclusions : IO.Ref (Std.HashMap MatchKey Expr) ← IO.mkRef {}

private def matchKey (m : ForwardRuleMatch) : MatchKey :=
  let (args,levels) := m.match.reconstructArgs m.rule
  (m.rule.name.name,args,levels)

/-- Apply a complete match exactly as Aesop's `ForwardRuleMatch.apply` does
with `skipExistingProps`. Aesop compares the new statement with every
hypothesis up to reducible unfolding. A statement that is present word for
word passes that test at once; otherwise we check only hypotheses in the
matching reducible-head bucket via `isHypRedundantFast`. -/
private def applyMatch (goal : MVarId) (m : ForwardRuleMatch) (known : Std.HashSet Expr)
    (knownByHead : Std.HashMap HeadKey (Array Expr))
    (tally : Tally) : ScriptT BaseM (Option (MVarId × FVarId × Array FVarId × Expr) × Tally) :=
  goal.withContext do
    let tally := { tally with visited := tally.visited+1 }
    let key := matchKey m
    if let some statement := (← conclusions.get)[key]? then
      if known.contains statement then return (none,{ tally with remembered := tally.remembered+1 })
    let t0 ← IO.monoMsNow
    let some prf ← m.getProof goal | return (none,tally)
    let type ← inferType prf
    let statement ← instantiateMVars type
    conclusions.modify (·.insert key statement)
    let t1 ← IO.monoMsNow
    let tally := { tally with proofMs := tally.proofMs+(t1-t0) }
    if known.contains statement then return (none,{ tally with verbatim := tally.verbatim+1 })
    let redundant ← isHypRedundantFast statement knownByHead
    let tally := { tally with compareMs := tally.compareMs+((← IO.monoMsNow)-t1) }
    if redundant then return (none,{ tally with reducible := tally.reducible+1 })
    let name ← getUnusedUserName forwardHypPrefix
    let hyp := { userName := name, value := prf, type }
    let (goal, #[hyp]) ← assertHypothesisS goal hyp (md := .default)
      | throwError "saturate: asserting one hypothesis returned a different number"
    let tally := { tally with added := tally.added+1 }
    if ! m.rule.destruct then
      return (some (goal,hyp,#[],statement),tally)
    let usedPropHyps ← goal.withContext m.getPropHyps
    let (goal,_) ← tryClearManyS goal usedPropHyps
    return (some (goal,hyp,usedPropHyps,statement),tally)

/-- Aesop's stateful saturation loop with persistent `CachedForwardState` reuse,
dirty-rule wavefront batching (`updateDirty`), and head-bucketed reducible dedup. -/
private partial def saturateIndexedCached (rs : LocalRuleSet) (goal : MVarId)
    (cache? : Option CachedForwardState := none) :
    ScriptT BaseM (MVarId × Tally × CachedForwardState) :=
  goal.withContext do
    goal.checkNotAssigned `saturate
    let t0 ← IO.monoMsNow
    let timed := (← IO.getEnv "CH_REPLAY_TIMING").isSome
    let env ← getEnv
    let traced := if timed then catalogTraceRules.getState env else {}
    let targetType ← instantiateMVars (← goal.getType)
    let mut warmCache : Option CachedForwardState := none
    let mut newDecls : Array (LocalDecl × Expr) := #[]
    let mut known : Std.HashSet Expr := {}
    if let some cache := cache? then
      if targetType == cache.targetType then
        let mut matched := 0
        let mut mismatch := false
        for ldecl in ← getLCtx do
          if ldecl.isImplementationDetail then continue
          let ty ← instantiateMVars ldecl.type
          known := known.insert ty
          match cache.indexed[ldecl.fvarId]? with
          | some oldTy =>
            if oldTy == ty then matched := matched + 1
            else mismatch := true
          | none =>
            newDecls := newDecls.push (ldecl, ty)
        if !mismatch && matched == cache.indexed.size then
          warmCache := some cache
    if let some cache := warmCache then
      if newDecls.isEmpty then
        let stateMs := (← IO.monoMsNow) - t0
        if timed then
          logInfo m!"CH-TYPED-STATE {← goal.getTag} cached=true newHyps=0 indexMs=0 patternMs=0 enqueueMs=0 updateMs=0 initialMatches=0"
        return (goal, { stateMs }, cache)
      let mut indexed := cache.indexed
      let mut knownByHead := cache.knownByHead
      let mut slot : Std.HashMap RuleName Nat := {}
      let mut groups : Array (ForwardRule × Array (FVarId × PremiseIndex)) := #[]
      let mut hyps := cache.fs.hyps
      let mut patterned : Array (FVarId × Array (ForwardRule × Substitution)) := #[]
      let mut dirty : Std.HashSet RuleName := {}
      let mut indexMs := 0
      let mut patternMs := 0
      for (ldecl, ty) in newDecls do
        indexed := indexed.insert ldecl.fvarId ty
        knownByHead := insertHeadKey knownByHead (← headKeyOf ty) ty
        let a ← IO.monoMsNow
        let rules ← rs.applicableForwardRules ldecl.type
        let b ← IO.monoMsNow
        let patInsts ← rs.forwardRulePatternSubstsInLocalDecl ldecl
        indexMs := indexMs + (b - a)
        patternMs := patternMs + ((← IO.monoMsNow) - b)
        for (r, i) in rules do
          dirty := dirty.insert r.name
          match slot[r.name]? with
          | some k => groups := groups.modify k fun (rule, items) => (rule, items.push (ldecl.fvarId, i))
          | none =>
            slot := slot.insert r.name groups.size
            groups := groups.push (r, #[(ldecl.fvarId, i)])
        unless rules.isEmpty do
          hyps := hyps.insert ldecl.fvarId (rules.map fun (r, i) => (r.name, i)).toPArray'
        unless patInsts.isEmpty do
          for (r, _) in patInsts do dirty := dirty.insert r.name
          patterned := patterned.push (ldecl.fvarId, patInsts)
      let c ← IO.monoMsNow
      let mut ruleStates := cache.fs.ruleStates
      for (r, items) in groups do
        let mut state := (ruleStates.find? r.name).getD r.initialRuleState
        for (h, i) in items do state := state.enqueueRawHyp (.fvarId h) i
        ruleStates := ruleStates.insert r.name state
      let mut fs : ForwardState := { cache.fs with ruleStates, hyps }
      for (h, patInsts) in patterned do fs := fs.enqueuePatSubsts (.hyp h) patInsts
      let enqueueMs := (← IO.monoMsNow) - c
      let u ← IO.monoMsNow
      let (ready, ruleMatches) ← updateDirty goal fs dirty
      let updateMs := (← IO.monoMsNow) - u
      let mut queue : Queue := ∅
      for m in ruleMatches do queue := queue.insert m
      for um in cache.unproved do queue := queue.insert um
      if timed then
        logInfo m!"CH-TYPED-STATE {← goal.getTag} cached=true newHyps={newDecls.size} indexMs={indexMs} patternMs={patternMs} enqueueMs={enqueueMs} updateMs={updateMs} initialMatches={ruleMatches.size}"
      go traced targetType ready indexed queue {} #[] false ∅ known knownByHead goal { stateMs := (← IO.monoMsNow) - t0 }
    else
      known := {}
      let mut knownByHead : Std.HashMap HeadKey (Array Expr) := {}
      let mut indexed : Std.HashMap FVarId Expr := {}
      let mut queue : Queue := ∅
      let mut slot : Std.HashMap RuleName Nat := {}
      let mut groups : Array (ForwardRule × Array (FVarId × PremiseIndex)) := #[]
      let mut hyps : PHashMap FVarId (PArray (RuleName × PremiseIndex)) := {}
      let mut patterned : Array (FVarId × Array (ForwardRule × Substitution)) := #[]
      let mut dirty : Std.HashSet RuleName := {}
      let mut indexMs := 0
      let mut patternMs := 0
      for ldecl in ← getLCtx do
        if ldecl.isImplementationDetail then continue
        let ty ← instantiateMVars ldecl.type
        known := known.insert ty
        knownByHead := insertHeadKey knownByHead (← headKeyOf ty) ty
        indexed := indexed.insert ldecl.fvarId ty
        let a ← IO.monoMsNow
        let rules ← rs.applicableForwardRules ldecl.type
        let b ← IO.monoMsNow
        let patInsts ← rs.forwardRulePatternSubstsInLocalDecl ldecl
        indexMs := indexMs + (b - a)
        patternMs := patternMs + ((← IO.monoMsNow) - b)
        for (r, i) in rules do
          dirty := dirty.insert r.name
          match slot[r.name]? with
          | some k => groups := groups.modify k fun (rule, items) => (rule, items.push (ldecl.fvarId, i))
          | none =>
            slot := slot.insert r.name groups.size
            groups := groups.push (r, #[(ldecl.fvarId, i)])
        unless rules.isEmpty do
          hyps := hyps.insert ldecl.fvarId (rules.map fun (r, i) => (r.name, i)).toPArray'
        unless patInsts.isEmpty do
          for (r, _) in patInsts do dirty := dirty.insert r.name
          patterned := patterned.push (ldecl.fvarId, patInsts)
      let c ← IO.monoMsNow
      let mut ruleStates : PHashMap RuleName RuleState := {}
      for (r, items) in groups do
        if traced.contains r.name.name then
          let required := r.slotClusters.flatten.map (·.premiseIndex.toNat)
          let seen := (items.map (·.2.toNat)).toList.eraseDups
          logInfo m!"CH-RULE-SLOTS {← goal.getTag} {r.name.name} required={required} indexed={seen}"
        let mut state := r.initialRuleState
        for (h, i) in items do state := state.enqueueRawHyp (.fvarId h) i
        ruleStates := ruleStates.insert r.name state
      let mut fs : ForwardState := { ruleStates, hyps, patSubsts := {} }
      for (h, patInsts) in patterned do fs := fs.enqueuePatSubsts (.hyp h) patInsts
      let enqueueMs := (← IO.monoMsNow) - c
      let patInsts ← rs.forwardRulePatternSubstsInExpr (← goal.getType)
      for (r, _) in patInsts do dirty := dirty.insert r.name
      fs := fs.enqueueTargetPatSubsts patInsts
      for m in rs.constForwardRuleMatches do queue := queue.insert m
      let u ← IO.monoMsNow
      let (ready, ruleMatches) ← updateDirty goal fs dirty
      let updateMs := (← IO.monoMsNow) - u
      for m in ruleMatches do queue := queue.insert m
      if timed then
        logInfo m!"CH-TYPED-STATE {← goal.getTag} cached=false indexMs={indexMs} patternMs={patternMs} enqueueMs={enqueueMs} updateMs={updateMs} initialMatches={ruleMatches.size}"
      go traced targetType ready indexed queue {} #[] false ∅ known knownByHead goal { stateMs := (← IO.monoMsNow) - t0 }
where
  go (traced : NameSet) (targetType : Expr) (fs : ForwardState)
      (indexed : Std.HashMap FVarId Expr) (queue : Queue)
      (dirty : Std.HashSet RuleName)
      (unproved : Array ForwardRuleMatch) (addedSinceRetry : Bool)
      (erasedHyps : Std.HashSet FVarId) (known : Std.HashSet Expr)
      (knownByHead : Std.HashMap HeadKey (Array Expr))
      (goal : MVarId) (tally : Tally) : ScriptT BaseM (MVarId × Tally × CachedForwardState) := do
    checkSystem "saturate"
    goal.withContext do
      let some (m, queue) := queue.deleteMin
        | if !dirty.isEmpty then
            let t0 ← IO.monoMsNow
            let (fs, ruleMatches) ← updateDirty goal fs dirty
            let queue := ruleMatches.foldl (init := queue) fun queue m => queue.insert m
            let tally := { tally with stateMs := tally.stateMs + ((← IO.monoMsNow) - t0) }
            return ← go traced targetType fs indexed queue {} unproved addedSinceRetry erasedHyps known knownByHead goal tally
          else if !unproved.isEmpty && addedSinceRetry then
            let mut retryQueue : Queue := ∅
            for um in unproved do
              unless um.anyHyp erasedHyps.contains do
                retryQueue := retryQueue.insert um
            if retryQueue.isEmpty then
              return (goal, tally, { fs, indexed, targetType, unproved := #[], knownByHead })
            else
              return ← go traced targetType fs indexed retryQueue {} #[] false erasedHyps known knownByHead goal tally
          else
            let kept := unproved.filter fun um => !um.anyHyp erasedHyps.contains
            return (goal, tally, { fs, indexed, targetType, unproved := kept, knownByHead })
      if m.rule.name.phase == .unsafe || m.anyHyp erasedHyps.contains then
        return ← go traced targetType fs indexed queue dirty unproved addedSinceRetry erasedHyps known knownByHead goal tally
      let old := tally
      let (result, tally) ← applyMatch goal m known knownByHead tally
      let isUnproved := result.isNone &&
        tally.remembered == old.remembered &&
        tally.verbatim == old.verbatim &&
        tally.reducible == old.reducible
      if traced.contains m.rule.name.name then
        let status := if result.isSome then "added" else if tally.remembered > old.remembered then "remembered"
          else if tally.verbatim > old.verbatim then "verbatim" else if tally.reducible > old.reducible then "reducible"
          else "unproved"
        logInfo m!"CH-RULE {← goal.getTag} {m.rule.name.name} {status}"
        if let some (_, _, _, statement) := result then
          logInfo m!"CH-RULE-FACT {← goal.getTag} {m.rule.name.name} {statement}"
      let some (goal, hyp, removedHyps, statement) := result
        | let unproved := if isUnproved then unproved.push m else unproved
          return ← go traced targetType fs indexed queue dirty unproved addedSinceRetry erasedHyps known knownByHead goal tally
      goal.withContext do
        let t0 ← IO.monoMsNow
        let mut dirty := dirty
        let mut fs := fs
        let mut indexed := indexed
        let mut erasedHyps := erasedHyps
        for h in removedHyps do
          if let some hs := fs.hyps.find? h then
            for (r, _) in hs do dirty := dirty.insert r
          if let some ps := fs.patSubsts.find? (.hyp h) then
            for (r, _) in ps do dirty := dirty.insert r
          fs := fs.eraseHyp h
          indexed := indexed.erase h
          erasedHyps := erasedHyps.insert h
        let type ← hyp.getType
        let rules ← rs.applicableForwardRules type
        let patInsts ← rs.forwardRulePatternSubstsInLocalDecl (← hyp.getDecl)
        for (r, _) in rules do dirty := dirty.insert r.name
        for (r, _) in patInsts do dirty := dirty.insert r.name
        fs := fs.enqueueHypWithPatSubsts hyp rules patInsts
        indexed := indexed.insert hyp statement
        let known := known.insert statement
        let knownByHead ←
          if removedHyps.isEmpty then
            pure (insertHeadKey knownByHead (← headKeyOf statement) statement)
          else do
            let mut kbh : Std.HashMap HeadKey (Array Expr) := {}
            for ldecl in ← getLCtx do
              if ldecl.isImplementationDetail then continue
              let ty ← instantiateMVars ldecl.type
              kbh := insertHeadKey kbh (← headKeyOf ty) ty
            pure kbh
        if removedHyps.isEmpty then
          -- Wavefront batching: defer `updateDirty` until the current queue wave drains!
          go traced targetType fs indexed queue dirty unproved true erasedHyps known knownByHead goal
            { tally with stateMs := tally.stateMs + ((← IO.monoMsNow) - t0) }
        else
          let (fs', ruleMatches) ← updateDirty goal fs dirty
          let queue := ruleMatches.foldl (init := queue) fun queue m => queue.insert m
          go traced targetType fs' indexed queue {} unproved true erasedHyps known knownByHead goal
            { tally with stateMs := tally.stateMs + ((← IO.monoMsNow) - t0) }

/-- Build the `CHGraphFamilies` forward rule set once per replay call. -/
def buildRuleSet : TacticM (LocalRuleSet × Aesop.Options') := do
  let options ← Aesop.Frontend.mkForwardOptions none false
  let sets ← Aesop.Frontend.getGlobalRuleSets #[`CHGraphFamilies]
  let rules ← Aesop.mkLocalRuleSet sets options
  return (rules, options)

/-- Run `CHGraphFamilies` saturation on `goal`, reusing `cache?` when available.
With `CH_REPLAY_BASELINE` set, delegates directly to `Aesop.saturate`. -/
def saturateWithCache (rules : LocalRuleSet) (options : Aesop.Options') (goal : MVarId)
    (cache? : Option CachedForwardState) : TacticM (MVarId × Option CachedForwardState) := withCurrHeartbeats do
  let original := (← IO.getEnv "CH_REPLAY_BASELINE").isSome ||
    !(aesop.dev.statefulForward.get (← getOptions))
  let prior := (← goal.getDecl).lctx
  let (next, nextCache) ← if original then
    pure ((← Aesop.saturate rules goal options).1, none)
  else do
    let (((next, tally, nextCache), _), _) ← (saturateIndexedCached rules goal cache?).run.run
    if (← IO.getEnv "CH_REPLAY_TIMING").isSome then
      logInfo m!"CH-TYPED {← goal.getTag} matches={tally.visited} remembered={tally.remembered} verbatim={tally.verbatim} reducible={tally.reducible} added={tally.added} proofMs={tally.proofMs} compareMs={tally.compareMs} stateMs={tally.stateMs}"
    pure (next, some nextCache)
  next.withContext do
    let finalCtx := (← next.getDecl).lctx
    for l in finalCtx do
      unless l.isImplementationDetail || prior.contains l.fvarId do
        logInfo m!"CH-FORWARD {← next.getTag} {l.type}"
  return (next, nextCache)

/-- Saturate precisely the registered graph rules. The Aesop forward index
matches by type and term, so distinct instances of a rule can fire on
different labels in the same context. No depth cutoff is supplied.

With CH_REPLAY_BASELINE set this calls `Aesop.saturate` unchanged. -/
elab "saturate_ch_families" : tactic => withCurrHeartbeats do
  let (rules, options) ← buildRuleSet
  let g ← getMainGoal
  let (next, _) ← saturateWithCache rules options g none
  replaceMainGoal [next]
end LeanCH.BR.CHForwardCatalog

import Lean.Elab.Tactic.Omega

namespace LeanCH.BR.CHLinearClosure
open Lean Meta Elab Tactic

private def integerType (t : Expr) : Bool := t.isConstOf ``Nat || t.isConstOf ``Int

/-- Treat named order parameters and finite cardinalities as variables without opening their arguments. -/
private def parameter (e : Expr) : Bool :=
  e.isFVar || [`LeanCH.BR.CHRuleCatalog.Input.n, `LeanCH.BR.CHRuleCatalog.Input.s,
    `LeanCH.BR.CHRuleCatalog.cutoff, `CH.ceilDiv, `Finset.card, `Fintype.card].contains (e.getAppFn.constName?.getD Name.anonymous)

private partial def atoms (e : Expr) : Option (Array Expr) := do
  let e := e.consumeMData
  if parameter e then return #[e]
  if e.nat?.isSome || e.isRawNatLit then return #[]
  let fn ← e.getAppFn.constName?
  let args := e.getAppArgs
  if [``Nat.succ, ``Int.ofNat, ``Neg.neg].contains fn then
    return ← atoms (← args.back?)
  let b ← args.back?
  let a ← args[args.size-2]?
  unless [``HAdd.hAdd, ``HSub.hSub, ``Nat.add, ``Nat.sub, ``Int.add, ``Int.sub].contains fn ||
      ([``HMul.hMul, ``Nat.mul, ``Int.mul].contains fn && (a.int?.isSome || b.int?.isSome || a.isRawNatLit || b.isRawNatLit)) do failure
  return (← atoms a) ++ (← atoms b)

private def sides (p : Expr) : Option (Expr × Expr) := do
  if let some (ty,a,b) := p.eq? then
    guard (integerType ty)
    return (a,b)
  let fn ← p.getAppFn.constName?
  let args := p.getAppArgs
  if [``LT.lt, ``LE.le, ``GT.gt, ``GE.ge].contains fn then
    guard (args.size == 4 && integerType args[0]!)
  else
    guard ([``Nat.lt, ``Nat.le, ``Int.lt, ``Int.le].contains fn && args.size == 2)
  let a := args[args.size-2]!
  let b := args.back!
  return if fn == ``GT.gt || fn == ``GE.ge then (b,a) else (a,b)

/-- Run omega on a closed implication. Numeric parameters are bound afresh, so
the solver has no access to graph definitions, local instances, or other hypotheses. -/
def closeLinear (g : MVarId) : TacticM Unit := do
  let mut candidates : Array (Expr × Expr × Array Expr) := #[]
  let mut seen : Std.HashSet Expr := {}
  let mut orders : Std.HashMap (Expr × Expr) (Bool × Nat) := {}
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t := d.type.consumeMData
      let some (a,b) := sides t | continue
      if seen.contains t then continue
      let some left := atoms a | continue
      let some right := atoms b | continue
      seen := seen.insert t
      let strict := [``LT.lt, ``GT.gt, ``Nat.lt, ``Int.lt].contains (t.getAppFn.constName?.getD .anonymous)
      let entry := (t, d.toExpr, left ++ right)
      if let some (other,idx) := orders[(b,a)]? then
        if strict || other then
          candidates := #[candidates[idx]!, entry]
          break
      let idx := candidates.size
      let remember (key : Expr × Expr) (table : Std.HashMap (Expr × Expr) (Bool × Nat)) :=
        if table[key]?.any Prod.fst then table else table.insert key (strict,idx)
      orders := remember (a,b) orders
      if t.isAppOfArity ``Eq 3 then orders := remember (b,a) orders
      candidates := candidates.push entry
  if candidates.isEmpty then return
  -- Simple clashes are found over the entire context. Bound the general affine solve.
  let selected := candidates.extract (candidates.size - 128) candidates.size
  let types := selected.map Prod.fst
  let proofs := selected.map (·.2.1)
  let params := (selected.flatMap (·.2.2)).foldl
    (fun acc p => if acc.contains p then acc else acc.push p) (#[] : Array Expr)
  let mut names : Std.HashMap Expr Expr := {}
  let mut vars := #[]
  let mut sorts := #[]
  for p in params do
    let v := mkFVar (← mkFreshFVarId)
    names := names.insert p v
    vars := vars.push v
    let sort ← inferType p
    unless integerType sort do return
    sorts := sorts.push sort
  let mut target ← mkArrowN (types.map fun t => t.replace fun e => names[e]?) (mkConst ``False)
  target := target.abstract vars
  for sort in sorts.reverse do target := .forallE `x sort target .default
  if target.hasFVar || target.hasMVar then return
  let goals ← getGoals
  let saved ← saveState
  try
    let prf ← withLCtx {} #[] do
      let test ← mkFreshExprSyntheticOpaqueMVar target
      setGoals [test.mvarId!]
      withCurrHeartbeats <| withTheReader Core.Context (fun ctx => {ctx with maxHeartbeats := 2000000}) do
        withoutRecover <| evalTactic (← `(tactic| intros; omega -splitDisjunctions -splitNatSub -splitMinMax))
      unless (← getGoals).isEmpty do throwError "arithmetic remains open"
      instantiateMVars test
    let contradiction := (mkAppN (mkAppN prf params) proofs).headBeta
    setGoals goals
    g.assign (← mkFalseElim (← g.getType) contradiction)
    replaceMainGoal []
    let used := (collectFVars {} contradiction).fvarSet
    let labels ← proofs.filterMapM fun h => do
      if used.contains h.fvarId! then return some (← h.fvarId!.getUserName)
      return none
    logInfo m!"CH-NUMERIC-CLOSE {← g.getTag} premises={labels}"
  catch err =>
    saved.restore
    if err.isInterrupt || (err.isRuntime && !err.isMaxHeartbeat) then throw err

end LeanCH.BR.CHLinearClosure

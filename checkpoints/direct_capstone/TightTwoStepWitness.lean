import Mathlib.Tactic

/-! Exact finite computations for the 24-vertex counterexample to tight two-step pruning.
The reduction from individual vertices to these ten type masks is in the checkpoint README. -/

namespace LeanCH.DirectCapstone.TightTwoStepWitness

private def rows : Array Nat := #[928, 96, 74, 66, 66, 896, 33, 284, 28, 28]
private def weights : Array Nat := #[2, 2, 1, 1, 4, 4, 4, 1, 1, 4]
private def types := List.range 10

private def image (s : Nat) : Nat :=
  types.foldl (fun z i => if s.testBit i then z ||| rows[i]! else z) 0

private def mass (s : Nat) : Int :=
  (types.map (fun i => if s.testBit i then (weights[i]! : Int) else 0)).sum

private def images (s : Nat) : Nat × Nat × Nat :=
  let a := image s
  let b := image a
  (a, b, image b)

private def subsets (indices : List Nat) : List Nat :=
  indices.foldl (fun acc i => acc ++ acc.map (fun s => s ||| (1 <<< i))) [0]

/-- The root restrictions give one upper bound for Ψ and another for MIX. -/
private def rootCaps (i : Nat) : Int × Int :=
  let allowed := types.filter fun k =>
    let (_, second, third) := images (1 <<< k)
    !((second ||| third).testBit i)
  let sets := (subsets allowed).filter (fun s => s.testBit i)
  let values := sets.map fun s =>
    let (a, b, c) := images s
    (a.testBit i, mass s - mass a, mass b - mass c, mass a - mass b)
  let pairs := values.flatMap fun (hit, psiCol, mixCol, _) =>
    values.filterMap fun (hit', psiRow, _, mixRow) =>
      if hit && hit' then none else some (psiCol + psiRow, mixCol + mixRow)
  (pairs.foldl (fun z t => max z t.1) (-100), pairs.foldl (fun z t => max z t.2) (-100))

def upperBounds : Int × Int :=
  (types.map fun i =>
    let caps := rootCaps i
    ((weights[i]! : Int) * caps.1, (weights[i]! : Int) * caps.2)).foldl
    (fun (v, w) (v', w') => (v + v', w + w')) (0, 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem upperBounds_eq : upperBounds = (-78, -73) := by decide +kernel

private def psiCols : Array Nat := #[33, 66, 28, 24, 28, 32, 64, 896, 768, 896]
private def psiRows : Array Nat := #[97, 90, 28, 24, 28, 32, 64, 896, 768, 896]
private def mixCols : Array Nat := #[1, 26, 4, 8, 16, 33, 64, 128, 384, 640]
private def mixRows : Array Nat := #[1, 66, 772, 8, 276, 32, 66, 160, 256, 672]

private def compatible (p r : Array Nat) : Bool := types.all fun i =>
  (p[i]! &&& r[i]!).testBit i && types.all fun j =>
    let (a, b, _) := images p[j]!
    let (c, d, _) := images r[i]!
    !(((a ||| b).testBit i && c.testBit j) || (a.testBit i && d.testBit j))

private def scores (p r : Array Nat) : Int × Int × Int :=
  (types.map fun i =>
    let (a, b, c) := images p[i]!
    let (d, e, f) := images r[i]!
    let w : Int := weights[i]!
    (w * (mass p[i]! - mass a + mass r[i]! - mass d),
     w * (mass b - mass c + mass d - mass e),
     w * (2 * (mass p[i]! + mass r[i]!) + mass c + mass f - 3 * (mass a + mass d)))).foldl
    (fun (a, b, c) (d, e, f) => (a + d, b + e, c + f)) (0, 0, 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem attaining_pairs :
    compatible psiCols psiRows = true ∧ compatible mixCols mixRows = true ∧
    (scores psiCols psiRows).1 = -78 ∧ (scores mixCols mixRows).2.1 = -73 ∧
    (scores psiCols psiRows).2.2 = 156 := by decide +kernel

private def vertexChecks : Bool := types.all fun i =>
  let root := 1 <<< i
  let (a, b, c) := images root
  let ball := a ||| b ||| c
  let reached := types.foldl (fun s _ => s ||| image s) root
  !ball.testBit i && decide (mass ball ≤ 3 * mass a) && reached == 1023

/-- The proper type masks suffice to test expansion in the graph, since each nonempty
subset of a fiber has the same image as the full fiber. -/
private def expansionCheck : Bool :=
  (List.range 1022).all fun i => decide (mass (i + 1) < mass (image (i + 1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem graph_checks :
    mass 1023 = 24 ∧ image 1023 = 1023 ∧ vertexChecks = true ∧ expansionCheck = true := by
  decide +kernel

end LeanCH.DirectCapstone.TightTwoStepWitness

import checkpoints.flag_sos_20261202.FlagSOSN5

/-!
# Public Flag-SOS Results for the Caccetta–Häggkvist Triangle Case (`q = 3`)

Exposes the exact finite-`n` triangle bound `1721 * n ≤ 5000 * r` (`α = 0.3442`,
strictly improving Hladký–Král'–Norin `0.3465` for every finite `n ≥ 1`) in
`LeanCH.Results` directly on `CH.Digraph`, together with `#guard_msgs` axiom checks
and a satisfiable finite-graph witness confirming non-vacuity.
-/

namespace LeanCH.Results

/-- **Exact finite-`n` triangle bound (`α = 1721/5000 = 0.3442`).**
Every loopless digraph on `n ≥ 1` vertices with minimum out-degree `r` satisfying
`1721 * n ≤ 5000 * r` has a directed cycle of length at most `3`. -/
theorem ch_triangle_1721_5000 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 1721 * n ≤ 5000 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.FlagSOS.triangle_1721_5000 G hn hloop hdeg hbound

/-- Non-vacuity witness: the complete loopless digraph on `n = 2, r = 1` satisfies
all hypotheses of `ch_triangle_1721_5000` (`1721 * 2 ≤ 5000 * 1`). -/
example : CH.HasDirectedCycleAtMost (fun u v => decide (u ≠ v)) 2 3 := by
  refine ch_triangle_1721_5000 (n := 2) (r := 1) (fun u v => decide (u ≠ v)) (by omega) ?_ ?_ (by omega)
  · intro v _; simp
  · intro v _
    by_cases h0 : v = 0
    · refine ⟨[1], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; subst h0; decide
    · refine ⟨[0], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; refine ⟨by omega, by simp [h0]⟩

end LeanCH.Results

/-- info: 'LeanCH.Results.ch_triangle_1721_5000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_triangle_1721_5000

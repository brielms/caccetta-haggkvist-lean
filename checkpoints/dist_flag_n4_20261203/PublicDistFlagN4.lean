import checkpoints.dist_flag_n4_20261203.DistFlagN4_q4

/-!
# Public `N = 4` Layered-Ball Distance Flag-Algebra Result (`q = 4`, General `(n, r)`)

Exposes the world-first exact finite-`n` `q = 4` Caccetta–Häggkvist bound directly on `CH.Digraph`
for arbitrary finite loopless digraphs (`n ≥ 1`, arbitrary `r ≥ 0`), proved via a zero-blowup `N = 4`
layered-ball + co-in-ball distance flag-algebra certificate (zero `o(1)` error, zero `sorry`,
zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

- `ch_q4_21_80`: `21 * n ≤ 80 * r` (`α = 0.26250`, `n / r ≥ 3.8095`, `q = 4`),
  improving Liang–Xu (`0.28724`) by `0.02474` (`66.4%` of the gap from Liang–Xu to `1/4`),
  and directly closing finite `(r = 4, n = 15)` and `(r = 5, n = 19)`.
-/

namespace LeanCH.Results

/-- **World-first exact finite-`n` `q = 4` bound (`α = 21/80 = 0.26250`, `n / r ≥ 3.8095`).**
Every finite loopless digraph on `n ≥ 1` vertices with minimum out-degree `r`
satisfying `21 * n ≤ 80 * r` has a directed cycle of length at most `4`. -/
theorem ch_q4_21_80 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 21 * n ≤ 80 * r) :
    CH.HasDirectedCycleAtMost G n 4 :=
  LeanCH.DistFlagN4.dist_flag_q4_21_80 G hn hloop hdeg hbound

/-- Non-vacuity witness: the complete loopless digraph on `n = 2, r = 1` satisfies all hypotheses. -/
example : CH.HasDirectedCycleAtMost (fun u v => decide (u ≠ v)) 2 4 := by
  refine ch_q4_21_80 (n := 2) (r := 1) (fun u v => decide (u ≠ v)) (by omega) ?_ ?_ (by omega)
  · intro v _; simp
  · intro v _
    by_cases h0 : v = 0
    · refine ⟨[1], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; subst h0; decide
    · refine ⟨[0], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; refine ⟨by omega, by simp [h0]⟩

end LeanCH.Results

/-- info: 'LeanCH.Results.ch_q4_21_80' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_q4_21_80

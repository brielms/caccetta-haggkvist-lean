import checkpoints.flag_sos_20261202.FlagSOSN5
import checkpoints.flag_sos_20261202.FlagSOSN6
import checkpoints.flag_sos_20261202.FlagSOSN6T4_17_50

/-!
# Public Flag-SOS Results for the Caccetta–Häggkvist Triangle Case (`q = 3`)

Exposes exact finite-`n` triangle bounds directly on `CH.Digraph`, proved via
pure-kernel integer sum-of-squares flag-algebra certificates (zero `o(1)` error,
zero `native_decide`, standard axioms only):

The lexicographic transfer gives the stronger sufficient condition `17 * (n - 1) ≤ 50 * r`
for positive minimum degree. Its public corollaries cover the triangle row through degree 17
and all positive orders through 53 at degree 18.

- `ch_triangle_1721_5000`: `1721 * n ≤ 5000 * r` (`α = 0.3442`, `N = 5`, rank 27).
- `ch_triangle_171_500`:   `171 * n ≤ 500 * r`   (`α = 0.3420`, `N = 6`, `t = 2`, rank 51),
  strictly improving Hladký–Král'–Norin (`0.3465`) by `0.0045` (`34.2%` of the
  remaining gap to `1/3`), and closing `(r = 11, n = 32)` through `(r = 13, n = 38)`.
- `ch_triangle_17_50`:     `17 * n ≤ 50 * r`     (`α = 0.3400`, `N = 6`, `t = 0, 2, 4`, rank 144),
  strictly improving Hladký–Král'–Norin (`0.3465`) by `0.0065` (`49.4%` of the
  remaining gap to `1/3`), and closing all finite triangle cases through
  `(r = 16, n = 47)` and `(r = 17, n = 50)`.
-/

namespace LeanCH.Results

/-- **Exact finite-`n` triangle bound (`α = 1721/5000 = 0.3442`, `N = 5`).**
Every loopless digraph on `n ≥ 1` vertices with minimum out-degree `r` satisfying
`1721 * n ≤ 5000 * r` has a directed cycle of length at most `3`. -/
theorem ch_triangle_1721_5000 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 1721 * n ≤ 5000 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.FlagSOS.triangle_1721_5000 G hn hloop hdeg hbound

/-- **Exact finite-`n` triangle bound (`α = 171/500 = 0.3420`, `N = 6`, `t = 2`).**
Every loopless digraph on `n ≥ 1` vertices with minimum out-degree `r` satisfying
`171 * n ≤ 500 * r` has a directed cycle of length at most `3`. -/
theorem ch_triangle_171_500 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 171 * n ≤ 500 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.FlagSOS.triangle_171_500 G hn hloop hdeg hbound

/-- **Exact finite-`n` triangle bound (`α = 17/50 = 0.3400`, `N = 6`, `t = 0, 2, 4`).**
Every loopless digraph on `n ≥ 1` vertices with minimum out-degree `r` satisfying
`17 * n ≤ 50 * r` has a directed cycle of length at most `3`. -/
theorem ch_triangle_17_50 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 17 * n ≤ 50 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.FlagSOS.triangle_17_50 G hn hloop hdeg hbound

/-- Non-vacuity witness: the complete loopless digraph on `n = 2, r = 1` satisfies
all hypotheses of `ch_triangle_1721_5000`, `ch_triangle_171_500`, and `ch_triangle_17_50`. -/
example : CH.HasDirectedCycleAtMost (fun u v => decide (u ≠ v)) 2 3 := by
  refine ch_triangle_17_50 (n := 2) (r := 1) (fun u v => decide (u ≠ v)) (by omega) ?_ ?_ (by omega)
  · intro v _; simp
  · intro v _
    by_cases h0 : v = 0
    · refine ⟨[1], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; subst h0; decide
    · refine ⟨[0], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; refine ⟨by omega, by simp [h0]⟩

/-- The triangle case of CH holds for all degrees from one through seventeen. -/
theorem ch_triangle_through_seventeen {n r : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (hr : 0 < r) (upper : r ≤ 17) (order : n ≤ 3*r)
    (loops : CH.Loopless G n) (degree : CH.MinOutdegreeAtLeast G n r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.FlagSOS.triangle_17_50_pred G hn hr loops degree (by omega)

/-- At minimum outdegree eighteen, all positive orders through 53 force a short cycle. -/
theorem ch_triangle_eighteen_through_53 {n : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (order : n ≤ 53) (loops : CH.Loopless G n)
    (degree : CH.MinOutdegreeAtLeast G n 18) : CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.FlagSOS.triangle_17_50_pred G hn (by decide) loops degree (by omega)

end LeanCH.Results

/-- info: 'LeanCH.Results.ch_triangle_1721_5000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_triangle_1721_5000

/-- info: 'LeanCH.Results.ch_triangle_171_500' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_triangle_171_500

/-- info: 'LeanCH.Results.ch_triangle_17_50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_triangle_17_50

/-- info: 'LeanCH.Results.ch_triangle_through_seventeen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_triangle_through_seventeen

/-- info: 'LeanCH.Results.ch_triangle_eighteen_through_53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_triangle_eighteen_through_53

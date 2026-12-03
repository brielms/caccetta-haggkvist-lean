import checkpoints.flag_sos_20261202.DistFlagN3_q4
import checkpoints.flag_sos_20261202.DistFlagN3_q5
import checkpoints.flag_sos_20261202.DistFlagN3_q6
import checkpoints.flag_sos_20261202.DistFlagN3_q7
import checkpoints.flag_sos_20261202.DistFlagN3_q8

/-!
# Public Layered-Ball Distance Flag-Algebra Results (`q = 4, 5, 6, 7, 8`, General `(n, r)`)

Exposes exact finite-`n` Phase 4 Caccetta–Häggkvist bounds directly on `CH.Digraph`
for arbitrary finite loopless digraphs (`n ≥ 1`, arbitrary `r ≥ 0`), proved via
zero-blowup `N = 3` layered-ball distance flag-algebra certificates (zero `o(1)` error,
zero `sorry`, zero `native_decide`, standard axioms only):

- `ch_q4_269_1000`: `269 * n ≤ 1000 * r` (`α = 0.2690`, `n / r ≥ 3.7175`, `q = 4`).
- `ch_q5_217_1000`: `217 * n ≤ 1000 * r` (`α = 0.2170`, `n / r ≥ 4.6083`, `q = 5`).
- `ch_q6_23_125`:   `23 * n ≤ 125 * r`   (`α = 0.1840`, `n / r ≥ 5.4348`, `q = 6` — shatters `1/5 = 0.2000`).
- `ch_q7_161_1000`: `161 * n ≤ 1000 * r` (`α = 0.1610`, `n / r ≥ 6.2112`, `q = 7` — shatters `1/6 = 0.1667`).
- `ch_q8_29_200`:   `29 * n ≤ 200 * r`   (`α = 0.1450`, `n / r ≥ 6.8966`, `q = 8` — 86.2% of `1/8`).
-/

namespace LeanCH.Results

/-- **Exact finite-`n` `q = 4` bound (`α = 269/1000 = 0.2690`, `n / r ≥ 3.7175`).**
Every finite loopless digraph on `n ≥ 1` vertices with minimum out-degree `r`
satisfying `269 * n ≤ 1000 * r` has a directed cycle of length at most `4`. -/
theorem ch_q4_269_1000 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 269 * n ≤ 1000 * r) :
    CH.HasDirectedCycleAtMost G n 4 :=
  LeanCH.DistFlagN3.dist_flag_q4_269_1000 G hn hloop hdeg hbound

/-- **Exact finite-`n` `q = 5` bound (`α = 217/1000 = 0.2170`, `n / r ≥ 4.6083`).**
Every finite loopless digraph on `n ≥ 1` vertices with minimum out-degree `r`
satisfying `217 * n ≤ 1000 * r` has a directed cycle of length at most `5`. -/
theorem ch_q5_217_1000 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 217 * n ≤ 1000 * r) :
    CH.HasDirectedCycleAtMost G n 5 :=
  LeanCH.DistFlagN3.dist_flag_q5_217_1000 G hn hloop hdeg hbound

/-- **Exact finite-`n` `q = 6` bound (`α = 23/125 = 0.1840`, `n / r ≥ 5.4348`).**
Shatters the `1/5 = 0.2000` barrier for every finite `n ≥ 1` and general `(n, r)`:
every finite loopless digraph on `n ≥ 1` vertices with minimum out-degree `r`
satisfying `23 * n ≤ 125 * r` has a directed cycle of length at most `6`. -/
theorem ch_q6_23_125 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 23 * n ≤ 125 * r) :
    CH.HasDirectedCycleAtMost G n 6 :=
  LeanCH.DistFlagN3.dist_flag_q6_23_125 G hn hloop hdeg hbound

/-- **Exact finite-`n` `q = 7` bound (`α = 161/1000 = 0.1610`, `n / r ≥ 6.2112`).**
Shatters the `1/6 = 0.1667` barrier for every finite `n ≥ 1` and general `(n, r)`:
every finite loopless digraph on `n ≥ 1` vertices with minimum out-degree `r`
satisfying `161 * n ≤ 1000 * r` has a directed cycle of length at most `7`. -/
theorem ch_q7_161_1000 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 161 * n ≤ 1000 * r) :
    CH.HasDirectedCycleAtMost G n 7 :=
  LeanCH.DistFlagN3.dist_flag_q7_161_1000 G hn hloop hdeg hbound

/-- **Exact finite-`n` `q = 8` bound (`α = 29/200 = 0.1450`, `n / r ≥ 6.8966`).**
Reaches `86.2%` of the `1/8` Caccetta–Häggkvist target for every finite `n ≥ 1` and general `(n, r)`:
every finite loopless digraph on `n ≥ 1` vertices with minimum out-degree `r`
satisfying `29 * n ≤ 200 * r` has a directed cycle of length at most `8`. -/
theorem ch_q8_29_200 {n r : Nat} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 29 * n ≤ 200 * r) :
    CH.HasDirectedCycleAtMost G n 8 :=
  LeanCH.DistFlagN3.dist_flag_q8_29_200 G hn hloop hdeg hbound

/-- Non-vacuity witness: the complete loopless digraph on `n = 2, r = 1` satisfies
all hypotheses of `ch_q4_269_1000`, `ch_q5_217_1000`, `ch_q6_23_125`, `ch_q7_161_1000`,
and `ch_q8_29_200`. -/
example : CH.HasDirectedCycleAtMost (fun u v => decide (u ≠ v)) 2 8 := by
  refine ch_q8_29_200 (n := 2) (r := 1) (fun u v => decide (u ≠ v)) (by omega) ?_ ?_ (by omega)
  · intro v _; simp
  · intro v _
    by_cases h0 : v = 0
    · refine ⟨[1], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; subst h0; decide
    · refine ⟨[0], rfl, by simp, fun w hw => ?_⟩
      simp at hw; subst hw; refine ⟨by omega, by simp [h0]⟩

end LeanCH.Results

/-- info: 'LeanCH.Results.ch_q4_269_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_q4_269_1000

/-- info: 'LeanCH.Results.ch_q5_217_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_q5_217_1000

/-- info: 'LeanCH.Results.ch_q6_23_125' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_q6_23_125

/-- info: 'LeanCH.Results.ch_q7_161_1000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_q7_161_1000

/-- info: 'LeanCH.Results.ch_q8_29_200' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_q8_29_200

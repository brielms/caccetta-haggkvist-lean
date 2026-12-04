import checkpoints.dist_flag_univ_20261203.DistFlagUniv_q3
import checkpoints.dist_flag_univ_20261203.DistFlagUniv_q5
import checkpoints.dist_flag_univ_20261203.DistFlagUniv_q6

/-!
# Public Exact Finite-`n` Zero-Blowup Distance-Flag Theorems (`q = 3, 5, 6`)

Zero blowup, zero edge deletion, zero `o(1)` error, zero `sorry`, zero `native_decide`,
standard axioms strictly within `[propext, Classical.choice, Quot.sound]`.
-/

namespace LeanCH.Results

/-- Exact finite-`n` `q = 3` (`C₃`-free) bound: `17 * n ≤ 49 * r` (`α = 0.34694`, `n / r ≥ 2.8824`). -/
theorem ch_q3_17_49 {n r : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 17 * n ≤ 49 * r) :
    CH.HasDirectedCycleAtMost G n 3 :=
  LeanCH.DistFlagUniv.dist_flag_q3_17_49 G hn hloop hdeg hbound

/-- Exact finite-`n` `q = 5` (`C₅`-free) bound: `43 * n ≤ 200 * r` (`α = 0.21500`, `n / r ≥ 4.6512`). -/
theorem ch_q5_43_200 {n r : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 43 * n ≤ 200 * r) :
    CH.HasDirectedCycleAtMost G n 5 :=
  LeanCH.DistFlagUniv.dist_flag_q5_43_200 G hn hloop hdeg hbound

/-- Exact finite-`n` `q = 6` (`C₆`-free) bound: `9 * n ≤ 50 * r` (`α = 0.18000`, `n / r ≥ 5.5556`). -/
theorem ch_q6_9_50 {n r : ℕ} (G : CH.Digraph)
    (hn : 0 < n) (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : 9 * n ≤ 50 * r) :
    CH.HasDirectedCycleAtMost G n 6 :=
  LeanCH.DistFlagUniv.dist_flag_q6_9_50 G hn hloop hdeg hbound

/-- info: 'LeanCH.Results.ch_q3_17_49' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_q3_17_49

/-- info: 'LeanCH.Results.ch_q5_43_200' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_q5_43_200

/-- info: 'LeanCH.Results.ch_q6_9_50' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ch_q6_9_50

end LeanCH.Results

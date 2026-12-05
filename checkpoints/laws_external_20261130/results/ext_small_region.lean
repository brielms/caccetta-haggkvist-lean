import checkpoints.laws_external_20261130.results.ext_row_induction
import checkpoints.laws_external_20261130.results.ext_ch_q_le_6

namespace LeanCH.BR.ExtSmallRegion
open Finset BRq2 BRq3 ExtRowInduction
open ExtTightDipAndWindow (bfs)

/-- The positive shells meet every midpoint floor on this base region. -/
theorem mid_floor {q r : ℕ} (hr : 1 ≤ r) (rq : r ≤ q) (region : r ≤ 3 ∨ q ≤ 6)
    {D : CH.Digraph} {V : Finset ℕ} {u j : ℕ} (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = r) (hu : u ∈ V)
    (j2 : 2 ≤ j) (depth : j ≤ q - q / 2) :
    r*j ≤ ∑ i ∈ Icc 1 j, (bfs D V u i).card := by
  by_cases small : r ≤ 3
  · have free' := free.mono_bound (show j+1 ≤ q by omega)
    have grow : r*j+1 ≤ (ball D V u j).card := by
      have cases : r=1 ∨ r=2 ∨ r=3 := by omega
      rcases cases with rfl | rfl | rfl
      · have h := BR45.ball_one_growth free' (fun v hv => (reg v hv).ge) hu j (by omega)
        omega
      · exact ball_growth (j+1) (by omega) D V free' (fun v hv => (reg v hv).ge) u hu j (by omega)
      · have h := BRq3.ball_all (j+1) (by omega) D V free' reg u hu
        simpa using h
    rw [ExtTightDipAndWindow.ball_card_bfs hu] at grow
    omega
  · have hr4 : 4 ≤ r := by omega
    have h1 : (bfs D V u 1).card = r := by
      rw [ExtTightDipAndWindow.bfs_pos one_ne_zero]
      exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
    have h2 : r ≤ (bfs D V u 2).card := ExtCHQLe6.bfs_layer2_ge free (by omega) hr rq reg hu
    have h23 : 2*r ≤ (bfs D V u 2).card + (bfs D V u 3).card :=
      ExtCHQLe6.radius3_floor_all_r4 free (ExtTightDipAndWindow.bfs_sub hu) hr4 rq
        (fun i _ x hx => ExtTightDipAndWindow.bfs_depth i x hx) h1 ExtTightDipAndWindow.bfs_disj
        (fun i _ _ v hv => (reg v (ExtTightDipAndWindow.bfs_sub hu i hv)).ge)
        (fun i hi hij => ExtTightDipAndWindow.bfs_step free hu i hi (by omega))
    have jcases : j=2 ∨ j=3 := by omega
    rcases jcases with rfl | rfl
    · rw [show Icc 1 2 = {1,2} by decide, sum_pair (by decide : (1:ℕ) ≠ 2)]
      omega
    · rw [show Icc 1 3 = {1,2,3} by decide, sum_insert (by decide), sum_pair (by decide : (2:ℕ) ≠ 3)]
      omega

theorem cv_region {q r : ℕ} (hr : 1 ≤ r) (rq : r ≤ q) (region : r ≤ 3 ∨ q ≤ 6) :
    CVLaw' q r := by
  intro D V u k free reg hu k1 kd _ _
  exact mid_floor hr rq region free reg hu (by omega) kd

theorem window_small_region {q r : ℕ} (hr : 1 ≤ r) (rq : r ≤ q) (region : r ≤ 3 ∨ q ≤ 6) :
    WindowLaw' q r := by
  intro D V u k free reg hu k1 kd _ _ _ _
  exact mid_floor hr rq region free reg hu (by omega) kd

theorem ch_small_region {q r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (rq : r ≤ q)
    (region : r ≤ 3 ∨ q ≤ 6) : CHdegAt q r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro D V ne deg free
    exact ch_inductive_step' hq hr rq
      (fun d hd hdr => ih d hdr hd (by omega) (by omega))
      (cv_region hr rq region) (window_small_region hr rq region) free ne deg

#print axioms cv_region
#print axioms window_small_region
#print axioms ch_small_region
end LeanCH.BR.ExtSmallRegion

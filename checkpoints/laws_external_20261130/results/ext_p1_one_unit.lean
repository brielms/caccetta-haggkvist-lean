import checkpoints.laws_external_20261130.results.ext_p1_one_rise
import checkpoints.laws_external_20261130.results.ext_adjacent_dip
import checkpoints.laws_external_20261130.results.ext_diagonal_flat_core

namespace LeanCH.BR.ExtP1OneRise
open Finset BRq2 BRq3 ExtTightDipAndWindow

/-- Through ceiling half-depth, a regular root with at most one positive
width unit has no dip anywhere in its prefix. Earlier cumulative floors
are unnecessary. The horizon shell itself does not enter the mass bound. -/
theorem one_positive_no_dip {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r + 1 ≤ q) (strip : q ≤ 2 * r - 6) (half : k ≤ q - q / 2)
    (root : (bfs D V u 1).card = r)
    (mass : (∑ j ∈ Icc 1 (k - 1), ((bfs D V u j).card - r)) ≤ 1) :
    ∀ i, 1 ≤ i → i ≤ k → r ≤ (bfs D V u i).card := by
  classical
  let width := fun j => (bfs D V u j).card
  let S := Icc 1 (k-1)
  have cost : (∑ j ∈ S, (width j-r)) ≤ 1 := mass
  have single {j : ℕ} (jm : j ∈ S) : width j-r ≤ 1 :=
    (single_le_sum (fun _ _ => Nat.zero_le _) jm).trans cost
  have unique {a b : ℕ} (am : a ∈ S) (bm : b ∈ S) (wa : r < width a) (wb : r < width b) : a=b := by
    by_contra ne
    have inc : ({a,b} : Finset ℕ) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | xb
      · exact am
      exact (mem_singleton.mp xb).symm ▸ bm
    have pay := (sum_le_sum_of_subset_of_nonneg (f := fun j => width j-r) inc
      (fun _ _ _ => Nat.zero_le _)).trans cost
    rw [sum_pair ne] at pay
    omega
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro i1 ik
    by_cases one : i=1
    · simp [one,root]
    by_cases flat : ∀ j, 1 ≤ j → j < i → width j=r
    · have prev := (ExtDiagonalFlatCore.flat_core_floor (l := i-1)
          (free.mono_bound (by omega : r ≤ q)) hu degree (by omega) (by omega) (by omega)
          (fun j j1 jl => flat j j1 (by omega))).2
      simpa only [show i-1+1=i by omega] using prev
    push Not at flat
    obtain ⟨w,w1,wi,wide⟩ := flat
    have wm : w ∈ S := mem_Icc.mpr ⟨w1,by omega⟩
    have above : r < width w := by
      have earlier : r ≤ width w := ih w wi w1 (by omega)
      omega
    have w2 : 2 ≤ w := by
      by_contra! small
      have wone : w=1 := by omega
      exact wide (by simpa [wone,width] using root)
    have widths (j : ℕ) (j1 : 1 ≤ j) (ji : j < i) : width j=if j=w then r+1 else r := by
      by_cases eq : j=w
      · subst j
        have oneUnit := single wm
        rw [ite_eq_left rfl]; omega
      rw [ite_eq_right eq]
      have floor : r ≤ width j := ih j ji j1 (by omega)
      by_contra ne
      exact eq (unique (mem_Icc.mpr ⟨j1,by omega⟩) wm (by omega) above)
    by_cases two : r+2 ≤ q
    · exact no_repaid_dip_half free hu degree r10 two (by omega) w2 wi (by omega) widths
    by_cases adjacent : i=w+1
    · by_contra! dip
      rw [adjacent] at dip
      have impossible := (ExtAdjacentDip.adjacent_dip_fan free hu degree r10 (by omega) w2 (by omega)
        (fun j j1 jw => by simpa [jw.ne] using widths j j1 (by omega))
        (by simpa using widths w w1 wi) (by omega)).1
      omega
    have lower := ExtSeparatedSlackOne.separated_slack_floor (k := i-1) free hu degree r10 rq w2
      (by omega) (by omega) (fun j j1 ji => widths j j1 (by omega))
    simpa only [show i-1+1=i by omega] using lower

#print axioms one_positive_no_dip
end LeanCH.BR.ExtP1OneRise

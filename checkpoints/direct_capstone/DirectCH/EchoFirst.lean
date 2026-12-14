import checkpoints.direct_capstone.DirectCH.EchoBalance

/-! # The obstruction at a minimal shifted failure, including both equalizers -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w z : V → ℝ} {t r : ℝ}

open PathPrune

open Duplex UnitLoads
variable {v x y : V → ℝ} {h f : V → V → ℝ}

theorem law_exists [Nonempty V] (first : ShiftFirst D 3)
    (pw : ∀ i, 0 < w i) (pv : ∀ i, 0 < v i) :
    ∃ h, Law D w v h := by
  obtain ⟨h,H⟩ := SquareRate.prices D (arrows D) (gaps D) pv (fun i => (pw i).le)
  refine ⟨h,pw,pv,H,?_⟩
  intro i j hj
  have a : j ∈ rowSet (arrows D) i := by rwa [arcs_row]
  obtain ⟨S,sub,js,p⟩ := (H i).witness _ a
  have u := p S (Subset.refl _)
  rw [sdiff_self, SquareRate.cost, reach_eq, SquareRate.cost, reach_eq] at u
  have zero : reached D i ∅ = ∅ := by ext; simp [reach_mem]
  rw [show (⊥ : Finset V) = ∅ from rfl, zero, sum_empty, sub_zero] at u
  by_contra! bad
  have ne : ¬ (reached D i S).Nonempty := by
    intro live
    have k := sum_pos (s := S) (fun k _ => pv k) ⟨j,js⟩
    exact (sum_pos (s := reached D i S) (fun k _ => pw k) live).not_ge
      (u.trans (mul_nonpos_of_nonpos_of_nonneg bad k.le))
  have miss : outN D j ⊆ outN D i \ {j} := by
    intro k hk
    have jk := mem_outN.mp hk
    have ij := mem_outN.mp hj
    have off : k ≠ j := by rintro rfl; exact isQFree_irrefl (by decide) first.free _ jk
    refine mem_sdiff.mpr ⟨?_,by simpa using off⟩
    by_contra no
    have ik : i ≠ k := by rintro rfl; exact isQFree_asym (by decide) first.free ij jk
    exact ne ⟨k,reach_mem.mpr ⟨mem_gaps.mpr ⟨ik,fun t => no (mem_outN.mpr t),
      isQFree_no_tri le_rfl first.free ij jk⟩,j,js,jk⟩⟩
  have smaller := sum_le_sum_of_subset_of_nonneg miss (fun k _ _ => (forward_exact first k).1.le)
  rw [sum_sdiff_eq_sub (singleton_subset_iff.mpr hj),sum_singleton] at smaller
  linarith only [smaller,(forward_exact first j).1,(forward_exact first i).1,
    (forward_exact first i).2,(forward_exact first j).2]

def discrepancy (D : V → V → Prop) [DecidableRel D] :=
  (∑ i, (forward (revAdj D) i - forward D i) ^ 2) / 3

theorem strict_split [Nonempty V] (first : ShiftFirst D 3)
    (plus : Law D (forward (revAdj D) + x) (forward D + y) h)
    (minus : Law D (forward (revAdj D) - x) (forward D - y) f) :
    split_score D (forward (revAdj D)) x y h f + discrepancy D +
      2 * (∑ i, forward D i) ≤ 0 := by
  have a := split_bound first.free plus minus
  have e := SquareRate.inverse_identity first
  dsimp only at e
  norm_num only [Nat.cast_ofNat] at e
  unfold discrepancy forward at *
  unfold SquareRate.weights at e
  linarith only [a,e]

theorem strict_product [Nonempty V] (first : ShiftFirst D 3)
    (L : Law D (forward (revAdj D)) (forward D) h) :
    ledger D (forward (revAdj D)) (fun i k => (1 - quote D h i k) * (1 - quote D h k i)) +
      discrepancy D + 2 * (∑ i, forward D i) ≤ 0 := by
  have a := strict_split (x := 0) (y := 0) first
    (by simpa using L : Law D (forward (revAdj D) + 0) (forward D + 0) h)
    (by simpa using L : Law D (forward (revAdj D) - 0) (forward D - 0) h)
  simpa [split_score,pairMass,crossMass,ledger,pairing] using a

end
end LeanCH.DirectCapstone.DiagonalRepair

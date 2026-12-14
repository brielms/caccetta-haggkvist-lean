import checkpoints.direct_capstone.DirectCH.LinkBill

/-! # A substitution rule with different starting and ending laws -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open ArcCore

variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ} {k : ℕ}

/-- Allow two thirds of the excess arriving mass at every vertex. -/
def Reserve (D : V → V → Prop) [DecidableRel D] (μ : V → V → ℝ) : Prop :=
  ∀ x, ∀ t : ℝ, 0 ≤ t → 3 * t ≤ 2 →
    toll D μ x + t * (recv μ x - send μ x) ≤ 0

theorem Reserve.pays {μ : V → V → ℝ} (r : Reserve D μ) (hf : IsQFree D 3) : Pays D μ := by
  rw [pays_iff]
  intro x
  simp only [charge_cast hf]
  simpa [toll] using r x 0 le_rfl (by norm_num)

theorem Reserve.subst (S : Sub B D c s)
    {μ : I → I → ℝ} (r : Reserve B μ)
    (nn : ∀ i j, 0 ≤ μ i j) (supp : ∀ i j, ¬ B i j → μ i j = 0) :
    Reserve D (spread c s μ) := by
  intro x t nt bound
  have pos : 0 ≤ Sub.inner D c s x := by
    unfold Sub.inner
    exact sum_nonneg fun i _ => mul_nonneg (S.nn i) (by unfold incoming; split <;> norm_num)
  have cap : s x + 3 * Sub.inner D c s x ≤ 1 := S.cap x
  have low : 0 ≤ 2 * Sub.inner D c s x + s x * t :=
    add_nonneg (by positivity) (mul_nonneg (S.nn x) nt)
  have high : 3 * (2 * Sub.inner D c s x + s x * t) ≤ 2 := by
    linarith only [cap,mul_le_mul_of_nonneg_left bound (S.nn x)]
  have b := r (c x) _ low high
  have margin := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr cap)
    (show 0 ≤ send μ (c x) from sum_nonneg fun j _ => nn _ _)
  rw [S.lifted μ supp]
  have se : send (spread c s μ) x = s x * send μ (c x) := S.row μ x
  have re : recv (spread c s μ) x = s x * recv μ (c x) := S.col μ x
  rw [se,re]
  linarith only [b,margin]

def Reserved (D : V → V → Prop) [DecidableRel D] (k : ℕ) : Prop :=
  ∃ L : Links D k, Reserve D L.arc

theorem Reserved.subst (S : Sub B D c s) (r : Reserved B k) : Reserved D k := by
  obtain ⟨L,ok⟩ := r
  refine ⟨S.lift L,?_⟩
  rw [S.arc]
  exact ok.subst S (fun i j => sum_nonneg fun t ht => L.nn t (mem_range.mp ht) i j)
    (fun i j off => sum_eq_zero fun t ht => L.along t (mem_range.mp ht) i j off)

theorem Reserved.openDual (hf : IsQFree D 3) (r : Reserved D k) : OpenDual D k := by
  obtain ⟨L,ok⟩ := r
  exact ⟨L,ok.pays hf⟩

end
end LeanCH.DirectCapstone.SquareLift

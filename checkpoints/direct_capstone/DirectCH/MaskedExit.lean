import checkpoints.direct_capstone.DirectCH.MaskedBands

/-! # An arc test using only two ranges of common neighborhoods with hereditary local bounds -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone
namespace Masked
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {r : ℕ}

/-- The two possible ranges of the number of common successors. -/
def Bands (d t : ℕ) : Prop :=
  (d ≤ 4 * t + 2 ∧ 4 * t ≤ d + 3) ∨ 3 * d ≤ 4 * t + 7

structure Profile (D : V → V → Prop) [DecidableRel D] (d : ℕ) : Prop where
  free : IsQFree D 3
  order : 3 * d < Fintype.card V ∧ Fintype.card V ≤ 3 * d + 2
  regular : ∀ i, (outN D i).card = d
  local_out : ∀ i, Thin D (outN D i)
  local_in : ∀ i, Thin D (inN D i)
  common : ∀ i j, D i j → Bands d (outN D i ∩ outN D j).card

theorem Seed.profile [Nonempty V] (s : Seed D r) :
    Profile (lift D) (Fintype.card V + r - 1) := by
  have lower := s.near
  have upper := s.strict
  have large := s.large
  refine ⟨Masked.free s.free,?_,?_,fun i => (local_both s.free s.proper i).1,
    fun i => (local_both s.free s.proper i).2,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    omega
  · rintro ⟨i,a⟩
    have h := degree D i a
    rw [s.regular] at h
    omega
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  change (i = j ∧ D a b) ∨ (i + 1 = j ∧ a ≠ b) at e
  rcases e with ⟨rfl,_⟩|⟨rfl,_⟩
  · apply Or.inr
    have h := within_common D i a b
    omega
  apply Or.inl
  rw [across_common]
  by_cases h : a ∈ outN D b
  · have h' := card_erase_add_one h
    rw [s.regular] at h'
    omega
  rw [erase_eq_of_notMem h,s.regular]
  omega

theorem Seed.expensive (s : Seed D r) (p q : Fin 4 × V) (e : lift D p q) :
    0 < psi2Weight (lift D) (fun _ => 1) p q := by
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  change (i = j ∧ D a b) ∨ (i + 1 = j ∧ a ≠ b) at e
  rcases e with ⟨rfl,ab⟩|⟨rfl,ab⟩
  · apply lt_of_lt_of_le _ (internal s.free i a b ab)
    rw [s.regular]
    have h : (3 : ℝ) ≤ r := by exact_mod_cast s.large
    linarith
  apply lt_of_lt_of_le _ (crossing s.free i a b ab)
  rw [s.regular,s.regular]
  have h : (Fintype.card V : ℝ) < 3 * r := by exact_mod_cast s.strict
  linarith

theorem Seed.not_arc [Nonempty V] (s : Seed D r) : ¬Psi2ArcUnweighted (lift D) := by
  intro yes
  let a := Classical.arbitrary V
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (outN D a).card by rw [s.regular]; have := s.large; omega)
  obtain ⟨p,q,e,small⟩ := yes ⟨(0,a),(0,b),.inl ⟨rfl,mem_outN.mp hb⟩⟩
  have high := s.expensive p q e
  rw [psi2Weight,sub_pos] at high
  simp only [sum_const,nsmul_eq_mul,mul_one] at high
  exact high.not_ge (by exact_mod_cast small)

def Test : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (d : ℕ), Profile D d → Psi2ArcUnweighted D

end Masked

end
end LeanCH.DirectCapstone.SquareLift

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_masked_arcs (test : SquareLift.Masked.Test) :
    CaccettaHaggkvistFixedQ 3 := by
  by_contra bad
  obtain ⟨V,_,_,_,D,_,r,s⟩ := SquareLift.Masked.obtain_seed bad
  exact s.not_arc (test _ _ _ s.profile)

end LeanCH.DirectCapstone

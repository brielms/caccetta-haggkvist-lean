import checkpoints.direct_capstone.DirectCH.CH3Capstone

/-! # Maximal bipartite orientations with no negative Razborov cycle -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

/-- A nonnegative margin on each adjacent pair suffices, even on walks with repetitions. -/
theorem pair_margin {n : ℕ} {D : Fin n → Fin n → Prop} [DecidableRel D]
    (free : IsQFree D 3) (w : Fin n → ℝ) {b : ℝ}
    (pay : ∀ i j, D i j →
      b ≤ 3 * (outLoad D w i + outLoad D w j) - 2 * ∑ x, w x)
    {l : ℕ} [NeZero l] (c : Fin l → Fin n) (arc : ∀ i, D (c i) (c (i + 1))) :
    (l : ℝ) * b ≤ 2 * ∑ i, razTwoPathW D w (c i) (c (i + 1)) (c (i + 2)) := by
  rw [razborov_cycle_identity free w c arc]
  have bound := sum_le_sum (s := univ) fun i _ => pay _ _ (arc i)
  have e := Equiv.sum_comp (Equiv.addRight (1 : Fin l)) (fun i => outLoad D w (c i))
  simp only [Equiv.coe_addRight] at e
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, e, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at bound ⊢
  linarith only [bound]

namespace Incidence

abbrev V := Fin 45

/-- Points 0 to 8, then the pairs {a,a+d} modulo nine for 1 ≤ d ≤ 4. -/
def incident (p s : V) : Bool :=
  let a := (s.val - 9) / 4
  let d := (s.val - 9) % 4 + 1
  p.val == a || p.val == (a + d) % 9

def edge (i j : V) : Prop :=
  if i.val < 9 then 9 ≤ j.val ∧ incident i j = false
  else j.val < 9 ∧ incident j i = true

instance : DecidableRel edge := by unfold edge; infer_instance

private lemma sides {i j : V} (e : edge i j) : i.val < 9 ↔ ¬j.val < 9 := by
  unfold edge at e
  split at e <;> omega

theorem free : IsQFree edge 3 := by
  intro k hk le i h
  interval_cases k
  · obtain ⟨j,a,e⟩ := h
    change j = i at e
    subst j
    have := sides a
    omega
  · obtain ⟨j,a,z,b,e⟩ := h
    change z = i at e
    subst z
    exact (by decide +kernel : ∀ u v, edge u v → ¬ edge v u) i j a b
  obtain ⟨j,a,z,b,x,d,e⟩ := h
  change x = i at e
  subst x
  have := sides a
  have := sides b
  have := sides d
  omega

set_option maxHeartbeats 8000000 in
private lemma relays : ∀ i j : V, i = j ∨ edge i j ∨ edge j i ∨ ∃ k, edge i k ∧ edge k j := by
  decide +kernel

theorem complete : ShortReturnComplete edge 3 := by
  intro i j
  rcases relays i j with e | e | e | ⟨k,a,b⟩
  · exact .inr ⟨0,by decide,e⟩
  · exact .inr ⟨1,by decide,j,e,rfl⟩
  · exact .inl e
  exact .inr ⟨2,by decide,k,a,j,b,rfl⟩

set_option maxHeartbeats 2500000 in
theorem degree : ∀ i, (outN edge i).card = if i.val < 9 then 28 else 2 := by
  decide +kernel

theorem zero {l : ℕ} [NeZero l] (c : Fin l → V) (arc : ∀ i, edge (c i) (c (i + 1))) :
    (∑ i, razTwoPathW edge (fun _ => 1) (c i) (c (i + 1)) (c (i + 2))) = 0 := by
  let f (v : V) := 3 * outLoad edge (fun _ => 1) v - ∑ _ : V, (1 : ℝ)
  have step (i) : f (c i) + f (c (i + 1)) = 0 := by
    have e := sides (arc i)
    simp only [f, outLoad, sum_const, nsmul_eq_mul, mul_one, degree, card_univ,
      Fintype.card_fin]
    split_ifs <;> norm_num <;> omega
  have h := congrArg (fun g : Fin l → ℝ => ∑ i, g i) (funext step)
  have eq := Equiv.sum_comp (Equiv.addRight (1 : Fin l)) (fun i => f (c i))
  simp only [Equiv.coe_addRight] at eq
  simp only [sum_add_distrib, eq, sum_const_zero] at h
  rw [razborov_cycle_identity free _ c arc]
  change ∑ i, f (c i) = 0
  linarith only [h]

end Incidence

theorem not_universal_negative_cycle :
    ¬ (∀ n : ℕ, 0 < n → ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → (∀ v, 0 < (outN D v).card) →
      ∃ (l : ℕ) (_ : NeZero l) (c : Fin l → Fin n),
        (∀ i : Fin l, D (c i) (c (i + 1))) ∧
        ∑ i, razTwoPathW D (fun _ => 1) (c i) (c (i + 1)) (c (i + 2)) < 0) := by
  intro all
  obtain ⟨l,_,c,arc,neg⟩ := all 45 (by decide) Incidence.edge Incidence.free
    Incidence.complete (fun i => by rw [Incidence.degree]; split <;> decide)
  exact neg.ne (Incidence.zero c arc)

end
end LeanCH.DirectCapstone.SquareLift

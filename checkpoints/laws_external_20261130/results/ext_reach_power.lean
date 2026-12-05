import checkpoints.laws_external_20261130.results.ext_deep_floor

namespace LeanCH.BR.ExtReachPower
open Finset BRq2 BRq3 ExtRowInduction

/-- Positive bounded walks inside W, with distinct endpoints. -/
noncomputable def power (D : CH.Digraph) (W : Finset ℕ) (t : ℕ) : CH.Digraph := by
  classical exact fun x y => decide (x ≠ y ∧ ∃ m, 1 ≤ m ∧ m ≤ t ∧ Walk D W x y m)

theorem lift_walk {D : CH.Digraph} {W T : Finset ℕ} {t a b n : ℕ}
    (w : Walk (power D W t) T a b n) :
    ∃ l, n ≤ l ∧ l ≤ n*t ∧ Walk D W a b l := by
  classical
  induction w with
  | refl a => exact ⟨0,by omega,by simp,.refl a⟩
  | @step a b z n _ edge _ ih =>
    obtain ⟨_,m,hm,mt,ab⟩ : a ≠ b ∧ ∃ m, 1 ≤ m ∧ m ≤ t ∧ Walk D W a b m := by
      simpa [power] using edge
    obtain ⟨l,nl,lt,bz⟩ := ih
    exact ⟨m+l,by omega,by rw [Nat.add_mul,one_mul]; omega,ab.append bz⟩

theorem free_power {D : CH.Digraph} {W T : Finset ℕ} {q c t : ℕ}
    (free : QFree D W q) (budget : c * t ≤ q) : QFree (power D W t) T c := by
  intro u m m1 mc w
  obtain ⟨l,ml,lt,ww⟩ := lift_walk w
  have := Nat.mul_le_mul_right t mc
  exact free u l (by omega) (by omega) ww

theorem power_order {D : CH.Digraph} {W T : Finset ℕ} {q c t b : ℕ}
    (free : QFree D W q) (budget : c * t ≤ q) (ne : T.Nonempty)
    (reached : ∀ z ∈ T, b ≤ (outN (power D W t) T z).card) (ch : CHdegAt c b) :
    c*b<T.card := ch _ T ne reached (free_power free budget)

theorem power_order_region {D : CH.Digraph} {W T : Finset ℕ} {q c t b : ℕ}
    (free : QFree D W q) (budget : c * t ≤ q) (ne : T.Nonempty)
    (reached : ∀ z ∈ T, b ≤ (outN (power D W t) T z).card) (b5 : 5 ≤ b) (cut : 2 * b - 4 ≤ c) :
    c*b<T.card := power_order free budget ne reached (ExtDeepFloor.ch_two_more b5 cut)

theorem power_two_traversals {D : CH.Digraph} {W T : Finset ℕ} {q t : ℕ}
    (free : QFree D W q) (budget : 2 * t ≤ q) (ne : T.Nonempty) :
    ∃ z ∈ T, 2*(outN (power D W t) T z).card < T.card := by
  classical
  let F := power D W t
  have hf : QFree F T 2 := free_power free budget
  have disj (x : ℕ) (hx : x ∈ T) : Disjoint (outN F T x) (BR45.inN F T x) := by
    apply disjoint_left.mpr
    intro y yo yi
    obtain ⟨yt,xy⟩ := mem_outN.mp yo
    have yx := (BR45.mem_inN.mp yi).2
    exact hf x 2 (by decide) (by decide) ((Walk.step yt xy (Walk.step hx yx (Walk.refl x))))
  have vertexCap (x : ℕ) (hx : x ∈ T) : (outN F T x).card + (BR45.inN F T x).card < T.card := by
    have sub : outN F T x ∪ BR45.inN F T x ⊆ T.erase x := by
      intro y hy
      rcases mem_union.mp hy with yo | yi
      · obtain ⟨yt,xy⟩ := mem_outN.mp yo
        exact mem_erase.mpr ⟨fun e => loopfree hf (by decide) hx (e ▸ xy),yt⟩
      · obtain ⟨yt,yx⟩ := BR45.mem_inN.mp yi
        exact mem_erase.mpr ⟨fun e => loopfree hf (by decide) hx (e ▸ yx),yt⟩
    have hh := card_le_card sub
    rw [card_union_of_disjoint (disj x hx),card_erase_of_mem hx] at hh
    have := card_pos.mpr ne
    omega
  by_contra! no
  change ∀ x ∈ T, T.card ≤ 2*(outN F T x).card at no
  obtain ⟨x,hx⟩ := ne
  have upper := sum_lt_sum (fun v hv => (vertexCap v hv).le) ⟨x,hx,vertexCap x hx⟩
  have lower := sum_le_sum no
  have balance : (∑ z ∈ T, (outN F T z).card) = ∑ z ∈ T, (BR45.inN F T z).card :=
    Compose.ThinRigid.sum_out_eq_sum_in F T
  rw [sum_add_distrib,← balance] at upper
  simp only [← mul_sum] at lower
  omega

#print axioms free_power
#print axioms power_order
#print axioms power_order_region
#print axioms power_two_traversals
end LeanCH.BR.ExtReachPower

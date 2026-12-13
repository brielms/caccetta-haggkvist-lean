import checkpoints.direct_capstone.DirectCH.RectangleSupport

/-! # Complete rectangles and a two-sided family of violations -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Rectify
open Finset UnitLoads
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} {q : ℕ}

abbrev Box (D : V → V → Prop) :=
  {a : Finset V × Finset V // a.1.Nonempty ∧ ∀ i ∈ a.1, ∀ j ∈ a.2, D i j}

/-- A single price for every complete directed rectangle with at
least one tail. -/
def Pack (D : V → V → Prop) (q : ℕ) : Prop :=
  ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ∀ S T : Finset V, S.Nonempty → (∀ i ∈ S, ∀ j ∈ T, D i j) →
      (∑ i ∈ S, p i) + (q : ℝ) * (∑ i ∈ T, p i) ≤ ∑ i, p i

def gain (q : ℕ) (S T : Finset V) (v : V) : ℝ :=
  (if v ∈ S then 1 else 0) + q * (if v ∈ T then 1 else 0) - 1

lemma total_gain (q : ℕ) (S T : Finset V) (p : V → ℝ) :
    (∑ v, gain q S T v * p v) =
      (∑ i ∈ S, p i) + (q : ℝ) * (∑ i ∈ T, p i) - ∑ i, p i := by
  simp only [gain, sub_mul, add_mul, mul_assoc, ite_mul, one_mul, zero_mul,
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  simp [sum_ite_mem]

/-- If no common price works, there is a finite list of rectangles
and positive weights beating every vertex. A single positive price
on the vertices also violates every rectangle on this list. -/
theorem failed [Nonempty V] (bad : ¬Pack D q) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (S T : I → Finset V)
      (p : I → ℝ) (x : V → ℝ),
      (∀ i, (S i).Nonempty) ∧ (∀ i, ∀ a ∈ S i, ∀ b ∈ T i, D a b) ∧
      (∀ i, 0 < p i) ∧ (∀ v, 0 < ∑ i, p i * gain q (S i) (T i) v) ∧
      (∀ v, 0 < x v) ∧
      ∀ i, (∑ v, x v) < (∑ v ∈ S i, x v) + (q : ℝ) * ∑ v ∈ T i, x v := by
  classical
  let _ : Nonempty (Box D) := ⟨⟨(univ, ∅), univ_nonempty, by simp⟩⟩
  let M (a : Box D) := gain q a.1.1 a.1.2
  have fail : ¬∀ w : Box D → ℝ, (∀ a, 0 ≤ w a) → ∃ v, 0 ≤ ∑ a, -M a v * w a := by
    intro test
    obtain ⟨x, nn, one, pay⟩ := (Endpoint.minimax (fun v a => -M a v)).mp test
    apply bad
    refine ⟨x, nn, one, fun S T ne edge => ?_⟩
    have h := pay ⟨(S,T), ne, edge⟩
    change 0 ≤ ∑ v, x v * -gain q S T v at h
    simp only [neg_mul, mul_comm (x _), sum_neg_distrib, neg_nonneg, total_gain, sub_nonpos] at h
    exact h
  push Not at fail
  obtain ⟨w, nn, hi⟩ := fail
  have good (v) : 0 < ∑ a, w a * M a v := by
    simpa only [neg_mul, mul_comm (M _ _), sum_neg_distrib, neg_neg_iff_pos] using hi v
  obtain ⟨U, p, x, ne, pp, hp, xp, hx⟩ := extract M w nn good
  let _ : Nonempty U := ne.to_subtype
  refine ⟨U, inferInstance, inferInstance, fun i => i.val.val.1, fun i => i.val.val.2,
    fun i => p i, x, fun i => i.val.property.1, fun i => i.val.property.2,
    fun i => pp i i.property, fun v => ?_, xp, fun i => ?_⟩
  · have h := hp v
    rw [← sum_coe_sort] at h
    exact h
  · have h := hx i i.property
    unfold M at h
    rwa [total_gain, sub_pos] at h

lemma Pack.blocks {I : Type*} [Fintype I] (P : Pack D q) (S T : I → Finset V)
    (ne : ∀ i, (S i).Nonempty) (edge : ∀ i, ∀ a ∈ S i, ∀ b ∈ T i, D a b)
    (p : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (bad : ∀ v, 0 < ∑ i, p i * gain q (S i) (T i) v) : False := by
  obtain ⟨x, nx, one, cap⟩ := P
  obtain ⟨v, _, h⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  have pos : 0 < ∑ j, (∑ i, p i * gain q (S i) (T i) j) * x j :=
    sum_pos' (fun j _ => mul_nonneg (bad j).le (nx j))
      ⟨v, mem_univ _, mul_pos (bad v) ((nx v).lt_of_ne h.symm)⟩
  simp only [sum_mul, mul_assoc] at pos
  rw [sum_comm] at pos
  simp only [← mul_sum, total_gain] at pos
  exact pos.not_ge (sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (nn i) (sub_nonpos.mpr (cap _ _ (ne i) (edge i))))

end
end LeanCH.DirectCapstone.Rectify

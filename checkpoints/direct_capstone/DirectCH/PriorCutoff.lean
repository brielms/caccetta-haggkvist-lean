import checkpoints.direct_capstone.DirectCH.ExactSupport

/-! # Reusing all smaller cutoffs on arbitrary supports

At a first weighted failure, every smaller cutoff gives a weighted
witness including the price of the vertex itself. The support size at
the smaller cutoff is unrestricted. A cyclic blowup handles this
distinction without assuming any instance of literal CH.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
noncomputable section

variable {q m k : ℕ}

private theorem integer_failure (hk : 2 ≤ k) {D : Fin m → Fin m → Prop} [DecidableRel D]
    (hf : IsQFree D k) (a : Fin m → ℕ) (pos : 0 < ∑ i, a i)
    (bad : ∀ i, (∑ j, a j) < a i + k * ∑ j ∈ outN D i, a j) :
    ∃ n, Failure k n := by
  classical
  let V := Σ i, Fin (k * a i)
  let E := fun x y : V => y ∈ cyclicBlockOut k a D x
  let s := ∑ i, a i
  have size : Fintype.card V = k * s := by
    simp [V, s, Fintype.card_sigma, mul_sum]
  have card : 0 < Fintype.card V := by rw [size]; exact Nat.mul_pos (by omega) pos
  let _ : Nonempty V := Fintype.card_pos_iff.mp card
  have hp : 0 < (s : ℝ) := by exact_mod_cast pos
  refine ⟨_, failure hk (D := E) (cyclicBlock_isQFree a D hf) (a := fun _ => (s : ℝ)⁻¹)
    (fun _ => inv_pos.mpr hp) ?_⟩
  constructor
  · rw [sum_const, card_univ, size, nsmul_eq_mul, Nat.cast_mul, mul_assoc,
      mul_inv_cancel₀ hp.ne', mul_one]
  intro x
  have hset : outN E x = cyclicBlockOut k a D x := by ext j; simp [mem_outN, E]
  rw [hset, sum_const, nsmul_eq_mul, ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  have h := bad x.1
  rw [cyclicBlockOut_card a D x (isQFree_irrefl (by omega) hf _)]
  exact_mod_cast (show s ≤ k * (∑ i ∈ outN D x.1, a i) + (a x.1 - 1) by unfold s; omega)

private theorem lower_fin (prior : Prior q m) (hk : 2 ≤ k) (lt : k < q)
    {n : ℕ} [Nonempty (Fin n)] {D : Fin n → Fin n → Prop} [DecidableRel D]
    (hf : IsQFree D k) (w : Fin n → ℝ) (pos : ∀ i, 0 < w i) :
    ∃ i, w i + (k : ℝ) * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  classical
  by_contra! bad
  let f := fun i => w i + (k : ℝ) * (∑ j ∈ outN D i, w j) - ∑ j, w j
  obtain ⟨b, _, best⟩ := exists_min_image univ f univ_nonempty
  have hb : 0 < f b := sub_pos.mpr (bad b)
  let s := ((Fintype.card (Fin n) : ℝ) + 1) / f b
  have hs : 0 < s := div_pos (by positivity) hb
  have big : (Fintype.card (Fin n) : ℝ) < s * f b := by
    unfold s
    rw [div_mul_cancel₀ _ hb.ne']
    linarith
  let a := fun i => ⌈s * w i⌉₊
  have ha (i) : 0 < a i := by
    have h : 0 < (a i : ℝ) := (mul_pos hs (pos i)).trans_le (Nat.le_ceil _)
    exact_mod_cast h
  obtain ⟨l, fail⟩ := integer_failure hk hf a (sum_pos (fun i _ => ha i) univ_nonempty)
    (fun i => DegreeProduct.ceil_preserves s hs w w pos i _
      (big.trans_le (mul_le_mul_of_nonneg_left (best i (mem_univ i)) hs.le)))
  exact prior k l (.inl lt) fail

/-- A weighted vertex inequality at every smaller cutoff, with no
restriction on the order or the individual positive weights. -/
theorem Prior.outward {V : Type*} [Fintype V] [Nonempty V]
    (prior : Prior q m) (lt : k < q) {D : V → V → Prop} [DecidableRel D]
    (hf : IsQFree D k) (w : V → ℝ) (pos : ∀ i, 0 < w i) :
    ∃ i, w i + (k : ℝ) * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  classical
  by_cases hk : 2 ≤ k
  · let e := Fintype.equivFin V
    let E := fun i j => D (e.symm i) (e.symm j)
    let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D (e.symm i) (e.symm j)))
    let _ : Nonempty (Fin (Fintype.card V)) := ⟨e (Classical.arbitrary V)⟩
    obtain ⟨i, hi⟩ := lower_fin prior hk lt (D := E) (isQFree_transport e hf)
      (fun j => w (e.symm j)) (fun _ => pos _)
    refine ⟨e.symm i, ?_⟩
    rw [outN, sum_filter, e.symm.sum_comp w] at hi
    rw [outN, sum_filter, ← e.symm.sum_comp (fun j => if D (e.symm i) j then w j else 0)]
    exact hi
  let x := Classical.arbitrary V
  refine ⟨x, ?_⟩
  by_cases hz : k = 0
  · simpa [hz] using (single_le_sum (fun j _ => (pos j).le) (mem_univ x))
  have self : x ∉ outN D x := fun h => isQFree_irrefl (by omega) hf _ (mem_outN.mp h)
  have bound := sum_le_sum_of_subset_of_nonneg (subset_univ (insert x (outN D x)))
    (fun j _ _ => (pos j).le)
  rw [sum_insert self] at bound
  simpa [show k = 1 by omega] using bound

end
end LeanCH.DirectCapstone.UnitLoads

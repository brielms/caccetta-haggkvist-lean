import checkpoints.direct_capstone.DirectCH.Selector
import checkpoints.direct_capstone.DirectCH.ThinningDual

/-! # A local minimum test for a single stochastic selector

Each row may independently choose an allowed shifted cost, using the
corresponding row of a common Gram matrix as its prices. The minimum
test is equivalent to a single stochastic matrix, fixed before prices.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {q : ℕ} {L : V → V → Prop} {B : V → V → ℝ}

/-- Lower bounds on all the allowed choices in each row cannot have
a strictly positive sum. -/
def SelectorTest (q : ℕ) (D : V → V → Prop) [DecidableRel D] (L : V → V → Prop) : Prop :=
  ∀ (m : ℕ) (v : V → Fin m → ℝ), (∀ i k, 0 ≤ ∑ t, v i t * v k t) →
    ∀ z : V → ℝ, (∀ i j, L i j → z i ≤ selectorCost q D (fun k => ∑ t, v i t * v k t) j) →
      ∑ i, z i ≤ 0

theorem SelectorBound.lower (h : SelectorBound q D B)
    (sub : ∀ i j, B i j ≠ 0 → L i j) : SelectorTest q D L := by
  intro m v nn z le
  refine le_trans (sum_le_sum fun i _ => ?_) (h.test m v nn)
  calc
    z i = ∑ j, B i j * z i := by rw [← sum_mul, h.total, one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      by_cases e : B i j = 0
      · simp [e]
      exact mul_le_mul_of_nonneg_left (le i j (sub i j e)) (h.nn i j)

namespace SelectorTest

private def Gram (G : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ G i j) ∧ ∃ (m : ℕ) (v : V → Fin m → ℝ),
    ∀ i j, G i j = ∑ t, v i t * v j t

omit [Fintype V] in
private lemma gram_sum {n : ℕ} (g : Fin n → {G : V → V → ℝ // Gram G})
    (x : Fin n → ℝ) (nn : ∀ k, 0 ≤ x k) :
    Gram (fun i j => ∑ k, (g k).val i j * x k) := by
  classical
  refine ⟨fun i j => sum_nonneg fun k _ =>
    mul_nonneg ((g k).property.1 i j) (nn k), ?_⟩
  choose m v hv using fun k => (g k).property.2
  let T := Σ k, Fin (m k)
  let e := Fintype.equivFin T
  let u (i : V) (t : T) := v t.1 i t.2 * Real.sqrt (x t.1)
  refine ⟨Fintype.card T, fun i t => u i (e.symm t), fun i j => ?_⟩
  rw [e.symm.sum_comp (fun t => u i t * u j t)]
  unfold T
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  rw [hv k i j, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  dsimp only [u]
  linear_combination -(v k i t * v k j t) * Real.sq_sqrt (nn k)

private lemma rows (h : SelectorTest q D L) (refl : ∀ i, L i i)
    {G : V → V → ℝ} (hg : Gram G) :
    ∃ f : {f : V → V // ∀ i, L i (f i)}, (∑ i, selectorCost q D (G i) (f.val i)) ≤ 0 := by
  classical
  obtain ⟨nn, m, v, eq⟩ := hg
  have choose (i) : ∃ j, L i j ∧ ∀ a, L i a →
      selectorCost q D (G i) j ≤ selectorCost q D (G i) a := by
    obtain ⟨j, hj, min⟩ := exists_min_image (univ.filter (L i)) (selectorCost q D (G i))
      ⟨i, mem_filter.mpr ⟨mem_univ _, refl i⟩⟩
    exact ⟨j, (mem_filter.mp hj).2, fun a ha => min a (mem_filter.mpr ⟨mem_univ _, ha⟩)⟩
  choose f hf min using choose
  refine ⟨⟨f, hf⟩, h m v (fun i j => (nn i j).trans_eq (eq i j)) _ ?_⟩
  intro i a allowed
  simpa only [← eq] using min i a allowed

private lemma linear {ι : Type*} [Fintype ι] (g : ι → V → ℝ) (x : ι → ℝ) (i : V) :
    selectorCost q D (fun j => ∑ k, g k j * x k) i =
      ∑ k, selectorCost q D (g k) i * x k := by
  simp only [selectorCost, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (s := outN D i), sum_comm (s := (univ : Finset V)) (t := (univ : Finset ι))]
  simp only [← sum_mul, mul_sum]

theorem exists_bound (h : SelectorTest q D L) (refl : ∀ i, L i i) :
    ∃ B, SelectorBound q D B ∧ ∀ i j, B i j ≠ 0 → L i j := by
  classical
  let I := {f : V → V // ∀ i, L i (f i)}
  let J := {G : V → V → ℝ // Gram G}
  let _ : Nonempty I := ⟨⟨id, refl⟩⟩
  let M (f : I) (G : J) := -∑ i, selectorCost q D (G.val i) (f.val i)
  have tests (n : ℕ) (g : Fin n → J) (x : Fin n → ℝ) (nn : ∀ k, 0 ≤ x k) :
      ∃ f, 0 ≤ ∑ k, M f (g k) * x k := by
    obtain ⟨f, le⟩ := h.rows refl (gram_sum g x nn)
    refine ⟨f, ?_⟩
    simp only [M, neg_mul, sum_mul, sum_neg_distrib, neg_nonneg]
    rw [sum_comm]
    simpa only [linear (fun k => (g k).val _) x] using le
  obtain ⟨p, nn, total, pay⟩ := ThinningDual.uniform M tests
  let B (i j : V) := ∑ f, if (f : I).val i = j then p f else 0
  have sumB (i : V) (c : V → ℝ) :
      (∑ j, B i j * c j) = ∑ f, p f * c (f.val i) := by
    simp only [B, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp
  refine ⟨B, ⟨fun i j => sum_nonneg fun f _ => ?_, fun i => ?_, ?_⟩, ?_⟩
  · split <;> first | exact nn f | exact le_rfl
  · simpa only [mul_one, total] using sumB i (fun _ => 1)
  · intro m v hg
    let G : J := ⟨fun i j => ∑ t, v i t * v j t, hg, m, v, fun _ _ => rfl⟩
    have le := pay G
    simp only [M, mul_neg, mul_sum, sum_neg_distrib, neg_nonneg] at le
    rw [sum_comm] at le
    simp_rw [sumB]
    exact le
  intro i j ne
  by_contra no
  apply ne
  exact sum_eq_zero fun f _ => ite_eq_right (show f.val i ≠ j from fun e => no (e ▸ f.property i))

end SelectorTest

theorem selectorLocal_iff :
    (∃ B, SelectorBound q D B ∧ SelectorLocal D B) ↔
      SelectorTest q D (fun i j => i = j ∨ D i j) := by
  constructor
  · rintro ⟨B, h, sub⟩
    exact h.lower sub
  exact fun test => test.exists_bound fun _ => Or.inl rfl

end
end LeanCH.DirectCapstone

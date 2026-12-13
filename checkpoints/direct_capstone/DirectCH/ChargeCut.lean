import checkpoints.direct_capstone.DirectCH.ChargeMatrix

/-! # Choosing one distribution across all matrices and price offsets -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Charge
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {X : V → V → ℝ} {K : ℝ}

abbrev Choice (V : Type) := V × V × Finset V

def cut (D : V → V → Prop) [DecidableRel D] (a : Choice V) (j : V) : ℝ :=
  (if D a.2.1 j then 1 else 0) - if j ∈ holes D a.2.1 ∩ a.2.2 then 1 else 0

def scoreCut (D : V → V → Prop) [DecidableRel D] (K : ℝ) (a : Choice V)
    (X : V → V → ℝ) (z : V → ℝ) :=
  K * (∑ j, cut D a j * (score D X a.2.1 j - z j)) - score D X a.1 a.1

private theorem select (test : Test D K) (hx : Admissible X) (z : V → ℝ) :
    ∃ a, 0 ≤ scoreCut D K a X z := by
  obtain ⟨i, l, h⟩ := test X hx z
  let S := univ.filter fun j => score D X l j ≤ z j
  let a : Choice V := (i, l, S)
  have eq : (∑ j, cut D a j * (score D X l j - z j)) = gain D X z l := by
    rw [gain, outN, sum_filter, holes, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [cut, a, mem_inter, S, mem_filter, mem_univ, true_and, holes, sub_mul,
      ite_mul, one_mul, zero_mul]
    by_cases m : j ≠ l ∧ ¬D l j ∧ ¬D j l
    · by_cases le : score D X l j ≤ z j
      · rw [ite_eq_left (And.intro m le), ite_eq_left m, max_eq_left (by linarith only [le])]
        ring
      simp [m, le, max_eq_right (show z j - score D X l j ≤ 0 by linarith only [lt_of_not_ge le])]
    simp [m]
  refine ⟨a, sub_nonneg.mpr ?_⟩
  exact h.trans_eq (congrArg (K * ·) eq.symm)

omit [DecidableEq V] in
private theorem combine {n : ℕ} (g : Fin n → V → V → ℝ) (p : Fin n → ℝ)
    (ng : ∀ k, Admissible (g k)) (np : ∀ k, 0 ≤ p k) :
    Admissible (fun i j => ∑ k, g k i j * p k) := by
  refine ⟨fun i j => sum_nonneg fun k _ => mul_nonneg ((ng k).nn i j) (np k),
    fun i j => sum_congr rfl fun k _ => by rw [(ng k).symm i j], fun z => ?_⟩
  have eq : (∑ i, ∑ j, z i * (∑ k, g k i j * p k) * z j) =
      ∑ k, (∑ i, ∑ j, z i * g k i j * z j) * p k := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm (s := univ) (t := (univ : Finset V)) (f := fun k i =>
      ∑ j, z i * g k i j * z j * p k)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
  rw [eq]
  exact sum_nonneg fun k _ => mul_nonneg ((ng k).psd z) (np k)

omit [DecidableEq V] in
private lemma linear {n : ℕ} (D : V → V → Prop) [DecidableRel D]
    (g : Fin n → V → V → ℝ) (p : Fin n → ℝ) (i j : V) :
    score D (fun i j => ∑ k, g k i j * p k) i j =
      ∑ k, score D (g k) i j * p k := by
  simp only [score, selectorCost, sub_mul, add_mul, mul_assoc, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (s := outN D i), sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Fin n)))]
  simp only [← sum_mul, mul_sum]

private theorem mix {n : ℕ} (D : V → V → Prop) [DecidableRel D] (K : ℝ)
    (a : Choice V) (g : Fin n → V → V → ℝ) (z : Fin n → V → ℝ) (p : Fin n → ℝ) :
    scoreCut D K a (fun i j => ∑ k, g k i j * p k) (fun j => ∑ k, z k j * p k) =
    ∑ k, scoreCut D K a (g k) (z k) * p k := by
  simp only [scoreCut, linear, sub_mul, sum_sub_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset V))]
  simp only [← sum_sub_distrib, mul_sum]

theorem Test.distribution [Nonempty V] (test : Test D K) :
    ∃ p : Choice V → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∀ X, Admissible X → ∀ z, 0 ≤ ∑ a, p a * scoreCut D K a X z := by
  let J := {g : V → V → ℝ // Admissible g} × (V → ℝ)
  let M (a : Choice V) (f : J) := scoreCut D K a f.1.val f.2
  have ok (n : ℕ) (f : Fin n → J) (p : Fin n → ℝ) (np : ∀ i, 0 ≤ p i) :
      ∃ a, 0 ≤ ∑ k, M a (f k) * p k := by
    have hx := combine (fun k => (f k).1.val) p (fun k => (f k).1.property) np
    obtain ⟨a, h⟩ := select test hx (fun j => ∑ k, (f k).2 j * p k)
    exact ⟨a, h.trans_eq (mix D K a (fun k => (f k).1.val) (fun k => (f k).2) p)⟩
  obtain ⟨p, nn, t, good⟩ := ThinningDual.uniform M ok
  exact ⟨p, nn, t, fun g hg z => good (⟨g, hg⟩, z)⟩

end
end LeanCH.DirectCapstone.Charge

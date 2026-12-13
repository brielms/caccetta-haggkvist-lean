import checkpoints.direct_capstone.DirectCH.CubicExclusion

/-! # Iteration on arcs admitting a short return -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.ShortArc
open Finset
noncomputable section

variable {V U : Type} [Fintype V] [Fintype U] {D : V → V → Prop} {E : U → U → Prop}
    [DecidableRel D] [DecidableRel E] {w : V → ℝ} {v : U → ℝ} {c : ℝ}

/-- An arc on a directed digon or triangle. The outer graph is loopless. -/
def returns (D : V → V → Prop) (i j : V) : Prop :=
  D i j ∧ (D j i ∨ ∃ k, D j k ∧ D k i)

instance decReturns (D : V → V → Prop) [DecidableRel D] : DecidableRel (returns D) :=
  fun i j => inferInstanceAs (Decidable (D i j ∧ (D j i ∨ ∃ k, D j k ∧ D k i)))

/-- Keep all arcs without short returns. For the others and for pairs
in one fiber, use the inner digraph. -/
def iterate (D : V → V → Prop) (E : U → U → Prop) (x y : V × U) : Prop :=
  (D x.1 y.1 ∨ x.1 = y.1) ∧
    ((x.1 = y.1 ∨ returns D x.1 y.1) → E x.2 y.2)

omit [Fintype V] [Fintype U] [DecidableRel D] [DecidableRel E] in
theorem iterate_free (free : IsQFree E 3) : IsQFree (iterate D E) 3 := by
  have two (x y : V × U) (xy : iterate D E x y) (yx : iterate D E y x) : E x.2 y.2 := by
    apply xy.2
    rcases xy.1 with a | a
    · rcases yx.1 with b | b
      · exact .inr ⟨a, .inl b⟩
      exact .inl b.symm
    exact .inl a
  have tri (x y z : V × U) (xy : iterate D E x y)
      (yz : iterate D E y z) (zx : iterate D E z x) : E x.2 y.2 := by
    apply xy.2
    rcases xy.1 with a | a
    · rcases yz.1 with b | b <;> rcases zx.1 with e | e
      · exact .inr ⟨a, .inr ⟨_, b, e⟩⟩
      · exact .inr ⟨a, .inl (e ▸ b)⟩
      · exact .inr ⟨a, .inl (b ▸ e)⟩
      exact .inl (b.trans e).symm
    exact .inl a
  intro k hk k3 x walk
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · obtain ⟨y, xy, yx⟩ := walk
    subst y
    exact isQFree_irrefl (by decide) free _ (xy.2 (.inl rfl))
  · obtain ⟨y, xy, z, yz, zx⟩ := walk
    subst z
    exact isQFree_asym (by decide) free (two x y xy yz) (two y x yz xy)
  obtain ⟨y, xy, z, yz, u, zu, ux⟩ := walk
  subst u
  exact isQFree_no_tri le_rfl free (tri x y z xy yz zu)
    (tri y z x yz zu xy) (tri z x y zu xy yz)

def out (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  ∑ j ∈ outN D i, w j

/-- Contribution of the inner graph at a given input density. -/
def response (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (c : ℝ) (i : V) :=
  out D w i - (1 - c) * out (returns D) w i + c * w i

theorem iterate_out [DecidableRel (iterate D E)] (ir : ∀ i, ¬D i i)
    (w : V → ℝ) (tv : ∑ j, v j = 1) (x : V × U) :
    out (iterate D E) (fun p => w p.1 * v p.2) x = response D w (out E v x.2) x.1 := by
  classical
  unfold response out outN
  simp only [sum_filter, Fintype.sum_prod_type]
  rw [← show (∑ j, if x.1 = j then w j else 0) = w x.1 by simp,
    mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : x.1 = j
  · subst j
    have n : ¬ returns D x.1 x.1 := fun h => ir _ h.1
    simp [iterate, ir, n, sum_mul, ite_mul, mul_comm (w x.1)]
  by_cases a : returns D x.1 j
  · simp [iterate, e, a, a.1]
    have inner : (∑ l, if E x.2 l then w j * v l else 0) =
        w j * ∑ l, if E x.2 l then v l else 0 := by simp [mul_sum, mul_ite]
    rw [inner]
    ring
  by_cases b : D x.1 j
  · simp [iterate, e, a, b, ← mul_sum, tv]
  simp [iterate, e, a, b]

/-- Failure of the row inequality increases the inner minimum by a
fixed amount until it exceeds c. -/
theorem amplify [Nonempty V] (ir : ∀ i, ¬D i i)
    (nn : ∀ i, 0 ≤ w i) (tw : ∑ i, w i = 1) (bad : ∀ i, c < response D w c i) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U)
      (H : U → U → Prop) (_ : DecidableRel H) (u : U → ℝ),
        IsQFree H 3 ∧ (∀ k, 0 ≤ u k) ∧ (∑ k, u k) = 1 ∧ ∀ k, c < out H u k := by
  classical
  obtain ⟨i, _, low⟩ := exists_min_image univ (response D w c) univ_nonempty
  let ε := response D w c i - c
  have pos : 0 < ε := sub_pos.mpr (bad i)
  by_contra! none
  have stage (n : ℕ) : ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (_ : Nonempty U)
      (H : U → U → Prop) (_ : DecidableRel H) (u : U → ℝ),
      IsQFree H 3 ∧ (∀ k, 0 ≤ u k) ∧ (∑ k, u k) = 1 ∧ ∀ k, n * ε ≤ out H u k := by
    induction n with
    | zero =>
      let H := fun _ _ : Unit => False
      refine ⟨Unit, inferInstance, inferInstance, inferInstance, H, inferInstance, fun _ => 1,
        ?_, fun _ => zero_le_one, by simp, fun _ => by simp [out, outN, H]⟩
      intro k hk _ a h
      cases k with
      | zero => omega
      | succ k => exact h.choose_spec.1
    | succ n ih =>
      obtain ⟨U, f, eq, ne, H, dec, u, hf, pn, tu, floor⟩ := ih
      obtain ⟨l, hl⟩ := none U f eq ne H dec u hf pn tu
      have nc := (floor l).trans hl
      refine ⟨V × U, inferInstance, inferInstance, inferInstance, iterate D H,
        inferInstance, fun p => w p.1 * u p.2, iterate_free hf, fun p => mul_nonneg (nn _) (pn _),
        ?_, fun x => ?_⟩
      · rw [Fintype.sum_prod_type]
        simp only [← mul_sum, tu, mul_one, tw]
      rw [iterate_out ir w tu, Nat.cast_add, Nat.cast_one]
      have cap : out (returns D) w x.1 + w x.1 ≤ 1 := by
        have miss : x.1 ∉ outN (returns D) x.1 := fun e => ir _ (mem_outN.mp e).1
        rw [add_comm, out, ← sum_insert miss]
        exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)).trans tw.le
      have slope := add_nonneg (show 0 ≤ out (returns D) w x.1 from
        sum_nonneg fun j _ => nn j) (nn x.1)
      have gap : c + ε ≤ response D w c x.1 := by
        unfold ε
        linarith only [low x.1 (mem_univ _)]
      unfold response at gap ⊢
      linarith only [gap, mul_le_mul_of_nonneg_right (floor x.2) slope,
        mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr nc)]
  obtain ⟨n, hn⟩ := exists_nat_gt (c / ε)
  obtain ⟨U, f, eq, ne, H, dec, u, hf, pn, tu, floor⟩ := stage n
  obtain ⟨l, hl⟩ := none U f eq ne H dec u hf pn tu
  exact ((div_lt_iff₀ pos).mp hn).not_ge ((floor l).trans hl)

end
end LeanCH.DirectCapstone.ShortArc

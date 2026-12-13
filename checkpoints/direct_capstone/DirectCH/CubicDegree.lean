import checkpoints.direct_capstone.DirectCH.CubicFrame
import checkpoints.direct_capstone.DirectCH.PathDegree
import checkpoints.direct_capstone.DirectCH.CH3SmallR

/-! # Passing a uniform separation from the cubic to the finite degree bound -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset
noncomputable section

/-- A single small parameter excludes all nearly extremal regular graphs. -/
def Separated : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 1000000 ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
      (w : V → ℝ) (b d : ℝ), ¬ Frame D w b δ d

private def OrderBound (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
    [DecidableRel D] (r : ℕ), IsQFree D 3 → (∀ i, r ≤ (outN D i).card) →
      (r : ℝ) ≤ c * Fintype.card V

private theorem base_gap (sep : Separated) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 →
      cubic b = 0 → OrderBound (b - η) := by
  obtain ⟨δ, dp, ds, no⟩ := sep
  refine ⟨δ ^ 16 / 4, by positivity, ?_⟩
  intro b lo hi root V _ _ _ D _ r hf deg
  by_contra! bad
  obtain ⟨E, _, free, reg⟩ := CH3SmallR.exists_outReg_sub D hf deg
  have bp : 0 ≤ b := by linarith only [lo]
  obtain ⟨i, h⟩ := weighted_cubic free (w := fun _ => 1) (fun _ => zero_le_one)
    bp (by linarith only [hi]) root.ge
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, reg] at h
  let n := (Fintype.card V : ℝ)
  have np : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have s : 0 ≤ δ ^ 16 * n := by positivity
  change (r : ℝ) ≤ b * (n - 1) at h
  change (b - δ ^ 16 / 4) * n < r at bad
  apply no V E (fun _ => 1 / n) b (r / n)
  refine ⟨free, fun _ => one_div_pos.mpr np, ?_, ?_, root, lo, hi, dp, ds, ?_, ?_, ?_⟩
  · simp only [sum_const, nsmul_eq_mul, card_univ]
    change n * (1 / n) = 1
    field_simp
  · intro i
    simp only [mass, sum_const, nsmul_eq_mul, reg]
    ring
  · intro i
    rw [div_le_iff₀ np]
    linarith only [h, bad, lo]
  · rw [sub_le_comm, le_div_iff₀ np]
    linarith only [bad, s]
  · rw [div_le_iff₀ np]
    linarith only [h, bp]

section Product
variable {V U : Type} {D : V → V → Prop} {E : U → U → Prop}

def lex (D : V → V → Prop) (E : U → U → Prop) (i j : V × U) : Prop :=
  D i.1 j.1 ∨ (i.1 = j.1 ∧ E i.2 j.2)

lemma lex_free (hd : IsQFree D 3) (he : IsQFree E 3) : IsQFree (lex D E) 3 := by
  have di := isQFree_irrefl (by decide) hd
  have da {i j : V} (a : D i j) : ¬ D j i := isQFree_asym (by decide) hd a
  intro k hk k3 x walk
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · obtain ⟨y, xy, yx⟩ := walk
    subst y
    exact xy.elim (di _) (fun h => isQFree_irrefl (by decide) he _ h.2)
  · obtain ⟨y, xy, z, yz, zx⟩ := walk
    subst z
    rcases xy with a | ⟨a, a'⟩ <;> rcases yz with b | ⟨b, b'⟩
    · exact da a b
    · exact di _ (b ▸ a : D x.1 x.1)
    · exact di _ (a ▸ b : D y.1 y.1)
    exact isQFree_asym (by decide) he a' b'
  obtain ⟨y, xy, z, yz, u, zu, ux⟩ := walk
  subst u
  rcases xy with a | ⟨a, a'⟩ <;> rcases yz with b | ⟨b, b'⟩ <;>
    rcases zu with c | ⟨c, c'⟩
  · exact isQFree_no_tri le_rfl hd a b c
  · exact da a (c ▸ b : D y.1 x.1)
  · exact da (b ▸ a : D x.1 z.1) c
  · exact di _ (b.trans c ▸ a : D x.1 x.1)
  · exact da b (a ▸ c : D z.1 y.1)
  · exact di _ (c.trans a ▸ b : D y.1 y.1)
  · exact di _ (a.trans b ▸ c : D z.1 z.1)
  exact isQFree_no_tri le_rfl he a' b' c'

private lemma lex_degree [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    [DecidableRel D] [DecidableRel E] [DecidableRel (lex D E)] (hd : IsQFree D 3)
    (x : V × U) :
    (outN (lex D E) x).card = (outN D x.1).card * Fintype.card U + (outN E x.2).card := by
  have eq : outN (lex D E) x =
      (outN D x.1 ×ˢ univ) ∪ ({x.1} ×ˢ outN E x.2) := by
    ext p
    simp only [mem_outN, lex, mem_union, mem_product, mem_univ, and_true, mem_singleton, eq_comm]
  have dis : Disjoint (outN D x.1 ×ˢ (univ : Finset U)) ({x.1} ×ˢ outN E x.2) := by
    refine disjoint_left.mpr fun p hp h => ?_
    have e := mem_singleton.mp (mem_product.mp h).1
    have arc := mem_outN.mp (mem_product.mp hp).1
    rw [e] at arc
    exact isQFree_irrefl (by decide) hd _ arc
  rw [eq, card_union_of_disjoint dis, card_product, card_product, card_singleton, one_mul, card_univ]

end Product


/-- If a degree bound in terms of the full order holds for every graph,
the same coefficient works with the root removed. A violating graph as
the outer factor of a lexicographic product yields a uniform additive
improvement to any previous bound. Iterating makes that impossible. -/
private theorem drop_root {c : ℝ} (h : OrderBound c) (V : Type)
    [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
    [DecidableRel D] (r : ℕ) (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card) :
    (r : ℝ) ≤ c * ((Fintype.card V : ℝ) - 1) := by
  classical
  by_contra! bad
  let ε := (r : ℝ) - c * ((Fintype.card V : ℝ) - 1)
  have pos : 0 < ε := sub_pos.mpr bad
  have strengthen (k : ℕ) : ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U]
      (E : U → U → Prop) [DecidableRel E] (s : ℕ), IsQFree E 3 →
      (∀ i, s ≤ (outN E i).card) → (s : ℝ) + k * ε ≤ c * Fintype.card U := by
    induction k with
    | zero =>
      intro U _ _ _ E _ s he de
      simpa only [Nat.cast_zero, zero_mul, add_zero] using h U E s he de
    | succ k ih =>
      intro U _ _ _ E _ s he de
      have bound := ih (V × U) (lex D E) (r * Fintype.card U + s) (lex_free hf he)
        (fun i => by
          rw [lex_degree hf]
          exact Nat.add_le_add (Nat.mul_le_mul_right _ (deg i.1)) (de i.2))
      rw [Fintype.card_prod] at bound
      push_cast at bound ⊢
      have m : (1 : ℝ) ≤ Fintype.card U := by exact_mod_cast Fintype.card_pos (α := U)
      have extra := mul_le_mul_of_nonneg_left m pos.le
      unfold ε at extra bound ⊢
      linarith only [extra, bound]
  obtain ⟨k, hk⟩ := exists_nat_gt (c * Fintype.card V / ε)
  have upper := strengthen k V D r hf deg
  linarith only [upper, (div_lt_iff₀ pos).mp hk, Nat.cast_nonneg (α := ℝ) r]

/-- A uniform improvement to the finite degree bound, including the
subtraction of one from the order. -/
theorem degree_gap (sep : Separated) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 → cubic b = 0 →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
        [DecidableRel D] (r : ℕ), IsQFree D 3 → (∀ i, r ≤ (outN D i).card) →
          (r : ℝ) ≤ (b - η) * ((Fintype.card V : ℝ) - 1) := by
  obtain ⟨η, pos, bound⟩ := base_gap sep
  exact ⟨η, pos, fun b lo hi root => drop_root (bound b lo hi root)⟩

/-- The degree improvement gives the literal cycle conclusion with
the conjectured ceiling, including when it is below three. -/
theorem literal_cycle_gap (sep : Separated) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : ℝ, 342 / 1000 ≤ b → b ≤ 343 / 1000 → cubic b = 0 →
      ∀ {G : CH.Digraph} {n r : ℕ}, 0 < n → 0 < r → CH.Loopless G n →
        CH.MinOutdegreeAtLeast G n r → (b - η) * ((n : ℝ) - 1) < r →
        CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  obtain ⟨η, pos, bound⟩ := degree_gap sep
  refine ⟨η, pos, ?_⟩
  intro b lo hi root G n r hn hr hloop hmin density
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk h => ch_noCycle_to_isQFree hloop bad k hk (h.trans hq)
  apply density.not_ge
  simpa only [Fintype.card_fin] using
    bound b lo hi root (Fin n) (chAdj G n) r free (ch_minOutdeg_to_finset_card hmin)

end
end LeanCH.DirectCapstone.PathPrune.Separation

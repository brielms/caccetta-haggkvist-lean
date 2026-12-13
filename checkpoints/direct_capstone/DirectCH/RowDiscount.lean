import checkpoints.direct_capstone.DirectCH.RowTop

/-! # One simultaneous linear certificate for all row choices at three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S T : Finset V} {x a b : V → ℝ}

/-- Put both available rows at every vertex in a single matrix. -/
def menu (D : V → V → Prop) [DecidableRel D] : Matrix (Bool × V) V ℝ :=
  Matrix.of fun p j => game D (if p.1 then 1 else 0) p.2 j

/-- At each vertex charge other rows against the selected row. Both
choices must have the same upper bound, entry by entry. The total
saving is strict, but a loss at an individual vertex is allowed. -/
def Discount (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (R L : Matrix V (Bool × V) ℝ) (B : Matrix V V ℝ) (w c : V → ℝ),
    (∀ i k, 0 ≤ R i k) ∧ (∀ i k, 0 ≤ L i k) ∧
    (∀ i, ∑ k, R i k ≤ c i) ∧ (∀ i, ∑ k, L i k ≤ c i) ∧
    (∀ i j, w i * game D 0 i j ≤ B i j + (R * menu D) i j) ∧
    (∀ i j, w i * game D 1 i j ≤ B i j + (L * menu D) i j) ∧
    (∀ j, ∑ i, B i j ≤ 0) ∧ (∑ i, c i) < ∑ i, w i

private theorem charge (cap : Capped D 1 1 x) {R : Matrix V (Bool × V) ℝ}
    {B : Matrix V V ℝ} {i : V} {w c t : ℝ}
    (nn : ∀ k, 0 ≤ R i k) (cost : ∑ k, R i k ≤ c)
    (bound : ∀ j, w * game D t i j ≤ B i j + (R * menu D) i j)
    (px : ∀ j, 0 ≤ x j) (act : (game D t *ᵥ x) i = 1) :
    w ≤ (B *ᵥ x) i + c := by
  have upper (k : Bool × V) : (menu D *ᵥ x) k ≤ 1 := by
    rcases k with ⟨_ | _, j⟩
    · exact (cap j).1
    exact (cap j).2
  have pay : ((R * menu D) *ᵥ x) i ≤ c := by
    rw [← Matrix.mulVec_mulVec]
    exact le_trans (sum_le_sum fun k _ => mul_le_of_le_one_right (nn k) (upper k)) cost
  calc
    w = w * (game D t *ᵥ x) i := by rw [act, mul_one]
    _ ≤ (B *ᵥ x) i + ((R * menu D) *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, mul_sum, ← sum_add_distrib, ← mul_assoc]
      exact sum_le_sum fun j _ => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (bound j) (px j)
    _ ≤ _ := add_le_add le_rfl pay

theorem Discount.no_top (test : Discount D) (px : ∀ j, 0 ≤ x j)
    (sat : AtTop D 1 1 x) : False := by
  obtain ⟨R, L, B, w, c, nr, nl, cr, cl, br, bl, col, gap⟩ := test
  have row (i) : w i ≤ (B *ᵥ x) i + c i := by
    rcases sat.2 i with h | h
    · exact charge sat.1 (nr i) (cr i) (br i) px h
    exact charge sat.1 (nl i) (cl i) (bl i) px h
  have low : ∑ i, (B *ᵥ x) i ≤ 0 := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_comm]
    apply sum_nonpos
    intro j _
    rw [← sum_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (col j) (px j)
  have h := sum_le_sum (s := univ) fun i _ => row i
  rw [sum_add_distrib] at h
  exact gap.not_ge (h.trans (add_le_of_nonpos_left low))

theorem Discount.excludes (test : Discount D) (C : Core D S) : False := by
  obtain ⟨x, px, sat, _⟩ := greatest (a := 1) (b := 1) C
    (fun _ => zero_le_one) (fun _ => zero_le_one)
  exact test.no_top px sat

variable {n : ℕ}

def NoTop (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x : V → ℝ, (∀ j, 0 ≤ x j) → AtTop D 1 1 x → False

theorem top_switch (test : RowProduct.OnPrimes NoTop n) : SwitchThrough n := by
  intro U _ _ _ size G _ T C
  obtain ⟨x, px, sat, _⟩ := greatest (a := 1) (b := 1) C
    (fun _ => zero_le_one) (fun _ => zero_le_one)
  exact (test U size G C.free C.complete (RowProduct.strong C)
    (RowProduct.prime C) x px sat).elim

theorem top_iff (n : ℕ) : RowProduct.OnPrimes NoTop n ↔ ∀ m ≤ n, ¬Fails m := by
  refine ⟨fun test m le bad => ?_, fun safe U _ _ _ size G _ free _ _ _ x px sat => ?_⟩
  · obtain ⟨U, _, _, _, size, G, _, T, C⟩ := RowChoice.minimal bad
    exact C.no_joint (top_switch test U (size.trans le) G T C)
  classical
  let R := univ.filter fun i => (game G 0 *ᵥ x) i = 1
  have e (i) : (pick G R *ᵥ x) i = 1 := by
    rw [pick_load]
    split
    next h => exact (mem_filter.mp h).2
    next h => exact (sat.2 i).resolve_left fun eq => h (mem_filter.mpr ⟨mem_univ _, eq⟩)
  have live : Wins G R := by
    let u : U → ℝ := fun i => max 0 (-(pick G R *ᵥ 1) i)
    let c := (∑ i, u i) + 1
    have nn (i) : 0 ≤ u i := le_max_left _ _
    have pc : 0 ≤ c := add_nonneg (sum_nonneg fun i _ => nn i) zero_le_one
    refine ⟨1 + c • x, fun i => add_pos_of_pos_of_nonneg one_pos (mul_nonneg pc (px i)), ?_⟩
    intro i
    have lt : -(pick G R *ᵥ 1) i < c :=
      ((le_max_right _ _).trans (single_le_sum (f := u) (fun j _ => nn j) (mem_univ i))).trans_lt
        (lt_add_one _)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, e, mul_one]
    linarith only [lt]
  exact safe _ size ⟨U, inferInstance, inferInstance, inferInstance, rfl,
    G, inferInstance, free, R, live⟩

end
end LeanCH.DirectCapstone.RowTop

namespace LeanCH.DirectCapstone

theorem literal_CH3_of_row_discounts {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowProduct.OnPrimes RowTop.Discount n) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_row_switch hn hr hloop hmin hnr
  apply RowTop.top_switch
  intro V _ _ _ size D _ free sat strong prime x px eq
  exact (test V size D free sat strong prime).no_top px eq

end LeanCH.DirectCapstone

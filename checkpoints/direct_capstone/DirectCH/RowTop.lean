import checkpoints.direct_capstone.DirectCH.ProductThree

/-! # Greatest simultaneous responses by finite row selection -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowTop
open Finset UnitLoads
noncomputable section

open Skew RowChoice
open scoped Matrix

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S T : Finset V} {x a b : V → ℝ}

def Capped (D : V → V → Prop) [DecidableRel D] (a b x : V → ℝ) : Prop :=
  ∀ i, (game D 0 *ᵥ x) i ≤ a i ∧ (game D 1 *ᵥ x) i ≤ b i

def AtTop (D : V → V → Prop) [DecidableRel D] (a b x : V → ℝ) : Prop :=
  Capped D a b x ∧ ∀ i, (game D 0 *ᵥ x) i = a i ∨ (game D 1 *ᵥ x) i = b i

def bill (T : Finset V) (a b : V → ℝ) (i : V) := if i ∈ T then a i else b i

private theorem mono (C : Core D S) (win : Wins D T) {y : V → ℝ}
    (le : ∀ i, (pick D T *ᵥ y) i ≤ (pick D T *ᵥ x) i) : y ≤ x := by
  intro i
  exact sub_nonneg.mp (C.nonneg_at win (x - y) (by
    rw [Matrix.mulVec_sub]
    exact fun j => sub_nonneg.mpr (le j)) i)

/-- Take the larger excess at each vertex. Switching all violated rows
at once still wins, even if the original demand had zero entries. -/
private theorem improve (win : Wins D T) (nx : ∀ i, 0 ≤ x i)
    (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i)
    (eq : pick D T *ᵥ x = bill T a b) :
    ∃ U, Wins D U ∧ ∀ i, (pick D U *ᵥ x) i - bill U a b i =
      max ((game D 0 *ᵥ x) i - a i) ((game D 1 *ᵥ x) i - b i) := by
  classical
  obtain ⟨w, pw, hw⟩ := win
  let h := game D 0 *ᵥ x - a
  let f := game D 1 *ᵥ x - b
  let U := univ.filter fun i => f i < h i ∨ (f i = h i ∧ i ∈ T)
  have mem (i) : i ∈ U ↔ f i < h i ∨ (f i = h i ∧ i ∈ T) := by simp [U]
  have best (i) : (pick D U *ᵥ x) i - bill U a b i = max (h i) (f i) := by
    rw [pick_load, bill]
    by_cases u : i ∈ U
    · have le := (mem i).mp u
      rw [ite_eq_left u, ite_eq_left u, max_eq_left (le.elim LT.lt.le fun p => p.1.le)]
      rfl
    rw [ite_eq_right u, ite_eq_right u, max_eq_right (le_of_not_gt fun e => u ((mem i).mpr (.inl e)))]
    rfl
  refine ⟨U, ?_, best⟩
  have alt (i) : (0 < (pick D U *ᵥ w) i ∧ 0 ≤ (pick D U *ᵥ x) i) ∨
      0 < (pick D U *ᵥ x) i := by
    have r := congrFun eq i
    rw [pick_load, bill] at r
    have old := hw i
    rw [pick_load] at old
    rw [pick_load, pick_load]
    by_cases t : i ∈ T <;> by_cases u : i ∈ U <;> simp only [t, u, ↓reduceIte] at r old ⊢
    · exact .inl ⟨old, (na i).trans r.ge⟩
    · have lt : h i < f i := lt_of_not_ge fun le =>
        u ((mem i).mpr (le.lt_or_eq.imp_right fun e => ⟨e, t⟩))
      change (game D 0 *ᵥ x) i - a i < (game D 1 *ᵥ x) i - b i at lt
      exact .inr (by linarith only [r, lt, nb i])
    · have lt : f i < h i := ((mem i).mp u).resolve_right fun e => t e.2
      change (game D 1 *ᵥ x) i - b i < (game D 0 *ᵥ x) i - a i at lt
      exact .inr (by linarith only [r, lt, na i])
    exact .inl ⟨old, (nb i).trans r.ge⟩
  let g (i) := max 0 (-(pick D U *ᵥ w) i / (pick D U *ᵥ x) i)
  let c := (∑ i, g i) + 1
  have nn (i) : 0 ≤ g i := le_max_left _ _
  have pc : 0 ≤ c := add_nonneg (sum_nonneg fun i _ => nn i) zero_le_one
  refine ⟨w + c • x, fun i => add_pos_of_pos_of_nonneg (pw i) (mul_nonneg pc (nx i)), fun i => ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases alt i with ⟨p, n⟩ | p
  · exact add_pos_of_pos_of_nonneg p (mul_nonneg pc n)
  have lt : -(pick D U *ᵥ w) i / (pick D U *ᵥ x) i < c :=
    ((le_max_right _ _).trans (single_le_sum (f := g) (fun j _ => nn j) (mem_univ i))).trans_lt
      (lt_add_one _)
  linarith only [(div_lt_iff₀ p).mp lt]

/-- Both sets of caps may vary independently. A single winning policy
attains the componentwise minimum over all winning inverse responses. -/
theorem attained (C : Core D S) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i) :
    ∃ x, (∀ i, 0 ≤ x i) ∧ AtTop D a b x ∧ (∀ y, Capped D a b y → y ≤ x) ∧
      (∀ T, Wins D T → x ≤ (pick D T)⁻¹ *ᵥ bill T a b) ∧
      ∃ T, Wins D T ∧ x = (pick D T)⁻¹ *ᵥ bill T a b := by
  classical
  let R (U : Finset V) := (pick D U)⁻¹ *ᵥ bill U a b
  let W := univ.filter (Wins D)
  have mem (U) : U ∈ W ↔ Wins D U := by simp [W]
  obtain ⟨T, t, cost⟩ := exists_min_image W (fun U => ∑ i, R U i) ⟨S, (mem S).mpr C.live⟩
  have win := (mem T).mp t
  have eq : pick D T *ᵥ R T = bill T a b := C.solve_at win _
  have nn := C.nonneg_at win (R T) (fun i => by rw [eq, bill]; split <;> [exact na i; exact nb i])
  obtain ⟨U, live, best⟩ := improve win nn na nb eq
  have eqU : pick D U *ᵥ R U = bill U a b := C.solve_at live _
  have le : R U ≤ R T := by
    apply mono C live
    intro i
    rw [eqU, ← sub_nonneg, best]
    have e := congrFun eq i
    rw [pick_load, bill] at e
    split at e
    · exact (sub_nonneg.mpr e.ge).trans (le_max_left _ _)
    exact (sub_nonneg.mpr e.ge).trans (le_max_right _ _)
  have same : R U = R T := by
    ext i
    refine le_antisymm (le i) (le_of_not_gt fun lt => ?_)
    exact (sum_lt_sum (fun j _ => le j) ⟨i, mem_univ _, lt⟩).not_ge (cost U ((mem U).mpr live))
  rw [same] at eqU
  have cap : Capped D a b (R T) := by
    intro i
    have e := (best i).symm
    rw [eqU, sub_self] at e
    exact ⟨sub_nonpos.mp ((max_le_iff.mp e.le).1), sub_nonpos.mp ((max_le_iff.mp e.le).2)⟩
  have pay (y) (c : Capped D a b y) (L) (w : Wins D L) : y ≤ R L := by
    apply mono C w
    intro i
    change (pick D L *ᵥ y) i ≤ (pick D L *ᵥ ((pick D L)⁻¹ *ᵥ bill L a b)) i
    rw [C.solve_at w, pick_load, bill]
    split
    · exact (c i).1
    exact (c i).2
  refine ⟨R T, nn, ⟨cap, fun i => ?_⟩, fun y h => pay y h T win, pay _ cap, T, win, rfl⟩
  have e := congrFun eq i
  rw [pick_load, bill] at e
  split at e
  · exact .inl e
  exact .inr e

theorem greatest (C : Core D S) (na : ∀ i, 0 ≤ a i) (nb : ∀ i, 0 ≤ b i) :
    ∃ x, (∀ i, 0 ≤ x i) ∧ AtTop D a b x ∧ (∀ y, Capped D a b y → y ≤ x) ∧
      ∀ T, Wins D T → x ≤ (pick D T)⁻¹ *ᵥ bill T a b := by
  obtain ⟨x, nx, top, big, low, _⟩ := attained C na nb
  exact ⟨x, nx, top, big, low⟩

/-- Any nonempty intersection of signed caps has a greatest element.
At every vertex at least one of its two caps is attained. -/
theorem signed (C : Core D S) (feas : Capped D a b x) :
    ∃ z, AtTop D a b z ∧ ∀ y, Capped D a b y → y ≤ z := by
  let u := a - game D 0 *ᵥ x
  let v := b - game D 1 *ᵥ x
  obtain ⟨z, _, ⟨cap, top⟩, big, _⟩ := greatest (a := u) (b := v) C
    (fun j => sub_nonneg.mpr (feas j).1) (fun j => sub_nonneg.mpr (feas j).2)
  refine ⟨z + x, ⟨fun i => ?_, fun i => ?_⟩, fun y hy i => ?_⟩
  · simp only [Matrix.mulVec_add, Pi.add_apply]
    exact ⟨le_sub_iff_add_le.mp (cap i).1, le_sub_iff_add_le.mp (cap i).2⟩
  · simp only [Matrix.mulVec_add, Pi.add_apply]
    exact (top i).imp eq_sub_iff_add_eq.mp eq_sub_iff_add_eq.mp
  · have h : Capped D u v (y - x) := by
      intro j
      simp only [Matrix.mulVec_sub, Pi.sub_apply, u, v]
      exact ⟨sub_le_sub (hy j).1 le_rfl, sub_le_sub (hy j).2 le_rfl⟩
    exact sub_le_iff_le_add.mp (big _ h i)

end
end LeanCH.DirectCapstone.RowTop

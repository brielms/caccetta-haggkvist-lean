import checkpoints.direct_capstone.DirectCH.PhiFunctional

/-! # Exact obstruction to corrections supported only on nonedges

The separating vectors have mixed signs. They disprove a restriction on
the support of the correction in an SPN decomposition of the minimized
shifted form. The unrestricted SPN criterion survives on this example.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeSPN
open Finset
noncomputable section

private abbrev V := Fin 10

private def mask : V → ℕ := ![254, 508, 8, 16, 32, 68, 140, 284, 572, 125]

/-- Column j is bit j, starting with the least significant bit. -/
def edge (i j : Fin 10) : Prop := (mask i).testBit j.val = true

instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((mask i).testBit j.val = true))

theorem free : IsQFree edge 3 := by
  have loop : ∀ i, ¬ edge i i := by decide +kernel
  have two : ∀ i j, edge i j → ¬ edge j i := by decide +kernel
  have three : ∀ i j k, edge i j → edge j k → ¬ edge k i := by decide +kernel
  intro k lo hi i h
  interval_cases k
  · obtain ⟨j, e, eq⟩ := h
    change j = i at eq
    exact loop i (eq ▸ e)
  · obtain ⟨j, e, k, f, eq⟩ := h
    change k = i at eq
    exact two i j e (eq ▸ f)
  · obtain ⟨j, e, k, f, l, g, eq⟩ := h
    change l = i at eq
    exact three i j k e f (eq ▸ g)

theorem maximal : ShortReturnComplete edge 3 := by
  have h : ∀ i j, edge j i ∨ i = j ∨ edge i j ∨ ∃ k, edge i k ∧ edge k j := by
    decide +kernel
  intro i j
  rcases h i j with e | e | e | ⟨k, f, g⟩
  · exact .inl e
  · exact .inr ⟨0, by decide, e⟩
  · exact .inr ⟨1, by decide, j, e, rfl⟩
  exact .inr ⟨2, by decide, k, f, j, g, rfl⟩

theorem strong : StronglyConnected edge := by
  have step : ∀ i, edge i (i + 1) := by decide +kernel
  let next := fun i : V => i + 1
  have cover : ∀ i j : V, ∃ k : V, next^[k.val] i = j := by unfold next; decide +kernel
  have walk (k : ℕ) (i : V) : hasWalk edge k i (next^[k] i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ⟨_, step i, ih _⟩
  intro i j
  obtain ⟨k, rfl⟩ := cover i j
  exact ⟨_, walk k.val i⟩

private def distinguishes (i j k : V) : Prop :=
  ¬ ((edge i k ↔ edge j k) ∧ (edge k i ↔ edge k j))

private instance decSep (i j k : V) : Decidable (distinguishes i j k) := by
  unfold distinguishes
  infer_instance

private def rank : V → V → ℕ :=
  ![![0, 0, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 0, 2, 2, 2, 2, 2, 3, 1, 1],
    ![0, 2, 0, 4, 3, 3, 2, 2, 1, 1], ![0, 2, 4, 0, 3, 3, 2, 2, 1, 1],
    ![0, 2, 3, 3, 0, 3, 2, 2, 1, 1], ![0, 2, 3, 3, 3, 0, 2, 2, 1, 1],
    ![0, 2, 2, 2, 2, 2, 0, 2, 1, 1], ![0, 3, 2, 2, 2, 2, 2, 0, 1, 1],
    ![0, 1, 1, 1, 1, 1, 1, 1, 0, 1], ![0, 1, 1, 1, 1, 1, 1, 1, 1, 0]]

/-- Every set of at least two vertices closed under distinguishing
vertices contains 0 and 1, then all ten vertices. -/
theorem prime (S : Finset (Fin 10)) (size : 2 ≤ S.card)
    (ext : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, (edge i k ↔ edge j k) ∧ (edge k i ↔ edge k j)) :
    S = univ := by
  have force (i j k : V) (hi : i ∈ S) (hj : j ∈ S) (split : distinguishes i j k) : k ∈ S :=
    Classical.byContradiction fun miss => split (ext i hi j hj k miss)
  have descend : ∀ i j : V, i ≠ j → j ≠ (if i = 0 then 1 else 0) →
      ∃ k : V, k ≠ i ∧ rank i k < rank i j ∧ distinguishes i j k := by decide +kernel
  have anchor (i : V) (hi : i ∈ S) : (if i = 0 then (1 : V) else 0) ∈ S := by
    have ne : (S.erase i).Nonempty := card_pos.mp (by have := card_erase_add_one hi; omega)
    obtain ⟨j, hj, min⟩ := exists_min_image (S.erase i) (rank i) ne
    by_contra h
    obtain ⟨no, hj⟩ := mem_erase.mp hj
    obtain ⟨k, ki, lt, d⟩ := descend i j no.symm (fun e => h (e ▸ hj))
    exact lt.not_ge (min k (mem_erase.mpr ⟨ki, force i j k hi hj d⟩))
  have zero : (0 : V) ∈ S := by
    obtain ⟨i, hi⟩ := card_pos.mp (by omega : 0 < S.card)
    by_cases h : i = 0
    · exact h ▸ hi
    simpa only [h, ↓reduceIte] using anchor i hi
  have one : (1 : V) ∈ S := by simpa using anchor 0 zero
  let depth : V → ℕ := ![0, 0, 4, 4, 3, 3, 2, 2, 1, 1]
  have spread : ∀ k : V, k ≠ 0 → k ≠ 1 →
      ∃ j : V, depth j < depth k ∧ distinguishes 0 j k := by unfold depth; decide +kernel
  by_contra proper
  have ne : Sᶜ.Nonempty := by
    by_contra none
    exact proper (eq_univ_iff_forall.mpr fun i => Classical.byContradiction fun h =>
      none ⟨i, mem_compl.mpr h⟩)
  obtain ⟨k, hk, low⟩ := exists_min_image Sᶜ depth ne
  have miss := mem_compl.mp hk
  obtain ⟨j, lt, d⟩ := spread k (fun e => miss (e.symm ▸ zero)) (fun e => miss (e.symm ▸ one))
  by_cases hj : j ∈ S
  · exact miss (force 0 j k zero hj d)
  exact lt.not_ge (low j (mem_compl.mpr hj))

private def bit (k i : V) : ℤ := if edge k i then 1 else 0

private def reduced (i j : V) : ℤ :=
  9 * (∑ k, bit k i * bit k j) - (∑ k, bit k i) * (∑ k, bit k j) +
    (if i = j then 0 else 1)

/-- Evaluate a real matrix as a quadratic form. -/
def form (M : Fin 10 → Fin 10 → ℝ) (x : Fin 10 → ℝ) : ℝ :=
  ∑ i, ∑ j, M i j * (x i * x j)

private lemma sum_gram (b : V → V → ℝ) (c x : V → ℝ) :
    form (fun i j => ∑ k, c k * (b k i * b k j)) x =
      ∑ k, c k * (∑ i, b k i * x i) ^ 2 := by
  simp only [form, sq, sum_mul_sum]
  simp only [sum_mul, mul_sum]
  rw [sum_comm (f := fun k i => ∑ j, c k * (b k i * x i * (b k j * x j)))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
  ring

private lemma form_eq (x : V → ℝ) :
    mSubMatForm (adjMat edge) 3 x = form (fun i j => (reduced i j : ℝ)) x := by
  let b := adjMat edge
  have d : ∑ k, matVec b x k = ∑ i, (∑ k, b k i) * x i := by
    simp only [matVec, sum_mul]
    rw [sum_comm]
  have gram : (∑ k, (matVec b x k) ^ 2) = form (fun i j => ∑ k, b k i * b k j) x := by
    simpa only [matVec, one_mul] using (sum_gram b (fun _ => 1) x).symm
  have cast (k i : V) : (bit k i : ℝ) = b k i := by simp [bit, b, adjMat]
  have off : (∑ i, x i) ^ 2 - (∑ i, x i ^ 2) =
      ∑ i, ∑ j, (if i = j then (0 : ℝ) else 1) * (x i * x j) := by
    have eq (i j : V) : (if i = j then (0 : ℝ) else 1) * (x i * x j) =
        x i * x j - (if i = j then x i ^ 2 else 0) := by
        split <;> rename_i h
        · subst j; simp [sq]
        · simp
    simp only [eq, sum_sub_distrib, sum_ite_eq, mem_univ, ↓reduceIte, sq, sum_mul_sum]
  unfold mSubMatForm
  change ((3 : ℕ) : ℝ) ^ 2 * ((∑ k, (matVec b x k) ^ 2) -
    (∑ k, matVec b x k) ^ 2 / ((Fintype.card V : ℝ) - 1)) + _ = _
  rw [gram, d, off]
  have cc : (Fintype.card V : ℝ) = 10 := by simp
  rw [cc]
  norm_num only [Nat.cast_ofNat, Int.cast_ofNat, show (10 : ℝ) - 1 = 9 by norm_num]
  simp only [form, reduced, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, cast,
    Int.cast_ofNat, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero]
  rw [sq (∑ i, _ * x i), sum_mul_sum]
  have regroup (s t : ℝ) : 9 * (s - t / 9) = 9 * s - t := by ring
  rw [regroup]
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

private def witness : V → ℤ := ![2, 2, -1, -1, -1, -1, 0, 0, 2, 2]
private def load : V → ℤ := ![12, 9, -6, -6, -6, -5, 0, 3, 9, 12]

private lemma value (v : V → ℤ) :
    mSubMatForm (adjMat edge) 3 (fun i => v i) =
      ((∑ i, ∑ j, reduced i j * (v i * v j) : ℤ) : ℝ) := by
  rw [form_eq]
  simp only [form, Int.cast_sum, Int.cast_mul]

/-- A rank-one matrix nonnegative on every nonedge separates the
reduced form from the proposed restricted cone. -/
theorem separation :
    ∃ w : Fin 10 → ℝ, (∀ i j, ¬edge i j → ¬edge j i → 0 ≤ w i * w j) ∧
      mSubMatForm (adjMat edge) 3 w = -4 := by
  have signs : ∀ i j, ¬edge i j → ¬edge j i → 0 ≤ witness i * witness j := by decide +kernel
  have cost : (∑ i, ∑ j, reduced i j * (witness i * witness j)) = -4 := by decide +kernel
  refine ⟨fun i => witness i, fun i j h k => ?_, ?_⟩
  · dsimp only
    exact_mod_cast signs i j h k
  rw [value, cost]
  norm_num

/-- A nonnegative correction even allowing the diagonal must use arcs. -/
theorem no_nonedge_only (N : Fin 10 → Fin 10 → ℝ)
    (nn : ∀ i j, 0 ≤ N i j) (off : ∀ i j, edge i j → N i j = 0 ∧ N j i = 0)
    (psd : ∀ x, form N x ≤ mSubMatForm (adjMat edge) 3 x) : False := by
  obtain ⟨w, signs, cost⟩ := separation
  have pos : 0 ≤ form N w := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    by_cases e : edge i j
    · simp [(off i j e).1]
    by_cases f : edge j i
    · simp [(off j i f).2]
    exact mul_nonneg (nn i j) (signs i j e f)
  linarith only [pos, psd w, cost]

/-- Sum of correction entries on ordered adjacent pairs. A symmetric
unit-capped correction on two arc pairs has budget at most four. -/
def budget (N : Fin 10 → Fin 10 → ℝ) : ℝ :=
  ∑ i, ∑ j, if edge i j ∨ edge j i then N i j else 0

private def rebate (i j : V) : ℤ :=
  if edge i j ∨ edge j i then 0 else min 0 (load i * load j)

/-- Even paying every negative nonedge product at its unit cap leaves
a deficit of 292. An ordered adjacent entry can pay at most 72. -/
theorem necessary_budget (N : Fin 10 → Fin 10 → ℝ)
    (nn : ∀ i j, 0 ≤ N i j) (cap : ∀ i j, N i j ≤ 1)
    (psd : ∀ x, form N x ≤ mSubMatForm (adjMat edge) 3 x) :
    292 ≤ 72 * budget N := by
  have cost : (∑ i, ∑ j, reduced i j * (load i * load j)) = -322 := by decide +kernel
  have lower : ∀ i j, -72 ≤ load i * load j := by decide +kernel
  have extra : (∑ i, ∑ j, rebate i j) = -30 := by decide +kernel
  have le (i j : V) : (rebate i j : ℝ) -
      72 * (if edge i j ∨ edge j i then N i j else 0) ≤
      N i j * ((load i : ℝ) * load j) := by
    have hi := nn i j
    by_cases e : edge i j ∨ edge j i
    · have b : (-72 : ℝ) ≤ (load i : ℝ) * load j := by exact_mod_cast lower i j
      simp only [e, rebate, ↓reduceIte, Int.cast_zero]
      linarith only [mul_le_mul_of_nonneg_left b hi]
    simp only [rebate, e, ↓reduceIte, mul_zero, sub_zero, Int.cast_min, Int.cast_zero, Int.cast_mul]
    rcases le_total 0 ((load i : ℝ) * load j) with pos | neg
    · exact (min_le_left _ _).trans (mul_nonneg hi pos)
    apply (min_le_right _ _).trans
    simpa using mul_le_mul_of_nonpos_right (cap i j) neg
  have lb := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => le i j
  have upper := psd (fun i => load i)
  rw [value, cost] at upper
  simp only [sum_sub_distrib, ← mul_sum, ← Int.cast_sum, extra] at lb
  unfold form at upper
  unfold budget
  norm_num at lb upper
  linarith only [lb, upper]

private def repair (i j : V) : ℤ :=
  if (min i j = 0 ∧ (max i j = 2 ∨ max i j = 3 ∨ max i j = 4)) ∨
     (min i j = 4 ∧ max i j = 6) ∨ (min i j = 5 ∧ max i j = 7) then 1 else 0

private def denom : ℤ := 42710795454785052392614566530853770041344

private def weights : V → ℤ :=
  ![5338849431848131549076820816356721255168,
    83419522372627055454325325255573769612,
    842621438107343994488134598541149188,
    6288219687368238764836825362247382,
    40024029127520614486231561711617,
    211621121908487870308166956788,
    3016233857692878782707393632,
    80437329117536427715101696,
    3132846267661763217556992,
    1384881546973793327467008]

private def factors : V → V → ℤ :=
  ![![8, 0, 2, 2, 3, 5, 6, -2, -1, 0],
    ![0, 64, 24, 24, 32, 40, 48, 56, -8, 0],
    ![0, 0, 792, 280, 112, -72, 336, 312, 360, 192],
    ![0, 0, 0, 8576, 896, -576, -4440, 2496, 2880, 1536],
    ![0, 0, 0, 0, 124432, 24528, -20640, -23744, 57456, 28928],
    ![0, 0, 0, 0, 0, 1621984, 133784, 133840, 85232, 589568],
    ![0, 0, 0, 0, 0, 0, 8730238, 3674552, 6570760, -5028064],
    ![0, 0, 0, 0, 0, 0, 0, 60821053, 7573933, -19108854],
    ![0, 0, 0, 0, 0, 0, 0, 0, 224153044, -134761747],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 137587947]]

private lemma factor_identity : ∀ i j : V,
    denom * (reduced i j - repair i j) =
      ∑ k, weights k * (factors k i * factors k j) := by
  decide +kernel

/-- Five binary symmetric pairs give a positive semidefinite remainder.
Three pairs are adjacent and two are missing. -/
theorem repair_exists :
    ∃ N : Fin 10 → Fin 10 → ℝ,
      (∀ i j, N i j = N j i) ∧ (∀ i, N i i = 0) ∧
      (∀ i j, N i j = 0 ∨ N i j = 1) ∧ budget N = 6 ∧
      ∀ x, form N x ≤ mSubMatForm (adjMat edge) 3 x := by
  have sym : ∀ i j, repair i j = repair j i := by decide +kernel
  have diag : ∀ i, repair i i = 0 := by decide +kernel
  have binary : ∀ i j, repair i j = 0 ∨ repair i j = 1 := by decide +kernel
  have amount : (∑ i, ∑ j, if edge i j ∨ edge j i then repair i j else 0) = 6 := by
    decide +kernel
  refine ⟨fun i j => repair i j, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only; rw [sym]
  · intro i; simp [diag]
  · intro i j; dsimp only; exact_mod_cast binary i j
  · unfold budget
    dsimp only
    exact_mod_cast amount
  intro x
  have wnn : ∀ i, 0 ≤ weights i := by decide +kernel
  have dp : (0 : ℝ) < denom := by norm_num [denom]
  have gram := sum_gram (fun i j => (factors i j : ℝ)) (fun i => weights i) x
  have cert (i j : V) : (denom : ℝ) * ((reduced i j : ℝ) - repair i j) =
      ∑ k, (weights k : ℝ) * ((factors k i : ℝ) * factors k j) := by
    exact_mod_cast factor_identity i j
  rw [form_eq]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ dp
  have nonneg : 0 ≤ form (fun i j =>
      ∑ k, (weights k : ℝ) * ((factors k i : ℝ) * factors k j)) x := by
    rw [gram]
    exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast wnn i) (sq_nonneg _)
  simp only [← cert, form, mul_assoc, sub_mul, sum_sub_distrib, ← mul_sum] at nonneg
  simpa only [mul_sub, form] using nonneg

end
end LeanCH.DirectCapstone.NonedgeSPN

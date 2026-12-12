import checkpoints.direct_capstone.DirectCH.DoubleBoundary

/-! # A unit correction works on each entire orthant

For a fixed sign partition put a one on each crossing pair. This same
correction works on the entire orthant and on every fractional submatrix
whenever all nonnegative tests on the fractional box pass. A signed
failure yields a nonnegative failure by clipping the row loads, with the
opposite part's pair mass to spare.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitCap
open Finset
open DegreeProduct (pairMass)
noncomputable section

variable {V : Type*} [Fintype V] {q : ℕ} {A B N : V → V → ℝ} {x : V → ℝ}

/-- Symmetric nonnegative corrections bounded by the off-diagonal ones. -/
def Capped (N : V → V → ℝ) : Prop :=
  (∀ i j, N i j = N j i) ∧ (∀ i, N i i = 0) ∧ ∀ i j, 0 ≤ N i j ∧ N i j ≤ 1

/-- The amount subtracted from the quadratic form. -/
def charge (N : V → V → ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, N i j * (x i * x j)

/-- Put the maximum allowed correction on every crossing pair. -/
def cut (s : V → Bool) (i j : V) : ℝ := if s i = s j then 0 else 1

omit [Fintype V] in
theorem cut_capped (s : V → Bool) : Capped (cut s) := by
  refine ⟨fun i j => ?_, fun i => by simp [cut], fun i j => ?_⟩
  · simp [cut, eq_comm]
  · unfold cut
    split <;> norm_num

/-- Either sign is allowed at a zero coordinate. -/
def Matches (s : V → Bool) (x : V → ℝ) : Prop :=
  ∀ i, if s i then 0 ≤ x i else x i ≤ 0

private def up (x : V → ℝ) (i : V) : ℝ := max (x i) 0

omit [Fintype V] in
private lemma split_product {s : V → Bool} (sx : Matches s x) (i j : V) :
    x i * x j - cut s i j * (x i * x j) =
      up x i * up x j + up (-x) i * up (-x) j := by
  have hi := sx i
  have hj := sx j
  cases a : s i <;> cases b : s j <;>
    simp [a, b] at hi hj <;>
    simp [cut, up, a, b, hi, hj, neg_nonpos.mpr]

private lemma pair_split {s : V → Bool} (sx : Matches s x) :
    pairMass x - charge (cut s) x = pairMass (up x) + pairMass (up (-x)) := by
  have h := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun j _ => split_product sx i j))
  simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum, ← sq] at h
  have single (i : V) : x i ^ 2 = up x i ^ 2 + up (-x) i ^ 2 := by
    simpa [cut, sq] using split_product sx i i
  unfold pairMass charge
  rw [show ∑ i, x i ^ 2 = _ from sum_congr (s₁ := univ) rfl (fun i _ => single i),
    sum_add_distrib]
  linarith only [h]

private lemma pair_nonneg (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ pairMass x := by
  have h : (∑ i, x i ^ 2) ≤ ∑ i, x i * ∑ j, x j :=
    sum_le_sum fun i _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hx j) (mem_univ i)) (hx i)
  rw [← sum_mul, ← sq] at h
  exact sub_nonneg.mpr h

/-- Rowwise thinning realizes the positive part of each signed load.
The new vertex weight is supported exactly where the original is positive. -/
private lemma thin (hb : ∀ i j, 0 ≤ B i j) (x : V → ℝ) :
    ∃ C : V → V → ℝ, (∀ i j, 0 ≤ C i j ∧ C i j ≤ B i j) ∧
      ∀ i, matVec C (up x) i = max (matVec B x i) 0 := by
  let a := matVec B (up x)
  let b := fun i => max (matVec B x i) 0
  have h0 (i) : 0 ≤ a i :=
    sum_nonneg fun j _ => mul_nonneg (hb i j) (le_max_right _ _)
  have hi (i) : b i ≤ a i :=
    max_le (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hb i j)) (h0 i)
  have lo (i) : 0 ≤ b i := le_max_right _ _
  refine ⟨fun i j => b i / a i * B i j, fun i j => ?_, fun i => ?_⟩
  · refine ⟨mul_nonneg (div_nonneg (lo i) (h0 i)) (hb i j),
      mul_le_of_le_one_left (hb i j) ?_⟩
    rcases (h0 i).eq_or_lt with h | h
    · simp [← h]
    exact (div_le_one h).mpr (hi i)
  · change ∑ j, b i / a i * B i j * up x j = b i
    simp_rw [mul_assoc, ← mul_sum]
    change b i / a i * a i = b i
    rcases (h0 i).eq_or_lt with h | h
    · rw [show b i = 0 from le_antisymm ((hi i).trans h.ge) (lo i)]
      simp
    exact div_mul_cancel₀ _ h.ne'

/-- An exact reduction for any signed test whose row loads have nonnegative
sum. No graph hypothesis is needed. -/
theorem reduce_signed {s : V → Bool} (sx : Matches s x) (hb : ∀ i j, 0 ≤ B i j)
    (total : 0 ≤ ∑ i, matVec B x i) (q : ℕ) :
    ∃ C : V → V → ℝ, (∀ i j, 0 ≤ C i j ∧ C i j ≤ B i j) ∧
      mSubMatForm C q (fun i => max (x i) 0) + pairMass (fun i => max (-x i) 0) ≤
        mSubMatForm B q x - charge (cut s) x := by
  obtain ⟨C, box, eq⟩ := thin hb x
  refine ⟨C, box, ?_⟩
  have h1 : (∑ i, matVec C (up x) i ^ 2) ≤ ∑ i, matVec B x i ^ 2 :=
    sum_le_sum fun i _ => by
      rw [eq]
      rcases le_total 0 (matVec B x i) with h | h
      · rw [max_eq_left h]
      rw [max_eq_right h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      exact sq_nonneg _
  have h2 : (∑ i, matVec B x i) ^ 2 ≤ (∑ i, matVec C (up x) i) ^ 2 :=
    pow_le_pow_left₀ total (sum_le_sum fun i _ => by rw [eq]; exact le_max_left _ _) _
  have hn : 0 ≤ (Fintype.card V : ℝ) - 1 ∨ Fintype.card V = 0 := by
    rcases Nat.eq_zero_or_pos (Fintype.card V) with h | h
    · exact .inr h
    exact .inl (sub_nonneg.mpr (by exact_mod_cast h))
  have hdiv : (∑ i, matVec B x i) ^ 2 / ((Fintype.card V : ℝ) - 1) ≤
      (∑ i, matVec C (up x) i) ^ 2 / ((Fintype.card V : ℝ) - 1) := by
    rcases hn with h | h
    · exact div_le_div_of_nonneg_right h2 h
    let _ := Fintype.card_eq_zero_iff.mp h
    simp
  have h := mul_le_mul_of_nonneg_left (sub_le_sub h1 hdiv) (sq_nonneg (q : ℝ))
  change mSubMatForm C q (up x) + pairMass (up (-x)) ≤ _
  have split := pair_split sx
  unfold mSubMatForm pairMass at *
  linarith only [h, split]

/-- Nonnegative tests on all entrywise thinnings of A. -/
def BoxTests (A : V → V → ℝ) (q : ℕ) : Prop :=
  ∀ B : V → V → ℝ, (∀ i j, 0 ≤ B i j ∧ B i j ≤ A i j) →
    ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → 0 ≤ mSubMatForm B q w

/-- For each orthant, fix one cut before choosing the submatrix or test vector. -/
def CutTests (A : V → V → ℝ) (q : ℕ) : Prop :=
  ∀ s : V → Bool, ∀ B : V → V → ℝ, (∀ i j, 0 ≤ B i j ∧ B i j ≤ A i j) →
    ∀ x : V → ℝ, Matches s x → charge (cut s) x ≤ mSubMatForm B q x

/-- Permit even the choice of correction to depend on the signed vector. -/
def RankOneTests (A : V → V → ℝ) (q : ℕ) : Prop :=
  ∀ B : V → V → ℝ, (∀ i j, 0 ≤ B i j ∧ B i j ≤ A i j) →
    ∀ x : V → ℝ, ∃ N : V → V → ℝ, Capped N ∧ charge N x ≤ mSubMatForm B q x

private lemma by_total (tests : BoxTests A q) (box : ∀ i j, 0 ≤ B i j ∧ B i j ≤ A i j)
    {s : V → Bool} (sx : Matches s x) (h : 0 ≤ ∑ i, matVec B x i) :
    charge (cut s) x ≤ mSubMatForm B q x := by
  obtain ⟨C, sub, le⟩ := reduce_signed sx (fun i j => (box i j).1) h q
  have hc := tests C (fun i j => ⟨(sub i j).1, (sub i j).2.trans (box i j).2⟩)
    (fun i => max (x i) 0) (fun _ => le_max_right _ _)
  exact sub_nonneg.mp ((add_nonneg hc (pair_nonneg _ (fun _ => le_max_right _ _))).trans le)

theorem BoxTests.cuts (tests : BoxTests A q) : CutTests A q := by
  intro s B box x sx
  rcases le_total 0 (∑ i, matVec B x i) with h | h
  · exact by_total tests box sx h
  have neg (i : V) : matVec B (-x) i = -matVec B x i := by simp [matVec]
  have total : 0 ≤ ∑ i, matVec B (-x) i := by simpa only [neg, sum_neg_distrib, neg_nonneg]
  have flips : Matches (fun i => !(s i)) (-x) := by
    intro i
    have hi := sx i
    cases hs : s i <;> simpa [hs] using hi
  have eq : cut (fun i => !(s i)) = cut s := by ext i j; simp [cut]
  have h' := by_total tests box flips total
  rw [eq] at h'
  simpa only [charge, mSubMatForm, neg, Pi.neg_apply, neg_mul_neg, neg_sq, sum_neg_distrib] using h'

theorem CutTests.rankOne (tests : CutTests A q) : RankOneTests A q := by
  intro B box x
  let s := fun i => decide (0 ≤ x i)
  refine ⟨cut s, cut_capped s, tests s B box x ?_⟩
  intro i
  simp only [s, decide_eq_true_eq]
  split
  · assumption
  exact le_of_not_ge (by assumption)

theorem RankOneTests.box (tests : RankOneTests A q) : BoxTests A q := by
  intro B sub w pos
  obtain ⟨N, cap, ok⟩ := tests B sub w
  exact le_trans (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (cap.2.2 i j).1 (mul_nonneg (pos i) (pos j))) ok

/-- The three tests agree on every nonnegative matrix, even without a graph. -/
theorem cut_iff_rankOne : CutTests A q ↔ RankOneTests A q :=
  ⟨CutTests.rankOne, fun h => h.box.cuts⟩

theorem box_iff_rankOne : BoxTests A q ↔ RankOneTests A q :=
  ⟨fun h => h.cuts.rankOne, RankOneTests.box⟩

private lemma unscale (hc : MSubFracCopos q (Fintype.card V))
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D q) :
    BoxTests (adjMat D) q := by
  intro B sub w nn
  let W := ∑ i, w i
  rcases (show 0 ≤ W from sum_nonneg fun i _ => nn i).eq_or_lt with eq | pos
  · have zero (i) := (sum_eq_zero_iff_of_nonneg fun j _ => nn j).mp eq.symm i (mem_univ i)
    simp [mSubMatForm, matVec, zero]
  have h := mSubFracCopos_transport hc rfl D hf B sub (fun i => W⁻¹ * w i)
    (fun i => mul_nonneg (inv_pos.mpr pos).le (nn i))
    (by rw [← mul_sum]; exact inv_mul_cancel₀ pos.ne')
  have mv (i : V) : matVec B (fun j => W⁻¹ * w j) i = W⁻¹ * matVec B w i := by
    unfold matVec
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have eq : mSubMatForm B q (fun j => W⁻¹ * w j) = (W⁻¹) ^ 2 * mSubMatForm B q w := by
    unfold mSubMatForm
    simp_rw [mv, mul_pow, ← mul_sum]
    ring
  rw [eq] at h
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (inv_pos.mpr pos))

theorem frac_iff_rankOne {m : ℕ} :
    MSubFracCopos q m ↔
      ∀ D : Fin m → Fin m → Prop, ∀ [DecidableRel D], IsQFree D q → RankOneTests (adjMat D) q := by
  constructor
  · intro hc D _ hf
    exact (unscale (by simpa using hc) hf).cuts.rankOne
  intro h D _ hf B sub w hw
  exact (h D hf).box B sub w hw.1

/-- An immediate unconditional range for all signed tests. -/
theorem cuts_le_twice_add_two {D : V → V → Prop} [DecidableRel D] (hq : 3 ≤ q)
    (hm : 2 ≤ Fintype.card V) (bound : Fintype.card V ≤ 2 * q + 2) (hf : IsQFree D q) :
    CutTests (adjMat D) q :=
  (unscale (mSubFracCopos_le_twice_add_two hq hm bound) hf).cuts

/-- At the first failing order, the critical binary adjacency already
has a strictly positive scalar direction with negative value at q. -/
private theorem binary_failure {m : ℕ} (P : PurePSDCriticalCore q m) :
    let _ := P.decAdj
    mSubMatForm (adjMat P.adj) q P.w < 0 := by
  let _ := P.decAdj
  have hm : 2 ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin]
    have := P.hq
    have := P.hm
    omega
  have hz := P.hzero
  rw [normUsqShiftR_eq_normUsqShiftMat] at hz
  have h := (mSubMatFormR_le_normUsqShiftMat hm _ _ _ _).trans hz.le
  let s := (∑ i, matVec (adjMat P.adj) P.w i ^ 2) -
    (∑ i, matVec (adjMat P.adj) P.w i) ^ 2 / ((Fintype.card (Fin m) : ℝ) - 1)
  change P.q₀ ^ 2 * s + pairMass P.w ≤ 0 at h
  have neg : s < 0 := by
    by_contra! he
    exact (not_lt.mpr h) (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) he)
      (DegreeProduct.pairMass_pos hm P.w P.hw_pos))
  have sq : P.q₀ ^ 2 < (q : ℝ) ^ 2 := by nlinarith [P.hq₀_ge, P.hq₀_lt]
  exact lt_of_lt_of_le (add_lt_add_left (mul_lt_mul_of_neg_right sq neg) _) h

/-- On each initial segment it suffices to test strictly positive weights on
the unthinned adjacency matrices. This also decides all signed rank-one
tests over the full box by `frac_iff_rankOne`. -/
theorem frac_iff_positive_binary {M : ℕ} (hq : 3 ≤ q) :
    (∀ m, 2 ≤ m → m ≤ M → MSubFracCopos q m) ↔
    ∀ m, 2 ≤ m → m ≤ M → ∀ D : Fin m → Fin m → Prop, ∀ [DecidableRel D],
      IsQFree D q → ∀ w : Fin m → ℝ, (∀ i, 0 < w i) → 0 ≤ mSubMatForm (adjMat D) q w := by
  constructor
  · intro h m hm hM D _ hf w hw
    exact ((frac_iff_rankOne.mp (h m hm hM)) D hf).box _ (adjMat_mem_matBox D)
      w (fun i => (hw i).le)
  intro h m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hM
    by_cases small : m ≤ q
    · exact mSubFracCopos_base_le_q hm small
    intro D _ hf B sub w hw
    by_contra! hneg
    obtain ⟨P, _⟩ := exists_purePSDCriticalCore_of_fail hq (by omega : q < m)
      (fun k hk hkm => ih k hkm hk (by omega)) D hf ⟨B, sub, w, hw, hneg⟩
    let _ := P.decAdj
    exact (binary_failure P).not_ge (h m hm hM P.adj P.hfree P.w P.hw_pos)

end
end LeanCH.DirectCapstone.UnitCap

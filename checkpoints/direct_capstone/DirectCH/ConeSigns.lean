import Mathlib.Tactic
import Mathlib.Basic.Real.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Oriented cones and replacement of one generator

Count a cone with the sign of its determinant when a test vector lies
in its interior. For generators on one side of a hyperplane, the count
is the sum of the counts after replacing one generator at a time by a
common vector on the same side. The proof uses a single ratio test.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.ConeSigns
noncomputable section
open Finset
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The test vector is an interior point of a full-dimensional cone. -/
def Active (c : I → ℝ) (W : Matrix I I ℝ) : Prop :=
  W.det ≠ 0 ∧ ∃ v, W *ᵥ v = c ∧ ∀ i, 0 < v i

/-- The signed contribution of one cone. -/
def score (c : I → ℝ) (W : Matrix I I ℝ) : ℝ := by
  classical
  exact if Active c W then Real.sign W.det else 0

/-- A test vector avoids the proper faces of a nonsingular basis. -/
def Regular (c : I → ℝ) (W : Matrix I I ℝ) : Prop :=
  W.det ≠ 0 → ∀ v, W *ᵥ v = c → ∀ i, v i ≠ 0

variable {c u : I → ℝ} {W : Matrix I I ℝ}

lemma active_score (h : Active c W) : score c W = Real.sign W.det := by
  classical
  simp [score, h]

lemma inactive_score (h : ¬ Active c W) : score c W = 0 := by
  classical
  simp [score, h]

lemma det_replace (W : Matrix I I ℝ) (i : I) (z : I → ℝ) :
    (W.updateCol i (W *ᵥ z)).det = z i * W.det := by
  have e : W *ᵥ z = fun k => ∑ j, z j • W k j := by
    funext k
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [e, W.det_updateCol_sum, smul_eq_mul]

/-- Coordinates of an expansion after a column has been replaced. -/
private def lift (z : I → ℝ) (i : I) (y : I → ℝ) : I → ℝ :=
  fun j => (if j = i then 0 else y j) + z j * y i

private lemma replace_mul (W : Matrix I I ℝ) (i : I) (z y : I → ℝ) :
    W.updateCol i (W *ᵥ z) *ᵥ y = W *ᵥ lift z i y := by
  funext k
  simp only [Matrix.mulVec, dotProduct, lift, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  rw [← add_sum_erase _ (fun j => W.updateCol i (W *ᵥ z) k j * y j)
    (mem_univ i), Matrix.updateCol_self, add_comm]
  refine congrArg (fun t => t + (W *ᵥ z) k * y i) ?_
  rw [← add_sum_erase _ (fun j => W k j * (if j = i then 0 else y j)) (mem_univ i)]
  simp only [↓reduceIte, mul_zero, zero_add]
  refine sum_congr rfl fun j hj => ?_
  have ne := (mem_erase.mp hj).1
  rw [Matrix.updateCol_ne ne]
  simp [ne]

private lemma solve (h : W.det ≠ 0) (v : I → ℝ) : ∃ z, W *ᵥ z = v :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (W.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)) v

private lemma inj (h : W.det ≠ 0) : Function.Injective W.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (W.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))

omit [DecidableEq I] in
private lemma positive_coordinate (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (neg : ∀ i, f (fun k => W k i) < 0) (hu : f u < 0)
    {z : I → ℝ} (eq : W *ᵥ z = u) : ∃ i, 0 < z i := by
  by_contra! hn
  have rep : W *ᵥ z = ∑ j, z j • (fun k => W k j) := by
    funext k
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [← eq, rep, map_sum] at hu
  apply hu.not_ge
  exact sum_nonneg fun i _ => by
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (hn i) (neg i).le


lemma sign_pos_mul {x y : ℝ} (hx : 0 < x) : Real.sign (x * y) = Real.sign y := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hx h), Real.sign_of_neg h]
  · rw [mul_zero]
  rw [Real.sign_of_pos (mul_pos hx h), Real.sign_of_pos h]

/-- When the test vector is inside, exactly one replacement remains
active. The coordinate minimizing the positive ratio is the pivot. -/
private lemma active_split (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (neg : ∀ i, f (fun k => W k i) < 0) (hu : f u < 0)
    (clean : ∀ i, Regular c (W.updateCol i u)) (inside : Active c W) :
    score c W = ∑ i, score c (W.updateCol i u) := by
  obtain ⟨det, v, rfl, hv⟩ := inside
  obtain ⟨z, rfl⟩ := solve det u
  obtain ⟨k, hk⟩ := positive_coordinate f neg hu (z := z) rfl
  obtain ⟨i, hi, best⟩ := exists_min_image (univ.filter (fun j => 0 < z j))
    (fun j => v j / z j) ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  have zi := (mem_filter.mp hi).2
  let t := v i / z i
  have ht : 0 < t := div_pos (hv i) zi
  let y := fun j => if j = i then t else v j - z j * t
  have hy : ∀ j, 0 ≤ y j := by
    intro j
    by_cases ji : j = i
    · simpa [y, ji] using ht.le
    simp only [y, ji, ↓reduceIte, sub_nonneg]
    by_cases pos : 0 < z j
    · rw [mul_comm]
      exact (le_div_iff₀ pos).mp (best j (mem_filter.mpr ⟨mem_univ _, pos⟩))
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pos) ht.le) (hv j).le
  have rep : W.updateCol i (W *ᵥ z) *ᵥ y = W *ᵥ v := by
    rw [replace_mul]
    congr 1
    funext j
    by_cases ji : j = i
    · subst j
      simp [lift, y, t, mul_div_cancel₀ _ zi.ne']
    simp [lift, y, ji]
  have di : (W.updateCol i (W *ᵥ z)).det ≠ 0 := by rw [det_replace]; exact mul_ne_zero zi.ne' det
  have new : Active (W *ᵥ v) (W.updateCol i (W *ᵥ z)) :=
    ⟨di, y, rep, fun j => (hy j).lt_of_ne (clean i di y rep j).symm⟩
  rw [sum_eq_single_of_mem i (mem_univ i), active_score ⟨det, v, rfl, hv⟩,
    active_score new, det_replace, sign_pos_mul zi]
  intro j _ ji
  apply inactive_score
  rintro ⟨_, w, hw, pos⟩
  rw [replace_mul] at hw
  have e := inj det hw
  have ej : z j * w j = v j := by simpa [lift] using congrFun e j
  have ei : w i + z i * w j = v i := by simpa [lift, ji.symm] using congrFun e i
  have zj := pos_of_mul_pos_left (show 0 < z j * w j by rw [ej]; exact hv j) (pos j).le
  have le : t ≤ w j := by
    apply (best j (mem_filter.mpr ⟨mem_univ _, zj⟩)).trans
    exact (div_le_iff₀ zj).mpr (by rw [mul_comm, ej])
  have lt : w j < t := (lt_div_iff₀ zi).mpr (by rw [mul_comm, ← ei]; exact lt_add_of_pos_left _ (pos i))
  exact lt.not_ge le


private lemma swap_det {i j : I} (ne : i ≠ j) :
    (W.submatrix id (Equiv.swap i j)).det = -W.det := by
  rw [Matrix.det_permute', Equiv.Perm.sign_swap ne]
  simp

omit [DecidableEq I] in
private lemma permute_mul (σ : Equiv.Perm I) (v : I → ℝ) :
    W.submatrix id σ *ᵥ (v ∘ σ) = W *ᵥ v := by
  funext k
  exact Equiv.sum_comp σ (fun l => W k l * v l)

private lemma swap_score {i j : I} (ne : i ≠ j) :
    score c (W.submatrix id (Equiv.swap i j)) = -score c W := by
  classical
  have active : Active c (W.submatrix id (Equiv.swap i j)) ↔ Active c W := by
    unfold Active
    rw [swap_det ne, neg_ne_zero]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨v, e, pos⟩
      refine ⟨v ∘ Equiv.swap j i, ?_, fun k => pos _⟩
      have h := permute_mul (W := W) (Equiv.swap i j) (v ∘ Equiv.swap j i)
      have en : (v ∘ Equiv.swap j i) ∘ Equiv.swap i j = v := by
        funext l
        simp [Equiv.swap_comm j i]
      rwa [← h, en]
    rintro ⟨v, e, pos⟩
    exact ⟨v ∘ Equiv.swap i j, (permute_mul _ v).trans e, fun k => pos _⟩
  by_cases h : Active c W
  · rw [active_score (active.mpr h), active_score h, swap_det ne, Real.sign_neg]
  rw [inactive_score (mt active.mp h), inactive_score h, neg_zero]

private lemma swap_regular {i j : I} (ne : i ≠ j) (reg : Regular c W) :
    Regular c (W.submatrix id (Equiv.swap i j)) := by
  intro det v e k
  rw [swap_det ne, neg_ne_zero] at det
  have h := permute_mul (W := W) (Equiv.swap i j) (v ∘ Equiv.swap i j)
  have en : (v ∘ Equiv.swap i j) ∘ Equiv.swap i j = v := by funext l; simp
  rw [en, e] at h
  simpa using reg det _ h.symm (Equiv.swap i j k)

omit [Fintype I] in
private lemma swap_back (W : Matrix I I ℝ) (u : I → ℝ) {i j : I} (ne : i ≠ j) :
    (W.updateCol i u).updateCol j (fun k => W k i) =
      (W.updateCol j u).submatrix id (Equiv.swap i j) := by
  ext k l
  by_cases hi : l = i
  · subst l
    simp [ne]
  by_cases hj : l = j
  · subst l
    simp [ne]
  simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Signed replacement formula. No independence assumption on the
original generators is required. -/
theorem split (f : (I → ℝ) →ₗ[ℝ] ℝ)
    (neg : ∀ i, f (fun k => W k i) < 0) (hu : f u < 0)
    (reg : Regular c W) (clean : ∀ i, Regular c (W.updateCol i u)) :
    score c W = ∑ i, score c (W.updateCol i u) := by
  classical
  by_cases h : Active c W
  · exact active_split f neg hu clean h
  by_cases ex : ∃ i, Active c (W.updateCol i u)
  · obtain ⟨i, hi⟩ := ex
    have neg' (j : I) : f (fun k => W.updateCol i u k j) < 0 := by
      by_cases e : j = i
      · subst j
        simpa only [Matrix.updateCol_self] using hu
      simpa only [Matrix.updateCol_ne e] using neg j
    have back : (W.updateCol i u).updateCol i (fun k => W k i) = W := by
      rw [Matrix.updateCol_idem, Matrix.updateCol_eq_self]
    have reg' (j : I) :
        Regular c ((W.updateCol i u).updateCol j (fun k => W k i)) := by
      by_cases e : i = j
      · subst j; rwa [back]
      rw [swap_back W u e]
      exact swap_regular e (clean j)
    have eq := active_split f neg' (neg i) reg' hi
    rw [← add_sum_erase _ _ (mem_univ i), back] at eq
    have flip : (∑ j ∈ univ.erase i,
        score c ((W.updateCol i u).updateCol j (fun k => W k i))) =
        -∑ j ∈ univ.erase i, score c (W.updateCol j u) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j hj => by
        have ij := (mem_erase.mp hj).1.symm
        rw [swap_back W u ij, swap_score ij]
    rw [flip] at eq
    rw [← add_sum_erase _ _ (mem_univ i)]
    linarith only [eq]
  rw [inactive_score h]
  exact (sum_eq_zero fun i _ => inactive_score (fun hi => ex ⟨i, hi⟩)).symm


open Filter Topology

private lemma inverse_after (hd : W.det ≠ 0) (v : I → ℝ) : W⁻¹ *ᵥ (W *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, W.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), Matrix.one_mulVec]

/-- A generic test vector can be taken from any nonempty open set. -/
theorem test_vector {J : Type*} [Finite J] (G : J → Matrix I I ℝ)
    {U : Set (I → ℝ)} (o : IsOpen U) (ne : U.Nonempty) :
    ∃ c ∈ U, ∀ j, Regular c (G j) := by
  let good (ji : J × I) := {x : I → ℝ | (G ji.1).det ≠ 0 → ((G ji.1)⁻¹ *ᵥ x) ji.2 ≠ 0}
  have op (ji : J × I) : IsOpen (good ji) := by
    by_cases h : (G ji.1).det = 0
    · simp [good, h]
    simp only [good, h, ne_eq, not_false_eq_true, true_implies]
    apply isOpen_ne_fun _ continuous_const
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have dn (ji : J × I) : Dense (good ji) := by
    rw [dense_iff_inter_open]
    rintro S hs ⟨x, hx⟩
    by_cases h : x ∈ good ji
    · exact ⟨x, hx, h⟩
    simp only [good, Set.mem_ofPred_eq, not_forall, ne_eq, not_not] at h
    obtain ⟨det, zero⟩ := h
    let z := G ji.1 *ᵥ fun _ => (1 : ℝ)
    have near : ∀ᶠ t : ℝ in 𝓝 0, x + t • z ∈ S := by
      have ct : Continuous (fun t : ℝ => x + t • z) := by fun_prop
      exact ct.continuousAt.eventually (hs.eventually_mem (by simpa using hx))
    obtain ⟨t, ht, mem⟩ := near.exists_gt
    refine ⟨_, mem, fun _ => ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, show (G ji.1)⁻¹ *ᵥ z = fun _ => (1 : ℝ) from
      inverse_after det _]
    simpa [zero] using ht.ne'
  classical
  let _ := Fintype.ofFinite J
  have every (S : Finset (J × I)) : Dense (⋂ ji ∈ S, good ji) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert ji S _ ih =>
      rw [Finset.set_biInter_insert, Set.inter_comm]
      exact ih.inter_of_isOpen_right (dn ji) (op ji)
  have all : Dense (⋂ ji, good ji) := by simpa using every univ
  obtain ⟨c, hc, hcU⟩ := all.exists_mem_open o ne
  refine ⟨c, hcU, fun j det v e i => ?_⟩
  have h : ((G j)⁻¹ *ᵥ c) i ≠ 0 := (Set.mem_iInter.mp hc (j, i)) det
  rwa [← e, inverse_after det] at h


/-- Choose columns from K on S and from the negative identity elsewhere. -/
def mixed (K : Matrix I I ℝ) (S : Finset I) : Matrix I I ℝ :=
  Matrix.of fun i j => if j ∈ S then K i j else (-1 : Matrix I I ℝ) i j

/-- Replacing column i forgets which generator had label i. Thus all
replacement scores cancel in the alternating sum over the choices. -/
lemma cancellation (K : Matrix I I ℝ) (u c : I → ℝ) :
    ∑ S ∈ (univ : Finset I).powerset, (-1 : ℝ) ^ S.card *
      (∑ i, score c ((mixed K S).updateCol i u)) = 0 := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  let P := univ.erase i
  have miss : i ∉ P := notMem_erase i _
  have eq : (univ : Finset I) = insert i P := (insert_erase (mem_univ i)).symm
  have same (S : Finset I) : (mixed K (insert i S)).updateCol i u =
      (mixed K S).updateCol i u := by
    ext k l
    by_cases ne : l = i
    · subst l; simp
    simp [mixed, ne]
  rw [eq, sum_powerset_insert miss, ← sum_add_distrib]
  apply sum_eq_zero
  intro S hS
  rw [same, card_insert_of_notMem (fun h => miss (mem_powerset.mp hS h)), pow_succ]
  ring


/-- Subtract a common vector from every generator. -/
def centered (M : Matrix I I ℝ) (u : I → ℝ) : Matrix I I ℝ :=
  Matrix.of (fun k j => M k j - u k)

lemma centered_det (M : Matrix I I ℝ) (u : I → ℝ) (i : I) :
    ((centered M u).updateCol i u).det = (M.updateCol i u).det := by
  let B (S : Finset I) := Matrix.of (fun k j => if j ∈ S then M k j - u k else M k j)
  let C (S : Finset I) := (B S).updateCol i u
  have same (S : Finset I) : (C S).det = (M.updateCol i u).det := by
    induction S using Finset.induction_on with
    | empty =>
      have eq : B ∅ = M := by ext; simp [B]
      simp only [C, eq]
    | @insert j S hj ih =>
      by_cases e : j = i
      · subst j
        have eq : C (insert i S) = C S := by
          ext k l
          by_cases h : l = i
          · subst l; simp [C]
          simp [C, B, h]
        rwa [eq]
      have eq : C (insert j S) =
          (C S).updateCol j (fun k => C S k j + (-1 : ℝ) • C S k i) := by
        ext k l
        by_cases h : l = j
        · subst l
          simp [C, B, hj, e, sub_eq_add_neg]
        by_cases h' : l = i
        · subst l; simp [C, h]
        simp [C, B, h, h']
      rwa [eq, Matrix.det_updateCol_add_smul_self _ e]
  have all : B univ = centered M u := by ext; simp [B, centered]
  simpa only [C, all] using same univ

private def shift (i : I) (v : I → ℝ) : I → ℝ :=
  fun j => if j = i then v i - ∑ k ∈ univ.erase i, v k else v j

private lemma centered_mul (M : Matrix I I ℝ) (u : I → ℝ) (i : I) (v : I → ℝ) :
    (centered M u).updateCol i u *ᵥ v = M.updateCol i u *ᵥ shift i v := by
  funext k
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ (fun j => M.updateCol i u k j * shift i v j) (mem_univ i),
    Matrix.updateCol_self, Matrix.updateCol_self]
  have lhs : ∑ j ∈ univ.erase i, (centered M u).updateCol i u k j * v j =
      (∑ j ∈ univ.erase i, M k j * v j) - u k * ∑ j ∈ univ.erase i, v j := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_ne (mem_erase.mp hj).1]
    exact sub_mul _ _ _
  have rhs : ∑ j ∈ univ.erase i, M.updateCol i u k j * shift i v j =
      ∑ j ∈ univ.erase i, M k j * v j :=
    sum_congr rfl fun j hj => by simp [shift, (mem_erase.mp hj).1]
  rw [lhs, rhs]
  simp only [shift, ↓reduceIte]
  ring

/-- When M and the apex contain the test vector with positive
coordinates in the original basis, subtracting the apex from the other
columns leaves all replacement scores unchanged. -/
lemma centered_score {M : Matrix I I ℝ} (det : M.det ≠ 0) {r d : I → ℝ}
    (hr : ∀ i, 0 < r i) (hd : ∀ i, 0 < d i) (i : I) :
    score (M *ᵥ d) ((centered M (M *ᵥ r)).updateCol i (M *ᵥ r)) =
      score (M *ᵥ d) (M.updateCol i (M *ᵥ r)) := by
  have good : Active (M *ᵥ d) ((centered M (M *ᵥ r)).updateCol i (M *ᵥ r)) ↔
      Active (M *ᵥ d) (M.updateCol i (M *ᵥ r)) := by
    unfold Active
    rw [centered_det]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨v, eq, pos⟩
      rw [centered_mul] at eq
      refine ⟨shift i v, eq, fun j => ?_⟩
      by_cases ji : j = i
      · subst j
        rw [replace_mul] at eq
        have e : r i * shift i v i = d i := by simpa [lift] using congrFun (inj det eq) i
        exact pos_of_mul_pos_right (e.symm ▸ hd i) (hr i).le
      simpa [shift, ji] using pos j
    rintro ⟨v, eq, pos⟩
    let y := fun j => if j = i then v i + ∑ k ∈ univ.erase i, v k else v j
    have sum : ∑ k ∈ univ.erase i, y k = ∑ k ∈ univ.erase i, v k :=
      sum_congr rfl fun k hk => by simp [y, (mem_erase.mp hk).1]
    have back : shift i y = v := by
      funext j
      by_cases ji : j = i
      · subst j; rw [shift, sum]; simp [y]
      simp [y, shift, ji]
    refine ⟨y, by rwa [centered_mul, back], fun j => ?_⟩
    by_cases ji : j = i
    · subst j
      simpa [y] using add_pos_of_pos_of_nonneg (pos i)
        (sum_nonneg (s := univ.erase i) fun k _ => (pos k).le)
    simpa [y, ji] using pos j
  by_cases h : Active (M *ᵥ d) (M.updateCol i (M *ᵥ r))
  · rw [active_score (good.mpr h), active_score h, centered_det]
  rw [inactive_score (mt good.mp h), inactive_score h]


private lemma score_empty (neg : ∀ i, c i < 0) :
    score c (-1 : Matrix I I ℝ) = (-1 : ℝ) ^ Fintype.card I := by
  have on : Active c (-1 : Matrix I I ℝ) := by
    refine ⟨by rw [Matrix.det_neg, Matrix.det_one]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero, -c, ?_, ?_⟩
    · rw [Matrix.neg_mulVec_neg, Matrix.one_mulVec]
    intro i
    exact neg_pos.mpr (neg i)
  rw [active_score on, Matrix.det_neg, Matrix.det_one, mul_one]
  rcases Nat.even_or_odd (Fintype.card I) with even | odd
  · rw [even.neg_one_pow, Real.sign_one]
  rw [odd.neg_one_pow, Real.sign_neg, Real.sign_one]

/-- A common strictly negative test vector in the original basis can
be chosen to avoid every potential degeneracy. -/
private lemma test_matrix {J : Type*} [Finite J] (G : J → Matrix I I ℝ)
    {M : Matrix I I ℝ} (det : M.det ≠ 0) {r : I → ℝ} (hr : ∀ i, 0 < r i)
    (hn : ∀ i, (M *ᵥ r) i < 0) :
    ∃ d : I → ℝ, (∀ i, 0 < d i) ∧ (∀ i, (M *ᵥ d) i < 0) ∧ ∀ j, Regular (M *ᵥ d) (G j) := by
  let U := ⋂ i : I, {c : I → ℝ | 0 < (M⁻¹ *ᵥ c) i ∧ c i < 0}
  have op : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    exact (isOpen_lt continuous_const (show Continuous (fun c => (M⁻¹ *ᵥ c) i) by
      simp only [Matrix.mulVec, dotProduct]
      fun_prop)).inter (isOpen_lt (continuous_apply i) continuous_const)
  have ne : U.Nonempty := by
    refine ⟨M *ᵥ r, Set.mem_iInter.mpr fun i => ⟨?_, hn i⟩⟩
    rw [inverse_after det]
    exact hr i
  obtain ⟨x, hx, gen⟩ := test_vector G op ne
  obtain ⟨d, rfl⟩ := solve det x
  exact ⟨d, fun i => by simpa only [inverse_after det] using (Set.mem_iInter.mp hx i).1,
    fun i => (Set.mem_iInter.mp hx i).2, gen⟩

/-- A determinant sign criterion. The original matrix M has a positive
input r with negative output u. Center its columns at u. Suppose every
proper mixture of centered and negative coordinate columns, together
with u, lies in a strict half-space. If no nontrivial proper mixture
represents a strictly negative vector with positive coefficients, the
determinant of M is negative. -/
theorem negative_det [Nonempty I] (M : Matrix I I ℝ) (det : M.det ≠ 0)
    (r : I → ℝ) (hr : ∀ i, 0 < r i) (hn : ∀ i, (M *ᵥ r) i < 0)
    (init : ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, (∀ i, f (fun k => M k i) < 0) ∧ f (M *ᵥ r) < 0)
    (sep : ∀ S : Finset I, S ≠ univ → ∃ f : (I → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, f (fun k => mixed (centered M (M *ᵥ r)) S k i) < 0) ∧ f (M *ᵥ r) < 0)
    (exclude : ∀ S : Finset I, S ≠ univ → S ≠ ∅ → ∀ c : I → ℝ, (∀ i, c i < 0) →
      ¬ Active c (mixed (centered M (M *ᵥ r)) S)) : M.det < 0 := by
  classical
  let u := M *ᵥ r
  let K := centered M u
  let R := fun S : Finset I => if S = univ then M else mixed K S
  let G : Finset I × Option I → Matrix I I ℝ := fun p =>
    match p.2 with
    | none => R p.1
    | some i => (R p.1).updateCol i u
  obtain ⟨d, hd, neg, reg⟩ := test_matrix G det hr hn
  let c := M *ᵥ d
  have all : R univ = M := by simp [R]
  have part (S : Finset I) : score c (R S) = ∑ i, score c ((mixed K S).updateCol i u) := by
    obtain ⟨f, left, right⟩ : ∃ f : (I → ℝ) →ₗ[ℝ] ℝ,
        (∀ i, f (fun k => R S k i) < 0) ∧ f u < 0 := by
      by_cases h : S = univ
      · rw [h, all]; exact init
      simpa only [R, h, ↓reduceIte] using sep S h
    rw [split f left right (reg (S, none)) (fun i => reg (S, some i))]
    apply sum_congr rfl
    intro i _
    by_cases h : S = univ
    · have full : mixed K univ = K := by ext; simp [mixed]
      rw [h, all, full]
      exact (centered_score det hr hd i).symm
    simp only [R, h, ↓reduceIte, c]
  have vanish : ∑ S ∈ (univ : Finset I).powerset, (-1 : ℝ) ^ S.card * score c (R S) = 0 := by
    simp_rw [part]
    exact cancellation K u c
  have mem : (univ : Finset I) ∈ univ.powerset := mem_powerset.mpr Subset.rfl
  rw [← add_sum_erase _ _ mem, all, active_score ⟨det, d, rfl, hd⟩, card_univ] at vanish
  have emp : (∅ : Finset I) ∈ univ.powerset.erase univ :=
    mem_erase.mpr ⟨univ_nonempty.ne_empty.symm, mem_powerset.mpr (empty_subset _)⟩
  have er : R ∅ = -1 := by
    rw [show R ∅ = mixed K ∅ from by simp [R, univ_nonempty.ne_empty.symm]]
    ext
    simp [mixed]
  rw [sum_eq_single_of_mem ∅ emp, er, score_empty neg, card_empty, pow_zero, one_mul] at vanish
  · by_contra! nonneg
    rw [Real.sign_of_pos (lt_of_le_of_ne nonneg det.symm)] at vanish
    exact (pow_ne_zero (Fintype.card I) (by norm_num : (-1 : ℝ) ≠ 0)) (by linarith only [vanish])
  intro S hS hne
  have ne := (mem_erase.mp hS).1
  rw [show R S = mixed K S by simp [R, ne], inactive_score (exclude S ne hne c neg), mul_zero]

end

end LeanCH.DirectCapstone.ConeSigns

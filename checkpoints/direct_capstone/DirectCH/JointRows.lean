import checkpoints.direct_capstone.DirectCH.RowSwitch

/-! # Simultaneous rows and a common distribution on every principal submatrix -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] {A B : Matrix V V ℝ}

def Same (A B : Matrix V V ℝ) : Prop :=
  ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
    ∃ i, 0 < x i ∧ (A *ᵥ x) i ≤ 0 ∧ (B *ᵥ x) i ≤ 0

def Common (A B : Matrix V V ℝ) : Prop :=
  ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    (∀ i, (A *ᵥ x) i ≤ 0) ∧ ∀ i, (B *ᵥ x) i ≤ 0

/-- On a smallest set with positive weighted column sums the rows
can be made simultaneously positive. Otherwise a probability on those
rows can be subtracted until one coefficient vanishes. -/
private lemma column (M : V → V → ℝ) [Nonempty V]
    (small : ∀ x : V → ℝ, (∀ i, 0 ≤ x i) → (∃ i, 0 < x i) →
      ∃ i, 0 < x i ∧ (∑ j, M i j * x j) ≤ 0) :
    ∃ j, (∑ i, M i j) ≤ 0 := by
  classical
  by_contra! bad
  let Good (S : Finset V) := S.Nonempty ∧ ∃ p : V → ℝ,
    (∀ i ∈ S, 0 < p i) ∧ ∀ j ∈ S, 0 < ∑ i ∈ S, p i * M i j
  have any : ∃ k, ∃ S : Finset V, Good S ∧ S.card = k :=
    ⟨_, univ, ⟨univ_nonempty, fun _ => 1, fun _ _ => one_pos, fun j _ => by simpa using bad j⟩, rfl⟩
  obtain ⟨S, ⟨ne, p, pp, high⟩, size⟩ := Nat.find_spec any
  let _ : Nonempty S := ne.to_subtype
  have test (x : S → ℝ) (nn : ∀ i, 0 ≤ x i) :
      ∃ i : S, 0 ≤ ∑ j : S, (-(p i * M i j)) * x j := by
    by_cases hz : ∃ j, 0 < x j
    · let u (i) := if h : i ∈ S then x ⟨i,h⟩ else 0
      obtain ⟨j, hj⟩ := hz
      have eq (i : S) : u i = x i := by simp [u, i.property]
      obtain ⟨i, hi, low⟩ := small u (fun i => by unfold u; split; exact nn _; exact le_rfl)
        ⟨j, by rw [eq]; exact hj⟩
      have si : i ∈ S := by by_contra no; simp [u, no] at hi
      have part : (∑ k, M i k * u k) = ∑ k : S, M i k * x k := by
        rw [← sum_subset (subset_univ S) (f := fun k => M i k * u k)
          (fun k _ no => by simp [u, no]), ← sum_coe_sort]
        simp only [eq]
      rw [part] at low
      refine ⟨⟨i, si⟩, ?_⟩
      simp only [neg_mul, mul_assoc, sum_neg_distrib, ← mul_sum]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (pp i si).le low)
    push Not at hz
    have zero (i) := le_antisymm (hz i) (nn i)
    exact ⟨Classical.arbitrary _, by simp [zero]⟩
  obtain ⟨q, nq, unit, cap⟩ := (Endpoint.minimax (fun i j : S => -(p i * M i j))).mp test
  obtain ⟨a, _, best⟩ := exists_max_image univ q univ_nonempty
  obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero (unit.trans_ne one_ne_zero)
  have ap := ((nq b).lt_of_ne hb.symm).trans_le (best b (mem_univ _))
  let T := S.filter fun i => ∃ hi : i ∈ S, q ⟨i, hi⟩ < q a
  let w (i) := if h : i ∈ S then (q a - q ⟨i, h⟩) * p i else 0
  have wt (i : S) : w i = (q a - q i) * p i := by simp [w, i.property]
  have sub : T ⊆ S := filter_subset _ _
  have gain (j) (hj : j ∈ S) : 0 < ∑ i ∈ T, w i * M i j := by
    have off (i) (hi : i ∈ S) (miss : i ∉ T) : w i * M i j = 0 := by
      have h : q ⟨i,hi⟩ = q a := (best _ (mem_univ _)).eq_or_lt.resolve_right
        (fun lt => miss (mem_filter.mpr ⟨hi, hi, lt⟩))
      simp [w, hi, h]
    rw [sum_subset sub off, ← sum_coe_sort]
    have c := cap ⟨j, hj⟩
    have h := mul_pos ap (high j hj)
    rw [← sum_coe_sort] at h
    simp only [mul_neg, sum_neg_distrib, neg_nonneg] at c
    simp only [wt, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
    exact sub_pos.mpr (lt_of_le_of_lt c h)
  have tn : T.Nonempty := by
    by_contra! empty
    have h := gain a a.property
    simp [empty] at h
  have good : Good T := by
    refine ⟨tn, w, ?_, fun j hj => gain j (sub hj)⟩
    intro i hi
    obtain ⟨si, hi', lt⟩ := mem_filter.mp hi
    unfold w
    rw [dite_eq_left si]
    exact mul_pos (sub_pos.mpr lt) (pp i si)
  have lt : T ⊂ S := ⟨sub, fun inc => by
    obtain ⟨_, _, h⟩ := mem_filter.mp (inc a.property)
    exact h.false⟩
  exact (card_lt_card lt).not_ge (size.trans_le (Nat.find_min' any ⟨T, good, rfl⟩))

theorem Same.common [Nonempty V] (h : Same A B) : Common A B := by
  let M (i : V) (j : V × Bool) := -(if j.2 then A j.1 i else B j.1 i)
  have test (p : V × Bool → ℝ) (nn : ∀ j, 0 ≤ p j) : ∃ i, 0 ≤ ∑ j, M i j * p j := by
    let W (i j : V) := p (i,true) * A i j + p (i,false) * B i j
    have small (x : V → ℝ) (nx : ∀ i, 0 ≤ x i) (ne : ∃ i, 0 < x i) :
        ∃ i, 0 < x i ∧ (∑ j, W i j * x j) ≤ 0 := by
      obtain ⟨i, hi, a, b⟩ := h x nx ne
      refine ⟨i, hi, ?_⟩
      simp only [W, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (nn _) a)
        (mul_nonpos_of_nonneg_of_nonpos (nn _) b)
    obtain ⟨i, hi⟩ := column W small
    refine ⟨i, ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [M, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, neg_mul,
      sum_neg_distrib, neg_nonneg]
    simpa only [W, add_comm, mul_comm] using hi
  obtain ⟨p, np, one, good⟩ := (Endpoint.minimax M).mp test
  refine ⟨p, np, one, fun i => ?_, fun i => ?_⟩
  · simpa [M, Matrix.mulVec, dotProduct, mul_comm] using good (i,true)
  simpa [M, Matrix.mulVec, dotProduct, mul_comm] using good (i,false)

private lemma extend_mul (M : Matrix V V ℝ) (S : Finset V) (x : S → ℝ)
    [DecidableEq V] (i : S) :
    (M *ᵥ (fun j => if h : j ∈ S then x ⟨j,h⟩ else 0)) i =
      (M.submatrix Subtype.val Subtype.val *ᵥ x) i := by
  let y (j) := if h : j ∈ S then x ⟨j,h⟩ else 0
  change (∑ j, M i j * y j) = ∑ j : S, M i j * x j
  rw [← sum_subset (subset_univ S) (f := fun j => M i j * y j)
    (fun j _ no => by simp [y, no]), ← sum_coe_sort]
  simp [y]

theorem Same.restrict (h : Same A B) (S : Finset V) :
    Same (A.submatrix (fun i : S => i.val) Subtype.val)
      (B.submatrix (fun i : S => i.val) Subtype.val) := by
  classical
  intro x nn ne
  let y (j) := if e : j ∈ S then x ⟨j,e⟩ else 0
  obtain ⟨i, hi⟩ := ne
  obtain ⟨j, hj, a, b⟩ := h y (fun j => by unfold y; split; exact nn _; exact le_rfl)
    ⟨i, by simpa [y] using hi⟩
  have js : j ∈ S := by by_contra no; simp [y, no] at hj
  refine ⟨⟨j, js⟩, by simpa [y, js] using hj, ?_, ?_⟩
  · rw [← extend_mul]
    exact a
  rw [← extend_mul]
  exact b

/-- One probability on every nonempty principal restriction is
equivalent to one positive coordinate passing both tests, at every
nonnegative nonzero price. No graph properties are required. -/
theorem same_iff_common :
    Same A B ↔ ∀ S : Finset V, S.Nonempty →
      Common (A.submatrix (fun i : S => i.val) Subtype.val)
        (B.submatrix (fun i : S => i.val) Subtype.val) := by
  classical
  constructor
  · intro h S ne
    let _ : Nonempty S := ne.to_subtype
    exact (h.restrict S).common
  intro cert
  by_contra no
  unfold Same at no
  push Not at no
  let supp (x : V → ℝ) := univ.filter fun i => 0 < x i
  let bad (x : V → ℝ) := (∀ i, 0 ≤ x i) ∧ (∃ i, 0 < x i) ∧
    ∀ i, 0 < x i → (A *ᵥ x) i ≤ 0 → 0 < (B *ᵥ x) i
  have ex : ∃ k, ∃ x, bad x ∧ (supp x).card = k := by
    obtain ⟨x, h⟩ := no
    exact ⟨_, x, h, rfl⟩
  obtain ⟨x, ⟨nn, ⟨i, hi⟩, fail⟩, size⟩ := Nat.find_spec ex
  let S := supp x
  have ne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have xp (a : S) : 0 < x a := (mem_filter.mp a.property).2
  obtain ⟨y, ny, one, a, b⟩ := cert S ne
  obtain ⟨j, _, nz⟩ := exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  obtain ⟨k, _, top⟩ := exists_max_image univ (fun l : S => y l / x l) ⟨j, mem_univ j⟩
  let c := y k / x k
  have cp : 0 < c := (div_pos ((ny j).lt_of_ne nz.symm) (xp j)).trans_le (top j (mem_univ j))
  let u (l) := if h : l ∈ S then y ⟨l,h⟩ else 0
  let z := c • x - u
  have onS (l : S) : u l = y l := by simp [u]
  have zn (l) : 0 ≤ z l := by
    change 0 ≤ c * x l - u l
    by_cases h : l ∈ S
    · rw [show u l = y ⟨l,h⟩ from onS ⟨l,h⟩]
      exact sub_nonneg.mpr ((div_le_iff₀ (xp ⟨l,h⟩)).mp (top ⟨l,h⟩ (mem_univ _)))
    simp only [u, dite_eq_right h, sub_zero]
    exact mul_nonneg cp.le (nn l)
  have keep (l) (h : 0 < z l) : l ∈ S := by
    by_contra no
    have zero : x l = 0 := (le_of_not_gt fun g => no (mem_filter.mpr ⟨mem_univ _, g⟩)).antisymm (nn l)
    simp [z, zero, u, no] at h
  have improve (l : S) : (A *ᵥ z) l.val ≤ 0 → 0 < (B *ᵥ z) l.val := by
    have av : (A *ᵥ u) l.val ≤ 0 := (extend_mul A S y l).trans_le (a l)
    have bv : (B *ᵥ u) l.val ≤ 0 := (extend_mul B S y l).trans_le (b l)
    simp only [z, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    intro g
    have al : (A *ᵥ x) l.val ≤ 0 := nonpos_of_mul_nonpos_right
      (le_trans (sub_nonpos.mp g) av) cp
    exact sub_pos.mpr (bv.trans_lt (mul_pos cp (fail l (xp l) al)))
  have some : ∃ l, 0 < z l := by
    by_contra! miss
    have eq : z = 0 := funext fun l => (miss l).antisymm (zn l)
    have h := improve k
    simp [eq] at h
  have bz : bad z := ⟨zn, some, fun l hl => improve ⟨l, keep l hl⟩⟩
  have sub : supp z ⊂ S := by
    refine ⟨fun l h => keep l (mem_filter.mp h).2, fun all => ?_⟩
    have p : 0 < z k := (mem_filter.mp (all k.property)).2
    change 0 < c * x k - u k at p
    rw [onS, show c * x k = y k from div_mul_cancel₀ _ (xp k).ne', sub_self] at p
    exact p.false
  exact (card_lt_card sub).not_ge (size.trans_le (Nat.find_min' ex ⟨z, bz, rfl⟩))

end
end LeanCH.DirectCapstone.RowChoice

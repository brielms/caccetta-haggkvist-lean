import checkpoints.direct_capstone.DirectCH.LoadRigidity

/-! # The inverse at a first strict shifted failure

The shifted slack matrix is H = I + qA − J. Minimality implies that
every signed vector with nonnegative H-image is nonnegative. Thus H
has a nonnegative inverse. The adjugate of I + qA reduces to the
identity modulo q, ruling out zero entries away from the diagonal.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D] {q m : ℕ}

/-- A strict violation of the shifted vertex inequality. -/
def ShiftFailure (q m : ℕ) : Prop :=
  0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D), IsQFree D q ∧
    ∃ w : Fin m → ℝ, (∀ i, 0 < w i) ∧
      ∀ i, (∑ j, w j) < w i + (q : ℝ) * ∑ j ∈ outN D i, w j

/-- Minimize the cutoff and then the order, using the shifted test
at the active cutoff and the full previous-cutoff theory below it. -/
structure ShiftFirst (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop where
  hq : 3 ≤ q
  free : IsQFree D q
  prior : Prior q (Fintype.card V)
  least : ∀ n < Fintype.card V, ¬ ShiftFailure q n
  strict : ∃ w : V → ℝ, (∀ i, 0 < w i) ∧
    ∀ i, (∑ j, w j) < w i + (q : ℝ) * ∑ j ∈ outN D i, w j

theorem shiftFailure [Nonempty V] (hf : IsQFree D q) (w : V → ℝ) (pos : ∀ i, 0 < w i)
    (bad : ∀ i, (∑ j, w j) < w i + (q : ℝ) * ∑ j ∈ outN D i, w j) :
    ShiftFailure q (Fintype.card V) := by
  let e := Fintype.equivFin V
  let E := fun i j => D (e.symm i) (e.symm j)
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D (e.symm i) (e.symm j)))
  refine ⟨Fintype.card_pos, E, inferInstance, isQFree_transport e hf, fun j => w (e.symm j),
    fun j => pos _, fun i => ?_⟩
  rw [e.symm.sum_comp w, outN, sum_filter,
    e.symm.sum_comp (fun j => if D (e.symm i) j then w j else 0)]
  simpa only [outN, sum_filter] using bad (e.symm i)

theorem Failure.shift (h : Failure q m) : ShiftFailure q m := by
  obtain ⟨_, hm, E, dec, free, w, pos, fits⟩ := h
  refine ⟨hm, E, dec, free, w, pos, fun i => ?_⟩
  linarith only [fits.1, pos i, mul_le_mul_of_nonneg_left (fits.2 i)
    (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]

/-- A literal counterexample supplies a first shifted failure. The
chosen graph can be completed at the same order. -/
theorem shiftFirst_of_not_CH (h : ¬ CH.CaccettaHaggkvistConjecture) :
    ∃ q m, 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D),
      ShiftFirst D q ∧ ShortReturnComplete D q := by
  classical
  obtain ⟨q, m, hq, hm, D, dec, a, b, T⟩ := tight_of_not_CH h
  let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  have bad : ∃ n, ShiftFailure q n :=
    ⟨m, Failure.shift ⟨T.right.hq, by omega, D, dec, T.right.free, a, T.right.pos, T.right.fits⟩⟩
  let n := Nat.find bad
  have mn (l : ℕ) (hl : l < n) : ¬ ShiftFailure q l := Nat.find_min bad hl
  obtain ⟨hn, E, _, free, w, pos, rows⟩ := (show ShiftFailure q n from Nat.find_spec bad)
  obtain ⟨G, sub, fg, sat⟩ := exists_shortReturnComplete E free
  have prev : Prior q n := by
    intro k l order fail
    rcases order with lt | ⟨rfl, lt⟩
    · exact T.right.prior k l (.inl lt) fail
    exact mn l lt fail.shift
  refine ⟨q, n, hn, G, inferInstance, ⟨hq, fg, by simpa using prev, by simpa using mn,
    w, pos, fun i => (rows i).trans_le ?_⟩, sat⟩
  have inc : outN E i ⊆ outN G i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => (pos j).le)) (Nat.cast_nonneg _)) _

namespace ShiftFirst
variable (F : ShiftFirst D q)
include F

theorem has_exit (i : V) : ∃ j, D i j := by
  obtain ⟨w, pos, bad⟩ := F.strict
  by_contra! none
  have empty : outN D i = ∅ := by ext j; simp [mem_outN, none j]
  have b := bad i
  rw [empty, sum_empty, mul_zero, add_zero] at b
  exact b.not_ge (single_le_sum (s := univ) (f := w) (fun j _ => (pos j).le) (mem_univ i))

/-- Every nonzero nonnegative weighting on a proper support has a
nonpositive slack at some vertex of its support. -/
theorem boundary (w : V → ℝ) (nn : ∀ i, 0 ≤ w i)
    (some : ∃ i, 0 < w i) (miss : ∃ i, w i = 0) :
    ∃ i, 0 < w i ∧ w i + (q : ℝ) * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  classical
  let S := univ.filter fun i => 0 < w i
  obtain ⟨x, hx⟩ := some
  obtain ⟨y, hy⟩ := miss
  let _ : Nonempty S := ⟨⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩⟩
  have small : Fintype.card S < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    apply card_lt_card
    refine ⟨subset_univ _, fun h => ?_⟩
    exact (mem_filter.mp (h (mem_univ y))).2.ne' hy
  have keep (f : V → ℝ) (zero : ∀ i, w i = 0 → f i = 0) :
      ∑ i ∈ S, f i = ∑ i, f i := by
    apply sum_subset (subset_univ _)
    exact fun i hi no => zero i (le_antisymm
      (le_of_not_gt fun h => no (mem_filter.mpr ⟨hi, h⟩)) (nn i))
  by_contra! bad
  let E := fun i j : S => D i j
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (D i j))
  apply F.least _ small
  apply shiftFailure (D := E) (isQFree_subtype F.free (fun i => i ∈ S)) (fun i => w i)
    (fun i => (mem_filter.mp i.property).2)
  intro i
  rw [sum_coe_sort S w, keep _ (fun _ h => h), outN, sum_filter,
    sum_coe_sort S (fun j => if D i j then w j else 0), keep _ (fun j h => by simp [h])]
  simpa only [outN, sum_filter] using bad i (mem_filter.mp i.property).2

end ShiftFirst

variable [DecidableEq V]

/-- The binary slack matrix H. -/
def shiftMat (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Matrix V V ℝ :=
  1 + (q : ℝ) • Matrix.of (adjMat D) - Matrix.of (fun _ _ => 1)

/-- Inverse of the slack matrix. -/
def shiftInverse (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Matrix V V ℝ :=
  (shiftMat D q)⁻¹

omit [Fintype V] in
lemma shiftMat_apply (D : V → V → Prop) [DecidableRel D] (q : ℕ) (i j : V) :
    shiftMat D q i j = (if i = j then (1 : ℝ) else 0) +
      (q : ℝ) * adjMat D i j - 1 := by
  simp [shiftMat, Matrix.one_apply]

lemma shiftMat_load (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) (i : V) :
    (shiftMat D q *ᵥ w) i = w i + (q : ℝ) * (∑ j ∈ outN D i, w j) - ∑ j, w j := by
  rw [shiftMat, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  change w i + (q : ℝ) * matVec (adjMat D) w i - ∑ j, 1 * w j = _
  simp only [matVec_adjMat_eq_outN, one_mul]

omit [Fintype V] in
lemma shiftMat_reverse (D : V → V → Prop) [DecidableRel D] (q : ℕ) :
    shiftMat (revAdj D) q = (shiftMat D q)ᵀ := by
  ext i j
  by_cases e : D j i <;> simp [shiftMat_apply, adjMat, revAdj, eq_comm, e]


lemma shiftInverse_reverse (D : V → V → Prop) [DecidableRel D] (q : ℕ) :
    shiftInverse (revAdj D) q = (shiftInverse D q)ᵀ := by
  rw [shiftInverse, shiftInverse, shiftMat_reverse, Matrix.transpose_nonsing_inv]

namespace ShiftFirst
variable [Nonempty V] (F : ShiftFirst D q)
include F

/-- A signed vector with nonnegative slack is itself nonnegative.
Move along a strictly feasible vector to the first boundary point. -/
theorem signed_nonneg (z : V → ℝ) (hz : ∀ i, 0 ≤ (shiftMat D q *ᵥ z) i) :
    ∀ i, 0 ≤ z i := by
  obtain ⟨w, pos, strict⟩ := F.strict
  intro i
  by_contra! bad
  obtain ⟨j, _, best⟩ := exists_max_image univ (fun k => -(z k) / w k) univ_nonempty
  let t := -(z j) / w j
  have ht : 0 < t := (div_pos (neg_pos.mpr bad) (pos i)).trans_le (best i (mem_univ _))
  let v := z + t • w
  have nn (k : V) : 0 ≤ v k := by
    change 0 ≤ z k + t * w k
    exact neg_le_iff_add_nonneg'.mp ((div_le_iff₀ (pos k)).mp (best k (mem_univ k)))
  have zero : v j = 0 := by
    change z j + t * w j = 0
    rw [show t * w j = -(z j) from div_mul_cancel₀ _ (pos j).ne', add_neg_cancel]
  have high (k : V) : 0 < (shiftMat D q *ᵥ v) k := by
    rw [show v = z + t • w from rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (hz k) (mul_pos ht (by
      rw [shiftMat_load]; exact sub_pos.mpr (strict k)))
  have ne : ∃ k, 0 < v k := by
    by_contra! none
    have eq : v = 0 := funext fun k => le_antisymm (none k) (nn k)
    have h := high j
    rw [eq, Matrix.mulVec_zero, Pi.zero_apply] at h
    exact lt_irrefl _ h
  obtain ⟨k, _, le⟩ := F.boundary v nn ne ⟨j, zero⟩
  have gt := high k
  rw [shiftMat_load] at gt
  exact le.not_gt (sub_pos.mp gt)

/-- The shifted slack matrix is invertible at a first failure. -/
theorem invertible : IsUnit (shiftMat D q) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y e
  have p := F.signed_nonneg (x - y) (fun i => by simp [Matrix.mulVec_sub, e])
  have n := F.signed_nonneg (y - x) (fun i => by simp [Matrix.mulVec_sub, e])
  exact funext fun i => le_antisymm (sub_nonneg.mp (n i)) (sub_nonneg.mp (p i))

theorem mul_inverse : shiftMat D q * shiftInverse D q = 1 :=
  Matrix.mul_nonsing_inv _ ((shiftMat D q).isUnit_iff_isUnit_det.mp F.invertible)

theorem inverse_mul : shiftInverse D q * shiftMat D q = 1 :=
  Matrix.nonsing_inv_mul _ ((shiftMat D q).isUnit_iff_isUnit_det.mp F.invertible)

/-- A column of P has exactly one unit of slack at its own row. -/
theorem column (i j : V) :
    shiftInverse D q i j + (q : ℝ) * (∑ k ∈ outN D i, shiftInverse D q k j) -
      ∑ k, shiftInverse D q k j = if i = j then 1 else 0 := by
  rw [← shiftMat_load D q (fun k => shiftInverse D q k j) i]
  change (shiftMat D q * shiftInverse D q) i j = _
  rw [F.mul_inverse, Matrix.one_apply]

theorem inverse_nonneg (i j : V) : 0 ≤ shiftInverse D q i j := by
  apply F.signed_nonneg (fun k => shiftInverse D q k j) _ i
  intro k
  rw [shiftMat_load, F.column]
  split <;> norm_num

theorem column_pos (j : V) : 0 < ∑ k, shiftInverse D q k j := by
  have nn (i : V) (_ : i ∈ univ) := F.inverse_nonneg i j
  by_contra! bad
  have zero (i : V) := (sum_eq_zero_iff_of_nonneg nn).mp
    (le_antisymm bad (sum_nonneg nn)) i (mem_univ i)
  have := F.column j j
  simp [zero] at this

/-- The transpose is also a first strict shifted failure. Its prices
can be chosen to be the column sums of P. -/
theorem reverse : ShiftFirst (revAdj D) q := by
  refine ⟨F.hq, isQFree_revAdj F.free, F.prior, F.least,
    (shiftInverse D q)ᵀ *ᵥ (fun _ => 1), ?_, ?_⟩
  · intro i
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one] using F.column_pos i
  intro i
  apply sub_pos.mp
  rw [← shiftMat_load, shiftMat_reverse, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, F.inverse_mul, Matrix.transpose_one, Matrix.one_mulVec]
  exact zero_lt_one

theorem row (i j : V) :
    shiftInverse D q i j + (q : ℝ) * (∑ k ∈ inN D j, shiftInverse D q i k) -
      ∑ k, shiftInverse D q i k = if i = j then 1 else 0 := by
  have h := F.reverse.column j i
  rw [shiftInverse_reverse] at h
  rw [show (if i = j then (1 : ℝ) else 0) = (if j = i then 1 else 0) from by simp [eq_comm]]
  exact h

end ShiftFirst


/-- Numerator of one inverse entry after clearing denominators in
the rank-one correction from K to K − J. -/
private def numerator {R : Type*} [CommRing R] (K : Matrix V V R) (i j : V) : R :=
  (K.det - ∑ k, ∑ l, K.adjugate k l) * K.adjugate i j +
    (∑ l, K.adjugate i l) * ∑ k, K.adjugate k j

private lemma map_numerator {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (K : Matrix V V R) (i j : V) :
    f (numerator K i j) = numerator (f.mapMatrix K) i j := by
  unfold numerator
  rw [← RingHom.map_adjugate]
  simp only [map_add, map_sub, map_mul, map_sum, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma numerator_zero (K : Matrix V V ℝ) (v : V → ℝ) (i j : V)
    (hv : ∀ k, (K *ᵥ v) k = (∑ l, v l) + (if k = j then 1 else 0))
    (zero : v i = 0) : numerator K i j = 0 := by
  have exp (k : V) : K.det * v k =
      (∑ l, K.adjugate k l) * (∑ l, v l) + K.adjugate k j := by
    have e : (K.adjugate *ᵥ (K *ᵥ v)) k = K.det * v k := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [← e]
    change ∑ l, K.adjugate k l * (K *ᵥ v) l = _
    simp only [hv, mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte]
  have tot := sum_congr (s₁ := univ) rfl (fun k _ => exp k)
  rw [← mul_sum, sum_add_distrib, ← sum_mul] at tot
  have row := exp i
  rw [zero, mul_zero] at row
  unfold numerator
  rw [show K.adjugate i j = -((∑ l, K.adjugate i l) * ∑ l, v l) by linarith only [row],
    show (∑ k, K.adjugate k j) =
      (K.det - ∑ k, ∑ l, K.adjugate k l) * ∑ l, v l by linarith only [tot]]
  ring

/-- For any graph, a solution of H v = eⱼ can have a zero coordinate
only at j, and only in orders congruent to two modulo q. -/
theorem zero_coordinate (hq : 2 ≤ q) (v : V → ℝ) (i j : V)
    (eq : ∀ k, v k + (q : ℝ) * (∑ l ∈ outN D k, v l) -
      ∑ l, v l = if k = j then 1 else 0)
    (zero : v i = 0) : i = j ∧ Fintype.card V ≡ 2 [MOD q] := by
  let _ : Fact (1 < q) := ⟨hq⟩
  let K : Matrix V V ℤ := Matrix.of fun k l =>
    (if k = l then 1 else 0) + (q : ℤ) * (if D k l then 1 else 0)
  have lift : (Int.castRingHom ℝ).mapMatrix K = 1 + (q : ℝ) • Matrix.of (adjMat D) := by
    ext k l
    simp [K, Matrix.one_apply, adjMat, RingHom.mapMatrix_apply]
  have red : (Int.castRingHom (ZMod q)).mapMatrix K = 1 := by
    ext k l
    simp [K, Matrix.one_apply, RingHom.mapMatrix_apply]
  have nz : (Int.castRingHom ℝ) (numerator K i j) = 0 := by
    rw [map_numerator, lift]
    apply numerator_zero _ v _ _ _ zero
    intro k
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    change v k + (q : ℝ) * matVec (adjMat D) v k = _
    rw [matVec_adjMat_eq_outN]
    linarith only [eq k]
  have int : numerator K i j = 0 := by
    change ((numerator K i j : ℤ) : ℝ) = 0 at nz
    exact_mod_cast nz
  have small := congrArg (Int.castRingHom (ZMod q)) int
  rw [map_numerator, red, map_zero] at small
  simp only [numerator, Matrix.adjugate_one, Matrix.det_one, Matrix.one_apply, sum_ite_eq,
    sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul, mul_one] at small
  by_cases ij : i = j
  · refine ⟨ij, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    rw [ite_eq_left ij, mul_one] at small
    push_cast
    linear_combination -small
  simp [ij] at small


namespace ShiftFirst
variable [Nonempty V] (F : ShiftFirst D q)
include F

theorem zero_entry {i j : V} (zero : shiftInverse D q i j = 0) :
    i = j ∧ Fintype.card V ≡ 2 [MOD q] :=
  zero_coordinate (by have := F.hq; omega) _ i j (fun k => F.column k j) zero

theorem offdiag_pos {i j : V} (ne : i ≠ j) : 0 < shiftInverse D q i j :=
  (F.inverse_nonneg i j).lt_of_ne (fun e => ne (F.zero_entry e.symm).1)

theorem entry_pos (ord : ¬ Fintype.card V ≡ 2 [MOD q]) (i j : V) :
    0 < shiftInverse D q i j :=
  (F.inverse_nonneg i j).lt_of_ne (fun e => ord (F.zero_entry e.symm).2)

/-- A zero on the diagonal gives a strictly positive shifted equality
on the one-vertex deletion, with no reweighting of the other entries. -/
theorem deletion_equality {i : V} (zero : shiftInverse D q i i = 0) :
    let E := fun x y : {v : V // v ≠ i} => D x y
    let _ : DecidableRel E := fun x y => inferInstanceAs (Decidable (D x y))
    let w := fun x : {v : V // v ≠ i} => shiftInverse D q x i
    (∀ x, 0 < w x) ∧ ∀ x, w x + (q : ℝ) * (∑ y ∈ outN E x, w y) = ∑ y, w y := by
  let w := fun x : V => shiftInverse D q x i
  refine ⟨fun x => F.offdiag_pos x.property, fun x => ?_⟩
  have eq := F.column x i
  rw [ite_eq_right x.property, sub_eq_zero, outN, sum_filter,
    Fintype.sum_eq_add_sum_subtype_ne w i,
    Fintype.sum_eq_add_sum_subtype_ne (fun y => if D x y then w y else 0) i] at eq
  simp only [w, zero, ite_self, zero_add] at eq
  rw [outN, sum_filter]
  exact eq

theorem row_sum (i : V) :
    (∑ k, shiftInverse D q i k) +
      (q : ℝ) * (∑ u ∈ outN D i, ∑ k, shiftInverse D q u k) -
      (∑ u, ∑ k, shiftInverse D q u k) = 1 := by
  have h := sum_congr (s₁ := univ) rfl fun j _ => F.column i j
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_comm (s := univ) (t := outN D i),
    sum_ite_eq, ite_eq_left (mem_univ i)] at h
  rw [sum_comm (s := univ) (t := univ) (f := fun k u => shiftInverse D q u k)] at h
  exact h

/-- Exact mass in every rectangle of successors against predecessors.
For j → i the two sides are disjoint by triangle-freeness. -/
theorem rectangle (i j : V) :
    (q : ℝ) ^ 2 * (∑ u ∈ outN D i, ∑ v ∈ inN D j, shiftInverse D q u v) =
      (∑ u, ∑ v, shiftInverse D q u v) - (∑ v, shiftInverse D q i v) -
      (∑ u, shiftInverse D q u j) + shiftInverse D q i j +
      (q : ℝ) * adjMat D i j + 1 - (if i = j then 1 else 0) := by
  have h := sum_congr (s₁ := outN D i) rfl fun u _ => F.row u j
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq',
    show (if j ∈ outN D i then (1 : ℝ) else 0) = adjMat D i j by simp [adjMat, mem_outN]] at h
  linear_combination (q : ℝ) * h + F.row_sum i - F.column i j



/-- On the boundary of the nonnegative orthant the only possible
nonzero vector with nonnegative slack is a positive multiple of one
exceptional column. In particular two simultaneous deletions always
force a strict negative slack somewhere. -/
theorem weak_boundary (z : V → ℝ) (nz : z ≠ 0)
    (weak : ∀ j, 0 ≤ (shiftMat D q *ᵥ z) j) {i : V} (zero : z i = 0) :
    shiftInverse D q i i = 0 ∧ Fintype.card V ≡ 2 [MOD q] ∧
      ∃ t : ℝ, 0 < t ∧ (∀ j, z j = t * shiftInverse D q j i) ∧
        (∀ j, j ≠ i → (shiftMat D q *ᵥ z) j = 0) := by
  let c := shiftMat D q *ᵥ z
  let P := shiftInverse D q
  have back : P *ᵥ c = z := by
    unfold P c
    rw [Matrix.mulVec_mulVec, F.inverse_mul, Matrix.one_mulVec]
  have vanish (j : V) : P i j * c j = 0 := by
    have cut : ∑ k, P i k * c k = 0 := (congrFun back i).trans zero
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (F.inverse_nonneg i k)
      (weak k))).mp cut j (mem_univ _)
  have alone (j : V) (ne : j ≠ i) : c j = 0 :=
    (mul_eq_zero.mp (vanish j)).resolve_left (F.offdiag_pos ne.symm).ne'
  have pos : 0 < c i := by
    apply (show 0 ≤ c i from weak i).lt_of_ne
    intro eq
    have emp : c = 0 := funext fun j => by
      by_cases h : j = i
      · subst j; exact eq.symm
      exact alone _ h
    rw [emp, Matrix.mulVec_zero] at back
    exact nz back.symm
  have diag : shiftInverse D q i i = 0 :=
    (mul_eq_zero.mp (vanish i)).resolve_right pos.ne'
  refine ⟨diag, (F.zero_entry diag).2, c i, pos, fun j => ?_, alone⟩
  rw [← back]
  change ∑ k, P j k * c k = c i * P j i
  rw [sum_eq_single_of_mem i (mem_univ _), mul_comm]
  exact fun k _ h => by rw [alone k h, mul_zero]

end ShiftFirst

end

end LeanCH.DirectCapstone.UnitLoads

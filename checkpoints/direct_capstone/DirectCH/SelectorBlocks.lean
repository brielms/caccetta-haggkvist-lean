import checkpoints.direct_capstone.DirectCH.Selector

/-! # Selectors for partial substitutions

An outer selector chooses a target class. Inside its own class it uses
the inner selector. On a crossing arc the conditional distribution may
depend on the source vertex and can be supported on a proper subset of
the target class. Each omitted arc reduces the score of the corresponding
row, paying for the restriction of the distribution.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone

open Finset
noncomputable section

namespace SelectorBlocks

variable {I : Type*} {F : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)]
  {q : ℕ} {Q : I → I → Prop} [DecidableRel Q]
  {D : Sigma F → Sigma F → Prop} [DecidableRel D]
  {A : I → I → ℝ} {K : ∀ i, F i → ∀ j, F j → ℝ}

abbrev inside (D : Sigma F → Sigma F → Prop) (i : I) (x y : F i) : Prop :=
  D ⟨i, x⟩ ⟨i, y⟩

def combine (A : I → I → ℝ) (K : ∀ i, F i → ∀ j, F j → ℝ)
    (x y : Sigma F) : ℝ :=
  A x.1 y.1 * K x.1 x.2 y.1 y.2

/-- The score saved at a row by not completing the join to class j. -/
def saving (q : ℕ) (Q : I → I → Prop) [DecidableRel Q]
    (D : Sigma F → Sigma F → Prop) [DecidableRel D]
    (i : I) (x : F i) (j : I) (w : F j → ℝ) : ℝ :=
  (q : ℝ) * ∑ y, if Q i j ∧ (i = j ∨ ¬ D ⟨i, x⟩ ⟨j, y⟩) then w y else 0

/-- Savings can come from every selected row, including rows in classes
other than the source and the class being paid for. -/
def Budget (q : ℕ) (Q : I → I → Prop) [DecidableRel Q]
    (D : Sigma F → Sigma F → Prop) [DecidableRel D]
    (A : I → I → ℝ) (K : ∀ i, F i → ∀ j, F j → ℝ) : Prop :=
  ∀ i (x : F i) j, i ≠ j → ∀ w : F j → ℝ, (∀ y, 0 ≤ w y) →
    A i j * (∑ y, K i x j y * selectorCost q (inside D j) w y) ≤
      ∑ k, A i k * ∑ z, K i x k z * saving q Q D k z j w

omit [Fintype I] in
lemma saving_nn (q : ℕ) (Q : I → I → Prop) [DecidableRel Q]
    (D : Sigma F → Sigma F → Prop) [DecidableRel D]
    (i : I) (x : F i) (j : I) (w : F j → ℝ) (nw : ∀ y, 0 ≤ w y) :
    0 ≤ saving q Q D i x j w :=
  mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun y _ => by
    split <;> first | exact nw y | exact le_rfl)

def project (w : Sigma F → ℝ) (j : I) : ℝ := ∑ y : F j, w ⟨j, y⟩

lemma split_cost (q : ℕ)
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → D ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (w : Sigma F → ℝ) (i : I) (x : F i) :
    selectorCost q D w ⟨i, x⟩ =
      selectorCost q Q (project w) i +
        selectorCost q (inside D i) (fun y => w ⟨i, y⟩) x -
      ∑ j, saving q Q D i x j (fun y => w ⟨j, y⟩) := by
  have one (j : I) :
      (q : ℝ) * (∑ y : F j, if D ⟨i, x⟩ ⟨j, y⟩ then w ⟨j, y⟩ else 0) =
        (q : ℝ) * (if Q i j then project w j else 0) +
        (if i = j then (q : ℝ) * (∑ y ∈ outN (inside D i) x, w ⟨i, y⟩) else 0) -
        saving q Q D i x j (fun y => w ⟨j, y⟩) := by
    by_cases eq : i = j
    · subst j
      by_cases e : Q i i <;> simp [e, saving, project, sum_outN_eq, inside]
    rw [ite_eq_right eq, add_zero, saving, ← mul_sub]
    apply congrArg ((q : ℝ) * ·)
    have split : (if Q i j then project w j else 0) =
        ∑ y : F j, if Q i j then w ⟨j, y⟩ else 0 := by
      by_cases e : Q i j <;> simp [project, e]
    rw [split, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases f : D ⟨i, x⟩ ⟨j, y⟩
    · simp [f, eq, refines i x j y eq f]
    by_cases e : Q i j <;> simp [f, e]
  have h := sum_congr (s₁ := univ) rfl fun j _ => one j
  rw [← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_ite_eq, ite_eq_left (mem_univ _)] at h
  unfold selectorCost
  rw [sum_outN_eq, Fintype.sum_sigma, h, sum_outN_eq Q, Fintype.sum_sigma w]
  unfold project
  ring

private lemma row_le
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → D ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (outer : SelectorBound q Q A)
    (nn : ∀ i (x : F i) j y, 0 ≤ K i x j y)
    (mass : ∀ i (x : F i) j, A i j ≠ 0 → ∑ y, K i x j y = 1)
    (paid : Budget q Q D A K)
    (w : Sigma F → ℝ) (nw : ∀ y, 0 ≤ w y) (i : I) (x : F i) :
    (∑ y, combine A K ⟨i, x⟩ y * selectorCost q D w y) ≤
      (∑ j, A i j * selectorCost q Q (project w) j) +
        A i i * ∑ z, K i x i z * selectorCost q (inside D i) (fun y => w ⟨i, y⟩) z := by
  let insideTerm (j : I) :=
    A i j * ∑ z, K i x j z * selectorCost q (inside D j) (fun y => w ⟨j, y⟩) z
  let save (k j : I) :=
    A i k * ∑ z, K i x k z * saving q Q D k z j (fun y => w ⟨j, y⟩)
  have cost (k : I) :
      (∑ z : F k, combine A K ⟨i, x⟩ ⟨k, z⟩ * selectorCost q D w ⟨k, z⟩) =
      A i k * selectorCost q Q (project w) k + insideTerm k - ∑ j, save k j := by
    simp only [combine, split_cost q refines w, mul_assoc, mul_sub, mul_add, mul_sum,
      sum_sub_distrib, sum_add_distrib, insideTerm, save]
    rw [sum_comm (f := fun z j => A i k * (K i x k z * saving q Q D k z j (fun y => w ⟨j, y⟩)))]
    congr 2
    by_cases e : A i k = 0
    · simp [e]
    rw [← mul_sum, ← sum_mul, mass i x k e, one_mul]
  have single (j : I) :
      insideTerm j - ∑ k, save k j ≤ if i = j then insideTerm i else 0 := by
    by_cases e : i = j
    · subst j
      rw [ite_eq_left rfl]
      exact sub_le_self _ (sum_nonneg fun k _ => mul_nonneg (outer.nn i k)
        (sum_nonneg fun z _ => mul_nonneg (nn i x k z)
          (saving_nn q Q D k z i _ (fun y => nw ⟨i, y⟩))))
    rw [ite_eq_right e]
    exact sub_nonpos.mpr (paid i x j e _ (fun y => nw ⟨j, y⟩))
  rw [Fintype.sum_sigma]
  simp_rw [cost]
  rw [sum_sub_distrib, sum_add_distrib, sum_comm (f := save), add_sub_assoc, ← sum_sub_distrib]
  have h := sum_le_sum (s := univ) fun j _ => single j
  rw [sum_ite_eq, ite_eq_left (mem_univ _)] at h
  exact add_le_add le_rfl h

omit [Fintype I] [DecidableEq I] [∀ i, Fintype (F i)] [DecidableRel D] in
theorem combine_local
    (diag : ∀ i, SelectorLocal (inside D i) (fun x y => K i x i y))
    (active : ∀ i (x : F i) j (y : F j), i ≠ j → A i j ≠ 0 → K i x j y ≠ 0 →
      D ⟨i, x⟩ ⟨j, y⟩) :
    SelectorLocal D (combine A K) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ hit
  change A i j * K i x j y ≠ 0 at hit
  by_cases e : i = j
  · subst j
    rcases diag i x y (right_ne_zero_of_mul hit) with h | h
    · exact Or.inl (by rw [h])
    exact Or.inr h
  exact Or.inr (active i x j y e (left_ne_zero_of_mul hit) (right_ne_zero_of_mul hit))

/-- General composition rule. Each payment is checked on a single
target class, and the tests combine for all nonnegative Gram matrices. -/
theorem combine_bound
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → D ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (outer : SelectorBound q Q A)
    (inner : ∀ i, SelectorBound q (inside D i) (fun x y => K i x i y))
    (nn : ∀ i (x : F i) j y, 0 ≤ K i x j y)
    (mass : ∀ i (x : F i) j, A i j ≠ 0 → ∑ y, K i x j y = 1)
    (paid : Budget q Q D A K) :
    SelectorBound q D (combine A K) := by
  constructor
  · exact fun i j => mul_nonneg (outer.nn _ _) (nn _ _ _ _)
  · rintro ⟨i, x⟩
    rw [Fintype.sum_sigma]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) (outer.total i)
    simp only [combine, ← mul_sum]
    by_cases e : A i j = 0
    · rw [e, zero_mul]
    rw [mass i x j e, mul_one]
  intro m v hne
  let G (x y : Sigma F) := ∑ t, v x t * v y t
  let u (i : I) (t : Fin m) := ∑ x : F i, v ⟨i, x⟩ t
  have gram (i j : I) :
      (∑ x : F i, project (G ⟨i, x⟩) j) = ∑ t, u i t * u j t := by
    simp only [u, project, G, sum_mul_sum]
    rw [sum_comm (f := fun t (x : F i) => ∑ y : F j, v ⟨i, x⟩ t * v ⟨j, y⟩ t)]
    exact sum_congr rfl fun x _ => sum_comm
  have agg (i j : I) :
      (∑ x : F i, selectorCost q Q (project (G ⟨i, x⟩)) j) =
        selectorCost q Q (fun h => ∑ t, u i t * u h t) j := by
    unfold selectorCost
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum,
      sum_comm (f := fun (x : F i) h => project (G ⟨i, x⟩) h),
      sum_comm (s := univ) (t := univ) (f := fun (x : F i) h => project (G ⟨i, x⟩) h)]
    simp_rw [gram]
  have up := outer.test m u (fun i j => by
    rw [← gram]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hne _ _)
  have step (i : I) :
      (∑ x : F i, ∑ y, combine A K ⟨i, x⟩ y * selectorCost q D (G ⟨i, x⟩) y) ≤
        ∑ j, A i j * selectorCost q Q (fun h => ∑ t, u i t * u h t) j := by
    have h := sum_le_sum (s := univ) fun x _ => row_le refines outer nn mass paid
      (G ⟨i, x⟩) (hne _) i x
    rw [sum_add_distrib,
      sum_comm (f := fun (x : F i) j => A i j * selectorCost q Q (project (G ⟨i, x⟩)) j),
      ← mul_sum] at h
    have down := (inner i).test m (fun x => v ⟨i, x⟩)
      (fun x y => hne ⟨i, x⟩ ⟨i, y⟩)
    have h' := le_trans h (add_le_of_nonpos_right
      (mul_nonpos_of_nonneg_of_nonpos (outer.nn i i) down))
    simp_rw [← mul_sum, agg] at h'
    exact h'
  rw [Fintype.sum_sigma (f := fun x => ∑ y,
    combine A K x y * selectorCost q D (G x) y)]
  exact le_trans (sum_le_sum (fun i _ => step i)) up

section Restricted
variable {V : Type*} [Fintype V] (H : V → V → Prop) [DecidableRel H]
    (R : V → Prop) [DecidablePred R]

/-- A distribution on the available targets pays at most q − 1
times the total price of the omitted labels. -/
structure RestrictedLaw (q : ℕ) (p : V → ℝ) : Prop where
  nn : ∀ y, 0 ≤ p y
  total : ∑ y, p y = 1
  supp : ∀ y, p y ≠ 0 → R y
  cost : ∀ w : V → ℝ, (∀ y, 0 ≤ w y) →
    (∑ z, p z * selectorCost q H w z) ≤
      ((q : ℝ) - 1) * ∑ y, if R y then 0 else w y

theorem restricted_law (ne : Nonempty {y // R y})
    {B : {y // R y} → {y // R y} → ℝ}
    (child : SelectorBound q (fun u v : {y // R y} => H u v) B) :
    ∃ p, RestrictedLaw H R q p := by
  let _ := ne
  obtain ⟨p, pn, total, cost⟩ := child.law
  let P := fun y => if e : R y then p ⟨y, e⟩ else 0
  have lift (f : ∀ y, R y → ℝ) :
      (∑ y, if e : R y then f y e else 0) = ∑ z : {y // R y}, f z z.property := by
    let g (y : V) := if e : R y then f y e else 0
    calc
      _ = ∑ y ∈ univ.filter R, g y := by
        rw [sum_filter]
        exact sum_congr rfl fun y _ => by by_cases e : R y <;> simp [g, e]
      _ = _ := by
        rw [sum_subtype (univ.filter R) (fun y => by simp : ∀ y, y ∈ univ.filter R ↔ R y)]
        exact sum_congr rfl fun z _ => dite_eq_left z.property
  refine ⟨P, fun y => ?_, ?_, fun y h => ?_, fun w nw => ?_⟩
  · unfold P
    split <;> first | exact pn _ | exact le_rfl
  · simp [P, lift, total]
  · by_contra no
    simp [P, no] at h
  let L := ∑ y, if R y then 0 else w y
  have split (f : V → ℝ) :
      (∑ y, f y) = (∑ y : {y // R y}, f y) + ∑ y, if R y then 0 else f y := by
    rw [← sum_subtype (univ.filter R) (fun y => by simp), sum_filter, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by split <;> simp
  have one (z : {y // R y}) :
      selectorCost q H w z ≤
        selectorCost q (fun u v : {y // R y} => H u v) (fun y => w y) z + ((q : ℝ) - 1) * L := by
    have h : (∑ y, if R y then 0 else if H z y then w y else 0) ≤ L := by
      refine sum_le_sum fun y _ => ?_
      split_ifs <;> first | exact le_rfl | exact nw _
    rw [selectorCost, selectorCost, sum_outN_eq, sum_outN_eq, split w,
      split (fun y => if H z y then w y else 0)]
    change _ - (_ + L) ≤ _
    linear_combination (q : ℝ) * h
  have bound := sum_le_sum (s := univ) fun z _ =>
    mul_le_mul_of_nonneg_left (one z) (pn z)
  rw [show (∑ z, P z * selectorCost q H w z) =
    (∑ z : {y // R y}, p z * selectorCost q H w z) from by
      simp [P, dite_mul, lift]]
  rw [show (∑ y, if R y then 0 else w y) = L from rfl]
  simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul] at bound
  exact le_trans bound (add_le_of_nonpos_left (cost _ (fun y => nw y)))

end Restricted

/-- A sufficient budget considering only savings from rows in the source
class. The saved cost need only be checked at omitted target vertices. -/
def Covered (q : ℕ) (D : Sigma F → Sigma F → Prop) [DecidableRel D]
    (A : I → I → ℝ) (B : ∀ i, F i → F i → ℝ) : Prop :=
  ∀ i (x : F i) j, i ≠ j → A i j ≠ 0 → ∀ y : F j, ¬ D ⟨i, x⟩ ⟨j, y⟩ →
    ((q : ℝ) - 1) * A i j ≤
      (q : ℝ) * A i i * ∑ z, if D ⟨i, z⟩ ⟨j, y⟩ then 0 else B i x z

theorem budget_of_covered
    (outer : SelectorBound q Q A) (locality : SelectorLocal Q A)
    (nn : ∀ i (x : F i) j y, 0 ≤ K i x j y)
    (laws : ∀ i (x : F i) j, i ≠ j → A i j ≠ 0 →
      RestrictedLaw (inside D j) (fun y => D ⟨i, x⟩ ⟨j, y⟩) q (K i x j))
    (covered : Covered q D A (fun i x y => K i x i y)) :
    Budget q Q D A K := by
  intro i x j ne w nw
  have good (k : I) : 0 ≤ A i k * ∑ z, K i x k z * saving q Q D k z j w :=
    mul_nonneg (outer.nn i k) (sum_nonneg fun z _ =>
      mul_nonneg (nn _ _ _ _) (saving_nn _ _ _ _ _ _ _ nw))
  by_cases active : A i j = 0
  · rw [active, zero_mul]
    exact sum_nonneg fun k _ => good k
  have edge := (locality _ _ active).resolve_left ne
  apply le_trans (mul_le_mul_of_nonneg_left ((laws i x j ne active).cost w nw) (outer.nn i j))
  apply le_trans _ (single_le_sum (s := univ) (fun k _ => good k) (mem_univ i))
  have point (y : F j) :
      A i j * (((q : ℝ) - 1) * (if D ⟨i, x⟩ ⟨j, y⟩ then 0 else w y)) ≤
      A i i * ∑ z, K i x i z * ((q : ℝ) * (if ¬ D ⟨i, z⟩ ⟨j, y⟩ then w y else 0)) := by
    by_cases e : D ⟨i, x⟩ ⟨j, y⟩
    · rw [ite_eq_left e, mul_zero, mul_zero]
      exact mul_nonneg (outer.nn i i) (sum_nonneg fun z _ =>
        mul_nonneg (nn _ _ _ _) (mul_nonneg (Nat.cast_nonneg _)
          (by split <;> first | exact nw y | exact le_rfl)))
    have h := mul_le_mul_of_nonneg_right (covered i x j ne active y e) (nw y)
    rw [ite_eq_right e]
    refine le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq ?_))
    simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun z _ => by
      by_cases hit : D ⟨i, z⟩ ⟨j, y⟩
      · simp [hit]
      simp only [hit, not_false_eq_true, ↓reduceIte]
      ring
  have h := sum_le_sum (s := univ) fun y _ => point y
  rw [← mul_sum, ← mul_sum, ← mul_sum, sum_comm] at h
  simp only [saving, edge, ne, false_or, true_and, mul_sum]
  simp only [mul_sum] at h
  exact h

variable {B : ∀ i, F i → F i → ℝ}

omit [DecidableEq I] in
/-- Sufficient coverage with just the diagonal entry of a source row. -/
theorem covered_of_diagonal (outer : SelectorBound q Q A)
    (inner : ∀ i, SelectorBound q (inside D i) (B i))
    (small : ∀ i (x : F i) j, i ≠ j → A i j ≠ 0 →
      ((q : ℝ) - 1) * A i j ≤ (q : ℝ) * A i i * B i x x) :
    Covered q D A B := by
  intro i x j ne active y absent
  apply le_trans (small i x j ne active)
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (outer.nn _ _))
  have h := single_le_sum (s := univ)
    (f := fun z => if D ⟨i, z⟩ ⟨j, y⟩ then 0 else B i x z)
    (fun z _ => by split <;> first | exact le_rfl | exact (inner i).nn x z)
    (mem_univ x)
  rwa [ite_eq_right absent] at h

omit [Fintype I] [DecidableEq I] in
/-- With source-independent targets the outer diagonal alone pays. -/
theorem covered_of_uniform
    (inner : ∀ i, SelectorBound q (inside D i) (B i))
    (same : ∀ i (x z : F i) j (y : F j), i ≠ j → A i j ≠ 0 →
      D ⟨i, z⟩ ⟨j, y⟩ → D ⟨i, x⟩ ⟨j, y⟩)
    (small : ∀ i j, i ≠ j → A i j ≠ 0 → ((q : ℝ) - 1) * A i j ≤ (q : ℝ) * A i i) :
    Covered q D A B := by
  intro i x j ne active y absent
  have no (z : F i) : ¬ D ⟨i, z⟩ ⟨j, y⟩ := fun e => absent (same i x z j y ne active e)
  simp only [no, ↓reduceIte, (inner i).total x, mul_one]
  exact small i j ne active

/-- Assemble local selectors from laws on the nonempty target sets of
active crossing arcs. The output remembers its diagonal entries, so the
same construction can be applied at another level. -/
theorem of_restricted
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → D ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (outer : SelectorBound q Q A) (locality : SelectorLocal Q A)
    (inner : ∀ i, SelectorBound q (inside D i) (B i))
    (inner_local : ∀ i, SelectorLocal (inside D i) (B i))
    (target : ∀ i (x : F i) j, i ≠ j → A i j ≠ 0 →
      ∃ p, RestrictedLaw (inside D j) (fun y => D ⟨i, x⟩ ⟨j, y⟩) q p)
    (covered : Covered q D A B) :
    ∃ C, SelectorBound q D C ∧ SelectorLocal D C ∧
      ∀ i (x : F i), C ⟨i, x⟩ ⟨i, x⟩ = A i i * B i x x := by
  classical
  have one (i : I) (x : F i) (j : I) :
      ∃ p : F j → ℝ, (∀ y, 0 ≤ p y) ∧ (A i j ≠ 0 → ∑ y, p y = 1) ∧
      (∀ e : i = j, p = cast (congrArg (fun a => F a → ℝ) e) (B i x)) ∧
      (i ≠ j → A i j ≠ 0 → RestrictedLaw (inside D j) (fun y => D ⟨i, x⟩ ⟨j, y⟩) q p) := by
    by_cases e : i = j
    · subst j
      exact ⟨B i x, (inner i).nn x, fun _ => (inner i).total x, fun _ => rfl,
        fun ne => (ne rfl).elim⟩
    by_cases a : A i j = 0
    · exact ⟨fun _ => 0, fun _ => le_rfl, fun h => (h a).elim, fun h => (e h).elim,
        fun _ h => (h a).elim⟩
    obtain ⟨p, hp⟩ := target i x j e a
    exact ⟨p, hp.nn, fun _ => hp.total, fun h => (e h).elim, fun _ _ => hp⟩
  choose K nn mass eq laws using one
  have diag (i : I) (x : F i) : K i x i = B i x := eq i x i rfl
  have same (i : I) : (fun x y => K i x i y) = B i := funext (diag i)
  have kin (i : I) : SelectorBound q (inside D i) (fun x y => K i x i y) := by
    rw [same i]
    exact inner i
  have kloc (i : I) : SelectorLocal (inside D i) (fun x y => K i x i y) := by
    rw [same i]
    exact inner_local i
  have paid := budget_of_covered outer locality nn laws
    (by rw [show (fun i x y => K i x i y) = B from funext same]; exact covered)
  exact ⟨combine A K, combine_bound refines outer kin nn mass paid,
    combine_local kloc (fun i x j y ne a => (laws i x j ne a).supp y),
    fun i x => by simp [combine, diag]⟩

/-- Induced selectors on the actual targets suffice for partial
substitutions. No hypotheses are required on the subsets used by
outer arcs of zero selector weight. -/
theorem partial_targets
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → D ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (outer : SelectorBound q Q A) (locality : SelectorLocal Q A)
    (inner : ∀ i, SelectorBound q (inside D i) (B i))
    (inner_local : ∀ i, SelectorLocal (inside D i) (B i))
    (target : ∀ i (x : F i) j, i ≠ j → A i j ≠ 0 →
      let S := {y : F j // D ⟨i, x⟩ ⟨j, y⟩}
      Nonempty S ∧ ∃ P, SelectorBound q (fun u v : S => inside D j u v) P)
    (covered : Covered q D A B) :
    ∃ C, SelectorBound q D C ∧ SelectorLocal D C ∧
      ∀ i (x : F i), C ⟨i, x⟩ ⟨i, x⟩ = A i i * B i x x := by
  apply of_restricted refines outer locality inner inner_local _ covered
  intro i x j ne act
  obtain ⟨h, P, test⟩ := target i x j ne act
  exact restricted_law _ _ h test

/-- In particular one may substitute nonempty classes by complete
joins on the active outer arcs, deleting arbitrary other crossing arcs. -/
theorem full_targets [∀ i, Nonempty (F i)]
    (refines : ∀ i (x : F i) j (y : F j), i ≠ j → D ⟨i, x⟩ ⟨j, y⟩ → Q i j)
    (outer : SelectorBound q Q A) (locality : SelectorLocal Q A)
    (inner : ∀ i, SelectorBound q (inside D i) (B i))
    (inner_local : ∀ i, SelectorLocal (inside D i) (B i))
    (full : ∀ i (x : F i) j (y : F j), i ≠ j → A i j ≠ 0 → D ⟨i, x⟩ ⟨j, y⟩) :
    ∃ C, SelectorBound q D C ∧ SelectorLocal D C ∧
      ∀ i (x : F i), C ⟨i, x⟩ ⟨i, x⟩ = A i i * B i x x := by
  apply of_restricted refines outer locality inner inner_local
  · intro i x j ne act
    obtain ⟨p, nn, total, cost⟩ := (inner j).law
    refine ⟨p, nn, total, fun y _ => full i x j y ne act, fun w nw => ?_⟩
    have all (y : F j) := full i x j y ne act
    simpa only [all, ↓reduceIte, sum_const_zero, mul_zero] using cost w nw
  intro i x j ne act y miss
  exact (miss (full i x j y ne act)).elim

end SelectorBlocks
end
end LeanCH.DirectCapstone

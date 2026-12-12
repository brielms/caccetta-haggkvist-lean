import checkpoints.direct_capstone.DirectCH.ExactSupport

/-! # Nonadjacent pairs cannot pay for a cutoff-three reduction

Split the vertices outside a nonadjacent pair x,y into parents assigned
to x, parents assigned to y, and vertices pointing to neither. A weighted
arc count leaves no untouched vertices if the exterior mass is at most
two. Equality would split the exterior into two anticomplete sets of
unit mass, each requiring more than half a unit at its assigned head.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace PairSelection

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {a : V → ℝ}

/-- Contribution of one potential head to the row at i. -/
def pay (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (i j : V) : ℝ :=
  if D i j then a j else 0

private lemma pay_le (pos : ∀ i, 0 < a i) (i j : V) : pay D a i j ≤ a j := by
  unfold pay
  split <;> first | exact le_rfl | exact (pos j).le

private lemma max_pay (pos : ∀ i, 0 < a i) (i : V) (S : Finset V) :
    ∑ j ∈ S, pay D a i j ≤ ∑ j ∈ S, a j :=
  sum_le_sum fun j _ => pay_le pos i j

private lemma full_pay (pos : ∀ i, 0 < a i) (i : V) (S : Finset V)
    (load : ∑ j ∈ S, a j ≤ ∑ j ∈ S, pay D a i j) :
    ∀ j ∈ S, D i j := by
  intro j hj
  by_contra no
  have lt := sum_lt_sum (s := S) (f := pay D a i) (g := a) (fun u _ => pay_le pos i u)
    ⟨j, hj, by simpa [pay, no] using pos j⟩
  exact load.not_gt lt

/-- The weighted internal arc count, retaining the full diagonal
deficit from every positive price. -/
theorem internal_bound_nonneg [DecidableEq V] (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i)
    (S : Finset V) :
    2 * (∑ i ∈ S, a i * ∑ j ∈ S, pay D a i j) + (∑ i ∈ S, a i ^ 2) ≤ (∑ i ∈ S, a i) ^ 2 := by
  let e := fun i j => a i * pay D a i j
  have le (i j : V) :
      e i j + e j i + (if j = i then a i ^ 2 else 0) ≤ a i * a j := by
    by_cases eq : j = i
    · subst j
      simp [e, pay, isQFree_irrefl (by decide) hf i, sq]
    rw [ite_eq_right eq, add_zero]
    by_cases h : D i j
    · simp [e, pay, h, isQFree_asym (by decide) hf h]
    have cap : pay D a j i ≤ a i := by
      unfold pay
      split <;> first | exact le_rfl | exact nn i
    have h' := mul_le_mul_of_nonneg_left cap (nn j)
    simpa only [e, pay, h, ↓reduceIte, mul_zero, zero_add, mul_comm (a i) (a j)] using h'
  have row (i : V) (hi : i ∈ S) :
      (∑ j ∈ S, e i j) + (∑ j ∈ S, e j i) + a i ^ 2 ≤ ∑ j ∈ S, a i * a j := by
    simpa only [sum_add_distrib, sum_ite_eq', hi, ↓reduceIte] using
      (sum_le_sum (s := S) fun j _ => le i j)
  have bound := sum_le_sum row
  have expand : (∑ i ∈ S, a i * ∑ j ∈ S, pay D a i j) =
      ∑ i ∈ S, ∑ j ∈ S, e i j := by simp only [mul_sum, e]
  rw [sq, sum_mul_sum, expand]
  simp only [sum_add_distrib] at bound
  rw [sum_comm (f := fun i j => e j i)] at bound
  rwa [two_mul]

theorem internal_bound [DecidableEq V] (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (S : Finset V) :
    2 * (∑ i ∈ S, a i * ∑ j ∈ S, pay D a i j) + (∑ i ∈ S, a i ^ 2) ≤ (∑ i ∈ S, a i) ^ 2 :=
  internal_bound_nonneg hf (fun i => (pos i).le) S

/-- An oriented induced subgraph on positive weights has strictly
less than half the square of its mass in weighted arcs. -/
theorem internal_strict (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (S : Finset V) (ne : S.Nonempty) :
    2 * (∑ i ∈ S, a i * ∑ j ∈ S, pay D a i j) < (∑ i ∈ S, a i) ^ 2 := by
  classical
  have sqpos := sum_pos (fun i _ => sq_pos_of_pos (pos i)) ne
  exact (lt_add_of_pos_right _ sqpos).trans_le (internal_bound hf pos S)

private lemma protected_group (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (S : Finset V) {x : V} (hit : ∀ j ∈ S, D j x) (i : V) :
    (∑ j ∈ S, pay D a i j) + (if D x i then ∑ j ∈ S, a j else 0) ≤ ∑ j ∈ S, a j := by
  split
  · have zero : ∑ j ∈ S, pay D a i j = 0 := by
      apply sum_eq_zero
      intro j hj
      have no := isQFree_no_tri (by decide) hf (hit j hj) ‹D x i›
      simp [pay, no]
    rw [zero, zero_add]
  simpa using max_pay (D := D) pos i S

private lemma internal_half (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (S : Finset V) (mass : ∑ j ∈ S, a j = 1) {c : ℝ}
    (floor : ∀ i ∈ S, 1 ≤ c + ∑ j ∈ S, pay D a i j) : 1 < 2 * c := by
  have ne : S.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no, sum_empty] at mass
    norm_num at mass
  have lo : (∑ i ∈ S, a i) * (1 - c) ≤ ∑ i ∈ S, a i * ∑ j ∈ S, pay D a i j := by
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (by linarith only [floor i hi]) (pos i).le
  have up := internal_strict hf pos S ne
  rw [mass] at up lo
  linarith

/-- Untouched rows must pay for both groups of incoming contacts. -/
theorem untouched_bound (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (G H U : Finset V) {x y : V} (gx : ∀ i ∈ G, D i x) (hy : ∀ i ∈ H, D i y)
    (row : ∀ i ∈ U, 1 ≤ (∑ j ∈ G, pay D a i j) + (∑ j ∈ H, pay D a i j) +
        ∑ j ∈ U, pay D a i j) :
    let g := ∑ j ∈ G, a j
    let h := ∑ j ∈ H, a j
    let u := ∑ j ∈ U, a j
    2 * (u + g * (∑ j ∈ U, pay D a x j) + h * (∑ j ∈ U, pay D a y j)) +
      (∑ j ∈ U, a j ^ 2) ≤ 2 * u * (g + h) + u ^ 2 := by
  classical
  let g := ∑ j ∈ G, a j
  let h := ∑ j ∈ H, a j
  let u := ∑ j ∈ U, a j
  have local_bound (i : V) (hi : i ∈ U) :
      a i + g * pay D a x i + h * pay D a y i ≤
        a i * (g + h) + a i * ∑ j ∈ U, pay D a i j := by
    have h1 := protected_group hf pos G gx i
    have h2 := protected_group hf pos H hy i
    have bound : 1 + (if D x i then g else 0) + (if D y i then h else 0) ≤
        (g + h) + ∑ j ∈ U, pay D a i j := by
      unfold g h
      linarith only [h1, h2, row i hi]
    have scaled := mul_le_mul_of_nonneg_left bound (pos i).le
    unfold pay at scaled ⊢
    split_ifs at scaled ⊢ <;> linarith only [scaled]
  have total := sum_le_sum local_bound
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, ← sum_mul] at total
  have upper := internal_bound hf pos U
  change u + g * _ + h * _ ≤ u * (g + h) + _ at total
  change 2 * _ + _ ≤ u ^ 2 at upper
  dsimp only
  unfold g h u at total
  unfold u at upper
  linarith only [total, upper]

/-- Untouched vertices cannot fill their unit loads if the total
exterior price is at most two. An arc from x into the untouched set
blocks every return to the group of parents assigned to x. -/
private lemma no_untouched (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (G H U : Finset V) {x y : V} (gx : ∀ i ∈ G, D i x) (hy : ∀ i ∈ H, D i y)
    (row : ∀ i ∈ U, 1 ≤ (∑ j ∈ G, pay D a i j) + (∑ j ∈ H, pay D a i j) +
        ∑ j ∈ U, pay D a i j)
    (xrow : 1 ≤ (∑ j ∈ H, a j) + ∑ j ∈ U, pay D a x j)
    (yrow : 1 ≤ (∑ j ∈ G, a j) + ∑ j ∈ U, pay D a y j)
    (small : (∑ j ∈ G, a j) + (∑ j ∈ H, a j) + (∑ j ∈ U, a j) ≤ 2) : U = ∅ := by
  classical
  by_contra bad
  have ne := nonempty_iff_ne_empty.mpr bad
  let g := ∑ j ∈ G, a j
  let h := ∑ j ∈ H, a j
  let u := ∑ j ∈ U, a j
  have gn : 0 ≤ g := sum_nonneg fun i _ => (pos i).le
  have hn : 0 ≤ h := sum_nonneg fun i _ => (pos i).le
  have un : 0 ≤ u := sum_nonneg fun i _ => (pos i).le
  have bound := untouched_bound hf pos G H U gx hy row
  have sqpos := sum_pos (fun i _ => sq_pos_of_pos (pos i)) ne
  have gbound := mul_le_mul_of_nonneg_left xrow gn
  have hbound := mul_le_mul_of_nonneg_left yrow hn
  have product : (g + h + u) * (g + h + u) ≤ (g + h + u) * 2 :=
    mul_le_mul_of_nonneg_left small (by positivity)
  change g * 1 ≤ g * (h + _) at gbound
  change h * 1 ≤ h * (g + _) at hbound
  change 2 * (u + g * _ + h * _) + _ ≤ 2 * u * (g + h) + u ^ 2 at bound
  linarith only [bound, sqpos, gbound, hbound, product, sq_nonneg (g - h)]

variable [Fintype V]

/-- In every triangle-free oriented support with unit lower loads
and total mass at most three, the complement of any nonadjacent pair
has mass strictly above two. Neither minimality nor completion is used. -/
theorem independent_pair (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (total : ∑ i, a i ≤ 3) (load : ∀ i, 1 ≤ ∑ j ∈ outN D i, a j)
    {x y : V} (ne : x ≠ y) (nxy : ¬ D x y) (nyx : ¬ D y x) :
    a x + a y + 2 < ∑ i, a i := by
  classical
  by_contra! small
  let T := (univ.erase x).erase y
  let G := T.filter fun i => D i x
  let H := (T \ G).filter fun i => D i y
  let U := (T \ G) \ H
  have subG : G ⊆ T := filter_subset _ _
  have subH : H ⊆ T \ G := filter_subset _ _
  have gx (i : V) (hi : i ∈ G) := (mem_filter.mp hi).2
  have hy (i : V) (hi : i ∈ H) := (mem_filter.mp hi).2
  have split_sum (f : V → ℝ) : ∑ i, f i =
      f x + f y + (∑ i ∈ G, f i) + (∑ i ∈ H, f i) + ∑ i ∈ U, f i := by
    have yy : y ∈ univ.erase x := mem_erase.mpr ⟨ne.symm, mem_univ _⟩
    have xy : ∑ i, f i = f x + (f y + ∑ i ∈ T, f i) := by
      rw [← add_sum_erase _ f (mem_univ x), ← add_sum_erase _ f yy]
    have h1 := sum_sdiff subG (f := f)
    have h2 : (∑ i ∈ U, f i) + (∑ i ∈ H, f i) = ∑ i ∈ T \ G, f i := sum_sdiff subH
    linarith only [xy, h1, h2]
  have rows (i : V) : 1 ≤ pay D a i x + pay D a i y +
      (∑ j ∈ G, pay D a i j) + (∑ j ∈ H, pay D a i j) + ∑ j ∈ U, pay D a i j := by
    rw [← split_sum]
    simpa only [pay, outN, sum_filter] using load i
  have urows (i : V) (hi : i ∈ U) : 1 ≤
      (∑ j ∈ G, pay D a i j) + (∑ j ∈ H, pay D a i j) + ∑ j ∈ U, pay D a i j := by
    obtain ⟨ht, nh⟩ := mem_sdiff.mp hi
    have nx : ¬ D i x := fun h => (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
    have ny : ¬ D i y := fun h => nh (mem_filter.mpr ⟨ht, h⟩)
    simpa only [pay, nx, ny, ↓reduceIte, zero_add] using rows i
  have left : 1 ≤ (∑ j ∈ H, pay D a x j) + ∑ j ∈ U, pay D a x j := by
    have z : ∑ j ∈ G, pay D a x j = 0 := sum_eq_zero fun j hj =>
      by simp [pay, isQFree_asym (by decide) hf (gx j hj)]
    have h := rows x
    rw [z] at h
    simpa [pay, isQFree_irrefl (by decide) hf x, nxy] using h
  have right : 1 ≤ (∑ j ∈ G, pay D a y j) + ∑ j ∈ U, pay D a y j := by
    have z : ∑ j ∈ H, pay D a y j = 0 := sum_eq_zero fun j hj =>
      by simp [pay, isQFree_asym (by decide) hf (hy j hj)]
    have h := rows y
    rw [z] at h
    simpa [pay, isQFree_irrefl (by decide) hf y, nyx] using h
  have sum := split_sum a
  have xl := max_pay (D := D) pos x H
  have yl := max_pay (D := D) pos y G
  have empty := no_untouched hf pos G H U gx hy urows
    (left.trans (add_le_add_left xl _)) (right.trans (add_le_add_left yl _))
    (by linarith only [sum, small])
  rw [empty, sum_empty, add_zero] at left right sum
  have g1 : ∑ i ∈ G, a i = 1 := by linarith only [sum, small, left, right, xl, yl]
  have h1 : ∑ i ∈ H, a i = 1 := by linarith only [sum, small, left, right, xl, yl]
  have xH := full_pay (D := D) pos x H (h1.le.trans left)
  have yG := full_pay (D := D) pos y G (g1.le.trans right)
  have xx : 1 < 2 * a x := by
    apply internal_half hf pos G g1
    intro i hi
    have cross : ∑ j ∈ H, pay D a i j = 0 := sum_eq_zero fun j hj => by
      simp [pay, isQFree_no_tri (by decide) hf (hy j hj) (yG i hi)]
    have e := rows i
    rw [empty, sum_empty, cross] at e
    simpa [pay, gx i hi, isQFree_asym (by decide) hf (yG i hi)] using e
  have yy : 1 < 2 * a y := by
    apply internal_half hf pos H h1
    intro i hi
    have cross : ∑ j ∈ G, pay D a i j = 0 := sum_eq_zero fun j hj => by
      simp [pay, isQFree_no_tri (by decide) hf (gx j hj) (xH i hi)]
    have e := rows i
    rw [empty, sum_empty, cross] at e
    simpa [pay, hy i hi, isQFree_asym (by decide) hf (xH i hi)] using e
  linarith only [total, sum, g1, h1, xx, yy]

variable [DecidableEq V]

/-- Quantitative cost of an adjacent pair x → y. Assign every
common parent to y. Its price is charged a second time because x
cannot point back to that parent. -/
theorem adjacent_deficit (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (load : ∀ i, 1 ≤ ∑ j ∈ outN D i, a j) {x y : V} (xy : D x y) :
    let G := inN D x \ inN D y
    let H := (inN D y).erase x
    let U := ((univ.erase x).erase y) \ (G ∪ H)
    let g := ∑ j ∈ G, a j
    let h := ∑ j ∈ H, a j
    let r := ∑ j ∈ inN D x ∩ inN D y, a j
    let A := (∑ j, a j) - a x - a y
    0 < (∑ j ∈ U, a j ^ 2) ∧
      A * (2 - A) + g ^ 2 + h ^ 2 + 2 * g * r + (∑ j ∈ U, a j ^ 2) ≤ 2 * g * a y := by
  classical
  let G := inN D x \ inN D y
  let H := (inN D y).erase x
  let R := inN D x ∩ inN D y
  let T := (univ.erase x).erase y
  let U := T \ (G ∪ H)
  have irr := isQFree_irrefl (by decide) hf
  have yx := isQFree_asym (by decide) hf xy
  have ne : y ≠ x := by intro e; subst y; exact irr _ xy
  have gx (i : V) (hi : i ∈ G) : D i x := mem_inN.mp (mem_sdiff.mp hi).1
  have hy (i : V) (hi : i ∈ H) : D i y := mem_inN.mp (mem_erase.mp hi).2
  have disj : Disjoint G H := disjoint_left.mpr fun _ hg hh =>
    (mem_sdiff.mp hg).2 (mem_erase.mp hh).2
  have sub : G ∪ H ⊆ T := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · have e := gx i h
      refine mem_erase.mpr ⟨fun eq => yx (eq ▸ e), mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      intro eq
      subst i
      exact irr _ e
    have e := hy i h
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨(mem_erase.mp h).1, mem_univ _⟩⟩
    intro eq
    subst i
    exact irr _ e
  have subR : R ⊆ H := by
    intro i hi
    obtain ⟨ix, iy⟩ := mem_inter.mp hi
    exact mem_erase.mpr ⟨fun eq => by subst i; exact irr _ (mem_inN.mp ix), iy⟩
  have split_sum (f : V → ℝ) : ∑ i, f i =
      f x + f y + (∑ i ∈ G, f i) + (∑ i ∈ H, f i) + ∑ i ∈ U, f i := by
    have yy : y ∈ univ.erase x := mem_erase.mpr ⟨ne, mem_univ _⟩
    have eq : ∑ i, f i = f x + (f y + ∑ i ∈ T, f i) := by
      rw [← add_sum_erase _ f (mem_univ x), ← add_sum_erase _ f yy]
    have h : (∑ i ∈ U, f i) + (∑ i ∈ G ∪ H, f i) = ∑ i ∈ T, f i := sum_sdiff sub
    rw [sum_union disj] at h
    linarith only [eq, h]
  have rows (i : V) : 1 ≤ pay D a i x + pay D a i y +
      (∑ j ∈ G, pay D a i j) + (∑ j ∈ H, pay D a i j) + ∑ j ∈ U, pay D a i j := by
    rw [← split_sum]
    simpa only [pay, outN, sum_filter] using load i
  have urows (i : V) (hi : i ∈ U) : 1 ≤
      (∑ j ∈ G, pay D a i j) + (∑ j ∈ H, pay D a i j) + ∑ j ∈ U, pay D a i j := by
    obtain ⟨ht, nh⟩ := mem_sdiff.mp hi
    have ix := (mem_erase.mp (mem_erase.mp ht).2).1
    have ny : ¬ D i y := fun h => nh (mem_union.mpr (Or.inr (mem_erase.mpr ⟨ix, mem_inN.mpr h⟩)))
    have nx : ¬ D i x := fun h => nh (mem_union.mpr
      (Or.inl (mem_sdiff.mpr ⟨mem_inN.mpr h, fun e => ny (mem_inN.mp e)⟩)))
    simpa only [pay, nx, ny, ↓reduceIte, zero_add] using rows i
  have yrow : 1 ≤ ∑ j ∈ U, pay D a y j := by
    have zg : ∑ j ∈ G, pay D a y j = 0 := sum_eq_zero fun j hj =>
      by simp [pay, isQFree_no_tri (by decide) hf (gx j hj) xy]
    have zh : ∑ j ∈ H, pay D a y j = 0 := sum_eq_zero fun j hj =>
      by simp [pay, isQFree_asym (by decide) hf (hy j hj)]
    have h := rows y
    rw [zg, zh] at h
    simpa [pay, irr y, yx] using h
  have xrow : 1 ≤ a y + (∑ j ∈ H, a j) - (∑ j ∈ R, a j) + ∑ j ∈ U, pay D a x j := by
    have zg : ∑ j ∈ G, pay D a x j = 0 := sum_eq_zero fun j hj =>
      by simp [pay, isQFree_asym (by decide) hf (gx j hj)]
    have zr : ∑ j ∈ R, pay D a x j = 0 := sum_eq_zero fun j hj => by
      have jx := mem_inN.mp (mem_inter.mp hj).1
      simp [pay, isQFree_asym (by decide) hf jx]
    have bound := max_pay (D := D) pos x (H \ R)
    have cut_pay := sum_sdiff subR (f := pay D a x)
    have cut_mass := sum_sdiff subR (f := a)
    have h := rows x
    rw [zg, show pay D a x x = 0 by simp [pay, irr], show pay D a x y = a y by simp [pay, xy]] at h
    linarith only [bound, cut_pay, cut_mass, zr, h]
  have nonempty : U.Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no, sum_empty] at yrow
    norm_num at yrow
  let g := ∑ j ∈ G, a j
  let h := ∑ j ∈ H, a j
  let u := ∑ j ∈ U, a j
  let r := ∑ j ∈ R, a j
  have gn : 0 ≤ g := sum_nonneg fun i _ => (pos i).le
  have hn : 0 ≤ h := sum_nonneg fun i _ => (pos i).le
  have gbound := mul_le_mul_of_nonneg_left xrow gn
  have hbound := mul_le_mul_of_nonneg_left yrow hn
  have bound := untouched_bound hf pos G H U gx hy urows
  change 2 * (u + g * _ + h * _) + (∑ j ∈ U, a j ^ 2) ≤ 2 * u * (g + h) + u ^ 2 at bound
  change g * 1 ≤ g * (a y + h - r + _) at gbound
  change h * 1 ≤ h * _ at hbound
  have sum : (∑ j, a j) - a x - a y = g + h + u := by
    unfold g h u
    linarith only [split_sum a]
  refine ⟨sum_pos (fun i _ => sq_pos_of_pos (pos i)) nonempty, ?_⟩
  change ((∑ j, a j) - a x - a y) * (2 - ((∑ j, a j) - a x - a y)) +
    g ^ 2 + h ^ 2 + 2 * g * r + (∑ j ∈ U, a j ^ 2) ≤ 2 * g * a y
  rw [sum]
  linarith only [bound, gbound, hbound]

/-- At a heavy adjacent pair x → y, the price of y exceeds the
combined prices of all its other parents plus all common parents. -/
theorem adjacent_price (hf : IsQFree D 3) (pos : ∀ i, 0 < a i)
    (load : ∀ i, 1 ≤ ∑ j ∈ outN D i, a j) {x y : V} (xy : D x y)
    (heavy : ∑ j, a j ≤ a x + a y + 2) :
    (∑ i ∈ (inN D y).erase x, a i) + (∑ i ∈ inN D x ∩ inN D y, a i) < a y := by
  obtain ⟨diag, bound⟩ := adjacent_deficit hf pos load xy
  have ne : x ≠ y := by intro h; subst y; exact isQFree_irrefl (by decide) hf x xy
  have total : a x + a y ≤ ∑ j, a j := by
    rw [← sum_pair ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => (pos j).le)
  have mass := mul_nonneg (show 0 ≤ (∑ j, a j) - a x - a y by linarith)
    (show 0 ≤ 2 - ((∑ j, a j) - a x - a y) by linarith)
  let g := ∑ i ∈ inN D x \ inN D y, a i
  have gn : 0 ≤ g := sum_nonneg fun i _ => (pos i).le
  by_contra! bad
  have cost := mul_le_mul_of_nonneg_left bad gn
  have diff := sq_nonneg (g - ∑ i ∈ (inN D y).erase x, a i)
  unfold g at cost diff
  linarith only [mass, diag, bound, cost, diff]

end PairSelection

namespace UnitLoads

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D] {a b : V → ℝ}

/-- Every pair that pays for reducing the cutoff from three to two
must be joined by an arc. -/
theorem First.nonadjacent_price (F : First D 3 a) {x y : V} (ne : x ≠ y)
    (nxy : ¬ D x y) (nyx : ¬ D y x) : a x + a y + 2 < ∑ i, a i :=
  PairSelection.independent_pair F.free F.pos (by simpa using F.fits.1) F.fits.2 ne nxy nyx

theorem Tight.nonadjacent_price (T : Tight D 3 a b) {x y : V} (ne : x ≠ y)
    (nxy : ¬ D x y) (nyx : ¬ D y x) : a x + a y + 2 < ∑ i, a i :=
  T.right.nonadjacent_price ne nxy nyx

theorem Tight.nonadjacent_dual_price (T : Tight D 3 a b) {x y : V} (ne : x ≠ y)
    (nxy : ¬ D x y) (nyx : ¬ D y x) : b x + b y + 2 < ∑ i, b i :=
  T.left.nonadjacent_price ne nyx nxy

/-- In particular, two successors of a degree-two row are adjacent.
The same conclusion holds at a degree-two column by reversal. -/
theorem First.two_adjacent [DecidableEq V] (F : First D 3 a) {i x y : V}
    (ne : x ≠ y) (row : outN D i = {x, y}) : D x y ∨ D y x := by
  by_contra! no
  have lt := F.nonadjacent_price ne no.1 no.2
  have hi := F.fits.2 i
  rw [row, sum_pair ne] at hi
  have total : ∑ j, a j ≤ 3 := by simpa using F.fits.1
  linarith

/-- Vertices whose price pays for at least half the required deletion. -/
def heavyHeads (a : V → ℝ) : Finset V :=
  univ.filter fun i => ∑ j, a j ≤ 2 * a i + 2

lemma mem_heavyHeads {i : V} : i ∈ heavyHeads a ↔ ∑ j, a j ≤ 2 * a i + 2 := by
  simp [heavyHeads]

/-- The later of the two targets is the one reached from the other. -/
def lateHead (D : V → V → Prop) [DecidableRel D] [DecidableEq V] (i y : V) : Prop :=
  ∃ x, D x y ∧ outN D i = {x, y}

namespace First

variable [DecidableEq V] (F : First D 3 a)
include F

theorem adjacent_price {x y : V} (xy : D x y) (heavy : ∑ j, a j ≤ a x + a y + 2) :
    (∑ i ∈ (inN D y).erase x, a i) + (∑ i ∈ inN D x ∩ inN D y, a i) < a y :=
  PairSelection.adjacent_price F.free F.pos F.fits.2 xy heavy

/-- A common predecessor of a heavy pair costs twice its price at
the later head, once in each term of the adjacent-pair estimate. -/
theorem common_price {i x y : V} (ix : D i x) (iy : D i y) (xy : D x y)
    (heavy : ∑ j, a j ≤ a x + a y + 2) : 2 * a i < a y := by
  have ne : i ≠ x := by intro h; subst i; exact isQFree_irrefl (by decide) F.free _ ix
  have h1 : a i ≤ ∑ j ∈ (inN D y).erase x, a j :=
    single_le_sum (fun j _ => (F.pos j).le) (mem_erase.mpr ⟨ne, mem_inN.mpr iy⟩)
  have h2 : a i ≤ ∑ j ∈ inN D x ∩ inN D y, a j :=
    single_le_sum (fun j _ => (F.pos j).le) (mem_inter.mpr ⟨mem_inN.mpr ix, mem_inN.mpr iy⟩)
  linarith only [h1, h2, F.adjacent_price xy heavy]

theorem late_doubles {i y : V} (e : lateHead D i y) : 2 * a i < a y := by
  obtain ⟨x, xy, row⟩ := e
  have ne : x ≠ y := by intro h; subst x; exact isQFree_irrefl (by decide) F.free _ xy
  have hi := F.fits.2 i
  rw [row, sum_pair ne] at hi
  have total : ∑ j, a j ≤ 3 := by simpa using F.fits.1
  exact F.common_price (mem_outN.mp (by simp [row])) (mem_outN.mp (by simp [row]))
    xy (by linarith only [hi, total])

theorem late_exists {i : V} (size : (outN D i).card = 2) :
    ∃ y, lateHead D i y ∧ ∃ z ∈ heavyHeads a, D i z := by
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (by omega : 1 < (outN D i).card)
  have row : outN D i = {x, y} := Eq.symm (eq_of_subset_of_card_le
    (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [size, ne]))
  have hi := F.fits.2 i
  rw [row, sum_pair ne] at hi
  have total : ∑ j, a j ≤ 3 := by simpa using F.fits.1
  have hit : ∃ z ∈ heavyHeads a, D i z := by
    rcases le_total (a x) (a y) with le | le
    · exact ⟨y, mem_heavyHeads.mpr (by linarith only [total, hi, le]), mem_outN.mp hy⟩
    exact ⟨x, mem_heavyHeads.mpr (by linarith only [total, hi, le]), mem_outN.mp hx⟩
  rcases F.two_adjacent ne row with e | e
  · exact ⟨y, ⟨x, e, row⟩, hit⟩
  exact ⟨x, ⟨y, e, row.trans (pair_comm x y)⟩, hit⟩

/-- The price grows geometrically along any chain of later heads. -/
theorem late_growth {i j : V} {n : ℕ} (w : hasWalk (lateHead D) n i j) :
    (2 : ℝ) ^ n * a i ≤ a j ∧ (0 < n → (2 : ℝ) ^ n * a i < a j) := by
  induction n generalizing i with
  | zero =>
    change i = j at w
    subst i
    simp
  | succ n ih =>
    obtain ⟨z, e, path⟩ := w
    have lt := mul_lt_mul_of_pos_left (F.late_doubles e) (by positivity : (0 : ℝ) < 2 ^ n)
    rw [pow_succ, mul_assoc]
    have h := lt.trans_le (ih path).1
    exact ⟨h.le, fun _ => h⟩

theorem no_late_cycle {i : V} {n : ℕ} (hn : 0 < n) (w : hasWalk (lateHead D) n i i) :
    False := by
  have le : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  exact ((F.late_growth w).2 hn).not_ge (by simpa using mul_le_mul_of_nonneg_right le (F.pos i).le)

theorem two_light {i : V} (size : (outN D i).card = 2) : i ∉ heavyHeads a := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨y, e, _⟩ := F.late_exists size
  intro hi
  have cap : a y + 2 < ∑ j, a j := by
    have h := F.price y
    norm_num at h
    exact h
  linarith only [cap, F.late_doubles e, mem_heavyHeads.mp hi]

omit [DecidableEq V] in
lemma heavy_adjacent {x y : V} (hx : x ∈ heavyHeads a) (hy : y ∈ heavyHeads a)
    (ne : x ≠ y) : D x y ∨ D y x := by
  by_contra! no
  linarith only [mem_heavyHeads.mp hx, mem_heavyHeads.mp hy,
    F.nonadjacent_price ne no.1 no.2]

omit [DecidableEq V] in
/-- Any three heavy vertices form a transitive triangle. The common
predecessor would already cost more than the last vertex can pay. -/
theorem heavy_card : (heavyHeads a).card ≤ 2 := by
  classical
  by_contra! big
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp (by omega : 1 < (heavyHeads a).card)
  obtain ⟨z, hz, nz⟩ := exists_mem_notMem_of_card_lt_card (s := {x, y}) (t := heavyHeads a)
    (by rw [card_insert_of_notMem (by simpa using xy), card_singleton]; exact big)
  have zx : z ≠ x := fun e => nz (mem_insert.mpr (Or.inl e))
  have zy : z ≠ y := fun e => nz (mem_insert_of_mem (mem_singleton.mpr e))
  have : Nonempty V := ⟨x⟩
  have fork (r s t : V) (hr : r ∈ heavyHeads a) (hs : s ∈ heavyHeads a) (ht : t ∈ heavyHeads a)
      (rs : D r s) (rt : D r t) (st : D s t) : False := by
    have sum : ∑ j, a j ≤ a s + a t + 2 := by
      linarith only [mem_heavyHeads.mp hs, mem_heavyHeads.mp ht]
    have cap : a t + 2 < ∑ j, a j := by
      have h := F.price t
      norm_num at h
      exact h
    linarith only [cap, F.common_price rs rt st sum, mem_heavyHeads.mp hr]
  have turn (r s t : V) (hr : r ∈ heavyHeads a) (hs : s ∈ heavyHeads a) (ht : t ∈ heavyHeads a)
      (rt : r ≠ t) (st : s ≠ t) (rs : D r s) : False := by
    rcases F.heavy_adjacent hr ht rt with e | e
    · rcases F.heavy_adjacent hs ht st with d | d
      · exact fork r s t hr hs ht rs e d
      exact fork r t s hr ht hs e rs d
    rcases F.heavy_adjacent hs ht st with d | d
    · exact isQFree_no_tri (by decide) F.free rs d e
    exact fork t r s ht hr hs e d rs
  rcases F.heavy_adjacent hx hy xy with e | e
  · exact turn x y z hx hy hz zx.symm zy.symm e
  exact turn y x z hy hx hz zy.symm zx.symm e

end First

/-- Exact incoming prices bound the mass of all rows reaching any
fixed set of targets. -/
theorem Tight.mass_of_hits (T : Tight D 3 a b) (H S : Finset V)
    (hits : ∀ i ∈ S, ∃ j ∈ H, D i j) : ∑ i ∈ S, b i ≤ (H.card : ℝ) := by
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ H, if D i j then b i else 0 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨j, hj, e⟩ := hits i hi
      have h := single_le_sum (f := fun z => if D i z then b i else 0)
        (fun z _ => by split <;> first | exact (T.left.pos i).le | exact le_rfl) hj
      simpa [e] using h
    _ = ∑ j ∈ H, ∑ i ∈ S, if D i j then b i else 0 := sum_comm
    _ ≤ ∑ j ∈ H, ∑ i ∈ inN D j, b i := by
      refine sum_le_sum fun j _ => ?_
      rw [inN, sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (fun i _ _ => by split <;> first | exact (T.left.pos i).le | exact le_rfl)
    _ = _ := by simp [T.col]

/-- Rows of degree two carry strictly less than two units of the
reverse price. If both possible heavy heads are present, one points
to the other and pays part of the two units itself. -/
theorem Tight.two_row_mass (T : Tight D 3 a b) :
    ∑ i ∈ univ.filter (fun i => (outN D i).card = 2), b i < 2 := by
  classical
  let H := heavyHeads a
  let R := univ.filter fun i => (outN D i).card = 2
  have cover := T.mass_of_hits H
  have hits (i : V) (hi : i ∈ R) : ∃ j ∈ H, D i j := by
    obtain ⟨_, _, h⟩ := T.right.late_exists (mem_filter.mp hi).2
    exact h
  have two := T.right.heavy_card
  change H.card ≤ 2 at two
  change ∑ i ∈ R, b i < 2
  by_cases small : H.card < 2
  · exact (cover R hits).trans_lt (by exact_mod_cast small)
  obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (by omega : 1 < H.card)
  obtain ⟨u, hu, v, hv, e⟩ : ∃ u ∈ H, ∃ v ∈ H, D u v := by
    rcases T.right.heavy_adjacent hx hy ne with edge | edge
    · exact ⟨x, hx, y, hy, edge⟩
    exact ⟨y, hy, x, hx, edge⟩
  have miss : u ∉ R := fun h => T.right.two_light (mem_filter.mp h).2 hu
  have enlarged : ∀ i ∈ insert u R, ∃ j ∈ H, D i j := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact ⟨_, hv, e⟩
    exact hits i h
  have le := cover _ enlarged
  rw [sum_insert miss] at le
  linarith only [le, T.left.pos u, show (H.card : ℝ) ≤ 2 by exact_mod_cast two]

/-- A last heavy vertex and all its successors have degree at least
three. No successor can itself be heavy. -/
theorem First.last_heavy (F : First D 3 a) (nonempty : (heavyHeads a).Nonempty) :
    ∃ y ∈ heavyHeads a, (∀ v ∈ heavyHeads a, v = y ∨ D v y) ∧
      (∀ v ∈ outN D y, v ∉ heavyHeads a) ∧
      (∀ v ∈ heavyHeads a, 3 ≤ (outN D v).card) ∧
      (∀ v ∈ outN D y, 3 ≤ (outN D v).card) := by
  classical
  have hcard := F.heavy_card
  have last : ∃ y ∈ heavyHeads a, ∀ v ∈ heavyHeads a, v = y ∨ D v y := by
    by_cases one : (heavyHeads a).card ≤ 1
    · obtain ⟨y, hy⟩ := nonempty
      exact ⟨y, hy, fun v hv => Or.inl (card_le_one.mp one _ hv _ hy)⟩
    obtain ⟨x, hx, y, hy, ne⟩ := one_lt_card.mp (by omega : 1 < (heavyHeads a).card)
    have pair : heavyHeads a = {x, y} := Eq.symm (eq_of_subset_of_card_le
      (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [ne]; exact hcard))
    rcases F.heavy_adjacent hx hy ne with e | e
    · refine ⟨y, hy, fun v hv => ?_⟩
      rw [pair, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inr e
      exact Or.inl rfl
    refine ⟨x, hx, fun v hv => ?_⟩
    rw [pair, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    exact Or.inr e
  obtain ⟨y, hy, final⟩ := last
  have : Nonempty V := ⟨y⟩
  refine ⟨y, hy, final, ?_, ?_, ?_⟩
  · intro v hv high
    have e := mem_outN.mp hv
    rcases final v high with eq | back
    · subst v; exact isQFree_irrefl (by decide) F.free _ e
    exact isQFree_asym (by decide) F.free e back
  · intro v hv
    by_contra! small
    exact F.two_light (le_antisymm (by omega) (F.branch v)) hv
  intro v hv
  by_contra! small
  have e := mem_outN.mp hv
  obtain ⟨_, _, z, hz, vz⟩ := F.late_exists (le_antisymm (by omega) (F.branch v))
  rcases final z hz with eq | back
  · subst z; exact isQFree_asym (by decide) F.free e vz
  exact isQFree_no_tri (by decide) F.free e vz back

/-- There are at least four high-degree rows. The presence of a
second heavy head raises the lower bound to five. -/
theorem First.high_rows [Nonempty V] (F : First D 3 a) :
    max 1 (heavyHeads a).card + 3 ≤ (univ.filter fun v => 3 ≤ (outN D v).card).card := by
  classical
  let L := univ.filter fun v => 3 ≤ (outN D v).card
  by_cases ne : (heavyHeads a).Nonempty
  · obtain ⟨y, hy, _, outside, high, beyond⟩ := F.last_heavy ne
    have sub : heavyHeads a ∪ outN D y ⊆ L := union_subset
      (fun v hv => mem_filter.mpr ⟨mem_univ _, high v hv⟩)
      (fun v hv => mem_filter.mpr ⟨mem_univ _, beyond v hv⟩)
    have disj : Disjoint (heavyHeads a) (outN D y) := disjoint_left.mpr fun v h hv => outside v hv h
    have bound := card_le_card sub
    rw [card_union_of_disjoint disj] at bound
    have := high y hy
    have := card_pos.mpr ne
    change _ ≤ L.card
    omega
  have none := not_nonempty_iff_eq_empty.mp ne
  have all : L = univ := by
    apply eq_univ_iff_forall.mpr
    intro v
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra! small
    obtain ⟨_, _, z, hz, _⟩ := F.late_exists (le_antisymm (by omega) (F.branch v))
    rw [none] at hz
    exact notMem_empty _ hz
  change _ ≤ L.card
  rw [all, none, card_empty, card_univ]
  have := F.order
  omega

/-- The forward price of the degree-two rows is at most half the
total. At least one of the two price vectors assigns them at most one
unit, independently of the order of the support. -/
theorem Tight.two_row_split (T : Tight D 3 a b) :
    let R := univ.filter fun i => (outN D i).card = 2
    2 * (∑ i ∈ R, a i) ≤ (∑ i, a i) ∧
      ((∑ i ∈ R, a i) ≤ 1 ∨ (∑ i ∈ R, b i) ≤ 1) := by
  classical
  let H := heavyHeads a
  let R := univ.filter fun i => (outN D i).card = 2
  have hits (i : V) (hi : i ∈ R) : ∃ j ∈ H, D i j := by
    obtain ⟨_, _, h⟩ := T.right.late_exists (mem_filter.mp hi).2
    exact h
  by_cases ne : H.Nonempty
  swap
  · have emp : R = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi =>
      by obtain ⟨z, hz, _⟩ := hits i hi; exact ne ⟨z, hz⟩)
    have total : 0 ≤ ∑ i, a i := sum_nonneg fun i _ => (T.right.pos i).le
    change 2 * (∑ i ∈ R, a i) ≤ _ ∧ ((∑ i ∈ R, a i) ≤ _ ∨ _)
    rw [emp, sum_empty]
    exact ⟨by linarith, Or.inl (by norm_num)⟩
  obtain ⟨y, hy, _, outside, high, beyond⟩ := T.right.last_heavy ne
  have disj : Disjoint R (H ∪ outN D y) := by
    apply disjoint_left.mpr
    intro v hv hu
    have two := (mem_filter.mp hv).2
    rcases mem_union.mp hu with h | h
    · have := high v h; omega
    have := beyond v h; omega
  have disj' : Disjoint H (outN D y) := disjoint_left.mpr fun v h hv => outside v hv h
  have cap := sum_le_sum_of_subset_of_nonneg (subset_univ (R ∪ (H ∪ outN D y)))
    (fun v _ _ => (T.right.pos v).le)
  rw [sum_union disj, sum_union disj', T.row] at cap
  have ybound := single_le_sum (f := a) (fun v _ => (T.right.pos v).le) (show y ∈ H from hy)
  have scale := mem_heavyHeads.mp hy
  refine ⟨?_, ?_⟩
  · change 2 * (∑ i ∈ R, a i) ≤ _
    linarith only [cap, ybound, scale]
  by_cases one : H.card ≤ 1
  · exact Or.inr ((T.mass_of_hits H R hits).trans (by exact_mod_cast one))
  obtain ⟨u, hu, v, hv, diff⟩ := one_lt_card.mp (by omega : 1 < H.card)
  have pair : a u + a v ≤ ∑ i ∈ H, a i := by
    rw [← sum_pair diff]
    exact sum_le_sum_of_subset_of_nonneg
      (insert_subset hu (singleton_subset_iff.mpr hv)) (fun i _ _ => (T.right.pos i).le)
  left
  change (∑ i ∈ R, a i) ≤ 1
  linarith only [cap, pair, mem_heavyHeads.mp hu, mem_heavyHeads.mp hv]

end UnitLoads

end
end LeanCH.DirectCapstone

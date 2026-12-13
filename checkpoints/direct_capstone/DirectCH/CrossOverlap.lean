import checkpoints.direct_capstone.DirectCH.CrossPayment

/-! # Only the overlap of complementary maximum cuts can contribute -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section


namespace CrossCut
variable {V : Type*} [Fintype V] [DecidableEq V]
    {P Q : V → V → Prop} [DecidableRel P] [DecidableRel Q]
    {S E X Y U : Finset (V × V)} {w b c d : V → ℝ}

/-- A maximum deficit cut in each row. -/
structure Best (P : V → V → Prop) [DecidableRel P] (S E : Finset (V × V))
    (w : V → ℝ) (X : Finset (V × V)) (b : V → ℝ) : Prop where
  sub : X ⊆ S
  cap : TwoPrices P S E w w b
  tight : ∀ i, (∑ j ∈ rowSet X i, w j) = (∑ j ∈ targets P E i (rowSet X i), w j) + b i

theorem best_exists (P : V → V → Prop) [DecidableRel P] (S E : Finset (V × V)) (w : V → ℝ) :
    ∃ X b, Best P S E w X b := by
  let score (i) (T : Finset V) := (∑ j ∈ T, w j) - ∑ j ∈ targets P E i T, w j
  have best (i) : ∃ T ⊆ rowSet S i, ∀ J ⊆ rowSet S i, score i J ≤ score i T := by
    obtain ⟨U, hu, mx⟩ := exists_max_image (rowSet S i).powerset (score i)
      ⟨∅, mem_powerset.mpr (empty_subset _)⟩
    exact ⟨U, mem_powerset.mp hu, fun J h => mx J (mem_powerset.mpr h)⟩
  choose f sub eq using best
  let T := univ.filter fun p : V × V => p.2 ∈ f p.1
  have row (i) : rowSet T i = f i := by ext; simp [row_mem, T]
  refine ⟨T, fun i => score i (f i), ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ h
    exact row_mem.mp (sub i (mem_filter.mp h).2)
  · exact fun i J h => sub_le_iff_le_add'.mp (eq i J h)
  intro i
  rw [row]
  unfold score
  ring

theorem Best.total (h : Best P S E w X b) :
    pairMass w X = pairMass w (ends P E X) + budget w b := by
  have row (i) : rowSet (ends P E X) i = targets P E i (rowSet X i) := by
    ext
    simp only [row_mem, mem_targets, mem_ends]
  rw [pair_rows, pair_rows, budget]
  simp_rw [row, h.tight, mul_add, sum_add_distrib]

/-- Cutting the source prices can only reduce the cost of the part
outside a maximizing family. -/
theorem Best.discount {p : V → ℝ} (low : ∀ i, p i ≤ w i) (h : Best P S E w X b) (nn : ∀ i, 0 ≤ w i) (us : U ⊆ S)
    (cost : TwoPrices P (U ∩ X) E w p c) : TwoPrices P U E w p c := by
  intro i T st
  let R := rowSet X i
  let f := targets P E i
  have a := h.cap i (T ∪ R) (union_subset
    (fun _ e => row_mem.mpr (us (row_mem.mp (st e))))
    (fun _ e => row_mem.mpr (h.sub (row_mem.mp e))))
  have z := cost i (T ∩ R) (fun _ e => row_mem.mpr (mem_inter.mpr
    ⟨row_mem.mp (st (mem_inter.mp e).1), row_mem.mp (mem_inter.mp e).2⟩))
  have inc : f (T ∩ R) ⊆ f T ∩ f R := by
    intro j hj
    obtain ⟨m, k, hk, e⟩ := mem_targets.mp hj
    exact mem_inter.mpr ⟨mem_targets.mpr ⟨m, k, (mem_inter.mp hk).1, e⟩,
      mem_targets.mpr ⟨m, k, (mem_inter.mp hk).2, e⟩⟩
  have un : f (T ∪ R) = f T ∪ f R := by
    ext
    simp only [f, mem_union, mem_targets]
    grind
  change (∑ j ∈ T ∪ R, w j) ≤ (∑ j ∈ f (T ∪ R), w j) + b i at a
  rw [un] at a
  have add (A B : Finset V) : (∑ j ∈ A ∪ B, w j) + (∑ j ∈ A ∩ B, w j) =
      (∑ j ∈ A, w j) + ∑ j ∈ B, w j := sum_union_inter
  have le := sum_le_sum_of_subset_of_nonneg inc (f := w) (fun j _ _ => nn j)
  change (∑ j ∈ T, p j) ≤ (∑ j ∈ f T, w j) + c i
  change (∑ j ∈ T ∩ R, p j) ≤ (∑ j ∈ f (T ∩ R), w j) + c i at z
  have tight : (∑ j ∈ R, w j) = (∑ j ∈ f R, w j) + b i := h.tight i
  have loss := sum_le_sum (s := T \ R) (fun j _ => low j)
  linarith only [a, z, tight, le, add T R, add (f T) (f R), loss,
    sum_inter_add_sum_sdiff T R p, sum_inter_add_sum_sdiff T R w]

/-- The worst deficit on a restricted family occurs inside its
intersection with any maximizing family. -/
theorem Best.restrict (h : Best P S E w X b) (nn : ∀ i, 0 ≤ w i) (us : U ⊆ S)
    (cost : TwoPrices P (U ∩ X) E w w c) : TwoPrices P U E w w c :=
  h.discount (fun _ => le_rfl) nn us cost

omit [Fintype V] [DecidableEq V] in
private lemma twice (S : Finset (V × V)) : flipSet (flipSet S) = S := by
  ext ⟨i, j⟩
  rw [flip_mem, flip_mem]

omit [Fintype V] [DecidableEq V] in
private lemma mass (w : V → ℝ) (S : Finset (V × V)) : pairMass w (flipSet S) = pairMass w S :=
  flip_mass w w S

omit [Fintype V] [DecidableEq V] in
private lemma flip_sub (s : X ⊆ S) : flipSet X ⊆ flipSet S :=
  fun ⟨_, _⟩ h => flip_mem.mpr (s (flip_mem.mp h))

theorem compare (nn : ∀ i, 0 ≤ w i)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → P j k → Q l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (x : Best P S E w X b)
    (y : TwoPrices (revAdj P) (flipSet S) (flipSet E) w w c)
    (back : TwoPrices (revAdj Q) (flipSet X) E w w d) :
    pairMass w S + budget w b ≤ pairMass w E + budget w c + budget w d := by
  have corn (j i l k : V) (ij : (j, i) ∈ flipSet X) (kl : (l, k) ∈ flipSet S)
      (li : revAdj Q i l) (jk : revAdj P k j) :
      (j, l) ∈ E ∧ (i, k) ∈ ends P E X := by
    obtain ⟨a, z⟩ := diag i j k l (x.sub (flip_mem.mp ij)) (flip_mem.mp kl) jk li
    exact ⟨z, mem_ends.mpr ⟨a, j, flip_mem.mp ij, jk⟩⟩
  have le := bound nn nn nn back y corn
  rw [flip_mass, flip_mass] at le
  change pairMass w X + pairMass w S ≤ pairMass w E + pairMass w (ends P E X) + budget w d + budget w c at le
  linarith only [le, x.total]

variable {Z W : Finset (V × V)} {f g h : V → ℝ}

/-- When both directions are added, the two full deficit budgets
cancel. Only the restricted costs on complementary intersections remain. -/
theorem overlap (nn : ∀ i, 0 ≤ w i)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → P j k → Q l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (x : Best P S E w X b) (y : Best (revAdj P) (flipSet S) (flipSet E) w Y c)
    (z : Best Q S (flipSet E) w Z f) (v : Best (revAdj Q) (flipSet S) E w W g)
    (left : TwoPrices (revAdj Q) (flipSet X ∩ W) E w w d)
    (right : TwoPrices Q (flipSet Y ∩ Z) (flipSet E) w w h) :
    2 * (pairMass w S - pairMass w E) ≤ budget w d + budget w h := by
  have one := compare nn diag x y.cap (v.restrict nn (flip_sub x.sub) left)
  have rev (l k j i : V) (kl : (l, k) ∈ flipSet S) (ij : (j, i) ∈ flipSet S)
      (jk : revAdj P k j) (li : revAdj Q i l) :
      (l, j) ∈ flipSet E ∧ (k, i) ∈ flipSet E := by
    obtain ⟨m, n⟩ := diag i j k l (flip_mem.mp ij) (flip_mem.mp kl) jk li
    exact ⟨flip_mem.mpr n, flip_mem.mpr m⟩
  have sub := flip_sub y.sub
  rw [twice] at sub
  have cap : TwoPrices (revAdj (revAdj P)) (flipSet (flipSet S)) (flipSet (flipSet E))
      w w b := by
    rw [twice, twice]
    exact x.cap
  have two := compare nn rev y cap (z.restrict nn sub right)
  rw [mass, mass] at two
  linarith only [one, two]

private lemma empty_cost (P : V → V → Prop) [DecidableRel P] (E : Finset (V × V))
    (w : V → ℝ) : TwoPrices P ∅ E w w (fun _ => 0) := by
  intro i T sub
  have eq : T = ∅ := eq_empty_of_forall_notMem fun _ h => notMem_empty _ (row_mem.mp (sub h))
  simp [eq, targets]

theorem disjoint_bound (nn : ∀ i, 0 ≤ w i)
    (diag : ∀ i j k l, (i, j) ∈ S → (k, l) ∈ S → P j k → Q l i →
      (i, k) ∈ E ∧ (j, l) ∈ E)
    (x : Best P S E w X b) (y : Best (revAdj P) (flipSet S) (flipSet E) w Y c)
    (z : Best Q S (flipSet E) w Z f) (v : Best (revAdj Q) (flipSet S) E w W g)
    (left : Disjoint (flipSet X) W) (right : Disjoint (flipSet Y) Z) :
    pairMass w S ≤ pairMass w E := by
  have a := empty_cost (revAdj Q) E w
  have r := empty_cost Q (flipSet E) w
  rw [← disjoint_iff_inter_eq_empty.mp left] at a
  rw [← disjoint_iff_inter_eq_empty.mp right] at r
  have le := overlap nn diag x y z v a r
  simp only [budget, mul_zero, sum_const_zero, add_zero] at le
  linarith only [le]

open scoped Classical
open UnitLoads
variable {D : V → V → Prop} [DecidableRel D] {q t : ℕ}

private lemma band_flip (ht : t ∈ positions q) :
    flipSet (band D q t) = band D q (q - 1 - t) := by
  have h := positions_mem.mp ht
  ext ⟨i, j⟩
  rw [flip_mem, band_mem, band_mem, show q - 1 - t + 1 = q - t by omega,
    show q - (q - 1 - t) = t + 1 by omega, mem_gaps, mem_gaps]
  grind

/-- Compare a forward cut with the reverse cut at the complementary
separation, writing reverse arcs with head first. -/
def Split (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) : Prop :=
  ∀ t ∈ positions q, ∃ X W b g,
    Best (hasWalk D t) (arrows D) (band D q t) w X b ∧
    Best (revAdj (hasWalk D (q - 1 - t))) (flipSet (arrows D)) (band D q t) w W g ∧
    Disjoint (flipSet X) W

theorem Split.small [Nonempty V] (split : Split D q w) (free : IsQFree D q)
    (hq : 3 ≤ q) (pos : ∀ i, 0 < w i) :
    ∃ i, w i + q * (∑ j ∈ outN D i, w j) ≤ ∑ j, w j := by
  have nn (i) := (pos i).le
  have each (t) (ht : t ∈ positions q) : pairMass w (arrows D) ≤ pairMass w (band D q t) := by
    obtain ⟨X, W, _, _, x, v, left⟩ := split t ht
    have ht' := positions_mem.mp ht
    obtain ⟨Z, Y, _, _, z, y, right⟩ :=
      split (q - 1 - t) (positions_mem.mpr ⟨by omega, by omega⟩)
    rw [show q - 1 - (q - 1 - t) = t by omega] at y
    rw [← band_flip ht] at z y
    apply disjoint_bound nn (band_corners free ht) x y z v left
    exact disjoint_left.mpr fun ⟨i, j⟩ a b =>
      disjoint_left.mp right (flip_mem.mpr b) (flip_mem.mp a)
  have le := (sum_le_sum each).trans (bands_mass free nn)
  rw [sum_const, nsmul_eq_mul, positions_card] at le
  exact small_of_density le free hq pos

theorem exclude_split [Nonempty V] (first : ShiftFirst D q)
    (split : Split D q (weights D q)) : False := by
  obtain ⟨i, h⟩ := split.small first.free first.hq (weights_positive first)
  have eq : weights D q i + q * (∑ j ∈ outN D i, weights D q j) - (∑ j, weights D q j) = 1 :=
    first.row_sum i
  linarith only [eq, h]

end CrossCut

end
end LeanCH.DirectCapstone.SquareRate

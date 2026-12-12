import checkpoints.direct_capstone.DirectCH.SquareMass

/-! # Rotating directed squares through a dense family of nonedges

Take the two remaining vertices of a directed square as the next
opposite pair. In the unit-load range there is a nonempty family
in which every pair has many choices that remain in the family.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads.SquareCount
open Finset
noncomputable section

private lemma retain {I : Type*} [DecidableEq I] (B : Finset I) (w : I → ℝ)
    (nn : ∀ i, 0 ≤ w i) (L : I → Finset I) (swap : ∀ i j, j ∈ L i ↔ i ∈ L j)
    (loop : ∀ i, i ∉ L i) (t : ℝ)
    (high : 2 * t * (∑ i ∈ B, w i) <
      ∑ i ∈ B, w i * ∑ j ∈ B, if j ∈ L i then w j else 0) :
    ∃ S ⊆ B, S.Nonempty ∧ ∀ i ∈ S, t < ∑ j ∈ S ∩ L i, w j := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    have ne : B.Nonempty := by
      by_contra h
      simp [not_nonempty_iff_eq_empty.mp h] at high
    by_cases good : ∀ i ∈ B, t < ∑ j ∈ B ∩ L i, w j
    · exact ⟨B, Subset.rfl, ne, good⟩
    push Not at good
    obtain ⟨i, hi, low⟩ := good
    let R := B.erase i
    let d := fun k => ∑ j ∈ R, if j ∈ L k then w j else 0
    have cut (k : I) : (∑ j ∈ B, if j ∈ L k then w j else 0) =
        d k + if i ∈ L k then w i else 0 := (sum_erase_add _ _ hi).symm
    have small : d i ≤ t := by
      have eq : B ∩ L i = B.filter fun j => j ∈ L i := by ext; simp
      rw [eq, sum_filter, cut, ite_eq_right (loop i), add_zero] at low
      exact low
    have line (k : I) : w k * (∑ j ∈ B, if j ∈ L k then w j else 0) =
        w k * d k + w i * (if k ∈ L i then w k else 0) := by
      rw [cut, mul_add]
      simp only [swap k i]
      split <;> ring
    have erase : 2 * t * (∑ k ∈ R, w k) < ∑ k ∈ R, w k * d k := by
      rw [sum_congr rfl (fun k _ => line k), sum_add_distrib, ← mul_sum, cut, ite_eq_right (loop i),
        add_zero, ← sum_erase_add B w hi, ← sum_erase_add B (fun k => w k * d k) hi] at high
      change 2 * t * ((∑ k ∈ R, w k) + w i) <
        (∑ k ∈ R, w k * d k) + w i * d i + w i * d i at high
      linarith only [high, mul_le_mul_of_nonneg_left small (nn i)]
    obtain ⟨S, h, ne, rows⟩ := ih R (erase_ssubset hi) erase
    exact ⟨S, h.trans (erase_subset _ _), ne, rows⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {a : V → ℝ} {p q r : V × V}

/-- Ordered pairs opposite the two current endpoints, in either order. -/
def moves (D : V → V → Prop) [DecidableRel D] (p : V × V) : Finset (V × V) :=
  (bank D p.1 p.2 ×ˢ bank D p.2 p.1) ∪ (bank D p.2 p.1 ×ˢ bank D p.1 p.2)

lemma mem_moves : q ∈ moves D p ↔
    (q.1 ∈ bank D p.1 p.2 ∧ q.2 ∈ bank D p.2 p.1) ∨
    (q.1 ∈ bank D p.2 p.1 ∧ q.2 ∈ bank D p.1 p.2) := by
  simp only [moves, mem_union, mem_product]

lemma moves_symm : q ∈ moves D p ↔ p ∈ moves D q := by
  simp only [mem_moves, mem_bank]
  tauto

lemma moves_loop (hf : IsQFree D 3) (p : V × V) : p ∉ moves D p := by
  simp [mem_moves, mem_bank, isQFree_irrefl (by decide) hf p.1]

lemma moves_nonedge (hf : IsQFree D 3) (step : q ∈ moves D p) :
    q.2 ∈ nonAdj D q.1 := by
  have h : ∃ i j, q.1 ∈ bank D i j ∧ q.2 ∈ bank D j i := by
    rcases mem_moves.mp step with h | h
    · exact ⟨_, _, h⟩
    · exact ⟨_, _, h⟩
  obtain ⟨_, _, h1, h2⟩ := h
  obtain ⟨ne, no, no', _⟩ := bank_rotation hf h1 h2
  exact mem_filter.mpr ⟨mem_univ _, ne.symm, no, no'⟩

/-- The undirected graph of rotations is triangle-free. -/
theorem moves_no_triangle (hf : IsQFree D 3) (pq : q ∈ moves D p)
    (pr : r ∈ moves D p) : r ∉ moves D q := by
  have h : ∃ i j, q.1 ∈ bank D i j ∧ (r.1 ∈ bank D j i ∨ r.2 ∈ bank D j i) := by
    rcases mem_moves.mp pq with h | h
    · refine ⟨p.1, p.2, h.1, ?_⟩
      rcases mem_moves.mp pr with g | g
      · exact .inr g.2
      · exact .inl g.1
    · refine ⟨p.2, p.1, h.1, ?_⟩
      rcases mem_moves.mp pr with g | g
      · exact .inl g.1
      · exact .inr g.2
  obtain ⟨i, j, hq, hr⟩ := h
  have no (x : V) (hx : x ∈ bank D j i) : ¬ D q.1 x ∧ ¬ D x q.1 :=
    bank_anticomplete hf hq hx
  simp only [mem_moves, mem_bank]
  rcases hr with h | h <;> have := no _ h <;> tauto

/-- Ordered nonedges including both orientations. -/
def missingPairs (D : V → V → Prop) [DecidableRel D] : Finset (V × V) :=
  univ.filter fun p => p.2 ∈ nonAdj D p.1

lemma sum_missingPairs (D : V → V → Prop) [DecidableRel D] (f : V × V → ℝ) :
    (∑ p ∈ missingPairs D, f p) = ∑ x, ∑ y ∈ nonAdj D x, f (x,y) := by
  simp only [missingPairs, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_filter]
  simp

/-- The total weight of all rotations is twice the product of the two
opposite path weights. -/
theorem sum_moves (hf : IsQFree D 3) (a : V → ℝ) (p : V × V) :
    (∑ q ∈ moves D p, a q.1 * a q.2) = 2 * (mass D a p.1 p.2 * mass D a p.2 p.1) := by
  have dis : Disjoint (bank D p.1 p.2 ×ˢ bank D p.2 p.1) (bank D p.2 p.1 ×ˢ bank D p.1 p.2) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp (bank_disjoint hf _ _)
      (mem_product.mp h).1 (mem_product.mp k).1
  rw [moves, sum_union dis, sum_product, sum_product]
  simp only [mass, ← mul_sum, ← sum_mul]
  ring

/-- The family can be traversed indefinitely, with the same weight
guarantee at each step. Both orders of a next pair count. -/
theorem recurrent (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i) (pos : 0 < ∑ i, a i)
    (total : ∑ i, a i ≤ 3) (row : ∀ i, ∑ j ∈ outN D i, a j = 1) :
    ∃ S ⊆ missingPairs D, S.Nonempty ∧
      ∀ p ∈ S, 17 / 168 < ∑ q ∈ S ∩ moves D p, a q.1 * a q.2 := by
  let w := fun p : V × V => a p.1 * a p.2
  have eq (p : V × V) :
      (∑ q ∈ missingPairs D, if q ∈ moves D p then w q else 0) =
        2 * (mass D a p.1 p.2 * mass D a p.2 p.1) := by
    have E : (missingPairs D).filter (· ∈ moves D p) = moves D p := by
      ext q
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, moves_nonedge hf h⟩, h⟩⟩
    rw [← sum_filter, E]
    exact sum_moves hf a p
  apply retain (missingPairs D) w (fun i => mul_nonneg (nn _) (nn _)) (moves D)
    (fun _ _ => moves_symm) (moves_loop hf)
  simp_rw [eq]
  rw [sum_missingPairs, sum_missingPairs]
  have mul (x y : V) : w (x, y) * (2 * (mass D a x y * mass D a y x)) =
      2 * (a x * (a y * (mass D a x y * mass D a y x))) := by unfold w; ring
  simp only [mul, ← mul_sum, w]
  have high := abundant hf nn pos total row
  unfold squares at high
  linarith only [high, nonedge_lt hf pos total row]

/-- Every pair retained by the count has a large product, including
pairs that are reached only after several rotations. -/
theorem retained_product (hf : IsQFree D 3) (nn : ∀ i, 0 ≤ a i)
    {S : Finset (V × V)} (many : 17 / 168 < ∑ q ∈ S ∩ moves D p, a q.1 * a q.2) :
    17 / 336 < mass D a p.1 p.2 * mass D a p.2 p.1 := by
  have le := sum_le_sum_of_subset_of_nonneg (f := fun q : V × V => a q.1 * a q.2)
    (inter_subset_right (s₁ := S) (s₂ := moves D p)) (fun _ _ _ => mul_nonneg (nn _) (nn _))
  rw [sum_moves hf] at le
  linarith only [le, many]

end
end LeanCH.DirectCapstone.UnitLoads.SquareCount

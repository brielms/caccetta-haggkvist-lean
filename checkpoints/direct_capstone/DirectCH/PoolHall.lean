import checkpoints.direct_capstone.DirectCH.PoolContraction

/-! # Complete rectangles on the entire shifted cone -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Pool
open UnitLoads
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop}
    [DecidableRel D] {q : ℕ} {S T : Finset V} {w : V → ℝ}

/-- Collapse S to one vertex. Every outside row only gains.
The new vertex receives the mass of S and can reach all of T. -/
theorem strict_rectangle [Nonempty V] (P : ShiftFirst D q) (pos : ∀ j, 0 < w j)
    (rows : ∀ i, (∑ j, w j) ≤ w i + q * ∑ j ∈ outN D i, w j)
    {v : V} (off : v ∉ S) (strict : (∑ j, w j) < w v + q * ∑ j ∈ outN D v, w j)
    (many : 2 ≤ S.card) (rect : ∀ i ∈ S, ∀ j ∈ T, D i j) :
    (∑ j ∈ S, w j) + q * (∑ j ∈ T, w j) < ∑ j, w j := by
  classical
  let U := Option {i : V // i ∉ S}
  let f : V → U := fun i => if h : i ∈ S then none else some ⟨i, h⟩
  have root : block f none = S := by
    ext i
    by_cases h : i ∈ S <;> simp [mem_block, f, h]
  have onto : Function.Surjective f := by
    rintro (_ | ⟨i, hi⟩)
    · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < S.card by omega)
      exact ⟨j, by simp [f, hj]⟩
    exact ⟨i, by simp [f, hi]⟩
  have sm : Fintype.card U < Fintype.card V := by
    have eq : Fintype.card {i : V // i ∉ S} = Sᶜ.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext
      simp
    unfold U
    rw [Fintype.card_option, eq, card_compl]
    have := card_le_univ S
    omega
  have gain (i : {i : V // i ∉ S}) :
      w i + q * (∑ j ∈ outN D i.val, w j) ≤
        mass f w (some i) + q * ∑ j ∈ hits D f (some i), w j := by
    have eq : block f (some i) = {i.val} := by
      ext j
      by_cases h : j ∈ S
      · have ne : j ≠ i.val := fun e => i.property (e ▸ h)
        simp [mem_block, f, h, ne]
      simp [mem_block, f, h]
      exact ⟨fun he => congrArg Subtype.val (Option.some.inj he),
        fun he => congrArg some (Subtype.ext he)⟩
    have sub : outN D i.val ⊆ hits D f (some i) := by
      intro y hy
      refine mem_hits.mpr ⟨y, rfl, fun x hx => ?_⟩
      have h := mem_block.mpr hx
      rw [eq, mem_singleton] at h
      exact h.symm ▸ mem_outN.mp hy
    rw [mass, eq, sum_singleton]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => (pos j).le)) (Nat.cast_nonneg _)) _
  by_contra! gt
  let _ : Nonempty U := ⟨none⟩
  have pos' (a : U) : 0 < mass f w a := by
    obtain ⟨x, hx⟩ := onto a
    exact sum_pos (fun i _ => pos i) ⟨x, mem_block.mpr hx⟩
  have weak (a : U) : (∑ j, mass f w j) ≤
      mass f w a + q * ∑ b ∈ outN (link D f) a, mass f w b := by
    rw [total, exterior]
    cases a with
    | some i => exact (rows i).trans (gain i)
    | none =>
      have hit : T ⊆ hits D f none := by
        intro j hj
        refine mem_hits.mpr ⟨j, rfl, ?_⟩
        intro x hx
        exact rect x (root ▸ mem_block.mpr hx) j hj
      rw [mass, root]
      exact gt.trans (add_le_add_right (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hit fun j _ _ => (pos j).le) (Nat.cast_nonneg _)) _)
  have le := CrossCut.rigid (P.least _ sm) (by have := P.hq; omega)
    (free P.free f) pos' weak (some ⟨v, off⟩)
  rw [total, exterior] at le
  exact strict.not_ge ((gain ⟨v, off⟩).trans le)

variable [Nonempty V]

/-- The rectangle inequality holds throughout the closed cone of
nonnegative shifted loads, even if some coordinates vanish. -/
theorem rectangle (P : ShiftFirst D q) (nn : ∀ j, 0 ≤ w j)
    (rows : ∀ i, (∑ j, w j) ≤ w i + q * ∑ j ∈ outN D i, w j)
    (many : 2 ≤ S.card) (rect : ∀ i ∈ S, ∀ j ∈ T, D i j) :
    (∑ j ∈ S, w j) + q * (∑ j ∈ T, w j) ≤ ∑ j, w j := by
  by_contra! gt
  let gap := (∑ j ∈ S, w j) + q * (∑ j ∈ T, w j) - ∑ j, w j
  have gp : 0 < gap := sub_pos.mpr gt
  obtain ⟨z, pz, sz⟩ := P.strict
  have zp : 0 < ∑ j, z j := sum_pos (fun j _ => pz j) univ_nonempty
  let r := (∑ j, z j) / gap
  have rp : 0 < r := div_pos zp gp
  let u (i) := z i + r * w i
  have pu (i) : 0 < u i := add_pos_of_pos_of_nonneg (pz i) (mul_nonneg rp.le (nn i))
  have su (i) : (∑ j, u j) < u i + q * ∑ j ∈ outN D i, u j := by
    simp only [u, sum_add_distrib, ← mul_sum]
    linarith only [sz i, mul_le_mul_of_nonneg_left (rows i) rp.le]
  by_cases all : S = univ
  · have ht : T = ∅ := eq_empty_of_forall_notMem fun j hj =>
      isQFree_irrefl (by have := P.hq; omega) P.free j (rect j (by simp [all]) j hj)
    simp [all, ht] at gt
  obtain ⟨v, off⟩ : ∃ v, v ∉ S := by
    by_contra! no
    exact all (eq_univ_of_forall no)
  have le := strict_rectangle P pu (fun i => (su i).le) off (su v) many rect
  have eq : r * gap = ∑ j, z j := div_mul_cancel₀ _ gp.ne'
  unfold gap at eq
  simp only [u, sum_add_distrib, ← mul_sum] at le
  linarith only [le, eq, sum_pos (f := z) (fun j _ => pz j)
    (card_pos.mp (show 0 < S.card by omega)),
    mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (sum_nonneg (s := T) (f := z) fun j _ => (pz j).le)]

/-- Put one extra unit on any shared successor. This spends at most
the old unit slack on every row and leaves that successor strict. -/
theorem reserve (P : ShiftFirst D q) (many : 2 ≤ S.card) (ne : T.Nonempty)
    (rect : ∀ i ∈ S, ∀ j ∈ T, D i j) :
    let w := weights D q
    (∑ j ∈ S, w j) + q * (∑ j ∈ T, w j) + ((q : ℝ) - 1) < ∑ j, w j := by
  intro w
  obtain ⟨v, hv⟩ := ne
  have off : v ∉ S := fun h =>
    isQFree_irrefl (by have := P.hq; omega) P.free v (rect v h v hv)
  let z (x : V) := w x + if v = x then (1 : ℝ) else 0
  have le (x) : w x ≤ z x := by simp [z]; split <;> simp
  have pz (x) : 0 < z x := lt_of_lt_of_le (weights_positive P x) (le x)
  have bound (x) : (∑ j, z j) ≤ w x + q * ∑ j ∈ outN D x, z j := by
    have eq : w x + q * (∑ j ∈ outN D x, w j) - (∑ j, w j) = 1 := P.row_sum x
    rw [show (∑ j, z j) = (∑ j, w j) + 1 by simp [z, sum_add_distrib]]
    rw [← sub_eq_iff_eq_add'.mp eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => le j) (Nat.cast_nonneg _)) _
  have strict := (bound v).trans_lt (add_lt_add_left (show w v < z v by simp [z]) _)
  have h := strict_rectangle P pz (fun x => (bound x).trans (add_le_add_left (le x) _))
    off strict many rect
  simp [z, sum_add_distrib, hv, off] at h
  linarith only [h]

def missed (D : V → V → Prop) [DecidableRel D] (i : V) (S : Finset V) :=
  (outN D i).filter fun j => ∃ k ∈ S, ¬D k j

/-- All sets of competing rows can be charged to the pivot's heads
which at least one competitor misses. Even the whole pivot slack
can be reserved in addition to the competing masses. -/
theorem hall (P : ShiftFirst D q) (nn : ∀ j, 0 ≤ w j)
    (rows : ∀ i, (∑ j, w j) ≤ w i + q * ∑ j ∈ outN D i, w j)
    (i : V) (ne : S.Nonempty) (off : i ∉ S) :
    (∑ j ∈ S, w j) + (w i + q * (∑ j ∈ outN D i, w j) - ∑ j, w j) ≤
      q * ∑ j ∈ missed D i S, w j := by
  have sub : missed D i S ⊆ outN D i := filter_subset _ _
  have many : 2 ≤ (insert i S).card := by
    rw [card_insert_of_notMem off]
    have := card_pos.mpr ne
    omega
  have rect (x) (hx : x ∈ insert i S) (j) (hj : j ∈ outN D i \ missed D i S) : D x j := by
    obtain ⟨ij, no⟩ := mem_sdiff.mp hj
    rcases mem_insert.mp hx with rfl | h
    · exact mem_outN.mp ij
    by_contra miss
    exact no (mem_filter.mpr ⟨ij, x, h, miss⟩)
  have le := rectangle P nn rows many rect
  rw [sum_insert off, sum_sdiff_eq_sub sub] at le
  linarith only [le]

theorem column_hall (P : ShiftFirst D q) (i t : V) (ne : S.Nonempty) (off : i ∉ S) :
    (∑ j ∈ S, shiftInverse D q j t) + (if i = t then 1 else 0) ≤
      q * ∑ j ∈ missed D i S, shiftInverse D q j t := by
  have rows (x) := sub_nonneg.mp ((P.column x t).symm ▸
    (show (0 : ℝ) ≤ if x = t then 1 else 0 by split <;> simp) :
      0 ≤ shiftInverse D q x t + q * (∑ y ∈ outN D x, shiftInverse D q y t) -
        ∑ j, shiftInverse D q j t)
  have h := hall P (fun j => P.inverse_nonneg j t) rows i ne off
  rwa [P.column] at h

end Pool
end
end LeanCH.DirectCapstone.SquareRate

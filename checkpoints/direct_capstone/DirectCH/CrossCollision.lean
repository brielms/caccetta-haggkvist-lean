import checkpoints.direct_capstone.DirectCH.CrossCover

/-! # Charging backward cuts against first-band expansion -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section


namespace CrossCut
open UnitLoads
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q t : ℕ} {w b c a d g : V → ℝ} {X Y Z : Finset (V × V)}

/-- At each separation a cover of the forward deficits has to be cheap
enough to fit within the reverse budget, less that band's excess. -/
def Covered (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) : Prop :=
  ∃ r : ℕ → ℝ, 0 ≤ (∑ t ∈ positions q, r t) ∧ ∀ t ∈ positions q,
    ∃ X b c, Best (hasWalk D t) (arrows D) (band D q t) w X b ∧
      TwoPrices (revAdj (hasWalk D t)) (flipSet (arrows D)) (flipSet (band D q t)) w w c ∧
      ∀ z : Cut (flipSet X) → ℝ, Cover (flipSet X) w b z →
        budget w c + r t ≤ ∑ e, z e * fee (revAdj (hasWalk D (q - 1 - t))) (band D q t) w e

theorem Covered.density (h : Covered D q w) (free : IsQFree D q) (nn : ∀ i, 0 ≤ w i) :
    ((q - 2 : ℕ) : ℝ) * pairMass w (arrows D) ≤ pairMass w (gaps D) := by
  obtain ⟨r, nr, test⟩ := h
  have each (t) (ht : t ∈ positions q) :
      pairMass w (arrows D) + r t ≤ pairMass w (band D q t) := by
    obtain ⟨X, b, c, best, cap, lower⟩ := test t ht
    obtain ⟨z, hz, upper⟩ := cover_budget nn (band_corners free ht) best cap
    linarith only [upper, lower z hz]
  have le := (sum_le_sum each).trans (bands_mass free nn)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, positions_card] at le
  exact (le_add_of_nonneg_right nr).trans le

theorem exclude_cover [Nonempty V] (first : ShiftFirst D q)
    (h : Covered D q (weights D q) ∨ Covered (revAdj D) q (weights D q)) : False := by
  have pos := weights_positive first
  have nn (i) := (pos i).le
  have le : ((q - 2 : ℕ) : ℝ) * pairMass (weights D q) (arrows D) ≤
      pairMass (weights D q) (gaps D) := by
    rcases h with h | h
    · exact h.density first.free nn
    have t := h.density first.reverse.free nn
    rw [show arrows (revAdj D) = flipSet (arrows D) by ext ⟨i, j⟩; simp [flip_mem, revAdj],
      show gaps (revAdj D) = gaps D by ext ⟨i, j⟩; simp [revAdj, and_comm]] at t
    rw [show pairMass (weights D q) (flipSet (arrows D)) =
      pairMass (weights D q) (arrows D) from flip_mass _ _ _] at t
    exact t
  obtain ⟨i, h⟩ := small_of_density le first.free first.hq pos
  have eq : weights D q i + q * (∑ j ∈ outN D i, weights D q j) - (∑ j, weights D q j) = 1 :=
    first.row_sum i
  linarith only [eq, h]

/-- Reverse the two roots. The cover of the last backward deficits
now draws on first-band targets in the original orientation. -/
theorem last_cover (free : IsQFree D q) (hq : 3 ≤ q) (nn : ∀ i, 0 ≤ w i)
    (best : Best (revAdj (hasWalk D (q - 2))) (flipSet (arrows D)) (band D q 1) w Y c)
    (cap : TwoPrices (hasWalk D (q - 2)) (arrows D) (flipSet (band D q 1)) w w b) :
    ∃ z : Cut (flipSet Y) → ℝ, Cover (flipSet Y) w c z ∧
      (∑ e, z e * fee (hasWalk D 1) (band D q 1) w e) ≤
        budget w b - (pairMass w (arrows D) - pairMass w (band D q 1)) := by
  let P := hasWalk D (q - 2)
  let Q := hasWalk D 1
  have corners (l k j i : V) (kl : (l, k) ∈ flipSet (arrows D)) (ij : (j, i) ∈ flipSet (arrows D))
      (jk : revAdj P k j) (li : revAdj Q i l) :
      (l, j) ∈ band D q 1 ∧ (k, i) ∈ band D q 1 := by
    have h := band_corners free (positions_mem.mpr (show 1 ≤ 1 ∧ 1 ≤ q - 2 by omega))
      k l i j (flip_mem.mp kl) (flip_mem.mp ij) li
    rw [show q - 1 - 1 = q - 2 by omega] at h
    exact (h jk).symm
  have eq : flipSet (flipSet (arrows D)) = arrows D := by ext ⟨i, j⟩; rw [flip_mem, flip_mem]
  have cap' : TwoPrices (revAdj (revAdj P)) (flipSet (flipSet (arrows D)))
      (flipSet (band D q 1)) w w b := by rw [eq]; exact cap
  have h := cover_budget nn corners best cap'
  rw [show pairMass w (flipSet (arrows D)) = pairMass w (arrows D) from flip_mass _ _ _] at h
  exact h

variable [Nonempty V]

theorem first_last (first : ShiftFirst D q) (sat : ShortReturnComplete D q)
    (best : Best (revAdj (hasWalk D (q - 2))) (flipSet (arrows D)) (band D q 1) (weights D q) Y c)
    (cap : TwoPrices (hasWalk D (q - 2)) (arrows D) (flipSet (band D q 1))
      (weights D q) (weights D q) b)
    (front : Best (hasWalk D 1) (arrows D) (band D q 1) (weights D q) X g)
    (common : TwoPrices (hasWalk D 1) (flipSet Y ∩ X) (band D q 1)
      (weights D q) (weights D q) d)
    (nn : ∀ j, 0 ≤ a j) (low : ∀ j, a j ≤ weights D q j)
    (price : ∀ i j, (i, j) ∈ flipSet Y ∩ X →
      a j ≤ (1 - d i / (q * d i + weights D q i)) * weights D q j) :
    pairMass (weights D q) (arrows D) + budget a c ≤
      pairMass (weights D q) (band D q 1) + budget (weights D q) b := by
  have nw (i) := (weights_positive first i).le
  have sub : flipSet Y ⊆ arrows D := fun ⟨_, _⟩ h => flip_mem.mp (best.sub (flip_mem.mp h))
  have cut := first_discount first sat (inter_subset_left.trans sub) common price
  obtain ⟨z, hz, upper⟩ := last_cover first.free first.hq nw best cap
  have lower := hz.lower nn (fun _ => le_rfl) (front.discount low nw sub cut)
  rw [show budget (weights D q) (fun _ => 0) = 0 by simp [budget]] at lower
  linarith only [lower, upper]

/-- At three the entire excess is the sum of the inverse weights.
Even equality in the relaxed comparison is enough for exclusion. -/
theorem three_gap (first : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (best : Best (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) (weights D 3) Y c)
    (front : Best (hasWalk D 1) (arrows D) (band D 3 1) (weights D 3) X b)
    (common : TwoPrices (hasWalk D 1) (flipSet Y ∩ X) (band D 3 1)
      (weights D 3) (weights D 3) d)
    (nn : ∀ j, 0 ≤ a j) (low : ∀ j, a j ≤ weights D 3 j)
    (price : ∀ i j, (i, j) ∈ flipSet Y ∩ X →
      a j ≤ (1 - d i / (3 * d i + weights D 3 i)) * weights D 3 j) :
    (∑ i, weights D 3 i) + budget a c ≤ budget (weights D 3) b := by
  let w := weights D 3
  have eq : flipSet (band D 3 1) = band D 3 1 := by
    ext ⟨i, j⟩
    simp only [flip_mem, band_mem, mem_gaps, show 3 - 1 = (1 : ℕ) + 1 from rfl]
    grind
  have cap : TwoPrices (hasWalk D (3 - 2)) (arrows D) (flipSet (band D 3 1)) w w b := by
    rw [eq]; exact front.cap
  have le := first_last first sat best cap front common nn low (by simpa using price)
  have gap : pairMass w (band D 3 1) ≤ pairMass w (gaps D) :=
    mass_mono (fun i => (weights_positive first i).le) (filter_subset _ _)
  have row (i) : w i + 3 * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 := by
    simpa using (show w i + (3 : ℕ) * (∑ j ∈ outN D i, w j) - (∑ j, w j) = 1 from
      first.row_sum i)
  have ex := excess first.free w
  simp_rw [row, mul_one] at ex
  unfold w at ex gap cap
  linarith only [ex, gap, le]

theorem exclude_three (first : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (best : Best (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) (weights D 3) Y c)
    (front : Best (hasWalk D 1) (arrows D) (band D 3 1) (weights D 3) X b)
    (common : TwoPrices (hasWalk D 1) (flipSet Y ∩ X) (band D 3 1)
      (weights D 3) (weights D 3) d)
    (nn : ∀ j, 0 ≤ a j) (low : ∀ j, a j ≤ weights D 3 j)
    (price : ∀ i j, (i, j) ∈ flipSet Y ∩ X →
      a j ≤ (1 - d i / (3 * d i + weights D 3 i)) * weights D 3 j)
    (pay : budget (weights D 3) b ≤ budget a c) : False := by
  have pos : 0 < ∑ i, weights D 3 i := sum_pos (fun i _ => weights_positive first i) univ_nonempty
  linarith only [pos, pay, three_gap first sat best front common nn low price]

/-- No choice of discount is required when the backward deficit is
at least three halves of its forward counterpart. -/
theorem exclude_dominant (first : ShiftFirst D 3) (sat : ShortReturnComplete D 3)
    (best : Best (revAdj (hasWalk D 1)) (flipSet (arrows D)) (band D 3 1) (weights D 3) Y c)
    (front : Best (hasWalk D 1) (arrows D) (band D 3 1) (weights D 3) X b)
    (pay : 3 * budget (weights D 3) b ≤ 2 * budget (weights D 3) c) : False := by
  have common : TwoPrices (hasWalk D 1) (flipSet Y ∩ X) (band D 3 1) (weights D 3) (weights D 3) b :=
    fun i T h => front.cap i T (fun _ e =>
      row_mem.mpr (front.sub (mem_inter.mp (row_mem.mp (h e))).2))
  let w := weights D 3
  have pos : ∀ i, 0 < w i := weights_positive first
  refine exclude_three (a := fun i => 2 / 3 * w i) first sat best front common
    (fun i => mul_nonneg (by norm_num) (pos i).le)
    (fun i => mul_le_of_le_one_left (pos i).le (by norm_num)) ?_ ?_
  · intro i j _
    have bn : 0 ≤ b i := by simpa [targets] using front.cap i ∅ (empty_subset _)
    apply mul_le_mul_of_nonneg_right _ (pos j).le
    rw [le_sub_comm, div_le_iff₀ (by have := pos i; unfold w at this; positivity)]
    linarith only [show 0 < weights D 3 i from pos i]
  change 3 * budget w b ≤ 2 * budget w c at pay
  simp only [budget, mul_assoc, ← mul_sum]
  unfold budget at pay
  linarith only [pay]

end CrossCut

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate UnitLoads TiedNeighborhoods

/-- A lower bound on the cost of all fractional covers at a stable
first failure would suffice. This lower bound remains open. -/
theorem literal_CH_of_cross_covers
    (test : ∀ q m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      ShiftFirst D q → ShortReturnComplete D q → Stable D q → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      (CrossCut.Covered D q (weights D q) ∨ CrossCut.Covered (revAdj D) q (weights D q)) ∨
        (CrossCut.Covered (revAdj D) q (weights (revAdj D) q) ∨
          CrossCut.Covered (revAdj (revAdj D)) q (weights (revAdj D) q))) :
    CH.CaccettaHaggkvistConjecture := by
  by_contra bad
  obtain ⟨q, m, hm, D, _, P, sat, best⟩ := stable_of_not_CH bad
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rcases test q m hm D P sat best P.prime P.split_heads P.reverse.split_heads with h | h
  · exact CrossCut.exclude_cover P h
  exact CrossCut.exclude_cover P.reverse h

end LeanCH.DirectCapstone

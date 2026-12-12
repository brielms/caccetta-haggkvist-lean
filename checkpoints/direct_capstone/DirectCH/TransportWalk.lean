import checkpoints.direct_capstone.DirectCH.TransportDegree

/-! # Rotating weighted closed walks to pay every arc cut -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q t : ℕ}
    {u v : V → ℝ}

variable {B : Matrix V V ℝ}

/-- A nonnegative matrix supported on the arcs. -/
structure Supported (D : V → V → Prop) (B : Matrix V V ℝ) : Prop where
  nn : ∀ i j, 0 ≤ B i j
  arc : ∀ i j, 0 < B i j → D i j

namespace Supported

variable (h : Supported D B)
include h

omit [DecidableRel D] in
lemma nonneg (k : ℕ) (i j : V) : 0 ≤ (B ^ k) i j := by
  induction k generalizing i with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun l _ => mul_nonneg (h.nn i l) (ih l)

omit [DecidableRel D] in
lemma walk (k : ℕ) (i j : V) (p : 0 < (B ^ k) i j) : hasWalk D k i j := by
  induction k generalizing i with
  | zero =>
    by_contra ne
    change ¬i = j at ne
    simp [ne] at p
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply] at p
    by_contra fail
    apply p.not_ge
    apply sum_nonpos
    intro z _
    by_cases e : 0 < B i z
    · have m : ¬0 < (B ^ k) z j := fun pos => fail ⟨z, h.arc i z e, ih z pos⟩
      exact mul_nonpos_of_nonneg_of_nonpos e.le (le_of_not_gt m)
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt e) (h.nonneg k z j)

omit h in
/-- Mark the first arc and a second arc t steps later. -/
def mark (B : Matrix V V ℝ) (a b : ℕ) (e z : V × V) : ℝ :=
  B e.1 e.2 * ((B ^ a) e.2 z.1 * B z.1 z.2 * (B ^ b) z.2 e.1)

lemma row (a b : ℕ) (e : V × V) :
    (∑ z ∈ arrows D, mark B a b e z) = B e.1 e.2 * (B ^ (a + 1 + b)) e.2 e.1 := by
  rw [arrows, sum_filter]
  have same (z : V × V) : (if D z.1 z.2 then mark B a b e z else 0) = mark B a b e z := by
    split
    · rfl
    next miss =>
      have zero := le_antisymm (le_of_not_gt fun pos => miss (h.arc _ _ pos)) (h.nn _ _)
      simp [mark, zero]
  simp_rw [same]
  rw [Fintype.sum_prod_type, sum_comm, pow_add, pow_succ, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, sum_mul, mul_sum]
  rfl

omit h in
lemma reverse_mark (B : Matrix V V ℝ) (a b : ℕ) (e z : V × V) :
    mark B a b e z = mark B b a z e := by unfold mark; ring

theorem expansion {s M : ℝ} (mp : 0 < M)
    (rates : ∀ e ∈ arrows D, s * M ≤ B e.1 e.2 * (B ^ q) e.2 e.1 ∧
      B e.1 e.2 * (B ^ q) e.2 e.1 ≤ M) : ArcExpansion D q s := by
  intro t ht S ss T st closed
  let b := q - 1 - t
  have idx := positions_mem.mp ht
  have eq : t + 1 + b = q := by unfold b; omega
  have eq' : b + 1 + t = q := by omega
  have same (e) (es : e ∈ S) :
      (∑ z ∈ arrows D, mark B t b e z) = ∑ z ∈ T, mark B b t z e := by
    simp_rw [reverse_mark B t b e]
    symm
    refine sum_subset st fun z zz hz => ?_
    rw [reverse_mark]
    by_cases a : 0 < (B ^ t) e.2 z.1
    · have zero : (B ^ b) z.2 e.1 = 0 := by
        apply le_antisymm _ (h.nonneg _ _ _)
        exact le_of_not_gt fun p => hz (closed e es z zz
          ⟨h.walk t _ _ a, h.walk b _ _ p⟩)
      simp [mark, zero]
    have zero := le_antisymm (le_of_not_gt a) (h.nonneg _ _ _)
    simp [mark, zero]
  have lower := sum_le_sum (s := S) fun e es => (rates e (ss es)).1
  have upper := sum_le_sum (s := T) fun z zt => (rates z (st zt)).2
  have step (e) (es : e ∈ S) :
      B e.1 e.2 * (B ^ q) e.2 e.1 = ∑ z ∈ T, mark B b t z e := by
    rw [← same e es, h.row, eq]
  rw [sum_congr rfl step, sum_comm] at lower
  have mid (z : V × V) : (∑ e ∈ S, mark B b t z e) ≤ B z.1 z.2 * (B ^ q) z.2 z.1 := by
    rw [← eq', ← h.row]
    apply sum_le_sum_of_subset_of_nonneg ss
    intro e _ _
    exact mul_nonneg (h.nn _ _) (mul_nonneg
      (mul_nonneg (h.nonneg _ _ _) (h.nn _ _)) (h.nonneg _ _ _))
  have res := (lower.trans (sum_le_sum fun z _ => mid z)).trans upper
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at res
  apply le_of_mul_le_mul_right _ mp
  linarith only [res]

end Supported

end
end LeanCH.DirectCapstone.SquareRate

namespace LeanCH.DirectCapstone
open SquareRate PathPrune

/-- Arc loads count closed walks of length q+1, weighting each walk by
the product of its matrix entries. The identity also allows unit weights. -/
theorem literal_CH_of_return_spread {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) {s M : ℝ} (hs : 0 ≤ s) (mp : 0 < M)
    {B : Matrix (Fin n) (Fin n) ℝ} (support : Supported (chAdj G n) B)
    (spread : ∀ e ∈ arrows (chAdj G n),
      s ^ 2 * M ≤ B e.1 e.2 * (B ^ CH.ceilDiv n r) e.2 e.1 ∧
        B e.1 e.2 * (B ^ CH.ceilDiv n r) e.2 e.1 ≤ M)
    (close : (CH.ceilDiv n r - 2 : ℝ) * r * (1 - s) ^ 2 < 1 + s ^ 2) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  have cap : n ≤ CH.ceilDiv n r * r := by
    unfold CH.ceilDiv
    have b := Nat.div_add_mod (n + r - 1) r
    rw [mul_comm] at b
    have c := Nat.mod_lt (n + r - 1) hr
    omega
  apply literal_CH_of_arc_expansion hn hr hloop hmin hs (support.expansion mp spread)
  have a : (n : ℝ) ≤ (CH.ceilDiv n r : ℝ) * r := by exact_mod_cast cap
  have p : 0 < 1 + s ^ 2 := by positivity
  apply lt_of_le_of_lt a
  field_simp
  linarith only [close]

end LeanCH.DirectCapstone

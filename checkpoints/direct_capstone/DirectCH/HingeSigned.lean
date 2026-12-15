import checkpoints.direct_capstone.DirectCH.HingeCritical

/-! # Signed certificates depending only on the occupied coordinates -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


private lemma expand (D : V → V → Prop) [DecidableRel D] (x y p q : V → ℝ) :
    (∑ i, (p i * lower D x y i + q i * upper D x y i)) =
    3 * (∑ i, p i * inLoad D y i) - 4 * (∑ i, p i * nonEdgeLoad D x i) -
      (∑ i, p i * nonEdgeLoad D y i) + 3 * (∑ i, q i * outLoad D x i) -
      (∑ i, q i * nonEdgeLoad D x i) - (∑ i, q i * nonEdgeLoad D y i) := by
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold lower upper
  ring

theorem symmetric (D : V → V → Prop) [DecidableRel D] (x y p q : V → ℝ) :
    (∑ i, (p i * lower D x y i + q i * upper D x y i)) =
      ∑ i, (x i * lower D p q i + y i * upper D p q i) := by
  rw [expand,expand,sum_mul_inLoad_eq_outLoad D y p,sum_mul_inLoad_eq_outLoad D q x,
      sum_mul_nonEdgeLoad_symm D x p,sum_mul_nonEdgeLoad_symm D y p,
      sum_mul_nonEdgeLoad_symm D x q,sum_mul_nonEdgeLoad_symm D y q]
  ring

/-- On the occupied coordinates the certificate may be signed.
On the unoccupied ones the sign of its image is immaterial. -/
structure Certificate (D : V → V → Prop) [DecidableRel D] (S T : V → Prop)
    (p q : V → ℝ) : Prop where
  mass : 0 < ∑ i, (p i + q i)
  lp : ∀ i, ¬ S i → 0 ≤ p i
  uq : ∀ i, ¬ T i → 0 ≤ q i
  low : ∀ i, S i → lower D p q i ≤ 0
  high : ∀ i, T i → upper D p q i ≤ 0

theorem Obstruction.cost (a : Obstruction D x y c) (live : ∀ i, 0 < x i + y i)
    {p q : V → ℝ} (lp : ∀ i, ¬0 < x i → 0 ≤ p i) (uq : ∀ i, ¬0 < y i → 0 ≤ q i) :
    (∑ i, (p i + q i)) * c ≤ ∑ i, (x i * lower D p q i + y i * upper D p q i) := by
  rw [symmetric,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [add_mul]
  apply add_le_add
  · by_cases hp : 0 < x i
    · rw [(a.left i hp).1]
    exact mul_le_mul_of_nonneg_left (a.right i (by linarith [live i])).2 (lp i hp)
  by_cases hp : 0 < y i
  · rw [(a.right i hp).1]
  exact mul_le_mul_of_nonneg_left (a.left i (by linarith [live i])).2 (uq i hp)

theorem Obstruction.conflict (a : Obstruction D x y c) (live : ∀ i, 0 < x i + y i)
    {p q : V → ℝ} (d : Certificate D (fun i => 0 < x i) (fun i => 0 < y i) p q) :
    False := by
  have cost := (mul_pos d.mass a.pos).trans_le (a.cost live d.lp d.uq)
  apply cost.not_ge
  refine sum_nonpos fun i _ => add_nonpos ?_ ?_
  · rcases (a.nx i).eq_or_lt with z|pos
    · rw [← z,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos pos.le (d.low i pos)
  rcases (a.ny i).eq_or_lt with z|pos
  · rw [← z,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos pos.le (d.high i pos)

/-- The pair may be chosen after seeing the two supports. They can overlap. -/
def SignedCover (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ S T : V → Prop, (∀ i, S i ∨ T i) → ∃ p q, Certificate D S T p q

theorem SignedCover.exclude (d : SignedCover D) (a : Obstruction D x y c)
    (live : ∀ i, 0 < x i + y i) : False := by
  obtain ⟨_,_,cert⟩ := d (fun i => 0 < x i) (fun i => 0 < y i)
    (fun i => lt_or_lt_of_add_lt_add (by simpa using live i : 0 + 0 < x i + y i))
  exact a.conflict live cert

/-- Two certificates suffice when each needs a negative entry only
on one side of the same vertex. -/
theorem signedCover_of_pivot (v : V) (p q r s : V → ℝ)
    (a : Certificate D (fun _ => True) (fun _ => True) p q)
    (b : Certificate D (fun _ => True) (fun _ => True) r s)
    (hp : ∀ i, i ≠ v → 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, i ≠ v → 0 ≤ s i) : SignedCover D := by
  intro S T cover
  rcases cover v with l|u
  · exact ⟨p,q,a.mass,fun i h => hp i (by rintro rfl; contradiction),fun i _ => hq i,
      fun i _ => a.low i trivial,fun i _ => a.high i trivial⟩
  exact ⟨r,s,b.mass,fun i _ => hr i,fun i h => hs i (by rintro rfl; contradiction),
    fun i _ => b.low i trivial,fun i _ => b.high i trivial⟩

end
end LeanCH.DirectCapstone.HingePair

import checkpoints.direct_capstone.DirectCH.PoolHall
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # A common distribution on the merged rows -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Pool
open UnitLoads
open scoped Classical Matrix
variable {V U : Type*} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} {f : V → U}

abbrev Large (f : V → U) := {a : U // 2 ≤ (block f a).card}

def deficit (D : V → V → Prop) (q : ℕ) (f : V → U) (a : Large f) (w : V → ℝ) :=
  (∑ i, w i) - mass f w a.val - q * ∑ i ∈ hits D f a.val, w i

variable [Nonempty V]

/-- Even weak original rows suffice when every merged row gains
strictly. A small copy of a strict load repairs all singleton rows. -/
theorem weak_exclude (P : ShiftFirst D q) (onto : Function.Surjective f)
    (small : Fintype.card U < Fintype.card V) (w : V → ℝ)
    (weak : ∀ i, 0 ≤ (shiftMat D q *ᵥ w) i)
    (win : ∀ a : Large f, deficit D q f a w < 0) : False := by
  obtain ⟨z, pz, sz⟩ := P.strict
  have nn := P.signed_nonneg w weak
  have ne : (univ : Finset (Large f)).Nonempty := by
    by_contra h
    exact exclude P onto small pz sz fun a big => (h ⟨⟨a, big⟩, mem_univ _⟩).elim
  obtain ⟨b, _, best⟩ := exists_max_image univ
    (fun a : Large f => deficit D q f a z / (-deficit D q f a w)) ne
  let r := max 0 (deficit D q f b z / (-deficit D q f b w)) + 1
  have rp : 0 < r := (le_max_left _ _).trans_lt (lt_add_one _)
  let u (i) := z i + r * w i
  have pu (i) : 0 < u i := add_pos_of_pos_of_nonneg (pz i) (mul_nonneg rp.le (nn i))
  apply exclude P onto small pu
  · intro i
    have h := weak i
    rw [shiftMat_load] at h
    simp only [u, sum_add_distrib, ← mul_sum]
    linarith only [sz i, mul_nonneg rp.le h]
  intro a big
  let t : Large f := ⟨a, big⟩
  have lt : deficit D q f t z / (-deficit D q f t w) < r :=
    (best t (mem_univ _)).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))
  have h := (div_lt_iff₀ (neg_pos.mpr (win t))).mp lt
  simp only [deficit, mass, t] at h
  simp only [u, mass, sum_add_distrib, ← mul_sum]
  linarith only [h]

/-- One probability on the merged rows works for every column.
No singleton row participates in this distribution. -/
theorem distribution (P : ShiftFirst D q) (onto : Function.Surjective f)
    (small : Fintype.card U < Fintype.card V) :
    ∃ p : Large f → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
      ∀ j, 0 ≤ ∑ a, p a * deficit D q f a (fun i => shiftInverse D q i j) := by
  have ne : Nonempty (Large f) := by
    by_contra no
    obtain ⟨z, pz, sz⟩ := P.strict
    exact exclude P onto small pz sz fun a big => (no ⟨⟨a, big⟩⟩).elim
  let A := shiftInverse D q
  apply (Endpoint.minimax (fun (a : Large f) j => deficit D q f a (fun i => A i j))).mp
  intro x hx
  by_contra! bad
  apply weak_exclude P onto small (A *ᵥ x)
  · intro i
    rw [Matrix.mulVec_mulVec, show shiftMat D q * A = 1 from P.mul_inverse, Matrix.one_mulVec]
    exact hx i
  intro a
  have swap (S : Finset V) : ∑ j, (∑ i ∈ S, A i j) * x j =
      ∑ i ∈ S, (A *ᵥ x) i := by
    simp only [sum_mul, Matrix.mulVec, dotProduct]
    rw [sum_comm]
  have h := bad a
  simp only [deficit, mass, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, swap] at h
  exact h

end Pool
end
end LeanCH.DirectCapstone.SquareRate

import checkpoints.shen_extension.LayerNativePrefix

namespace LeanCH.BR.LayerPaymentAssembly
open Finset BRq2 BRq3

/-- Widths use positive shell indices. The root is counted separately. -/
def total (w : ℕ → ℕ) (k : ℕ) : ℕ := ∑ i ∈ range k, w (i+1)

theorem step (w : ℕ → ℕ) (k : ℕ) : total w (k+1) = total w k + w (k+1) := by
  simp only [total,sum_range_succ]

/-- The signed-excess formulation of the worker's payment law. -/
def Pays (q r : ℕ) (w : ℕ → ℕ) (k : ℕ) : Prop :=
  k*r + min (w k) q ≤ total w (k+1)

/-- A first floor failure on r ≤ q necessarily has two consecutive
narrow shells. Their combined deficit exceeds all earlier credit. -/
theorem failure {q r k : ℕ} {w : ℕ → ℕ} (rq : r ≤ q)
    (paid : Pays q r w (k+1))
    (earlier : k*r ≤ total w k) (previous : (k+1)*r ≤ total w (k+1))
    (bad : total w (k+2) < (k+2)*r) :
    w (k+1) < r ∧ w (k+2) < r ∧
      (total w k - k*r) + w (k+1) + w (k+2) < 2*r := by
  unfold Pays at paid
  rw [step w (k+1)] at paid bad
  rw [step w k] at paid bad previous
  rw [show k+2=(k+1)+1 by rfl,Nat.succ_mul,Nat.succ_mul] at bad
  rw [Nat.succ_mul] at previous paid
  change k*r+r+min (w (k+1)) q ≤ total w k+w (k+1)+w (k+2) at paid
  change total w k+w (k+1)+w (k+2) < k*r+r+r at bad
  by_cases top : r ≤ w (k+1)
  · have both := le_min top rq
    omega
  · omega

/-- The exact additional graph-level obligation after a narrow top.
The ordinary payment law handles every step with a wide or flat top. -/
theorem floors {q r K : ℕ} (w : ℕ → ℕ) (rq : r ≤ q) (first : w 1=r)
    (law : ∀ k, 1 ≤ k → k < K → Pays q r w k)
    (recover : ∀ k, k+1 < K → k*r ≤ total w k → (k+1)*r ≤ total w (k+1) →
      w (k+1) < r → w (k+2) < r →
      2*r ≤ (total w k-k*r)+w (k+1)+w (k+2)) :
    ∀ k ≤ K, k*r ≤ total w k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro bound
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp [total,first]
      | succ k =>
        by_contra! bad
        have ea := ih k (by omega) (by omega)
        have prev := ih (k+1) (by omega) (by omega)
        obtain ⟨a,b,loss⟩ := failure rq (law (k+1) (by omega) (by omega)) ea prev bad
        exact loss.not_ge (recover k (by omega) ea prev a b)

/-- The arithmetic obstruction exists at every positive degree and
q ≥ r+1. All five payments hold, but the fifth cumulative floor fails.
This is a width profile; graph realizability is an additional question. -/
theorem profile {r q : ℕ} (pos : 1 ≤ r) (rq : r+1 ≤ q) :
    ∃ w : ℕ → ℕ, w 1=r ∧ (∀ k, 1 ≤ k → k ≤ 5 → Pays q r w k) ∧ total w 5 + 1 = 5*r := by
  let w := fun k : ℕ => if k=2 then r+1 else if k=4 ∨ k=5 then r-1 else r
  refine ⟨w,by simp [w],?_,?_⟩
  · intro k lo hi
    interval_cases k <;> simp [Pays,total,sum_range_succ,w] <;> omega
  · simp [total,sum_range_succ,w]; omega

end LeanCH.BR.LayerPaymentAssembly

#print axioms LeanCH.BR.LayerPaymentAssembly.failure
#print axioms LeanCH.BR.LayerPaymentAssembly.floors
#print axioms LeanCH.BR.LayerPaymentAssembly.profile

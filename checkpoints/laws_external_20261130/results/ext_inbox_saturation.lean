import checkpoints.laws_external_20261130.results.ext_inbox_excursion_level

namespace LeanCH.BR.ExtInboxSaturation
open Finset ExtInboxExcursionTrace ExtInboxExcursionPrice ExtInboxPairCredit

/-- A backwards list of predecessors certifies a surviving branch of the
original area recurrence. The uncharged prefix has been relaxed in that
recurrence, so a certificate need not represent an actual graph. -/
def Witness (q r T : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | 1, A, b, ps => decide (A=0 ∧ T < b) && ps.isEmpty
  | _+2, A, b, [] => decide (T < b ∧ A ≤ b)
  | m+2, A, b, p :: ps =>
    decide (May q r (m+1) p A b ∧ (m+1=1 → p=0)) &&
      (if T < A ∨ T < b then ps.isEmpty else Witness q r T (m+1) p A ps)

/-- The very same witness certifies the upper bound at every larger cap. -/
theorem witness_price {q r T cap : ℕ} (j A b : ℕ) (ps : List ℕ)
    (fits : ps.sum ≤ cap) (good : Witness q r T j A b ps = true) :
    price q r T cap j A b ≤ ps.sum := by
  induction j generalizing A b ps with
  | zero => simp [Witness] at good
  | succ m ih =>
    cases m with
    | zero =>
      have ob := Bool.and_eq_true_iff.mp good
      have pos : A=0 ∧ T < b := of_decide_eq_true ob.1
      simp [price,pos]
    | succ n =>
      cases ps with
      | nil =>
        have pos : T < b ∧ A ≤ b := of_decide_eq_true good
        simp [price,pos]
      | cons p tail =>
        obtain ⟨eligible,endCond⟩ := Bool.and_eq_true_iff.mp good
        have pair : May q r (n+1) p A b ∧ (n+1=1 → p=0) := of_decide_eq_true eligible
        simp only [List.sum_cons] at fits ⊢
        rw [price]
        split
        · omega
        next =>
          let fee := fun v => if May q r (n+1) v A b ∧ (n+1=1 → v=0) then
            v+(if T < A ∨ T < b then 0 else price q r T cap (n+1) v A)
            else cap+1
          have bill := Finset.inf'_le (s := range (cap+1)) fee
            (mem_range.mpr (show p < cap+1 by omega))
          apply (min_le_right _ _).trans (bill.trans ?_)
          dsimp only [fee]
          rw [ite_eq_left pair]
          split
          · omega
          next lo =>
            have hit : Witness q r T (n+1) p A tail = true := by simpa [lo] using endCond
            have tailCost := ih p A tail (by omega) hit
            omega

/-- Once a surviving endpoint pays for the supplied predecessor list, no
choice of the cap can make it pay the complete-level certificate. -/
theorem no_cap {q r k a T e x : ℕ} {ps : List ℕ}
    (er : e+a < r) (xr : x < r+e)
    (order : q*min (r-1) (e+a+1) < r*(k+1)+e)
    (witness : Witness q r T k x e ps = true)
    (bill : ∀ d : Fin (r+1), 2 ≤ d.val → d.val ≤ k+2 → 2*d.val-5 ≤ q →
      let N := r+e-x
      let P := demand q r k (e+a) N d.val x
      (P+(r:ℤ)*(ps.sum) ≤ budget r k e x N) ∧
      (max x e ≤ T → P+(r:ℤ)*(T+1) ≤ budget r k e x N)) :
    ∀ cap, ¬ ExtInboxExcursionLevel.Level q r k a T cap := by
  intro cap cert
  rcases cert ⟨e,by omega⟩ er ⟨x,xr⟩ with ord | ⟨d,two,depth,win,branch⟩
  · exact order.not_ge ord
  let P := demand q r k (e+a) (r+e-x) d.val x
  let B := budget r k e x (r+e-x)
  obtain ⟨sumBill,peakBill⟩ := bill d two depth win
  change P+(r:ℤ)*(ps.sum) ≤ B at sumBill
  change (max x e ≤ T → P+(r:ℤ)*(T+1) ≤ B) at peakBill
  change B < P ∨ (max x e ≤ T ∧ B < P+(r:ℤ)*(T+1)) ∨
    max x e ≤ cap ∧ B < P+(r:ℤ)*(cap+1) ∧ B < P+(r:ℤ)*(price q r T cap k x e) at branch
  rcases branch with direct | ⟨inside,cheap⟩ | ⟨_,bounded,expensive⟩
  · have pos : 0 ≤ (r:ℤ)*(ps.sum) := by positivity
    omega
  · exact cheap.not_ge (peakBill inside)
  by_cases fits : ps.sum ≤ cap
  · have le := witness_price k x e ps fits witness
    have mul := mul_le_mul_of_nonneg_left
      (show (price q r T cap k x e:ℤ) ≤ (ps.sum:ℤ) by exact_mod_cast le)
      (show 0 ≤ (r:ℤ) by positivity)
    linarith only [sumBill,mul,expensive]
  have mul := mul_le_mul_of_nonneg_left
    (show (cap:ℤ)+1 ≤ (ps.sum:ℤ) by exact_mod_cast (show cap+1 ≤ ps.sum by omega))
    (show 0 ≤ (r:ℤ) by positivity)
  linarith only [sumBill,mul,bounded]

#print axioms witness_price
#print axioms no_cap
end LeanCH.BR.ExtInboxSaturation

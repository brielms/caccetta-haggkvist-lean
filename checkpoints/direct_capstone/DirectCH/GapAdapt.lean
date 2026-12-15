import checkpoints.direct_capstone.DirectCH.GapChoice

/-! # Exchanging adaptive and simultaneous prices in the signed comparison -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


variable {I : Type} [Fintype I] {p : V → V → ℝ}

def interval (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (y : V × V → ℝ) :=
  ∀ e ∈ gaps D, min 0 (1 - quote D h e.2 e.1) ≤ y e ∧ y e ≤ max 0 (1 - quote D h e.2 e.1)

def charge (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (p : V → V → ℝ) (y : V × V → ℝ) :=
  ∑ e ∈ gaps D, w e.1 * w e.2 * (p e.1 e.2 - 1) * y e

theorem gapSum (D : V → V → Prop) [DecidableRel D] (F : V × V → ℝ) : (∑ e ∈ gaps D, F e) =
    ∑ i, ∑ k ∈ rowSet (gaps D) i, F (i,k) := by
  rw [← univ_inter (gaps D),← filter_mem_eq_inter,sum_filter,Fintype.sum_prod_type]
  simp [rowSet,sum_filter]

theorem charge_bound (L : Law D w w h) {t : V × V → ℝ} (Y : interval D h t)
    (p : V → V → ℝ) : charge D w p t ≤ penalty D w h p := by
  rw [charge,gapSum]
  unfold penalty pairing
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [mul_assoc (w i) (w k),mul_assoc (w i),mul_assoc (w k)]
  apply mul_le_mul_of_nonneg_left _ (L.pw i).le
  apply mul_le_mul_of_nonneg_left _ (L.pw k).le
  obtain ⟨lo,hi⟩ := Y (i,k) (row_mem.mp hk)
  rcases le_total 0 (p i k - 1) with hp|hp
  · exact (mul_le_mul_of_nonneg_left hi hp).trans (by rw [mul_max_of_nonneg _ _ hp,mul_zero])
  refine (mul_le_mul_of_nonpos_left lo hp).trans ?_
  rcases min_choice 0 (1 - quote D h k i) with e|e
  · rw [e,mul_zero]; exact le_max_left _ _
  rw [e]; exact le_max_right _ _

omit [DecidableEq V] [Fintype V] in
private lemma avg (b : I → ℝ) (a : I → V → ℝ) (S : Finset V) :
    (∑ j ∈ S, ∑ r, b r * a r j) = ∑ r, b r * ∑ j ∈ S, a r j := by
  simp only [mul_sum]
  rw [sum_comm]

private lemma mix_route {b : I → ℝ} {m : I → V → ℝ} {R : I → V → V → ℝ}
    (P : ∀ r, Route D w (m r) (R r)) (nb : ∀ r, 0 ≤ b r) :
    Route D w (fun j => ∑ r, b r * m r j) (fun i k => ∑ r, b r * R r i k) := by
  have sc (i) (S : Finset V) : (∑ k ∈ S, w k * ∑ r, b r * R r i k) =
      ∑ r, b r * ∑ k ∈ S, w k * R r i k := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => sum_congr rfl fun k _ => mul_left_comm ..
  refine ⟨fun j => sum_nonneg fun r _ => mul_nonneg (nb r) ((P r).nonneg j),
    fun i k hk => sum_nonneg fun r _ => mul_nonneg (nb r) ((P r).prices i k hk),?_,?_⟩
  · intro i
    rw [sc,avg]
    exact sum_congr rfl fun r _ => congrArg (b r * ·) ((P r).mass i)
  intro i T sub
  rw [sc,avg]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ((P r).cover i T sub) (nb r)

private lemma mix_gain (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (b : I → ℝ) (m : I → V → ℝ) :
    gain D w (fun j => ∑ r, b r * m r j) = ∑ r, b r * gain D w (m r) := by
  change Concessions.linear D w w _ = ∑ r, b r * Concessions.linear D w w (m r)
  simp only [Concessions.linear_sum,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

/-- An action consists of both demands and path receipts. Given any
finite list of actions, the adversary may reveal all interval prices
before we pick an action. One mixture then works for every price. -/
theorem repair_of_responses [Nonempty I] (L : Law D w w h)
    {m : I → V → ℝ} {R : I → V → V → ℝ}
    (P : ∀ r, Route D w (m r) (R r))
    (tot : ∀ r, (∑ j, m r j) = ∑ j, w j)
    (response : ∀ t, interval D h t →
      ∃ r, charge D w (R r) t ≤ gain D w (m r) - gain D w w) :
    ∃ (b : I → ℝ), (∀ r, 0 ≤ b r) ∧ (∑ r, b r) = 1 ∧
      Route D w (fun j => ∑ r, b r * m r j) (fun i k => ∑ r, b r * R r i k) ∧
      (∑ j, ∑ r, b r * m r j) = (∑ j, w j) ∧
      gain D w w + penalty D w h (fun i k => ∑ r, b r * R r i k) ≤
        gain D w (fun j => ∑ r, b r * m r j) := by
  obtain ⟨b,nb,one,ok⟩ := mix_interval (Z := gaps D)
    (s := fun e => 1 - quote D h e.2 e.1)
    (fun r e => w e.1 * w e.2 * (R r e.1 e.2 - 1)) (fun r => gain D w (m r) - gain D w w)
    response
  refine ⟨b,nb,one,mix_route P nb,?_,?_⟩
  · rw [avg]
    simp_rw [tot,← sum_mul,one,one_mul]
  have eq (i k) :
      (∑ r, b r * (w i * w k * (R r i k - 1))) =
        w i * w k * ((∑ r, b r * R r i k) - 1) := by
    simp_rw [mul_left_comm (b _) (w i * w k),← mul_sum,mul_sub,mul_one,sum_sub_distrib,one]
    ring
  simp_rw [eq,mul_assoc (w _ * w _)] at ok
  rw [gapSum] at ok
  rw [show (∑ r, b r * (gain D w (m r) - gain D w w)) =
      (∑ r, b r * gain D w (m r)) - gain D w w by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,one,one_mul]] at ok
  rw [mix_gain,add_comm,← le_sub_iff_add_le]
  refine le_trans (le_of_eq ?_) ok
  unfold penalty pairing
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc,mul_max_of_nonneg _ _ (mul_nonneg (L.pw i).le (L.pw k).le),mul_zero]

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

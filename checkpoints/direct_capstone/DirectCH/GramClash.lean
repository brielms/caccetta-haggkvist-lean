import checkpoints.direct_capstone.DirectCH.GramKernel
import checkpoints.direct_capstone.DirectCH.ThirdBounds

/-! # The exact transport loss at the row sums of the shifted inverse -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

namespace Transport
open UnitLoads PathPrune
variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {B : V → V → ℝ} {w : V → ℝ} {k : ℝ}

def receive (B : V → V → ℝ) (w : V → ℝ) (j : V) := ∑ i, B i j * w i

omit [DecidableEq V] in
theorem Scaled.mass (h : Scaled D B k) (w : V → ℝ) :
    ∑ i, receive B w i = ∑ i, w i := by
  unfold receive
  rw [sum_comm]
  simp only [← sum_mul, h.totalRow, one_mul]

omit [DecidableEq V] in
theorem Scaled.pressure (h : Scaled D B k) (nn : ∀ i, 0 ≤ w i) :
    2 * k * (∑ i, (w i + receive B w i) * selectorCost 3 D w i) +
      (∑ i, (receive B w i - w i) ^ 2) ≤ 0 := by
  let v (i : V) (_ : Unit) := w i
  have le := h.pay Unit v (by
    intro i j
    simpa [prod,v] using mul_nonneg (nn i) (nn j))
  simp only [v,deliver,ball,Fintype.sum_unique] at le
  rw [mul_sum,← sum_add_distrib]
  simp only [selectorCost,Nat.cast_ofNat,receive]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) le
  ring

omit [DecidableEq V] in
theorem Scaled.flat (h : Scaled D B k) (nn : ∀ i, 0 ≤ w i) {t : ℝ}
    (eq : ∀ i, selectorCost 3 D w i = t) :
    4 * k * t * (∑ i, w i) + (∑ i, (receive B w i - w i) ^ 2) ≤ 0 := by
  have p := h.pressure nn
  simp only [eq, ← sum_mul, sum_add_distrib,h.mass w] at p
  linarith only [p]

omit [DecidableEq V] in
theorem Scaled.stationary (h : Scaled D B k) (nn : ∀ i, 0 ≤ w i)
    (eq : ∀ i, selectorCost 3 D w i = 0) : receive B w = w := by
  have nonneg (i : V) (_ : i ∈ (univ : Finset V)) := sq_nonneg (receive B w i - w i)
  have le := h.flat nn eq
  have zero := le_antisymm (show (∑ i, (receive B w i - w i) ^ 2) ≤ 0 by linarith)
    (sum_nonneg nonneg)
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg nonneg).mp zero i (mem_univ i)))


omit [DecidableEq V] in
private theorem Scaled.tangent [Nonempty V] (h : Scaled D B k) (pos : ∀ i, 0 < w i)
    (eq : ∀ i, selectorCost 3 D w i = 0) (d : V → ℝ) :
    (∑ i, w i * selectorCost 3 D d i) ≤ 0 := by
  have fix := h.stationary (fun i => (pos i).le) eq
  let a := ∑ i, w i * selectorCost 3 D d i
  let b := ∑ i, (d i + receive B d i) * selectorCost 3 D d i
  by_contra! bad
  have pa : 0 < a := bad
  obtain ⟨j,_,best⟩ := exists_max_image univ (fun i => -d i / w i) univ_nonempty
  let r := max (-d j / w j) (1 - b / (2 * a))
  let y i := r * w i + d i
  have ny (i) : 0 ≤ y i := by
    have le : -d i / w i ≤ r := (best i (mem_univ i)).trans (le_max_left ..)
    unfold y
    linarith only [(div_le_iff₀ (pos i)).mp le]
  have val (i) : selectorCost 3 D y i = selectorCost 3 D d i := by
    have old := eq i
    unfold selectorCost at old ⊢
    simp only [y,sum_add_distrib,← mul_sum]
    linear_combination r * old
  have recd (i) : receive B y i = r * w i + receive B d i := by
    have step : receive B y i = r * receive B w i + receive B d i := by
      simp only [receive,y,mul_add,mul_left_comm _ r,sum_add_distrib,← mul_sum]
    rwa [fix] at step
  have s : (∑ i, (y i + receive B y i) * selectorCost 3 D y i) = 2 * r * a + b := by
    unfold a b
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [val,recd]; unfold y; ring
  have move := h.pressure ny
  have le := nonpos_of_mul_nonpos_right (le_trans (le_add_of_nonneg_right
    (sum_nonneg fun i _ => sq_nonneg (receive B y i - y i))) move)
    (mul_pos (by norm_num) h.positive)
  rw [s] at le
  have lo : 1 - b / (2 * a) ≤ r := le_max_right ..
  have gap := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp
    (show 1 - r ≤ b / (2 * a) by linarith only [lo])
  linarith only [gap,pa,le]

omit [DecidableEq V] in
/-- At positive equality the very same weights balance the reverse graph. -/
theorem Scaled.eulerian [Nonempty V] (b : Scaled D B k) (pos : ∀ i, 0 < w i)
    (eq : ∀ i, selectorCost 3 D w i = 0) (j : V) :
    selectorCost 3 (revAdj D) w j = 0 := by
  classical
  let d (i : V) : ℝ := if i = j then 1 else 0
  have neg := b.tangent pos eq d
  have plus := b.tangent pos eq (fun i => -d i)
  have inv (i) : selectorCost 3 D (fun i => -d i) i = -selectorCost 3 D d i := by
    simp only [selectorCost,sum_neg_distrib]
    ring
  simp only [inv,mul_neg,sum_neg_distrib] at plus
  have row (i) : selectorCost 3 D d i = d i + 3 * (if D i j then 1 else 0) - 1 := by
    simp [selectorCost,d,mem_outN]
  simp only [row, d, mul_sub,mul_add,mul_one,
    mul_ite,mul_zero,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at neg plus
  rw [← sum_filter, ← sum_mul] at neg plus
  simp only [selectorCost,Nat.cast_ofNat,revAdj,outN]
  rw [mul_comm (3 : ℝ)]
  exact le_antisymm neg (neg_nonpos.mp plus)

theorem Scaled.excludes [Nonempty V] (F : ShiftFirst D 3) (b : Scaled D B k) : False := by
  have pos (i) := (forward_exact F i).1
  have flat (i) : selectorCost 3 D (forward D) i = 1 := by
    simpa only [selectorCost,Nat.cast_ofNat] using (forward_exact F i).2
  have le := b.flat (fun i => (pos i).le) flat
  exact (not_lt_of_ge le) (add_pos_of_pos_of_nonneg
    (mul_pos (by have := b.positive; positivity) (sum_pos (fun i _ => pos i) univ_nonempty))
    (sum_nonneg fun _ _ => sq_nonneg _))


/-- A linear feasibility condition, with no prescribed sign for the common
shifted load. This excludes the doubled four-cycle product obstruction. -/
def FlatLaw (D : V → V → Prop) [DecidableRel D] :=
  ∃ w : V → ℝ, (∀ i, 0 < w i) ∧ ∃ t : ℝ, ∀ i, selectorCost 3 D w i = t

omit [DecidableEq V] in
theorem FlatLaw.escape (h : FlatLaw D) (hf : IsQFree D 3) {i j : V} (edge : D i j) :
    ∃ l, D j l ∧ ¬D i l := by
  classical
  obtain ⟨w,pos,t,eq⟩ := h
  by_contra! none
  have sub : insert j (outN D j) ⊆ outN D i := by
    intro l hl
    rcases mem_insert.mp hl with e|a
    · exact mem_outN.mpr (e.symm ▸ edge)
    exact mem_outN.mpr (none l (mem_outN.mp a))
  have le := sum_le_sum_of_subset_of_nonneg sub (fun l _ _ => (pos l).le)
  rw [sum_insert (fun bad => isQFree_irrefl (by decide : 1 ≤ 3) hf j (mem_outN.mp bad))] at le
  have a := eq i
  have b := eq j
  simp only [selectorCost,Nat.cast_ofNat] at a b
  linarith only [a,b,pos i,pos j,le]

theorem flat_of_first [Nonempty V] (F : ShiftFirst D 3) : FlatLaw D :=
  ⟨forward D, fun i => (forward_exact F i).1, 1,
    fun i => by simpa only [selectorCost,Nat.cast_ofNat] using (forward_exact F i).2⟩


omit [DecidableEq V] in
/-- If the sum of the diagonal and the row minima is positive, the
same Gram test excludes every positive movement penalty. -/
theorem Scaled.diagonal {ι : Type} [Fintype ι] (h : Scaled D B k)
    (v : V → ι → ℝ) (nn : ∀ i j, 0 ≤ prod v v i j) (z : V → ℝ)
    (lo : ∀ i j, i = j ∨ D i j →
      z i ≤ ∑ l, v i l * (v j l - ball D v (fun t => ∑ a, v a t) j l)) :
    (∑ i, ((∑ l, v i l * (v i l - ball D v (fun t => ∑ a, v a t) i l)) + z i)) ≤ 0 := by
  let y i l := v i l - ball D v (fun t => ∑ a, v a t) i l
  have rows (i) : z i ≤ ∑ j, B i j * ∑ l, v i l * y j l := by
    have eq : z i = ∑ j, B i j * z i := by rw [← sum_mul,h.totalRow,one_mul]
    refine eq.trans_le (sum_le_sum fun j _ => ?_)
    by_cases e : B i j = 0
    · simp [e]
    exact mul_le_mul_of_nonneg_left (lo i j (h.support i j e)) (h.nn i j)
  have le : (∑ i, z i) ≤ ∑ j, ∑ l, deliver B v j l * y j l := by
    apply (sum_le_sum fun i _ => rows i).trans_eq
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [deliver, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have pay := h.pay ι v nn
  have aux : 2 * k * ((∑ i, ∑ l, v i l * y i l) +
      (∑ j, ∑ l, deliver B v j l * y j l)) ≤ 0 := by
    apply le_trans _ pay
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_add_distrib,mul_sum]
    refine sum_le_sum fun l _ => ?_
    rw [← add_mul,← mul_assoc]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [sum_add_distrib]
  exact (add_le_add le_rfl le).trans
    (nonpos_of_mul_nonpos_right aux (mul_pos (by norm_num) h.positive))

end Transport

end
end LeanCH.DirectCapstone.LoadCollision

namespace LeanCH.DirectCapstone
open UnitLoads TiedNeighborhoods LoadCollision.Transport

/-- It suffices to supply the one-step test in either orientation of each
completed prime graph admitting both positive flat laws.
The proof uses the row sums of the corresponding inverse. -/
theorem literal_CH3_of_transport
    (rule : ∀ n : ℕ, 0 < n → ∀ (D : Fin n → Fin n → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      SeparatedHeads D → SeparatedHeads (revAdj D) →
      FlatLaw D → FlatLaw (revAdj D) →
      (∃ B k, Scaled D B k) ∨ (∃ B k, Scaled (revAdj D) B k)) :
    CaccettaHaggkvistFixedQ 3 := by
  by_contra bad
  obtain ⟨m,hm,G,_,F,sat,prime,_⟩ := VertexExchange.of_failure bad
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases rule m hm G F.free sat prime F.split_heads F.reverse.split_heads
      (flat_of_first F) (flat_of_first F.reverse) with ⟨_,_,h⟩|⟨_,_,h⟩
  · exact Scaled.excludes F h
  exact Scaled.excludes F.reverse h

end LeanCH.DirectCapstone

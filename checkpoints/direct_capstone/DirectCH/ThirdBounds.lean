import checkpoints.direct_capstone.DirectCH.ThirdPressure
import checkpoints.direct_capstone.DirectCH.RowBalance

/-! # Strict collision for a cover with surplus on any row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open UnitLoads SquareRate

variable {V : Type} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {X L : Finset V}
    {z q d : V → ℝ} {T r a b : ℝ}

/-- A certificate with no slack has full support by reduction modulo
three. Thus a single strict cover row suffices even at equality. -/
theorem Center.strict_floor (c : Center D X L z T r) (p : Price D q)
    (nn : ∀ i, 0 ≤ d i) (cover : ∀ i, (if i ∈ L then 1 else 0) ≤ load D d i)
    (more : ∃ i, (if i ∈ L then 1 else 0) < load D d i) :
    1 + r < 3 * r * ∑ i, d i := by
  have rp := mul_pos (show (0 : ℝ) < 3 by norm_num) c.drop
  have nonneg (i) : 0 ≤ slack D q i := sub_nonneg.mpr (p.col i)
  have bound : (∑ i ∈ L, q i) ≤ ∑ i, d i := (le_add_of_nonneg_right
    (sum_nonneg (s := univ) fun i _ => mul_nonneg (nn i) (nonneg i))).trans (p.cover cover)
  by_cases flat : ∀ i, load (revAdj D) q i = 1
  · have pos : ∀ i, 0 < q i := RowChoice.shift_pos (D := revAdj D) p.nn p.unit flat
    obtain ⟨i,g⟩ := more
    have lt := sum_lt_sum (s := univ)
      (fun j _ => mul_le_mul_of_nonneg_left (cover j) (p.nn j))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_left g (pos i)⟩
    rw [swap_load] at lt
    simp only [mul_ite,mul_one,mul_zero,sum_ite_mem,univ_inter,flat] at lt
    have h := c.pressure p
    simp only [slack,flat,sub_self,mul_zero,sum_const_zero,add_zero] at h
    exact h.symm.trans_lt (mul_lt_mul_of_pos_left lt rp)
  push Not at flat
  obtain ⟨i,ne⟩ := flat
  have gt : 0 < slack D q i := sub_pos.mpr ((p.col i).lt_of_ne ne)
  have positive := sum_pos' (s := univ) (fun j _ => mul_nonneg (c.pos j).le (nonneg j))
    ⟨i,mem_univ _,mul_pos (c.pos i) gt⟩
  linarith only [positive,c.pressure p,mul_le_mul_of_nonneg_left bound rp.le]

/-- Every old parent needs a total of at least one unit among its
successors. Arbitrary fractional target weights are allowed. -/
theorem fractional_target (F : ShiftFirst D 3) (k : V) (d : Child k → ℝ)
    (nn : ∀ i, 0 ≤ d i) (nz : ∃ i, 0 < d i)
    (hit : ∀ i ∈ heads (revAdj D) k, 1 ≤ ∑ j ∈ outN (induced D k) i, d j) :
    1 < reduced D k k * ((∑ i, d i) - 1) := by
  obtain ⟨q,p⟩ := deletion_price F k
  let f := fun i => d i / 3
  have eq (i) : load (induced D k) f i =
      d i / 3 + ∑ j ∈ outN (induced D k) i, d j := by
    simp only [load,f,← sum_div]
    ring
  have cov (i) : (if i ∈ heads (revAdj D) k then 1 else 0) ≤
      ∑ j ∈ outN (induced D k) i, d j := by
    split
    · exact hit i ‹_›
    exact sum_nonneg fun j _ => nn j
  obtain ⟨i,hi⟩ := nz
  have h := (deletion_center F k).strict_floor p
    (d := f) (fun j => div_nonneg (nn j) (by norm_num))
    (fun j => by rw [eq]; linarith only [cov j,nn j])
    ⟨i,by rw [eq]; linarith only [cov i,hi]⟩
  simp only [f,← sum_div] at h
  linarith only [h]

/-- A bottleneck at one old parent gives the sharpened diagonal
bound. The target b supplies the missing two thirds at a. -/
theorem sink_floor (F : ShiftFirst D 3) (k : V) (a b : Child k)
    (dom : ∀ i ∈ heads (revAdj D) k, i ≠ a → induced D k i a)
    (exit : induced D k a b) : (3 : ℝ) / 2 < reduced D k k := by
  obtain ⟨q,p⟩ := deletion_price F k
  let d (i : Child k) : ℝ := (if i = a then 1 / 3 else 0) + (if i = b then 2 / 9 else 0)
  have nn (i) : 0 ≤ d i := by unfold d; split_ifs <;> norm_num
  have da : (1 : ℝ) / 3 ≤ d a := by simp [d]; split <;> norm_num
  have db : (2 : ℝ) / 9 ≤ d b := by simp [d]; split <;> norm_num
  have base (i) : 0 ≤ load (induced D k) d i := add_nonneg (nn i)
    (mul_nonneg (by norm_num) (sum_nonneg fun j _ => nn j))
  have cov (i) : (if i ∈ heads (revAdj D) k then 1 else 0) ≤ load (induced D k) d i := by
    split
    · next member =>
        unfold load
        by_cases ia : i = a
        · subst i
          linarith only [da,db,single_le_sum (s := outN (induced D k) a)
            (fun j _ => nn j) (mem_outN.mpr exit)]
        linarith only [nn i,da,single_le_sum (s := outN (induced D k) i)
          (fun j _ => nn j) (mem_outN.mpr (dom i member ia))]
    exact base i
  have extra : (if b ∈ heads (revAdj D) k then 1 else 0) < load (induced D k) d b := by
    have ba : b ≠ a := by
      rintro rfl
      exact isQFree_irrefl (by decide) F.free _ exit
    unfold load
    split
    · next member =>
        linarith only [db,da,single_le_sum (s := outN (induced D k) b)
          (fun j _ => nn j) (mem_outN.mpr (dom b member ba))]
    linarith only [db,sum_nonneg (s := outN (induced D k) b) (fun j _ => nn j)]
  have h := (deletion_center F k).strict_floor p nn cov ⟨b,extra⟩
  have tot : ∑ i, d i = 5 / 9 := by simp [d,sum_add_distrib]; norm_num
  rw [tot] at h
  linarith only [h]

/-- Two surviving targets that together meet all parents force a
strict residual greater than one. The targets need not be distinct. -/
theorem two_targets (F : ShiftFirst D 3) (k : V) (a b : Child k)
    (hit : ∀ i ∈ heads (revAdj D) k, induced D k i a ∨ induced D k i b) :
    1 < reduced D k k := by
  let d (i : Child k) : ℝ := (if i = a then 1 else 0) + (if i = b then 1 else 0)
  have nn (i) : 0 ≤ d i := by unfold d; split_ifs <;> norm_num
  have da : 1 ≤ d a := by unfold d; split_ifs <;> norm_num; contradiction
  have db : 1 ≤ d b := by unfold d; split_ifs <;> norm_num; contradiction
  have h := fractional_target F k d nn ⟨a,zero_lt_one.trans_le da⟩ (by
    intro i hi
    rcases hit i hi with e | e
    · exact da.trans (single_le_sum (fun j _ => nn j) (mem_outN.mpr e))
    exact db.trans (single_le_sum (fun j _ => nn j) (mem_outN.mpr e)))
  have tot : ∑ i, d i = 2 := by simp [d,sum_add_distrib]; norm_num
  rw [tot] at h
  linarith only [h]

/-- For any one deletion, either a signed cap certificate or a
small enough fractional cover suffices. Both are checked on the child. -/
def Upper (D : V → V → Prop) [DecidableRel D] (k : V) : Prop :=
  let E := induced D k
  let X := heads D k
  let L := heads (revAdj D) k
  (∃ q a b, Caps E X L q a b ∧ a + 2 * b ≤ 3) ∨
  (∃ d : Child k → ℝ, (∀ i, 0 ≤ d i) ∧ (∃ i, 0 < d i) ∧
    (∀ i ∈ L, 1 ≤ ∑ j ∈ outN E i, d j) ∧
    reduced D k k * ((∑ i, d i) - 1) ≤ 1)

theorem Upper.eliminate (F : ShiftFirst D 3) (k : V) (h : Upper D k) : False := by
  rcases h with ⟨_,_,_,p,u⟩ | ⟨d,nn,nz,hit,u⟩
  · exact (deletion_center F k).clash p u
  exact (fractional_target F k d nn nz hit).not_ge u

end
end LeanCH.DirectCapstone.VertexExchange

namespace LeanCH.DirectCapstone
open VertexExchange UnitLoads TiedNeighborhoods

/-- A comparison in either orientation at a single vertex suffices. -/
theorem literal_CH3_of_third_clash
    (test : ∀ m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      ∃ k, Upper D k ∨ Upper (revAdj D) k) :
    CaccettaHaggkvistFixedQ 3 := by
  by_contra bad
  obtain ⟨m,hm,G,_,F,sat,prime,_⟩ := VertexExchange.of_failure bad
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨k,h|h⟩ := test m hm G F.free sat prime
  · exact h.eliminate F k
  exact h.eliminate F.reverse k

end LeanCH.DirectCapstone

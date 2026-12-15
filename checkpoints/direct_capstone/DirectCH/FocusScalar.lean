import checkpoints.direct_capstone.DirectCH.FocusPressure

/-! # A linear tradeoff between order and indegree -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Focus
open Finset Separation Adaptive
open scoped Classical
noncomputable section

/-- Use units of one outgoing row. The argument of these functions
is 3 minus the total mass. -/
def base (v : ℝ) := 133 / 400 - v / 2

def loss (v : ℝ) := 192 / 100 * (beta - base v)

def cut (v : ℝ) := 59 / 1000 + 7 / 2 * v

def bias (v : ℝ) := beta + c * v

def diff (v x g : ℝ) :=
  2 * (base v - c*x) * ((bias v + c^2*g)*g - (1+c)*(25/13)*(loss v - base v*x)) -
    error (3-v)*g

private def firstTerm (v : ℝ) :=
  2 * base v * ((bias v + c^3)*c - (1+c)*(25/13)*loss v) - error (3-v)*c

private def secondTerm (v : ℝ) :=
  -2*c*((bias v + c^3)*c - (1+c)*(25/13)*loss v) +
    2*base v*(-bias v - 2*c^3 + (1+c)*(25/13)*base v) + error (3-v)

private def thirdTerm (v : ℝ) :=
  2 * (base v*c^2+c*(bias v + 2*c^3 - (1+c)*(25/13)*base v))

lemma constants {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 83 / 1000) :
    0 < base v ∧ loss v ≤ base v * cut v ∧ cut v < c ∧ 0 < base v - c * cut v := by
  have h := mul_nonneg lo (sub_nonneg.mpr hi)
  unfold loss cut base c beta
  constructor
  · linarith only [hi]
  constructor
  · linarith only [h,hi,lo]
  constructor <;> linarith only [hi]

private lemma signs {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 83 / 1000) :
    0 < firstTerm v ∧ 0 < firstTerm v + cut v * secondTerm v ∧
    0 ≤ thirdTerm v - 2*c^3*cut v ∧
    error (3-v) ≤ 2*(base v-c*cut v)*(bias v+2*c^2*(c-cut v)) := by
  have h := sub_nonneg.mpr hi
  have a := pow_nonneg h 3
  have b := mul_nonneg lo (sq_nonneg (83/1000-v))
  have d := mul_nonneg (sq_nonneg v) h
  have e := pow_nonneg lo 3
  unfold firstTerm secondTerm thirdTerm error bias loss cut base c beta
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,d,e]

private lemma floor_pos {v x : ℝ} (lo : 0 ≤ v) (hi : v ≤ 83 / 1000)
    (nx : 0 ≤ x) (bx : x ≤ cut v) :
    0 < diff v x (c - x) := by
  obtain ⟨a,b,d,_⟩ := signs lo hi
  have pos : 0 < firstTerm v + x * secondTerm v := by
    rcases le_total 0 (secondTerm v) with p|p
    · exact add_pos_of_pos_of_nonneg a (mul_nonneg nx p)
    linarith only [b,mul_le_mul_of_nonpos_right bx p]
  have ge : 0 ≤ thirdTerm v - 2*c^3*x := by
    linarith only [d,mul_le_mul_of_nonneg_left bx (pow_nonneg c_pos.le 3)]
  have eq : diff v x (c - x) = firstTerm v + x * secondTerm v +
      (thirdTerm v - 2*c^3*x) * x^2 := by
    unfold diff firstTerm secondTerm thirdTerm
    ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg pos (mul_nonneg ge (sq_nonneg _))

theorem diff_pos {v x g : ℝ} (lo : 0 ≤ v) (hi : v ≤ 83 / 1000)
    (nx : 0 ≤ x) (bx : x ≤ cut v) (ng : c - x ≤ g) :
    0 < diff v x g := by
  obtain ⟨_,_,lt,paid⟩ := constants lo hi
  obtain ⟨_,_,_,slope⟩ := signs lo hi
  have bias_pos : 0 ≤ bias v := add_nonneg beta_pos.le (mul_nonneg c_pos.le lo)
  have le : error (3-v) ≤ 2*(base v-c*x)*(bias v+c^2*(g+(c - x))) := by
    refine slope.trans (mul_le_mul ?_ ?_ (add_nonneg bias_pos (mul_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr lt.le))) ?_)
    · linarith only [mul_le_mul_of_nonneg_left bx c_pos.le]
    · linarith only [mul_le_mul_of_nonneg_left bx (sq_nonneg c),
        mul_le_mul_of_nonneg_left ng (sq_nonneg c)]
    linarith only [paid,mul_le_mul_of_nonneg_left bx c_pos.le]
  have eq : diff v x g = diff v x (c - x) + (g-(c - x)) *
      (2*(base v-c*x)*(bias v+c^2*(g+(c - x))) - error (3-v)) := by
    unfold diff
    ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg (floor_pos lo hi nx bx)
    (mul_nonneg (sub_nonneg.mpr ng) (sub_nonneg.mpr le))

end
end LeanCH.DirectCapstone.PathPrune.Focus

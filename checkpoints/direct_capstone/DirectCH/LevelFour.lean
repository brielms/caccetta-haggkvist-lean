import checkpoints.direct_capstone.DirectCH.StationaryLevel

/-! # The stationary level test for arbitrary four-periodic block sizes -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryLevel
open Finset
open scoped Classical
noncomputable section

/-- Above the threshold give weight two, and on it give weight one. -/
def vote (m x : ℝ) := if x < m then (0 : ℝ) else if m < x then 2 else 1

lemma vote_nn (m x : ℝ) : 0 ≤ vote m x := by
  unfold vote
  split_ifs <;> norm_num

lemma vote_mono {m x y : ℝ} (h : x ≤ y) : vote m x ≤ vote m y := by
  unfold vote
  split_ifs <;> linarith

private lemma vote_high {m x : ℝ} (h : 0 < vote m x) : m ≤ x := by
  by_contra! hlt
  rw [vote,ite_eq_left hlt] at h
  exact lt_irrefl _ h

private lemma opposite {x y m L R : ℝ} (l : 0 < L) (r : 0 < R)
    (eq : L * (x - m) + R * (y - m) = 0) : vote m x + vote m y = 2 := by
  rcases lt_trichotomy x m with a|a|a
  · have b : m < y := sub_pos.mp (pos_of_mul_pos_right
      (show 0 < R * (y - m) by linarith only [eq,mul_neg_of_pos_of_neg l (sub_neg.mpr a)]) r.le)
    simp [vote,a,b,not_lt.mpr b.le]
  · have b : y = m := sub_eq_zero.mp
      ((mul_eq_zero.mp (by rw [a,sub_self,mul_zero,zero_add] at eq; exact eq : R * (y - m)=0)).resolve_left r.ne')
    norm_num [vote,a,b]
  have b : y < m := by
    by_contra! bad
    linarith only [eq,mul_pos l (sub_pos.mpr a),mul_nonneg r.le (sub_nonneg.mpr bad)]
  simp [vote,a,b,not_lt.mpr a.le]

/-- Two consecutive high types pay jointly. The two stationary
equations imply d ≥ b and a * d ≥ b * c. -/
private theorem adjacent {a b c d x m u v z : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (nx : 0 ≤ x) (pm : 0 < m)
    (above : m ≤ u) (next : m ≤ v) (prev : z ≤ m)
    (hu : (x + b) * u = x * m + d * z) (hv : (x + c) * v = x * m + a * u) :
    0 ≤ a * (c + d - 2 * b) + b * (d + a - 2 * c) := by
  have high : b * u ≤ d * m := by
    linarith only [hu,mul_le_mul_of_nonneg_left above nx,mul_le_mul_of_nonneg_left prev pd.le]
  have db : 0 ≤ d - b := by
    apply nonneg_of_mul_nonneg_left _ pm
    linarith only [high,mul_le_mul_of_nonneg_left above pb.le]
  have au : c * m ≤ a * u := by
    linarith only [hv,mul_le_mul_of_nonneg_left next (add_nonneg nx pc.le)]
  have ad : 0 ≤ a * d - b * c := by
    apply nonneg_of_mul_nonneg_left _ pm
    linarith only [mul_le_mul_of_nonneg_left high pa.le,mul_le_mul_of_nonneg_left au pb.le]
  rcases le_total a (2 * b) with h|h
  · have tri : 0 ≤ a * a - a * b + b * b := by
      nlinarith only [sq_nonneg (a - b),mul_pos pa pb]
    apply nonneg_of_mul_nonneg_right _ pb
    linarith only [mul_nonneg pb.le (sq_nonneg (a - b)),mul_nonneg tri db,
      mul_nonneg (sub_nonneg.mpr h) ad]
  linarith only [sq_nonneg b,mul_nonneg (add_nonneg pa.le pb.le) db,
    mul_nonneg (sub_nonneg.mpr h) pc.le]

private theorem paid_pair {a b c d x m u v z : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (nx : 0 ≤ x) (pm : 0 < m) (sum : vote m v + vote m z = 2)
    (hu : (x + b) * u = x * m + d * z) (hv : (x + c) * v = x * m + a * u) :
    0 ≤ vote m u * vote m v * (a * (c + d - 2 * b) + b * (d + a - 2 * c)) := by
  rcases (vote_nn m u).eq_or_lt with h|hu'
  · rw [← h,zero_mul,zero_mul]
  rcases (vote_nn m v).eq_or_lt with h|hv'
  · rw [← h,mul_zero,zero_mul]
  have prev : z ≤ m := by
    by_contra! bad
    have vz : vote m z = 2 := by simp [vote,bad,not_lt.mpr bad.le]
    linarith only [vz,sum,hv']
  exact mul_nonneg (mul_pos hu' hv').le
    (adjacent pa pb pc pd nx pm (vote_high hu') (vote_high hv') prev hu hv)

/-- The four block sizes may be arbitrary positive reals. The background
mass x accounts for complete periods in each outgoing and incoming row.
No magnitude relations between the block sizes are needed. -/
theorem four_types {a b c d x m u v y z : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) (pd : 0 < d)
    (nx : 0 ≤ x) (pm : 0 < m)
    (avg : a * u + b * v + c * y + d * z = (a + b + c + d) * m)
    (hu : (x + b) * u = x * m + d * z) (hv : (x + c) * v = x * m + a * u)
    (hy : (x + d) * y = x * m + b * v) (hz : (x + a) * z = x * m + c * y) :
    vote m u + vote m y = 2 ∧ vote m v + vote m z = 2 ∧
    0 ≤ vote m u * (a * (c + d - 2 * b)) + vote m v * (b * (d + a - 2 * c)) +
        vote m y * (c * (a + b - 2 * d)) + vote m z * (d * (b + c - 2 * a)) := by
  have h0 : vote m u + vote m y = 2 :=
    opposite (L := x + a + b) (R := x + c + d) (by positivity) (by positivity)
      (by linarith only [hu,hy,avg])
  have h1 : vote m v + vote m z = 2 :=
    opposite (L := x + b + c) (R := x + d + a) (by positivity) (by positivity)
      (by linarith only [hv,hz,avg])
  refine ⟨h0,h1,?_⟩
  have h2 : vote m y + vote m u = 2 := (add_comm _ _).trans h0
  have h3 : vote m z + vote m v = 2 := (add_comm _ _).trans h1
  have sum := add_nonneg
    (add_nonneg (paid_pair pa pb pc pd nx pm h1 hu hv)
      (paid_pair pb pc pd pa nx pm h2 hv hy))
    (add_nonneg (paid_pair pc pd pa pb nx pm h3 hy hz)
      (paid_pair pd pa pb pc nx pm h0 hz hu))
  have even := congrArg (fun t => t * (vote m u * (a * (c + d - 2 * b)) +
    vote m y * (c * (a + b - 2 * d)))) h1
  have odd := congrArg (fun t => t * (vote m v * (b * (d + a - 2 * c)) +
    vote m z * (d * (b + c - 2 * a)))) h0
  linarith only [sum,even,odd]

end
end LeanCH.DirectCapstone.StationaryLevel

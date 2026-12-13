import checkpoints.direct_capstone.DirectCH.CubicFrame

/-! # Incoming mass of the selected sets and the three price tests -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset Cost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

def load (w : V → ℝ) (T : V → Finset V) (j : V) :=
  ∑ i, if j ∈ T i then w i else 0

def bottom (w : V → ℝ) (T : V → Finset V) (x : ℝ) :=
  univ.filter fun j => load w T j ≤ x

def targetsAt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ)
    (T : V → Finset V) (P : Finset V) (i : V) :=
  mass w (reached D i (T i) ∩ P)

theorem load_nn (F : Frame D w b δ d) (T : V → Finset V) (j : V) : 0 ≤ load w T j :=
  sum_nonneg fun i _ => by split <;> [exact F.nn _; exact le_rfl]

omit [DecidableEq V] in
theorem mass_nn (F : Frame D w b δ d) (P : Finset V) : 0 ≤ mass w P :=
  sum_nonneg fun i _ => F.nn i

omit [DecidableEq V] in
theorem mass_le (F : Frame D w b δ d) (P : Finset V) : mass w P ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ P) (fun i _ _ => F.nn i)).trans F.total.le

theorem load_test (w : V → ℝ) (T : V → Finset V) (z : V → ℝ) :
    (∑ j, z j * load w T j) = ∑ i, w i * ∑ j ∈ T i, z j := by
  simp only [load, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have sub : (T i) ⊆ univ := subset_univ _
  calc
    _ = ∑ j ∈ T i, z j * (if j ∈ T i then w i else 0) :=
      (sum_subset sub (fun j _ nj => by simp [nj])).symm
    _ = _ := sum_congr rfl fun j hj => by simp [hj, mul_comm]

theorem load_on (w : V → ℝ) (T : V → Finset V) (P : Finset V) :
    (∑ j ∈ P, w j * load w T j) = ∑ i, w i * mass w (T i ∩ P) := by
  have h := load_test w T (fun j => if j ∈ P then w j else 0)
  simpa only [ite_mul, zero_mul, ← sum_filter, filter_mem_eq_inter, univ_inter, mass] using h

theorem load_small (F : Frame D w b δ d) {P : Finset V} {x : ℝ} (hx : 0 ≤ x)
    (sub : P ⊆ bottom w T x) : (∑ i, w i * mass w (T i ∩ P)) ≤ x := by
  rw [← load_on]
  have h := sum_le_sum (s := P) fun j hj =>
    mul_le_mul_of_nonneg_left (mem_filter.mp (sub hj)).2 (F.nn j)
  rw [← sum_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (mass_le F P) hx).trans_eq (one_mul _))

omit [DecidableEq V] in
theorem Frame.tiny (F : Frame D w b δ d) : δ ^ 16 ≤ δ :=
  pow_le_of_le_one F.dp.le (by linarith [F.small]) (by decide)

theorem parts (F : Frame D w b δ d) (i : V) :
    mass w (inN D i) + d + mass w (SeymourCuts.holes D i) + w i = 1 := by
  rw [← F.reg i]
  exact (SeymourCuts.mass F.free w i).trans F.total

omit [DecidableEq V] in
private lemma incoming (F : Frame D w b δ d) :
    (∑ i, w i * mass w (inN D i)) = d := by
  have flip : (∑ i, w i * mass w (inN D i)) = ∑ i, w i * mass w (outN D i) := by
    simp only [mass, inN, outN, sum_filter, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  simp_rw [flip, F.reg, ← sum_mul, F.total, one_mul]

theorem average_size (F : Frame D w b δ d) (t : Tests F T) :
    134 / 1000 ≤ ∑ i, w i * mass w (T i) := by
  have count : (∑ i, w i * mass w (SeymourCuts.holes D i)) ≤ 1 - 2 * d := by
    have q := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (show mass w (inN D i) + d +
        mass w (SeymourCuts.holes D i) ≤ 1 by linarith [parts F i, F.pos i]) (F.nn i)
    simp only [mul_add, sum_add_distrib, ← sum_mul, F.total, incoming F] at q
    linarith
  have h := t.mid univ
  simp only [inter_univ, mul_sub, sum_sub_distrib, incoming F,
    mul_left_comm (w _) (1 - b), ← mul_sum] at h
  have dh : 34199 / 100000 ≤ d := by linarith [F.blo, F.near, F.tiny, F.small]
  have e := mul_le_mul_of_nonneg_left count (show 0 ≤ 1 - b by linarith [F.bhi])
  have cap : (1 - b) * (1 - 2 * d) ≤ (658 / 1000) * (1 - 2 * (34199 / 100000)) :=
    mul_le_mul (by linarith [F.blo]) (by linarith) (by linarith [F.le, F.bhi]) (by norm_num)
  linarith only [h, e, cap, dh, F.small]

theorem first_level (F : Frame D w b δ d) (t : Tests F T) (tr : Traps F T)
    {x : ℝ} (hx : 0 < x) (dx : δ ≤ x / 100000000) :
    1 / 100 ≤ mass w (bottom w T x) := by
  let H := univ.filter fun j => 121 / 1000 ≤ mass w (T j)
  have many : 13 / 1000 ≤ mass w H := by
    have h : ∀ i, mass w (T i) ≤ 121 / 1000 + if i ∈ H then 1 else 0 := by
      intro i
      split
      · linarith [mass_le F (T i)]
      next n => have r : ¬121 / 1000 ≤ mass w (T i) := fun e => n (mem_filter.mpr ⟨mem_univ _, e⟩)
                linarith
    have q := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (h i) (F.nn i)
    simp only [mul_add, sum_add_distrib, ← sum_mul, F.total, mul_ite, mul_one, mul_zero,
      ← sum_filter, filter_mem_eq_inter, univ_inter] at q
    have avg := average_size F t
    unfold mass at avg q ⊢
    linarith only [q, avg]
  have thin : (∑ j ∈ H, w j * load w T j) ≤ δ := by
    rw [load_on]
    have q : ∀ i, mass w (T i ∩ H) ≤ δ := by
      intro i
      have eq : T i ∩ H = (T i).filter fun j => 121 / 1000 ≤ mass w (T j) := by
        ext j
        simp [H]
      rw [eq]
      exact tr.large i
    simpa only [← sum_mul, F.total, one_mul] using
      sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (q i) (F.nn i))
  let P := bottom w T x
  have tail : mass w (H \ P) * x ≤ δ := by
    unfold mass
    rw [sum_mul]
    refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (F.nn i))
      ((sum_le_sum_of_subset_of_nonneg (sdiff_subset (s := H) (t := P))
        (fun j _ _ => mul_nonneg (F.nn j) (load_nn F T j))).trans thin)
    exact le_of_not_ge fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
  have hp : mass w (H ∩ P) ≤ mass w P :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right fun j _ _ => F.nn j
  have small : mass w (H \ P) ≤ 1 / 1000 := by
    apply le_of_mul_le_mul_right _ hx
    linarith
  change 1 / 100 ≤ mass w P
  unfold mass at hp many small ⊢
  linarith only [hp, many, small, sum_inter_add_sum_sdiff H P w]

end
end LeanCH.DirectCapstone.PathPrune.Separation

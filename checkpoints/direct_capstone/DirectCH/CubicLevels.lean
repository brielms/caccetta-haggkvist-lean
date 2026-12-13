import checkpoints.direct_capstone.DirectCH.CubicDemand

/-! # A fixed increase between two levels of incoming mass -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Separation
open Finset Cost
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {b δ d : ℝ} {T : V → Finset V}

open SeymourCuts (holes)

private lemma small_vertices (F : Frame D w b δ d) (t : Tests F T) (P : Finset V) :
    mass w (P.filter fun i => ¬259 / 1000 ≤ mass w (inN D i)) ≤ 1000 * δ := by
  let B := P.filter fun i => ¬259 / 1000 ≤ mass w (inN D i)
  have h (i) (hi : i ∈ B) :
      1 / 1000 ≤ (1 - b) * mass w (holes D i) - mass w (inN D i) := by
    have l := lt_of_not_ge (mem_filter.mp hi).2
    have e : 397 / 1000 ≤ mass w (holes D i) := by
      linarith only [parts F i, l, F.le, F.bhi, F.atom i, F.tiny, F.small]
    have q := mul_le_mul (show 657 / 1000 ≤ 1 - b by linarith [F.bhi]) e
      (by norm_num) (show 0 ≤ 1 - b by linarith [F.bhi])
    linarith only [q, l]
  have h' := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (F.nn i)).trans (t.low B)
  rw [← sum_mul] at h'
  change mass w B ≤ _
  unfold mass
  linarith only [h']

private lemma good_mass (F : Frame D w b δ d) (t : Tests F T) {x : ℝ} (hx : 0 ≤ x) :
    mass w (bottom w T x) ≤
      mass w ((bottom w T x).filter fun i => mass w (inN D i) ≤ 262 / 1000) +
      1000 * (x + δ) := by
  let P := bottom w T x
  let B := P.filter fun i => ¬mass w (inN D i) ≤ 262 / 1000
  have h (i) (hi : i ∈ B) :
      1 / 1000 ≤ mass w (inN D i) - (1 - b) * mass w (holes D i) := by
    have l := lt_of_not_ge (mem_filter.mp hi).2
    have e : mass w (holes D i) ≤ 3961 / 10000 := by
      linarith only [parts F i, l, F.near, F.blo, F.pos i, F.tiny, F.small]
    have q := mul_le_mul (show 1 - b ≤ 658 / 1000 by linarith [F.blo]) e
      (mass_nn F _) (by norm_num)
    linarith only [q, l]
  have h' := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (F.nn i)).trans (t.mid B)
  rw [← sum_mul] at h'
  have q := load_small (T := T) F hx (show B ⊆ bottom w T x from filter_subset _ _)
  have e := sum_filter_add_sum_filter_not P (fun i => mass w (inN D i) ≤ 262 / 1000) w
  change _ + (∑ i ∈ B, w i) = ∑ i ∈ bottom w T x, w i at e
  dsimp only [P] at e
  unfold mass at h' q e ⊢
  linarith only [h', q, e]

private lemma required (F : Frame D w b δ d) (t : Tests F T) (P : Finset V)
    (good : ∀ i ∈ P, mass w (inN D i) ≤ 262 / 1000) :
    mass w P * (169 / 1000) ≤ (∑ i, w i * targetsAt D w T P i) + δ := by
  have h (i) (hi : i ∈ P) : 169 / 1000 ≤ mass w (holes D i) - (1 - b) * d := by
    have low : 657 / 1000 ≤ 1 - b := by linarith [F.bhi]
    have r := mul_le_mul low low (by norm_num) (show 0 ≤ 1 - b by linarith [F.bhi])
    have l := mul_le_mul_of_nonneg_left F.le (show 0 ≤ 1 - b by linarith [F.bhi])
    linarith only [r, l, parts F i, good i hi, F.atom i, F.tiny, F.small, F.le]
  unfold mass
  rw [sum_mul]
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (F.nn i)).trans (t.high P)

private lemma supplied (F : Frame D w b δ d) (t : Tests F T) (piv : Pivot F T)
    (P Z : Finset V) (good : ∀ i ∈ Z, mass w (inN D i) ≤ 262 / 1000) :
    (∑ i ∈ P, w i * targetsAt D w T Z i) ≤ mass w P * (168 / 1000) + 1000 * δ := by
  let g (i : V) := 259 / 1000 ≤ mass w (inN D i)
  have h (i : V) : targetsAt D w T Z i ≤ 168 / 1000 + if ¬g i then 1 else 0 := by
    by_cases hg : g i
    · rw [ite_eq_right (not_not.mpr hg), add_zero]
      exact
        (show targetsAt D w T Z i ≤ 168 / 1000 from piv i Z hg good)
    rw [ite_eq_left hg]
    exact (mass_le F _).trans (by norm_num)
  have h' := sum_le_sum (s := P) fun i _ => mul_le_mul_of_nonneg_left (h i) (F.nn i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, mul_ite, mul_one, mul_zero, ← sum_filter] at h'
  exact h'.trans (add_le_add le_rfl (small_vertices F t P))

private lemma spill (F : Frame D w b δ d) (tr : Traps F T)
    {x y : ℝ} (hx : 0 ≤ x) (P : Finset V) (sub : P ⊆ bottom w T x) :
    (∑ i ∈ univ \ bottom w T y, w i * targetsAt D w T P i) * y ≤ x + δ := by
  have h : (∑ i, (w i * targetsAt D w T P i) * load w T i) ≤ x + δ := by
    rw [load_test]
    have u := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (tr.trap i P) (F.nn i)
    simp only [mul_add, sum_add_distrib, ← sum_mul, F.total, one_mul] at u
    exact u.trans (add_le_add (load_small F hx sub) le_rfl)
  have nn (i) : 0 ≤ w i * targetsAt D w T P i := mul_nonneg (F.nn i) (mass_nn F _)
  rw [sum_mul]
  refine le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (show y ≤ load w T i from le_of_not_ge fun e =>
      (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, e⟩)) (nn i)) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
    mul_nonneg (nn j) (load_nn F T j)).trans h

theorem gain (F : Frame D w b δ d) (t : Tests F T) (tr : Traps F T) (piv : Pivot F T)
    {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1 / 1000000000000) (xy : x ≤ y / 100000000)
    (dx : δ ≤ x / 100000000) :
    mass w (bottom w T x) + 1 / 100000 ≤ mass w (bottom w T y) := by
  let Z := (bottom w T x).filter fun i => mass w (inN D i) ≤ 262 / 1000
  have g : ∀ i ∈ Z, mass w (inN D i) ≤ 262 / 1000 := fun _ hi => (mem_filter.mp hi).2
  have a := required F t Z g
  have f := supplied F t piv (bottom w T y) Z g
  have hy : 0 < y := by linarith
  have v := spill F tr hx.le (y := y) Z (filter_subset _ _)
  have u : (∑ i ∈ univ \ bottom w T y, w i * targetsAt D w T Z i) ≤ 1 / 10000000 := by
    apply le_of_mul_le_mul_right _ hy
    linarith only [v, xy, dx, hx]
  have e := sum_sdiff (f := fun i => w i * targetsAt D w T Z i)
    (subset_univ (bottom w T y))
  have z : mass w (bottom w T x) ≤ mass w Z + 1000 * (x + δ) := good_mass F t hx.le
  linarith only [first_level F t tr hx dx, a, f, u, e, z, dx, hx', hx]

end
end LeanCH.DirectCapstone.PathPrune.Separation

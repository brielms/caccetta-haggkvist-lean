import checkpoints.direct_capstone.DirectCH.NonedgeThinning
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # Exact duality for unit-capped nonedge thinning

For finitely many signed scalar tests, a nonnegative price on the tests
can be absorbed into the vector coordinates. The signs of the resulting
inner products choose one symmetric zero-one matrix. Finite minimax and
compactness then give a single mixture valid for every scalar test.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace ThinningDual

/-- The row set is finite. An arbitrary set of columns can be tested
one finite list at a time, with a single final probability on rows. -/
theorem uniform {I J : Type*} [Fintype I] [Nonempty I] (M : I → J → ℝ)
    (test : ∀ n : ℕ, ∀ f : Fin n → J, ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      ∃ i, 0 ≤ ∑ j, M i (f j) * x j) :
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, 0 ≤ ∑ i, p i * M i j := by
  classical
  let T := fun j : J => {p : I → ℝ | 0 ≤ ∑ i, p i * M i j}
  have cl (j) : IsClosed (T j) :=
    isClosed_le continuous_const (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const)
  have finite (S : Finset J) :
      (BR.FiniteDual.simplex ∩ ⋂ j ∈ S, T j).Nonempty := by
    by_cases h : S.Nonempty
    · let e := Fintype.equivFin S
      have : Nonempty (Fin (Fintype.card S)) := ⟨e ⟨h.choose, h.choose_spec⟩⟩
      let f := fun k => (e.symm k).val
      obtain ⟨p, hp, total, good⟩ :=
        (Endpoint.minimax (fun i j => M i (f j))).mp (test _ f)
      refine ⟨p, ⟨hp, total⟩, Set.mem_iInter₂.mpr ?_⟩
      intro j hj
      change 0 ≤ ∑ i, p i * M i j
      simpa [f] using good (e ⟨j, hj⟩)
    obtain ⟨p, hp⟩ := BR.FiniteDual.simplex_nonempty (V := I)
    exact ⟨p, hp, Set.mem_iInter₂.mpr fun j hj => False.elim (h ⟨j, hj⟩)⟩
  obtain ⟨p, hp, all⟩ := BR.FiniteDual.simplex_compact.inter_iInter_nonempty T cl finite
  exact ⟨p, hp.1, hp.2, Set.mem_iInter.mp all⟩

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D]

private abbrev Mask (V : Type*) := V → V → Bool

private def pick (D : V → V → Prop) [DecidableRel D] (b : Mask V) (i j : V) : ℝ :=
  if (i ≠ j ∧ ¬ D i j ∧ ¬ D j i) ∧ b i j = true ∧ b j i = true then 1 else 0

omit [Fintype V] in
private lemma pick_symm (D : V → V → Prop) [DecidableRel D] (b : Mask V) (i j : V) :
    pick D b i j = pick D b j i := by
  simp only [pick, ne_comm (a := j) (b := i), and_comm]

omit [DecidableEq V] in
private lemma scale (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    (W : V → V → ℝ) (x : V → ℝ) (t : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    nonedgeThinningScalar q D W (fun i => Real.sqrt p * x i) (Real.sqrt p * t) =
      nonedgeThinningScalar q D W x t * p := by
  have row (i) : (Real.sqrt p * t - (∑ j ∈ outN D i, Real.sqrt p * x j)) ^ 2 =
      (t - ∑ j ∈ outN D i, x j) ^ 2 * p := by
    rw [← mul_sum, ← mul_sub, mul_pow, Real.sq_sqrt hp, mul_comm]
  have pair (i j) : W i j * (Real.sqrt p * x i * (Real.sqrt p * x j)) =
      W i j * (x i * x j) * p := by
    linear_combination W i j * x i * x j * Real.sq_sqrt hp
  unfold nonedgeThinningScalar
  simp_rw [row, pair]
  rw [mul_pow, Real.sq_sqrt hp]
  simp only [← sum_mul]
  ring

private lemma select (q : ℕ) (D : V → V → Prop) [DecidableRel D]
    {ι : Type} [Fintype ι] (v : V → ι → ℝ) (t : ι → ℝ) :
    ∃ b, nonedgeThinningEnergy q D v t =
      ∑ k, nonedgeThinningScalar q D (pick D b) (fun i => v i k) (t k) := by
  let g (i j) := ∑ k, v i k * v j k
  let b : Mask V := fun i j => decide (0 ≤ g i j)
  have sym (i j) : g j i = g i j := sum_congr rfl fun _ _ => mul_comm _ _
  have pt (i j) : (∑ k, pick D b i j * (v i k * v j k)) =
      if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then max (g i j) 0 else 0 := by
    rw [← mul_sum]
    change pick D b i j * g i j = _
    by_cases a : i ≠ j ∧ ¬ D i j ∧ ¬ D j i
    · by_cases h : 0 ≤ g i j
      · simp [pick, a, b, h, sym i j]
      simp [pick, a, b, h, sym i j, max_eq_right (le_of_not_ge h)]
    simp [pick, a]
  refine ⟨b, ?_⟩
  unfold nonedgeThinningEnergy nonedgeThinningScalar
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
  congr 1
  · congr 2
    rw [sum_comm]
  rw [sum_comm (f := fun k i => ∑ j, pick D b i j * (v i k * v j k))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun k j => pick D b i j * (v i k * v j k))]
  exact sum_congr rfl fun j _ => (pt i j).symm

theorem matrix_of_vector (ok : NonedgeThinningVec q D) : HasNonedgeThinning q D := by
  classical
  let M := fun b : Mask V => fun a : (V → ℝ) × ℝ =>
    nonedgeThinningScalar q D (pick D b) a.1 a.2
  have test (n : ℕ) (f : Fin n → (V → ℝ) × ℝ) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) :
      ∃ b, 0 ≤ ∑ k, M b (f k) * p k := by
    let v := fun i k => Real.sqrt (p k) * (f k).1 i
    let t := fun k => Real.sqrt (p k) * (f k).2
    obtain ⟨b, eq⟩ := select q D v t
    refine ⟨b, ?_⟩
    have hold := ok (Fin n) v t
    rw [eq] at hold
    simpa only [M, v, t, scale q D (pick D b) _ _ (hp _)] using hold
  obtain ⟨p, hp, total, all⟩ := uniform M test
  let W := fun i j => ∑ b, p b * pick D b i j
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro i j
    exact sum_congr rfl fun b _ => by rw [pick_symm D b i j]
  · exact fun i j => sum_nonneg fun b _ => mul_nonneg (hp b) (by unfold pick; split <;> norm_num)
  · intro i j
    let c : ℝ := if i ≠ j ∧ ¬ D i j ∧ ¬ D j i then 1 else 0
    have bound (b) : pick D b i j ≤ c := by
      by_cases h : i ≠ j ∧ ¬ D i j ∧ ¬ D j i
      · unfold pick c
        split_ifs <;> simp_all only [le_refl, zero_le_one]
      simp [c, pick, h]
    have pay := sum_le_sum (s := univ) fun b _ => mul_le_mul_of_nonneg_left (bound b) (hp b)
    rw [← sum_mul, total, one_mul] at pay
    exact pay
  intro x t
  have h := all (x, t)
  unfold M nonedgeThinningScalar at h
  dsimp only at h
  simp only [mul_add, sum_add_distrib, ← sum_mul, total, one_mul] at h
  unfold nonedgeThinningScalar W
  convert h using 2
  simp only [sum_mul, mul_sum, mul_assoc]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

end ThinningDual

/-- One matrix handles all signed tests exactly when the unrestricted
vector energy is nonnegative in every finite dimension. -/
theorem hasNonedgeThinning_iff_vector {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {D : V → V → Prop} [DecidableRel D] :
    HasNonedgeThinning q D ↔ NonedgeThinningVec q D :=
  ⟨nonedgeThinningVec_of_primal, ThinningDual.matrix_of_vector⟩

end
end LeanCH.DirectCapstone

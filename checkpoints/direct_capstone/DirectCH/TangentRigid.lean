import checkpoints.direct_capstone.DirectCH.TangentPair

/-! # Equality and balance on every smaller support -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Tangent
open Finset UnitLoads Skew RowChoice
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {s : ℝ} {x y : V → ℝ}

open TiedNeighborhoods

/-- All strictly smaller graphs satisfy the weak row test rigidly
at this parameter. -/
def RigidBelow (s : ℝ) (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U < n →
    ∀ (G : U → U → Prop) [DecidableRel G], IsQFree G 3 →
      ∀ w : U → ℝ, (∀ i, 0 < w i) → (∀ i, 0 ≤ (game G s *ᵥ w) i) →
        game G s *ᵥ w = 0 ∧ turn G *ᵥ w = 0

theorem rigid_below {n : ℕ} (lo : 0 < s) (hi : s < 1)
    (cold : ∀ m < n, ¬Skew.Failure m) (least : ∀ m < n, ¬Occurs s m) :
    RigidBelow s n := by
  intro U _ _ _ small G _ hf w pos weak
  have no (r) : ¬Live G r := by
    rintro ⟨hr, z, pz, rows⟩
    exact cold _ small ⟨U, inferInstance, inferInstance, inferInstance, rfl, G, inferInstance,
      hf, r, hr, z, pz, rows⟩
  obtain ⟨y, yn, ym, left, dot⟩ := stationary lo hi pos weak no
  have yp (i) : 0 < y i := by
    refine (yn i).lt_of_ne fun e => ?_
    have h := boundary_sign (isQFree_revAdj hf) lo hi
      (fun m lt => least m (lt.trans small)) yn ym (null_rev left) ⟨i, e.symm⟩ pos
    rw [rev_dot, dot] at h
    exact h.false
  have flat : game G s *ᵥ w = 0 := by
    have h : y ⬝ᵥ (game G s *ᵥ w) = 0 := by
      rw [Matrix.dotProduct_mulVec, left, zero_dotProduct]
    have nn (i) (_ : i ∈ univ) := mul_nonneg (yn i) (weak i)
    exact funext fun i => (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp h i
      (mem_univ i))).resolve_left (yp i).ne'
  refine ⟨flat, ?_⟩
  by_contra bad
  let c := (∑ i, w i)⁻¹
  have p := sum_pos (f := w) (s := univ) (fun i _ => pos i) univ_nonempty
  have cp : 0 < c := inv_pos.mpr p
  apply least _ small
  refine ⟨U, inferInstance, inferInstance, inferInstance, rfl, G, inferInstance, hf,
    c • w, fun i => mul_pos cp (pos i), ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ p.ne'
  · rw [Matrix.mulVec_smul, flat, smul_zero]
  rw [Matrix.mulVec_smul]
  exact smul_ne_zero cp.ne' bad

/-- Restricting a matrix row to the support of its argument does
not change its value. -/
lemma on_active (D : V → V → Prop) [DecidableRel D] (s : ℝ) (nn : ∀ i, 0 ≤ x i)
    (i : active x) :
    (game (onSupport D x) s *ᵥ (fun j => x j.val)) i = (game D s *ᵥ x) i.val := by
  have o : outN (onSupport D x) i =
      univ.filter (fun j : active x => j.val ∈ outN D i.val) := by
    ext; simp [mem_outN, onSupport]
  have b : inN (onSupport D x) i =
      univ.filter (fun j : active x => j.val ∈ inN D i.val) := by
    ext; simp [mem_inN, onSupport]
  have u : (∑ j : active x, x j.val) = ∑ j, x j := by simpa using active_sum nn univ
  rw [Skew.load, o, b, active_sum nn, active_sum nn, u, Skew.load]

theorem small_row (F : Skew.First D) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (nn : ∀ i, 0 ≤ x i) (some : ∃ i, 0 < x i) (miss : ∃ i, x i = 0) :
    ∃ i, 0 < x i ∧ (game D s *ᵥ x) i ≤ 0 := by
  obtain ⟨j, hj⟩ := some
  let _ : Nonempty (active x) := ⟨⟨j, mem_active.mpr hj⟩⟩
  obtain ⟨i, hi⟩ := miss
  have sm : (active x).card < Fintype.card V :=
    card_lt_univ_of_notMem (show i ∉ active x by simp [hi])
  by_contra! bad
  apply F.least _ sm
  refine ⟨active x, inferInstance, inferInstance, inferInstance, Fintype.card_coe _,
    onSupport D x, inferInstance, isQFree_subtype F.free (fun i => i ∈ active x),
    s, hs, fun i => x i.val, fun i => mem_active.mp i.property, fun i => ?_⟩
  rw [on_active D s nn]
  exact bad i (mem_active.mp i.property)

theorem RigidBelow.support (rig : RigidBelow s (Fintype.card V)) (hf : IsQFree D 3)
    (nn : ∀ i, 0 ≤ x i) (miss : ∃ i, x i = 0)
    (weak : ∀ i, 0 < x i → 0 ≤ (game D s *ᵥ x) i) (i : V) (pos : 0 < x i) (r : ℝ) :
    (game D r *ᵥ x) i = 0 := by
  let _ : Nonempty (active x) := ⟨⟨i, mem_active.mpr pos⟩⟩
  obtain ⟨j, hj⟩ := miss
  have sm : Fintype.card (active x) < Fintype.card V := by
    rw [Fintype.card_coe]
    exact card_lt_univ_of_notMem (show j ∉ active x by simp [hj])
  let w (k : active x) := x k.val
  have fit (k) : 0 ≤ (game (onSupport D x) s *ᵥ w) k :=
    (weak k.val (mem_active.mp k.property)).trans_eq (on_active D s nn k).symm
  obtain ⟨a, b⟩ := rig _ sm (onSupport D x) (isQFree_subtype hf (fun i => i ∈ active x))
    w (fun k => show 0 < x k.val from mem_active.mp k.property) fit
  have eq : game (onSupport D x) r *ᵥ w = 0 := by
    simp only [game, Matrix.sub_mulVec, Matrix.smul_mulVec, b, smul_zero, sub_zero] at a ⊢
    exact a
  exact (on_active D r nn ⟨i, mem_active.mpr pos⟩).symm.trans (congrFun eq _)

end
end LeanCH.DirectCapstone.Tangent

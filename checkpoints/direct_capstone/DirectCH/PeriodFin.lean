import checkpoints.direct_capstone.DirectCH.PeriodStrong

/-! # Refutation on the finite types quantified by the Target C bridge -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PeriodFour
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {t : ℕ}
open Q3ClosureCore

section
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : V → V → Prop} [DecidableRel D] {E : W → W → Prop} [DecidableRel E]
    (e : W ≃ V) (edge : ∀ i j, E i j ↔ D (e i) (e j))
include edge

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [DecidableRel D] [DecidableRel E] in
private lemma walk (n) (i j) : hasWalk E n i j ↔ hasWalk D n (e i) (e j) := by
  induction n generalizing i with
  | zero => exact e.injective.eq_iff.symm
  | succ n ih =>
    constructor
    · rintro ⟨x,ix,xj⟩
      exact ⟨e x,(edge i x).mp ix,(ih x).mp xj⟩
    rintro ⟨x,ix,xj⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    exact ⟨y,(edge i y).mpr ix,(ih y).mpr xj⟩

omit [DecidableEq V] [DecidableEq W] in
private lemma reg_map {r : ℕ} (reg : IsOutRegular D r) : IsOutRegular E r := by
  intro i
  have eq : (outN E i).map e.toEmbedding = outN D (e i) := by
    ext x
    obtain ⟨j,rfl⟩ := e.surjective x
    simp [mem_outN,edge]
  rw [← reg (e i),← eq,card_map]

omit [DecidableEq V] [DecidableEq W] in
private lemma in_map (i) : (inN E i).map e.toEmbedding = inN D (e i) := by
  ext x
  obtain ⟨j,rfl⟩ := e.surjective x
  simp [mem_inN,edge]

omit [DecidableEq V] [DecidableEq W] in
private lemma stat_map {r : ℕ} {p : W → ℝ} (st : IsStationary E r p) :
    IsStationary D r (p ∘ e.symm) := by
  refine ⟨fun _ => st.1 _,?_,?_⟩
  · rw [← Equiv.sum_comp e]
    simpa only [Function.comp_apply,e.symm_apply_apply] using st.2.1
  intro x
  obtain ⟨i,rfl⟩ := e.surjective x
  rw [← in_map e edge i,sum_map]
  simpa using st.2.2 i

private lemma target_map {r : ℕ} {p : W → ℝ} (good : TargetC E r p) :
    TargetC D r (p ∘ e.symm) := by
  have eq (i) : (ResidualFlow.secondOutN E i).map e.toEmbedding =
      ResidualFlow.secondOutN D (e i) := by
    ext x
    obtain ⟨k,rfl⟩ := e.surjective x
    simp only [mem_map, Equiv.toEmbedding_apply, Equiv.apply_eq_iff_eq, exists_eq_right,
      ResidualFlow.mem_secondOutN, ne_eq, edge]
    have eq2 : (∃ v, D (e i) (e v) ∧ D (e v) (e k)) ↔
        (∃ v, D (e i) v ∧ D v (e k)) := by
      constructor
      · rintro ⟨v,a,b⟩
        exact ⟨e v,a,b⟩
      rintro ⟨x,a,b⟩
      obtain ⟨v,rfl⟩ := e.surjective x
      exact ⟨v,a,b⟩
    rw [eq2]
  unfold TargetC
  rw [← Equiv.sum_comp e]
  apply good.trans
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [← in_map e edge i,← eq i,card_map,card_map]
  simp

end

/-- The refutation survives the exact vertex type in
`ResidualFlow.literal_CH3_of_targetC` and any choice of stationary law. -/
theorem counterexample {n : ℕ} (ht : 2 ≤ t) (hn : n = 3 * (28 * t + 8) + 4) :
    ∃ D : Fin n → Fin n → Prop, ∃ _ : DecidableRel D,
      IsQFree D 3 ∧ IsStronglyConnected D ∧ IsOutRegular D (28 * t + 8) ∧
      ∀ p, IsStationary D (28 * t + 8) p → ¬TargetC D (28 * t + 8) p := by
  let e : Fin n ≃ Vertex t := (Fintype.equivFinOfCardEq ((order t).trans hn.symm)).symm
  let E (i j : Fin n) := graph t (e i) (e j)
  let _ : DecidableRel E := fun i j => decBand 1 (e i) (e j)
  have edge (i j : Fin n) : E i j ↔ graph t (e i) (e j) := Iff.rfl
  refine ⟨E,inferInstance,?_,?_,reg_map e edge (regular t),?_⟩
  · intro k lo hi x h
    exact free t k lo hi (e x) ((walk e edge k x x).mp h)
  · intro x y
    obtain ⟨k,h⟩ := strong t (e x) (e y)
    exact ⟨k,(walk e edge k x y).mpr h⟩
  intro p st good
  exact stationary_fails ht _ (stat_map e edge st) (target_map e edge good)

theorem not_universal :
    ¬(∀ (n r : ℕ) [NeZero n] (D : Fin n → Fin n → Prop) [DecidableRel D]
      (α : Fin n → ℝ), 0 < r → IsQFree D 3 → IsOutRegular D r → IsStationary D r α →
      TargetC D r α) := by
  intro claimed
  obtain ⟨D,_,hf,_,reg,bad⟩ := counterexample (t := 2) (n := 196) (by decide) rfl
  obtain ⟨p,st⟩ := exists_stationary_of_outReg reg
  exact bad p st (claimed 196 64 D p (by decide) hf reg st)

end
end LeanCH.DirectCapstone.PeriodFour

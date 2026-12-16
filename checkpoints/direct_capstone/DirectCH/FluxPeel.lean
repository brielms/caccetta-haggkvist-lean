import checkpoints.direct_capstone.DirectCH.Q3KirchhoffClosure

/-! # A bound on internal arc mass from weighted second neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryFlux
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {S : Finset V} {w : V → ℝ}

/-- Outgoing mass restricted to the target set S. -/
def loadOn (D : V → V → Prop) [DecidableRel D] (S : Finset V) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j ∈ S, if D i j then w j else 0

lemma loadOn_le (nn : ∀ i, 0 ≤ w i) (i : V) : loadOn D S w i ≤ ∑ j ∈ S, w j :=
  sum_le_sum fun j _ => by split <;> [exact le_rfl; exact nn j]

lemma loadOn_mono (nn : ∀ i, 0 ≤ w i) {T : Finset V} (h : T ⊆ S) (i : V) :
    loadOn D T w i ≤ loadOn D S w i :=
  sum_le_sum_of_subset_of_nonneg h fun j _ _ => by split <;> [exact nn j; exact le_rfl]

/-- A removable vertex with twice its incoming mass charged to the first
and second neighborhoods in the reversed induced graph. -/
private lemma removable (free : IsQFree D 3) (pos : ∀ i ∈ S, 0 < w i) (ne : S.Nonempty) :
    ∃ i ∈ S, w i + 2 * loadOn (revAdj D) S w i + loadOn D S w i ≤ ∑ j ∈ S, w j := by
  let R : S → S → Prop := fun i j => D j.val i.val
  let _ : DecidableRel R := fun i j => inferInstanceAs (Decidable (D j.val i.val))
  let _ : Nonempty S := ne.to_subtype
  have h3 : IsQFree R 3 := isQFree_subtype (isQFree_revAdj free) (· ∈ S)
  have h2 : IsQFree R 2 := fun k a b => h3 k a (by omega)
  let y (i : S) := w i.val
  obtain ⟨v,good⟩ := Q3KirchhoffClosure.exists_weighted_seymour_vertex h2
    (w := y) (fun i => pos i.val i.property)
  have sub : ResidualFlow.secondOutN R v ⊆ Q3ArcHeadClosure.gapN R v := by
    intro j hj
    obtain ⟨ne',miss,k,hk,kj⟩ := ResidualFlow.mem_secondOutN.mp hj
    exact Q3ArcHeadClosure.mem_gapN.mpr ⟨ne',miss,ResidualFlow.isQFree_no_tri h3 hk kj⟩
  have gap := good.trans (sum_le_sum_of_subset_of_nonneg sub
    fun j _ _ => (pos j.val j.property).le)
  have cover := Q3ArcHeadClosure.four_way_sum h2 y v
  have trans (f : V → ℝ) : ∑ j : S, f j.val = ∑ j ∈ S, f j := by
    rw [← S.sum_attach f,attach_eq_univ]
  have hi : ∑ j ∈ outN R v, y j = loadOn (revAdj D) S w v.val := by
    rw [outN,sum_filter]
    exact trans (fun j => if D j v.val then w j else 0)
  have ho : ∑ j ∈ inN R v, y j = loadOn D S w v.val := by
    rw [inN,sum_filter]
    exact trans (fun j => if D v.val j then w j else 0)
  refine ⟨v.val,v.property,?_⟩
  rw [← hi,← ho,← trans w]
  change y v + _ + _ ≤ ∑ j, y j
  linarith only [cover,gap]

/-- The two terms on erasing i are the row and column through i. -/
private lemma erase_energy [DecidableEq V] (free : IsQFree D 3) {i : V} (hi : i ∈ S) :
    (∑ j ∈ S, w j * loadOn D S w j) =
      w i * (loadOn D S w i + loadOn (revAdj D) S w i) +
        ∑ j ∈ S.erase i, w j * loadOn D (S.erase i) w j := by
  have no : ¬ D i i := fun e => free 1 (by decide) (by decide) i ⟨i,e,rfl⟩
  have row (j : V) : loadOn D S w j =
      (if D j i then w i else 0) + loadOn D (S.erase i) w j :=
    (add_sum_erase _ _ hi).symm
  have col : w i * loadOn (revAdj D) S w i =
      ∑ j ∈ S.erase i, w j * (if D j i then w i else 0) := by
    change w i * (∑ j ∈ S, if D j i then w j else 0) = _
    rw [← add_sum_erase S (fun j => if D j i then w j else 0) hi,ite_eq_right no,
      zero_add,mul_sum]
    exact sum_congr rfl fun j _ => by split <;> ring
  rw [← add_sum_erase S (fun j => w j * loadOn D S w j) hi,mul_add,col,add_assoc,
    ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun j _ => by rw [row j,mul_add]

private lemma step {Y B x E I O : ℝ} (le : B ≤ Y) (nn : 0 ≤ x)
    (row : O ≤ B) (good : x = 0 ∨ x + 2 * I + O ≤ Y)
    (ih : 4 * E + (Y - x - min B (Y - x)) ^ 2 ≤ 2 * (Y - x) ^ 2) :
    4 * (x * (O + I) + E) + (Y - B) ^ 2 ≤ 2 * Y ^ 2 := by
  have inc : 2 * x * (O + I) ≤ x * (Y - x + B) := by
    rcases good with h | h
    · simp [h]
    rw [mul_comm 2 x, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) nn
  have loss : (Y - B) ^ 2 ≤ (Y - x - min B (Y - x)) ^ 2 + 2 * x * (Y - B) := by
    rcases le_total B (Y - x) with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg x]
    rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 2 * x - (Y - B) by linarith)]
  linarith only [ih,inc,loss]

/-- The missing arc mass has a quadratic lower bound in the difference
between total mass and any uniform internal row bound B. -/
theorem internal_energy (free : IsQFree D 3) (nn : ∀ i, 0 ≤ w i) {B : ℝ}
    (lo : 0 ≤ B) (hi : B ≤ ∑ j ∈ S, w j)
    (cap : ∀ i ∈ S, loadOn D S w i ≤ B) :
    4 * (∑ j ∈ S, w j * loadOn D S w j) + ((∑ j ∈ S, w j) - B) ^ 2 ≤
      2 * (∑ j ∈ S, w j) ^ 2 := by
  induction S using Finset.strongInductionOn generalizing B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simp only [sum_empty] at hi
      simp [le_antisymm hi lo]
    obtain ⟨i,hi',sel⟩ : ∃ i ∈ S, w i = 0 ∨ w i + 2 * loadOn (revAdj D) S w i +
        loadOn D S w i ≤ ∑ j ∈ S, w j := by
      by_cases pos : ∀ i ∈ S, 0 < w i
      · obtain ⟨i,u,v⟩ := removable free pos ne
        exact ⟨i,u,Or.inr v⟩
      push Not at pos
      obtain ⟨i,u,v⟩ := pos
      exact ⟨i,u,Or.inl (le_antisymm v (nn i))⟩
    have sl := sum_nonneg (s := S.erase i) (f := w) (fun j _ => nn j)
    have rec' := ih (S.erase i) (erase_ssubset hi') (le_min lo sl) (min_le_right B _)
      (fun j hj => le_min ((loadOn_mono nn (erase_subset i S) j).trans
        (cap j (mem_of_mem_erase hj))) (loadOn_le nn j))
    rw [show (∑ j ∈ S.erase i, w j) = (∑ j ∈ S, w j) - w i from by
      linarith only [add_sum_erase S w hi']] at rec'
    rw [erase_energy free hi']
    exact step hi (nn i) (cap i hi') sel rec'

end
end LeanCH.DirectCapstone.StationaryFlux

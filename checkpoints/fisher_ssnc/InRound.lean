import checkpoints.fisher_ssnc.FisherInduction

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section

/-- A joint Fisher and Seymour certificate lifts from any terminal induced
component. The new columns receive no first-neighbor mass from the component. -/
theorem commonFisher_terminal_lift {I J : Type*} [Fintype I] [Fintype J] {A : J → J → Prop}
    (f : I ↪ J) (closed : ∀ z, (∀ i, f i ≠ z) → ∀ i, ¬ A (f i) z)
    (child : CommonFisher (fun i j => A (f i) (f j))) : CommonFisher A := by
  classical
  obtain ⟨p,hp,lose,good⟩ := child
  have push (P : J → Prop) : weight (pushWeight f p) P = weight p (fun i => P (f i)) :=
    sum_push _ _ _
  refine ⟨pushWeight f p,pushWeight_mem_simplex _ hp,fun z => ?_,
    (zero_extension_iff f hp.1 good).mpr ?_⟩
  · rw [push,push]
    by_cases h : ∃ i, f i=z
    · obtain ⟨i,rfl⟩ := h; exact lose i
    · have outside := fun i (e : f i=z) => h ⟨i,e⟩
      simp only [weight,closed z outside,bit,ite_false,mul_zero,sum_const_zero]
      apply sum_nonneg
      intro i _
      split <;> simp [hp.1]
  · intro z outside
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hp.1 i)
    simp only [payoffEntry,bit,closed z outside,ite_false,sub_zero,zero_mul,add_zero]
    split <;> norm_num

/-- Number the vertices in cyclic order. Every vertex between the tail and head
of an arc points to its head. This is the in-round ordering condition. -/
def InRoundOrder {n : ℕ} (A : Fin n → Fin n → Prop) : Prop :=
  ∀ i j z, A i j → z ≠ i → (z-i).val < (j-i).val → A z j

/-- In an in-round order the farthest successor is beaten by every other
successor. One stationary density then verifies the exterior columns as well. -/
theorem commonFisher_inRound {n : ℕ} [Nonempty (Fin n)] {A : Fin n → Fin n → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (ord : InRoundOrder A) : CommonFisher A := by
  classical
  let : NeZero n := ⟨fun h => by subst n; exact Fin.elim0 (Classical.arbitrary (Fin 0))⟩
  by_cases all : ∀ i, ∃ j, A i j
  · have ends (i : Fin n) : ∃ j, A i j ∧ ∀ z, A i z → z ≠ j → A z j := by
      obtain ⟨a,ha⟩ := all i
      let S := univ.filter (A i)
      have sn : S.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
      obtain ⟨j,hj,maximal⟩ := exists_max_image S (fun v => (v-i).val) sn
      have ij := (mem_filter.mp hj).2
      refine ⟨j,ij,fun z iz ne => ord i j z ij (fun eq => ?_) ?_⟩
      · subst z; exact ori _ _ iz iz
      · apply lt_of_le_of_ne (maximal z (mem_filter.mpr ⟨mem_univ _,iz⟩))
        exact fun h => ne (sub_left_inj.mp (Fin.ext h))
    choose f arc last using ends
    obtain ⟨p,hp,hl,h⟩ := dual_of_dominated_successors ori f arc last
    refine ⟨p,hp,hl,fun z => ?_⟩
    rw [col_entry]; simpa using h z
  · push Not at all
    obtain ⟨u,hu⟩ := all
    have ev (P : Fin n → Prop) : weight (point u) P = bit (P u) := by simp [weight,point,ite_mul]
    refine ⟨point u,point_mem u,fun z => ?_,fun z => ?_⟩
    · rw [ev,ev]
      by_cases h : A z u <;> simp [bit,hu,h]
    · rw [col_entry,ev,ev]; by_cases h : Second A u z <;> simp [bit,hu,h]

/-- Round-decomposable local tournaments, and more generally substitutions into
an in-round quotient of any nonempty blocks with common Fisher densities. -/
theorem commonFisher_inRound_substitution {n : ℕ} [Nonempty (Fin n)]
    {A : Fin n → Fin n → Prop} (ori : ∀ i j, A i j → ¬ A j i) (ord : InRoundOrder A)
    {F : Fin n → Type*} [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    (H : ∀ i, F i → F i → Prop) (blocks : ∀ i, CommonFisher (H i)) :
    CommonFisher (substGraph A H) :=
  commonFisher_substitution ori H (commonFisher_inRound ori ord) blocks

theorem law_inRound_tournament_substitution {n : ℕ} [Nonempty (Fin n)]
    {A : Fin n → Fin n → Prop} (ori : ∀ i j, A i j → ¬ A j i) (ord : InRoundOrder A)
    {F : Fin n → Type*} [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)]
    (H : ∀ i, F i → F i → Prop) (orient : ∀ i u v, H i u v → ¬ H i v u)
    (complete : ∀ i u v, u ≠ v → H i u v ∨ H i v u) {c : ℝ} (hc : 0 ≤ c) :
    Law (substGraph A H) c := by
  let : Nonempty (Sigma F) := ⟨⟨Classical.arbitrary _,Classical.arbitrary _⟩⟩
  apply law_of_commonFisher (commonFisher_inRound_substitution ori ord H ?_) hc
  intro i
  obtain ⟨p,hp,lose⟩ := exists_losing (H i)
  refine ⟨p,hp,lose,fun z => ?_⟩
  rw [col_entry]
  simpa using dual_of_clique_support (orient i) hp.1 lose (fun u v _ _ => complete i u v) z

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.commonFisher_inRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_inRound

/-- info: 'LeanCH.Fisher.commonFisher_inRound_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_inRound_substitution

/-- info: 'LeanCH.Fisher.law_inRound_tournament_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_inRound_tournament_substitution

/-- info: 'LeanCH.Fisher.commonFisher_terminal_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_terminal_lift

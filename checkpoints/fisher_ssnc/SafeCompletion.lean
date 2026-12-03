import checkpoints.fisher_ssnc.Substitution

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual
open Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

/-- A completion is safe when it introduces no arc from an unreached vertex into
the first in-neighborhood of any target, using the original graph's distances. -/
def CutSafe (A T : I → I → Prop) : Prop :=
  ∀ z u, u ∈ remainder A z → ∀ v, A v z → T v u

omit [Nonempty I] in
/-- Fisher's cancellation also applies to a tournament completion with the
original graph's cuts. This controls every original Seymour column. -/
theorem seymour_dual_of_safe_completion {A T : I → I → Prop}
    (ot : ∀ u v, T u v → ¬ T v u) (ext : ∀ u v, A u v → T u v)
    (safe : CutSafe A T) {p : I → ℝ} (hp : ∀ u, 0 ≤ p u) (hl : Losing T p) (z : I) :
    weight p (fun u => A u z) ≤ weight p (fun u => Second A u z) := by
  let R := remainder A z
  let S := weight p (fun u => A u z)
  let B := weight p (fun u => Second A u z)
  have entry {u : I} (hu : u ∈ R) (v : I) :
      skew T u v ≤ (if v ∈ R then skew T u v else 0) + (bit (Second A v z) - bit (A v z)) := by
    by_cases hs : A v z
    · have hr : v ∉ R := fun h => (mem_filter.mp h).2.1 hs
      have hb : ¬ Second A v z := fun h => h.2.1 hs
      have rev := safe z u hu v hs
      simp [skew, bit, hr, hs, hb, rev, ot _ _ rev]
    · by_cases hb : Second A v z
      · have hr : v ∉ R := fun h => (mem_filter.mp h).2.2 hb
        by_cases h : T u v <;> by_cases h' : T v u <;> norm_num [skew, bit, hs, hb, hr, h, h']
      · have hr : v ∈ R := mem_filter.mpr ⟨mem_univ _,hs,hb⟩
        simp [hr,hs,hb,bit]
  have inner (u : I) (hu : u ∈ R) :
      (∑ v, p v * skew T u v) ≤ (∑ v ∈ R, p v * skew T u v) + (B-S) := by
    have h := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (entry hu v) (hp v))
    simpa only [R, remainder, B, S, weight, sum_filter, mem_filter, mem_univ, true_and,
      mul_add, mul_sub, mul_ite, mul_zero, sum_add_distrib, sum_sub_distrib] using h
  have cut := sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (inner u hu) (hp u))
  simp only [mul_add,sum_add_distrib,self_skew,zero_add,← sum_mul] at cut
  have nonneg : 0 ≤ ∑ u ∈ R, p u * (∑ v, p v * skew T u v) := by
    apply sum_nonneg
    intro u _
    apply mul_nonneg (hp u)
    simpa only [skew, mul_sub, sum_sub_distrib, sub_nonneg, weight] using hl u
  change S ≤ B
  by_cases hr : 0 < ∑ u ∈ R, p u
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg.trans cut) hr)
  · have hr0 := le_of_not_gt hr
    have h (v : I) : bit (A v z) - bit (Second A v z) ≤
        bit (T v z) - bit (T z v) + (if v ∈ R then 1 else 0) := by
      by_cases hs : A v z
      · have e := ext v z hs
        have hb : ¬ Second A v z := fun h => h.2.1 hs
        have hn : v ∉ R := fun g => (mem_filter.mp g).2.1 hs
        simp [bit,hs,hb,e,ot _ _ e,hn]
      · by_cases hb : Second A v z
        · have hn : v ∉ R := fun g => (mem_filter.mp g).2.2 hb
          by_cases e : T v z <;> by_cases e' : T z v <;> norm_num [bit,hs,hb,hn,e,e']
        · have hin : v ∈ R := mem_filter.mpr ⟨mem_univ _,hs,hb⟩
          by_cases e : T v z <;> by_cases e' : T z v <;> norm_num [bit,hs,hb,hin,e,e']
    have bound := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (h v) (hp v))
    have zero : (∑ v, if v ∈ R then p v else 0) = ∑ v ∈ R, p v := by simp
    simp only [mul_add,mul_sub,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_sub_distrib,zero] at bound
    have atz := hl z
    unfold weight at atz
    dsimp only [S,B,weight]
    linarith only [bound, atz, hr0]

/-- A direction for a missing pair is safe if its head's original successors
are reached from its tail in one or two steps. -/
def SafeDir (A : I → I → Prop) (a b : I) : Prop :=
  ∀ z, A b z → A a z ∨ Second A a z

omit [Fintype I] [Nonempty I] in
/-- If all missing edges are incident with one center, one direction of every
missing pair is safe. Opposite bad directions would require two nonadjacent
witnesses, neither of them the center. -/
theorem safe_direction_of_missing_star {A : I → I → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {a : I} (star : ∀ u v, Missing A u v → u = a ∨ v = a) {b : I} (hm : Missing A a b) :
    SafeDir A a b ∨ SafeDir A b a := by
  by_contra! both
  have h₁ := both.1
  have h₂ := both.2
  unfold SafeDir at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨z,bz,az,noaz⟩ := h₁
  obtain ⟨y,ay,by',noby⟩ := h₂
  have za : z ≠ a := fun h => hm.2.2 (h ▸ bz)
  have yb : y ≠ b := fun h => hm.2.1 (h ▸ ay)
  have ya : y ≠ a := by rintro rfl; exact ori _ _ ay ay
  have zh : z ≠ y := fun h => az (h ▸ ay)
  have non1 : ¬ A z y := fun zy => noby ⟨Ne.symm yb,by',z,bz,zy⟩
  have non2 : ¬ A y z := fun yz => noaz ⟨Ne.symm za,az,y,ay,yz⟩
  exact (star _ _ ⟨zh,non1,non2⟩).elim za ya

/-- Every oriented graph with a star of missing edges (in particular at most one
missing edge) has the weighted Seymour property. -/
theorem weighted_seymour_missing_star {A : I → I → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (a : I) (star : ∀ u v, Missing A u v → u = a ∨ v = a) : Law A 0 := by
  let T := fun u v => A u v ∨ (Missing A u v ∧
    ((u = a ∧ SafeDir A u v) ∨ (v = a ∧ ¬ SafeDir A v u)))
  have symm {u v : I} (h : Missing A u v) : Missing A v u := ⟨Ne.symm h.1,h.2.2,h.2.1⟩
  have ext (u v : I) : A u v → T u v := Or.inl
  have ot (u v : I) : T u v → ¬ T v u := by
    rintro (uv | ⟨hm,dir⟩) (vu | ⟨hm',dir'⟩)
    · exact ori _ _ uv vu
    · exact hm'.2.2 uv
    · exact hm.2.2 vu
    · rcases dir with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> rcases dir' with ⟨eq,k⟩ | ⟨eq,k⟩
      all_goals first | exact k h | exact h k | exact hm.1 eq | exact hm.1 eq.symm
  have complete (u v : I) (ne : u ≠ v) : T u v ∨ T v u := by
    by_cases uv : A u v
    · exact Or.inl (ext _ _ uv)
    by_cases vu : A v u
    · exact Or.inr (ext _ _ vu)
    have hm : Missing A u v := ⟨ne,uv,vu⟩
    rcases star _ _ hm with rfl | rfl
    · by_cases safe : SafeDir A u v
      · exact Or.inl (Or.inr ⟨hm,Or.inl ⟨rfl,safe⟩⟩)
      · exact Or.inr (Or.inr ⟨symm hm,Or.inr ⟨rfl,safe⟩⟩)
    · by_cases safe : SafeDir A v u
      · exact Or.inr (Or.inr ⟨symm hm,Or.inl ⟨rfl,safe⟩⟩)
      · exact Or.inl (Or.inr ⟨hm,Or.inr ⟨rfl,safe⟩⟩)
  have safe : CutSafe A T := by
    intro z u hu v vz
    obtain ⟨uz,ns⟩ := (mem_filter.mp hu).2
    have ne : u ≠ v := fun eq => uz (eq ▸ vz)
    refine (complete u v ne).resolve_left ?_
    rintro (uv | ⟨hm,dir⟩)
    · have nz : u ≠ z := by rintro rfl; exact ori _ _ vz uv
      exact ns ⟨nz,uz,v,uv,vz⟩
    · have good : SafeDir A u v := by
        rcases dir with ⟨_,h⟩ | ⟨rfl,h⟩
        · exact h
        · exact (safe_direction_of_missing_star ori star (symm hm)).resolve_left h
      exact (good z vz).elim uz ns
  obtain ⟨p,hp,hl⟩ := exists_losing T
  apply (law_iff_dual _ _).mpr
  refine ⟨p,hp,fun z => ?_⟩
  simpa only [col_entry,zero_mul,add_zero,sub_nonneg] using seymour_dual_of_safe_completion
    ot ext safe hp.1 hl z

omit [Nonempty I] in
/-- A triangle-free orientation whose missing edges have a common endpoint has a sink. -/
theorem sink_of_triangleFree_missing_star {A : I → I → Prop}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (a : I) (star : ∀ u v, Missing A u v → u = a ∨ v = a) : ∃ u, ∀ v, ¬ A u v := by
  classical
  let U := (univ : Finset I).erase a
  let out := fun u => U.filter (A u)
  have comp {x y : I} (hx : x ∈ U) (hy : y ∈ U) (ne : x ≠ y) : A x y ∨ A y x := by
    by_contra! h
    exact (star _ _ ⟨ne,h.1,h.2⟩).elim (ne_of_mem_erase hx) (ne_of_mem_erase hy)
  by_cases hex : U.Nonempty
  · obtain ⟨b,hb,least⟩ := exists_min_image U (fun u => (out u).card) hex
    have sink (z : I) (hz : z ∈ U) : ¬ A b z := by
      intro bz
      have sub : out z ⊆ out b := by
        intro v hv
        obtain ⟨hv,zv⟩ := mem_filter.mp hv
        have vb : b ≠ v := by rintro rfl; exact ori _ _ bz zv
        exact mem_filter.mpr ⟨hv,(comp hb hv vb).resolve_right (tri _ _ _ bz zv)⟩
      have nz : z ∉ out z := fun g => ori _ _ (mem_filter.mp g).2 (mem_filter.mp g).2
      have yes : z ∈ out b := mem_filter.mpr ⟨hz,bz⟩
      exact (Nat.not_lt_of_ge (least z hz)) (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => nz (eq.symm ▸ yes)⟩))
    by_cases ba : A b a
    · refine ⟨a,fun v av => ?_⟩
      by_cases va : v = a
      · subst v; exact ori _ _ av av
      by_cases vb : v = b
      · subst v; exact ori _ _ ba av
      have hv : v ∈ U := mem_erase.mpr ⟨va,mem_univ _⟩
      exact tri _ _ _ ba av ((comp hv hb vb).resolve_right (sink _ hv))
    · refine ⟨b,fun v e => ?_⟩
      by_cases va : v = a
      · exact ba (va ▸ e)
      · exact sink _ (mem_erase.mpr ⟨va,mem_univ _⟩) e
  · refine ⟨a,fun v e => ?_⟩
    have ne : v ≠ a := by rintro rfl; exact ori _ _ e e
    exact hex ⟨v,mem_erase.mpr ⟨ne,mem_univ _⟩⟩

omit [Nonempty I] in
/-- Both weighted laws hold on a triangle-free tournament minus any star. -/
theorem law_of_triangleFree_missing_star {A : I → I → Prop}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (a : I) (star : ∀ u v, Missing A u v → u = a ∨ v = a) {c : ℝ} (hc : 0 ≤ c) :
    Law A c := by
  obtain ⟨s,hs⟩ := sink_of_triangleFree_missing_star ori tri a star
  intro w hw
  refine ⟨s,?_⟩
  have hzero : weight w (A s) = 0 := by simp [weight,bit,hs]
  have nn (P : I → Prop) : 0 ≤ weight w P := sum_nonneg (fun u _ =>
    mul_nonneg (hw u) (by by_cases h : P u <;> simp [bit,h]))
  rw [hzero,mul_zero]
  exact add_nonneg (nn _) (mul_nonneg hc (nn _))

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.seymour_dual_of_safe_completion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.seymour_dual_of_safe_completion

/-- info: 'LeanCH.Fisher.safe_direction_of_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.safe_direction_of_missing_star

/-- info: 'LeanCH.Fisher.weighted_seymour_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.weighted_seymour_missing_star

/-- info: 'LeanCH.Fisher.sink_of_triangleFree_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.sink_of_triangleFree_missing_star

/-- info: 'LeanCH.Fisher.law_of_triangleFree_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_triangleFree_missing_star

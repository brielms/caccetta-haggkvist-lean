import checkpoints.fisher_ssnc.LocalHeads

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section

/-- A weighted witness on a terminal induced subgraph extends by zero. -/
theorem law_of_terminal_subgraph {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {A : W → W → Prop} (f : V ↪ W) (closed : ∀ u z, (∀ v, f v ≠ z) → ¬ A (f u) z)
    {c : ℝ} (hc : 0 ≤ c) (law : Law (fun u v => A (f u) (f v)) c) : Law A c := by
  obtain ⟨p,hp,old⟩ := (law_iff_dual _ _).mp law
  apply (law_iff_dual _ _).mpr
  refine ⟨pushWeight f p, pushWeight_mem_simplex f hp, (zero_extension_iff f hp.1 old).mpr ?_⟩
  intro z hz
  apply sum_nonneg
  intro v _
  apply mul_nonneg (hp.1 v)
  have h := closed v z hz
  by_cases hs : Second A (f v) z <;> by_cases hi : A z (f v) <;>
    simp [payoffEntry, bit, h, hs, hi, hc]
  linarith only [hc]

/-- In a triangle-free graph missing a matching, successors of a minimum-degree
vertex also have minimum outdegree and beat its other successors. The terminal
subgraph of minimum-degree vertices therefore satisfies both weighted laws. -/
theorem law_of_triangleFree_missing_matching {I : Type*} [Fintype I] [Nonempty I]
    {A : I → I → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (matching : ∀ u x y, Missing A u x → Missing A u y → x = y)
    {c : ℝ} (hc : 0 ≤ c) : Law A c := by
  classical
  let O := fun u => univ.filter (A u)
  have mem (u v : I) : v ∈ O u ↔ A u v := by simp [O]
  obtain ⟨a,_,least⟩ := exists_min_image (univ : Finset I) (fun u => (O u).card) univ_nonempty
  let S := univ.filter (fun u => (O u).card = (O a).card)
  have ins (u : I) : u ∈ S ↔ (O u).card = (O a).card := by simp [S]
  let : Nonempty S := ⟨⟨a,(ins a).mpr rfl⟩⟩
  have step (u : I) (hu : u ∈ S) (v : I) (uv : A u v) :
      v ∈ S ∧ ∀ w, A u w → w ≠ v → A v w := by
    have minDeg : (O u).card ≤ (O v).card := (ins u).mp hu ▸ least v (mem_univ _)
    have mv : v ∈ O u := (mem u v).mpr uv
    have vv : v ∉ O v := fun h => ori _ _ ((mem v v).mp h) ((mem v v).mp h)
    have missing {x : I} (vx : x ∈ O v) (no : x ∉ O u) : Missing A u x := by
      have e := (mem v x).mp vx
      exact ⟨fun eq => ori _ _ uv (eq ▸ e), fun ux => no ((mem u x).mpr ux),tri _ _ _ uv e⟩
    have exterior : ∃ x ∈ O v, x ∉ O u := by
      by_contra! h
      have sub : O v ⊆ O u := fun x hx => h x hx
      exact vv ((eq_of_subset_of_card_le sub minDeg).symm ▸ mv)
    obtain ⟨x,hx,hux⟩ := exterior
    let B := insert x ((O u).erase v)
    have sub : O v ⊆ B := by
      intro z hz
      by_cases uz : z ∈ O u
      · exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => vv (eq ▸ hz),uz⟩)
      · exact mem_insert.mpr (Or.inl (matching u z x (missing hz uz) (missing hx hux)))
    have size : B.card = (O u).card :=
      (card_insert_of_notMem (fun h => hux (mem_of_mem_erase h))).trans (card_erase_add_one mv)
    have eq := eq_of_subset_of_card_le sub (size ▸ minDeg)
    refine ⟨(ins v).mpr ((congrArg card eq).trans (size.trans ((ins u).mp hu))),fun w uw ne => ?_⟩
    exact (mem v w).mp (eq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨ne,(mem u w).mpr uw⟩))
  let f : S ↪ I := ⟨Subtype.val,Subtype.val_injective⟩
  apply law_of_terminal_subgraph f (fun u z hz uz => hz ⟨z,(step u u.2 z uz).1⟩ rfl) hc
  apply law_of_dominated_head (fun u v => ori (f u) (f v)) _ hc
  intro u has
  obtain ⟨t,ut⟩ := has
  refine ⟨t,ut,fun z uz ne => ?_⟩
  exact (step u u.2 z uz).2 t ut (fun eq => ne (Subtype.ext eq.symm))

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.law_of_terminal_subgraph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_terminal_subgraph

/-- info: 'LeanCH.Fisher.law_of_triangleFree_missing_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_triangleFree_missing_matching

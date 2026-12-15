import checkpoints.direct_capstone.DirectCH.TransitPaths

/-! # The internal edge inequality is closed under graph substitution -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Transit
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ}

def out (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : V) :=
  ∑ x, if D u x then w x else 0

def price (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u v : V) :=
  2 * out D w u + psi2Weight D w u v + out D w v + w v - ∑ x, w x

def Good (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ w : V → ℝ, (∀ x, 0 < w x) → ∃ u v, D u v ∧ price D w u v ≤ 0

omit [DecidableEq V] in
theorem out_split (S : Sub B D c s) (w : V → ℝ) (u : V) :
    out D w u = out B (total c w) (c u) + inside D c w u := by
  have eq : out B (total c w) (c u) = ∑ x, if B (c u) (c x) then w x else 0 := by
    simp only [out,← sum_filter]
    unfold total part
    rw [sum_comm]
    simp [sum_filter]
  rw [eq,inside,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : c u = c x
  · simp [incoming,h,isQFree_irrefl (by decide) S.base,ite_mul]
  simp [incoming,h,S.between u x h]

/-- Both endpoints contribute exactly their own sharp degree error. -/
theorem price_split (S : Sub B D c s) (w : V → ℝ)
    {u v : V} (uv : B (c u) (c v)) :
    price D w u v = price B (total c w) (c u) (c v) +
      (3 * inside D c w u + w u - total c w (c u)) +
      (3 * inside D c w v + w v - total c w (c v)) := by
  have eq : (∑ i, total c w i) = ∑ x, w x := by
    simp only [total,part]
    rw [sum_comm]
    simp
  unfold price
  rw [cross S w uv,out_split S w u,out_split S w v,eq]
  ring

theorem Good.subst (S : Sub B D c s) (base : Good B) : Good D := by
  intro w pw
  choose p hp low using representative S w (fun x => (pw x).le)
  have pos (i) : 0 < total c w i := by
    refine sum_pos' (fun x _ => by unfold part; split; exact (pw x).le; exact le_rfl)
      ⟨p i,mem_univ _,?_⟩
    simp [part,hp,pw]
  obtain ⟨i,j,ij,small⟩ := base (total c w) pos
  have e : B (c (p i)) (c (p j)) := by rwa [hp,hp]
  refine ⟨p i,p j,S.edge e,?_⟩
  rw [price_split S w e,hp,hp]
  linarith only [small,low i,low j]


omit [Fintype I] in
/-- Transport a complete fiber identification. All arcs between this
fiber and other blocks drop out of the internal test. -/
theorem Good.through {J : Type} [Fintype J] [DecidableEq J] {E : J → J → Prop}
    [DecidableRel E] (G : Good E) (i : I) (f : J → V) (inj : Function.Injective f)
    (label : ∀ j, c (f j) = i) (onto : ∀ x, c x = i → ∃ j, f j = x)
    (copy : ∀ j k, D (f j) (f k) ↔ E j k) : Through D c i := by
  intro w pw
  let y (j) := w (f j)
  have group' (g : V → ℝ) : ∑ x, g x * part c w i x = ∑ j, g (f j) * y j := by
    have eq : univ.filter (fun x => c x = i) = univ.image f := by
      ext x
      simp only [mem_image,mem_filter,mem_univ,true_and]
      exact ⟨onto x,fun ⟨j,e⟩ => e ▸ label j⟩
    simp only [part,mul_ite,mul_zero,← sum_filter,eq,y]
    exact sum_image inj.injOn
  have mass : total c w i = ∑ x, y x := by simpa [total] using group' (fun _ => 1)
  have h (j) : inside D c w (f j) = out E y j := by
    have h' : inside D c w (f j) = ∑ x, incoming D c x (f j) * part c w i x := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : c x = i
      · simp [part,hx]
      simp [incoming,label,Ne.symm hx]
    rw [h',group']
    simp [incoming,label,copy,out,ite_mul]
  obtain ⟨a,b,e,small⟩ := G y (fun j => pw _)
  have eq : psi2Weight D (part c w i) (f a) (f b) = psi2Weight E y a b := by
    rw [← score,group',← score]
    simp [coef,copy,inj.eq_iff]
  refine ⟨f a,f b,label a,label b,(copy a b).mpr e,?_⟩
  rw [h,h,eq,mass]
  exact sub_nonpos.mp small

end Transit

end
end LeanCH.DirectCapstone.SquareLift

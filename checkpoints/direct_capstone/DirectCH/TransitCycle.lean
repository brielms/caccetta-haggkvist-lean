import checkpoints.direct_capstone.DirectCH.TransitPaths

/-! # Internal transitions from a cycle or a mass-preserving permutation -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone ArcCore
namespace Transit
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]
  {B : I → I → Prop} [DecidableRel B] {D : V → V → Prop} [DecidableRel D]
  {c : V → I} {s : V → ℝ} {i : I}

omit [Fintype I]

lemma discount (w : V → ℝ) (pw : ∀ x, 0 < w x) {u v : V}
    (dis : ∀ x, c x = i → D u x → ¬ D v x) :
    psi2Weight D (part c w i) u v ≤ 0 := by
  rw [← score]
  refine sum_nonpos fun x _ => ?_
  by_cases h : c x = i
  · have miss : ¬(D u x ∧ D v x) := fun p => dis x h p.1 p.2
    simp only [part,h, ↓reduceIte,coef,miss]
    exact mul_nonpos_of_nonpos_of_nonneg (by split <;> norm_num) (pw x).le
  simp [part,h]

omit [DecidableRel B] in
/-- A permutation can carry the fiber mass across arcs with no
common successor in the fiber. The crossing laws remain unrestricted. -/
theorem of_perm (S : Sub B D c s) (p : Equiv.Perm V)
    (fix : ∀ u, c (p u) = c u) (pres : ∀ u, c u = i → s (p u) = s u)
    (move : ∀ u, c u = i → D u (p u))
    (dis : ∀ u, c u = i → ∀ x, c x = i → D u x → ¬D (p u) x) :
    Through D c i := by
  intro w pw
  let T := univ.filter fun u => c u = i
  let a := inside D c w
  let f (u) := a u + w u
  have perm : (∑ u ∈ T, s u * f (p u)) = ∑ u ∈ T, s u * f u := by
    have eq := Equiv.sum_comp p (fun u => if c u = i then s u * f u else 0)
    simp only [fix,← sum_filter] at eq
    refine (sum_congr rfl ?_).trans eq
    exact fun u hu => by rw [pres u (mem_filter.mp hu).2]
  have low : ∑ u ∈ T, s u * (2 * a u + f (p u)) ≤ total c w i := by
    simp only [mul_add,sum_add_distrib,perm]
    refine le_trans ?_ (weighted S i w (fun x => (pw x).le))
    rw [← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun u _ => by unfold f a; ring)
  have mass : ∑ u ∈ T, s u = 1 := S.unit i
  obtain ⟨u,hu,nz⟩ := exists_ne_zero_of_sum_ne_zero (by rw [mass]; norm_num :
    ∑ u ∈ T, s u ≠ 0)
  have some : ∃ v ∈ T, 2 * a v + f (p v) ≤ total c w i := by
    by_contra! high
    have lt : ∑ v ∈ T, s v * total c w i < ∑ v ∈ T, s v * (2 * a v + f (p v)) :=
      sum_lt_sum (fun v hv => mul_le_mul_of_nonneg_left (high v hv).le (S.nn v))
        ⟨u,hu,mul_lt_mul_of_pos_left (high u hu) ((S.nn _).lt_of_ne nz.symm)⟩
    rw [← sum_mul,mass,one_mul] at lt
    exact lt.not_ge low
  obtain ⟨v,hv,le⟩ := some
  have h := (mem_filter.mp hv).2
  refine ⟨v,p v,h,(fix v).trans h,move v h,?_⟩
  unfold f a at le
  linarith only [le,discount w pw (dis v h)]


/-- A closed directed cycle inside the fiber suffices. Incoming arcs
from the rest of that fiber are allowed. -/
theorem of_cycle (free : IsQFree D 3) (T : Finset V) (live : T.Nonempty)
    (label : ∀ u ∈ T, c u = i)
    (pred : ∀ v ∈ T, ∃ u ∈ T, D u v)
    (next : ∀ u ∈ T, ∃ v ∈ T, D u v ∧ ∀ x, c x = i → D u x → x = v) :
    Through D c i := by
  intro w pw
  obtain ⟨v,hv,least⟩ := exists_min_image T w live
  obtain ⟨u,hu,uv⟩ := pred v hv
  obtain ⟨x,hx,vx,onlyV⟩ := next v hv
  obtain ⟨y,hy,xy,_⟩ := next x hx
  obtain ⟨z,_,_,onlyZ⟩ := next u hu
  have onlyU (a) (ha : c a = i) (ua : D u a) : a = v :=
    (onlyZ a ha ua).trans (onlyZ v (label v hv) uv).symm
  have nz (a b) (h : D a b) : a ≠ b := fun eq =>
    isQFree_irrefl (by decide) free b (eq ▸ h)
  have vx' := nz v x vx
  have xy' := nz x y xy
  have vy : v ≠ y := fun h => isQFree_asym (by decide) free vx (h.symm ▸ xy)
  obtain ⟨p,hp,yp,_⟩ := next y hy
  have vp : v ≠ p := fun h =>
    free 3 (by decide) le_rfl v ⟨x,vx,y,xy,p,yp,h.symm⟩
  have xp : x ≠ p := fun h => isQFree_asym (by decide) free xy (h.symm ▸ yp)
  have yp' := nz y p yp
  have low : w v + (w x + (w y + w p)) ≤ total c w i := by
    have h : ∑ a ∈ ({v,x,y,p} : Finset V), part c w i a ≤ ∑ a, part c w i a :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => by
        unfold part; split; exact (pw _).le; exact le_rfl
    simpa [total,part,label v hv,label x hx,label y hy,label p hp,vx',xy',vy,vp,xp,yp'] using h
  have cost (a b : V) (ha : a ∈ T) (hb : b ∈ T) (ab : D a b)
      (only : ∀ z, c z = i → D a z → z = b) : inside D c w a = w b := by
    unfold inside
    rw [sum_eq_single b]
    · simp [incoming,label a ha,label b hb,ab]
    · intro z _ ne
      have miss : ¬(c a = c z ∧ D a z) := fun h =>
        ne (only z (h.1.symm.trans (label a ha)) h.2)
      simp [incoming,miss]
    simp
  have disc : psi2Weight D (part c w i) u v ≤ 0 := by
    refine discount w pw fun a ha ua va => ?_
    exact (nz v a va) (onlyU a ha ua).symm
  refine ⟨u,v,label u hu,label v hv,uv,?_⟩
  rw [cost u v hu hv uv onlyU,cost v x hv hx vx onlyV]
  linarith only [least y hy,least p hp,disc,low]

end Transit

namespace Thirteen

/-- The four-link failure at the base disappears whenever fiber eight
contains a closed directed cycle and all the fibers meet the column bound. -/
theorem restored_of_cycle {X : Type} [Fintype X] [DecidableEq X]
    {D : X → X → Prop} [DecidableRel D] {c : X → V} {s : X → ℝ}
    (S : Sub edge D c s) (T : Finset X) (live : T.Nonempty)
    (label : ∀ u ∈ T, c u = 8)
    (pred : ∀ v ∈ T, ∃ u ∈ T, D u v)
    (next : ∀ u ∈ T, ∃ v ∈ T, D u v ∧ ∀ x, c x = 8 → D u x → x = v) :
    OpenDual D 4 :=
  restored S (Transit.of_cycle S.free T live label pred next)

end Thirteen

end
end LeanCH.DirectCapstone.SquareLift

import checkpoints.direct_capstone.DirectCH.LinkClosure

/-! # From one open path to a family of certificates on expanded graphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {k : ℕ}

omit [DecidableEq V] [DecidableRel D] in
theorem Links.ends (L : Links D k) (x : V) :
    recv L.arc x - send L.arc x = L.p 0 x - L.p k x := by
  unfold recv send Links.arc
  rw [sum_comm,sum_comm (f := fun y t => L.f t x y),← sum_sub_distrib]
  rw [← neg_sub (L.p k x),← sum_range_sub (fun t => L.p t x),← sum_neg_distrib]
  exact sum_congr rfl fun t ht => by
    rw [L.target t (mem_range.mp ht),L.source t (mem_range.mp ht),neg_sub]

/-- The only open endpoint that can be costly is the last vertex.
As in Links, c 0 denotes the end and c k denotes the start. -/
theorem reserved_path (hf : IsQFree D 3) (c : ℕ → V)
    (valid : ∀ t < k, D (c (t + 1)) (c t))
    (test : ∀ x, walkCost D k c x ≤ 0)
    (endpt : c 0 = c k ∨ walkCost D k c (c 0) ≤ -1) : Reserved D k := by
  let B : Sample D k Unit :=
    ⟨fun _ => 1, fun _ => c, fun _ => zero_le_one, fun _ _ t h => valid t h⟩
  have pos : 0 < ∑ i, B.q i := by simp [B]
  let L := B.links pos
  refine ⟨L,?_⟩
  intro x a nn le
  have eq : toll D L.arc x = (walkCost D k c x : ℝ) := by
    unfold toll Links.arc
    simp only [sum_mul]
    have swap (u) : (∑ v, ∑ t ∈ range k, L.f t u v * ArcCore.coef D u v x) =
        ∑ t ∈ range k, ∑ v, L.f t u v * ArcCore.coef D u v x := sum_comm
    simp_rw [swap]
    rw [sum_comm,walkCost,Int.cast_sum]
    refine sum_congr rfl fun t _ => ?_
    have e := B.edge_test t (fun u v => ArcCore.coef D u v x)
    rw [charge_cast hf]
    simpa only [L, Sample.links, B, Fintype.sum_unique,one_mul] using e
  rw [eq,L.ends]
  have p (t) : L.p t x = if c t = x then 1 else 0 := by simp [L,Sample.links,B]
  rw [p,p]
  have small : (walkCost D k c x : ℝ) ≤ 0 := by exact_mod_cast test x
  rcases endpt with same | paid
  · rw [same,sub_self,mul_zero,add_zero]
    exact small
  by_cases e : c 0 = x
  · rw [e] at paid
    have b : (walkCost D k c x : ℝ) ≤ -1 := by exact_mod_cast paid
    simp only [e, ↓reduceIte]
    split <;> linarith
  rw [ite_eq_right e]
  split <;> linarith

namespace Eleven

abbrev Point := Fin 11
def rows : Point → ℕ := ![266,396,1800,272,96,1091,1159,1804,528,1072,9]
def edge (i j : Point) : Prop := (rows i).testBit j.val = true
instance : DecidableRel edge := fun i j => inferInstanceAs (Decidable ((rows i).testBit j.val = true))

def path : ℕ → Point
  | 0 => 6
  | 1 => 4
  | 2 => 3
  | 3 => 10
  | _ => 9

theorem four (hf : IsQFree edge 3) : Reserved edge 4 := by
  refine reserved_path hf path ?_ (by decide +kernel) (.inr (by decide +kernel))
  exact fun t ht => (by decide +kernel :
    ∀ i : Fin 4, edge (path (i.val + 1)) (path i.val)) ⟨t,ht⟩

/-- In particular the fibers need not be circulants or have the same order. -/
theorem family {X : Type} [Fintype X] [DecidableEq X] {G : X → X → Prop} [DecidableRel G]
    {label : X → Point} {s : X → ℝ} (S : Sub edge G label s) :
    OpenDual G 4 := ((four S.base).subst S).openDual S.free

end Eleven

end
end LeanCH.DirectCapstone.SquareLift

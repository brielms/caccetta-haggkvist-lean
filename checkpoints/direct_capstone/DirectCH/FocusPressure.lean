import checkpoints.direct_capstone.DirectCH.ArcLayers
import checkpoints.direct_capstone.DirectCH.DuplexDegree

/-! # One target can absorb the full price increase -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Focus
open Finset Separation Adaptive
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {S C G : Finset V} {i j k : V} {u f b θ : ℝ}

open ArcLayer

def extra (S : Finset V) (k : V) (θ : ℝ) (i j : V) :=
  if i ∈ S ∧ j = k then θ else 0

def corner (G : Finset V) (k : V) (θ : ℝ) (j l : V) :=
  if j = k ∧ l ∉ G then θ else 0

private lemma income (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (S : Finset V)
    (k : V) (θ : ℝ) :
    reward D w (fun i j => c * w j + extra S k θ i j) =
      c * pairMass w (arrows D) + θ * mass w (S ∩ inN D k) := by
  have part : (∑ p ∈ arrows D, w p.1 * extra S k θ p.1 p.2) =
      θ * mass w (S ∩ inN D k) := by
    rw [← univ_inter (arrows D), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type]
    have eq : S ∩ inN D k = univ.filter (fun i => i ∈ S ∧ D i k) := by ext; simp [mem_inN]
    rw [mass,eq,sum_filter,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single k]
    · by_cases g : D i k <;> by_cases t : i ∈ S <;> simp [extra,g,t,mul_comm]
    · intro j _ ne
      simp [extra,ne]
    simp
  unfold reward pairMass
  simp only [mul_add, sum_add_distrib, mul_left_comm (w _) c, ← mul_sum, part]

private lemma cost (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (G : Finset V)
    (k : V) (θ : ℝ) :
    ArcLayer.charge D (fun j l => c * w j + corner G k θ j l) =
      c^2 * pairMass w (gaps D) + 2*c*θ * mass w (SeymourCuts.holes D k \ G) := by
  have part : (∑ e ∈ gaps D, corner G k θ e.1 e.2 * w e.2) =
      θ * mass w (SeymourCuts.holes D k \ G) := by
    rw [← univ_inter (gaps D), ← filter_mem_eq_inter, sum_filter, Fintype.sum_prod_type,
      sum_eq_single k]
    · have eq : SeymourCuts.holes D k \ G = univ.filter (fun y => (k, y) ∈ gaps D ∧ y ∉ G) := by
        ext y
        simp [SeymourCuts.holes,ne_comm]
      rw [mass,eq,sum_filter,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      simp [corner,ite_and,mul_ite,ite_mul]
    · intro x _ ne
      simp [corner,ne]
    simp
  have rev : (∑ e ∈ gaps D, corner G k θ e.2 e.1 * w e.1) =
      θ * mass w (SeymourCuts.holes D k \ G) := by
    rw [← part]
    refine sum_bij (fun e _ => e.swap) (fun e he => Cost.gap_symm D _ _ he)
      (fun _ _ _ _ eq => Prod.swap_injective eq) ?_ (fun e _ => rfl)
    exact fun e he => ⟨e.swap, Cost.gap_symm D _ _ he, Prod.swap_swap e⟩
  have eq (e : V × V) (he : e ∈ gaps D) :
      (c * w e.1 + corner G k θ e.1 e.2) * (c * w e.2 + corner G k θ e.2 e.1) =
      c^2 * (w e.1 * w e.2) + c * (corner G k θ e.1 e.2 * w e.2) +
        c * (corner G k θ e.2 e.1 * w e.1) := by
    have ne := (mem_gaps.mp he).1
    unfold corner
    split_ifs with a b d
    · exact (ne (a.1.trans b.1.symm)).elim
    all_goals ring
  unfold ArcLayer.charge pairMass
  rw [sum_congr rfl eq, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    part,rev]
  ring

def error (W : ℝ) := (1+c^2)*(W^2-2*W)-2*c*W

structure Uniform (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) : Prop where
  free : IsQFree D 3
  positive : ∀ i, 0 < w i
  reg : ∀ i, mass w (outN D i) = 1

omit [DecidableEq V] in
lemma Uniform.nn (F : Uniform D w) (i : V) : 0 ≤ w i := (F.positive i).le

/-- All incoming arcs from S to one target k get the increase θ. Only
diagonals leaving G are charged and the quadratic term vanishes. -/
theorem single (F : Uniform D w) (no : ∀ l ∈ G, ∀ i ∈ S, ¬ D l i)
    (k : V) (p : 0 ≤ θ) (cut : Cuts D w (fun i j => c * w j + extra S k θ i j) 0) :
    2 * θ * (mass w (S ∩ inN D k) - c * mass w (SeymourCuts.holes D k \ G)) ≤
      error (∑ i, w i) := by
  have link : Backs D (fun i j => c * w j + extra S k θ i j)
      (fun j l => c * w j + corner G k θ j l) := by
    intro i j _ l _ _ _ li
    refine add_le_add le_rfl ?_
    unfold extra corner
    split_ifs with a b b
    · exact le_rfl
    · exact (b ⟨a.2,fun hl => no l hl i a.1 li⟩).elim
    · exact p
    exact le_rfl
  have pay := bound F.free F.nn (fun _ j _ => add_nonneg (mul_nonneg c_pos.le (F.nn j))
      (by unfold extra; split <;> first | exact p | exact le_rfl))
    (fun j _ _ => add_nonneg (mul_nonneg c_pos.le (F.nn j))
      (by unfold corner; split <;> first | exact p | exact le_rfl)) link cut
  rw [income,cost] at pay
  have arc : pairMass w (arrows D) = ∑ i, w i := by
    rw [arc_rows]
    change (∑ i, w i * mass w (outN D i)) = _
    simp [F.reg]
  have sq := Cost.pair_square F.free w
  rw [arc] at sq pay
  have z : budget w 0 = 0 := by simp [budget]
  rw [z] at pay
  unfold error
  unfold c beta at pay ⊢
  linarith only [pay,sq,show 0 ≤ ∑ i, w i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]

end
end LeanCH.DirectCapstone.PathPrune.Focus

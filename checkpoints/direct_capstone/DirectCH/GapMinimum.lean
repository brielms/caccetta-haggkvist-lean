import checkpoints.direct_capstone.DirectCH.PathDegree

/-! # Minimizing the price of a set of pairs

Only vertices of positive weight have to meet the outgoing floor.
Capping every weight at the floor preserves feasibility. This gives
a minimum on a finite box, including solutions on smaller supports.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Cost
open Finset Filter Topology
noncomputable section

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]
    {w z u p : V → ℝ} {X : Finset (V × V)} {r a : ℝ}

def Feasible (D : V → V → Prop) [DecidableRel D] (r : ℝ) (w : V → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
    ∀ i, 0 < w i → r ≤ ∑ j ∈ outN D i, w j

lemma Feasible.total (f : Feasible D r w) : r ≤ ∑ i, w i := by
  obtain ⟨i, hi⟩ := f.2.1
  exact (f.2.2 i hi).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun j _ _ => f.1 j))

lemma Feasible.cap (f : Feasible D r w) (hr : 0 < r) :
    Feasible D r (fun i => min (w i) r) := by
  obtain ⟨i, hi⟩ := f.2.1
  have nn (j) : 0 ≤ min (w j) r := le_min (f.1 j) hr.le
  refine ⟨nn, ⟨i, lt_min hi hr⟩, ?_⟩
  intro k hk
  by_cases some : ∃ j ∈ outN D k, r ≤ w j
  · obtain ⟨j, hj, big⟩ := some
    calc
      r = min (w j) r := (min_eq_right big).symm
      _ ≤ ∑ j ∈ outN D k, min (w j) r := single_le_sum (fun y _ => nn y) hj
  · refine (f.2.2 k (lt_of_lt_of_le hk (min_le_left _ _))).trans_eq ?_
    exact sum_congr rfl fun j hj =>
      (min_eq_left (le_of_not_ge fun b => some ⟨j, hj, b⟩)).symm

private lemma closed (hr : 0 < r) (D : V → V → Prop) [DecidableRel D] :
    IsClosed {w | Feasible D r w} := by
  have eq : {w | Feasible D r w} =
      (⋂ i, {w : V → ℝ | 0 ≤ w i}) ∩ {w | r ≤ ∑ i, w i} ∩
        (⋂ i, ({w | w i ≤ 0} ∪ {w | r ≤ ∑ j ∈ outN D i, w j})) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union]
    constructor
    · intro f
      exact ⟨⟨f.1, f.total⟩, fun i => or_iff_not_imp_left.mpr fun pos =>
        f.2.2 i (lt_of_not_ge pos)⟩
    · rintro ⟨⟨nn, big⟩, rows⟩
      refine ⟨nn, ?_, fun i hi => (rows i).resolve_left hi.not_ge⟩
      by_contra! no
      have zero : (∑ i, w i) ≤ 0 := sum_nonpos fun i _ => no i
      exact hr.not_ge (big.trans zero)
  rw [eq]
  exact ((isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le continuous_const (by fun_prop))).inter (isClosed_iInter fun i =>
      (isClosed_le (continuous_apply i) continuous_const).union
        (isClosed_le continuous_const (by fun_prop)))

theorem minimum (X : Finset (V × V)) (hr : 0 < r) (f : Feasible D r w) :
    ∃ z, Feasible D r z ∧ ∀ u, Feasible D r u → pairMass z X ≤ pairMass u X := by
  let K := Set.Icc (0 : V → ℝ) (fun _ => r) ∩ {u | Feasible D r u}
  have comp : IsCompact K := isCompact_Icc.inter_right (closed hr D)
  have box {u : V → ℝ} (v : Feasible D r u) : (fun i => min (u i) r) ∈ K :=
    ⟨⟨(v.cap hr).1, fun i => min_le_right _ _⟩, v.cap hr⟩
  have cont : Continuous (fun z => pairMass z X) := by unfold pairMass; fun_prop
  obtain ⟨z, hz, least⟩ := comp.exists_isMinOn ⟨_, box f⟩ cont.continuousOn
  refine ⟨z, hz.2, fun u v => (least (box v)).trans ?_⟩
  exact sum_le_sum fun e _ => mul_le_mul (min_le_left _ _) (min_le_left _ _)
    ((v.cap hr).1 e.2) (v.1 e.1)

end
end LeanCH.DirectCapstone.PathPrune.Cost

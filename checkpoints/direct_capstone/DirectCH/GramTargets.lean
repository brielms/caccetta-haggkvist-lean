import checkpoints.direct_capstone.DirectCH.GramLoads

/-! # A common price for all sources selecting the same row -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

namespace Transport
variable {V ι : Type} [DecidableEq V] [Fintype ι]
  {D : V → V → Prop} [DecidableRel D] {S : Finset V}
  {v x : V → ι → ℝ} {z : V → ℝ} {p f : V → V} {e : V → Finset V}

def demand (D : V → V → Prop) [DecidableRel D] (v : V → ι → ℝ) (S : Finset V) (f : V → V) :=
  ∑ i ∈ S, 3 * ∑ j ∈ S, if D (f i) j then prod v v i j else 0

def arrival (v : V → ι → ℝ) (S : Finset V) (f : V → V) (a : V) (k : ι) :=
  ∑ i ∈ group S f a, v i k

def errorSq (v x : V → ι → ℝ) (S : Finset V) (f : V → V) :=
  ∑ a ∈ S, ∑ k, (arrival v S f a k - x a k) ^ 2

variable [Fintype V]

private theorem reduce (v x : V → ι → ℝ) (S : Finset V)
    (hit : ∀ i ∈ S, f i ∈ S) :
    2 * (∑ i ∈ S, prod v x i (f i)) + errorSq v x S f =
      (∑ a, total v (group S f a)) + size x S := by
  have occ : (∑ a, total v (group S f a)) = ∑ a ∈ S, total v (group S f a) := by
    apply (sum_subset (subset_univ S) ?_).symm
    intro a _ ha
    have eq : group S f a = ∅ := filter_eq_empty_iff.mpr fun i hi he =>
      ha (he ▸ hit i hi)
    simp [eq,total]
  have flow : (∑ i ∈ S, prod v x i (f i)) =
      ∑ a ∈ S, ∑ k, arrival v S f a k * x a k := by
    rw [← sum_fiberwise_of_maps_to (s := S) (g := f) (t := S) (fun i hi => hit i hi)]
    refine sum_congr rfl fun a _ => ?_
    simp only [arrival,group,prod,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [flow,occ]
  unfold size errorSq
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [total_sq]
  simp only [prod,arrival,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem targets (rows : Below D v x S z) (hit : ∀ i ∈ S, f i ∈ S)
    (adj : ∀ i ∈ S, i = f i ∨ D i (f i)) :
    2 * (∑ i ∈ S, z i) + errorSq v x S f ≤
      (∑ a, total v (group S f a)) + size x S + 2 * demand D v S f := by
  have h := sum_le_sum fun i hi => rows i hi (f i) (hit i hi) (adj i hi)
  simp only [costs, sum_add_distrib] at h
  unfold demand
  linarith only [h, reduce v x S hit]

/-- This comparison is pointwise in both vector families. The target
selection f, the source labels p and the charged sets e may all vary. -/
theorem combine (hf : IsQFree D 3) (nn : ∀ i j, 0 ≤ prod v v i j)
    (safe : Safe D S p e) (rows : Below D v x S z) (hit : ∀ i ∈ S, f i ∈ S)
    (adj : ∀ i ∈ S, i = f i ∨ D i (f i)) (children : ∀ a, Test D (group S p a))
    (cap : 2 * demand D v S f + (∑ a, total v (group S f a)) ≤
      (∑ a, total v (group S p a)) + gaps D v S - size v S + shift v e S + errorSq v x S f) :
    2 * (self D v S + ∑ i ∈ S, z i) ≤ 4 * total v S + size x S - size v S := by
  linarith only [sources hf nn safe rows children, targets rows hit adj, count hf v S, cap]

omit [Fintype V] in
private theorem untouched (nn : ∀ i j, 0 ≤ prod v v i j) (safe : Safe D S p e) :
    shift v e S ≤ gaps D v S - size v S := by
  unfold shift gaps size
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold gap charge
  rw [add_sub_cancel_left, ← sum_filter]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => nn i k)
  intro k hk
  obtain ⟨sk,diff,back⟩ := safe.away i hi k hk
  exact mem_filter.mpr ⟨sk, fun b => diff (congrArg p b),
    safe.avoid i hi i hi (.inl rfl) rfl k hk,back⟩


theorem uncovered (hf : IsQFree D 3) (nn : ∀ i j, 0 ≤ prod v v i j)
    (rows : Below D v x S z) (hit : ∀ i ∈ S, f i ∈ S)
    (adj : ∀ i ∈ S, i = f i ∨ D i (f i))
    (stop : ∀ i ∈ S, ∀ k ∈ S, D i k → ¬D (f i) k)
    (ih : ∀ T ⊂ S, Test D T) :
    2 * (self D v S + ∑ i ∈ S, z i) ≤ 4 * total v S + size x S - size v S := by
  let e := fun i => S.filter (D (f i))
  have one (i) (hi : i ∈ S) (k) (hk : k ∈ e i) : ¬D k i := by
    have b := (mem_filter.mp hk).2
    rcases adj i hi with eq|a
    · rw [← eq] at b
      exact isQFree_asym (by decide : 2 ≤ 3) hf b
    exact isQFree_no_tri le_rfl hf a b
  have safe : Safe D S f e := by
    constructor
    · intro i hi k hk
      obtain ⟨sk,a⟩ := mem_filter.mp hk
      refine ⟨sk,fun eq => ?_, one i hi k hk⟩
      rw [← eq] at a
      rcases adj k sk with eq|link
      · rw [← eq] at a
        exact isQFree_irrefl (by decide : 1 ≤ 3) hf k a
      exact isQFree_asym (by decide : 2 ≤ 3) hf a link
    intro i _ j hj _ eq k hk link
    have no := stop j hj k (mem_filter.mp hk).1 link
    rw [eq] at no
    exact no (mem_filter.mp hk).2
  have eq : shift v e S = demand D v S f := by simp only [shift,charge,e,sum_filter,demand]
  have le := untouched nn safe
  have pos : 0 ≤ errorSq v x S f :=
    sum_nonneg fun i _ => sum_nonneg fun t _ => sq_nonneg _
  by_cases proper : ∀ a, group S f a ⊂ S
  · exact combine hf nn safe rows hit adj (fun a => ih _ (proper a))
      (by linarith only [le,eq,pos])
  push Not at proper
  obtain ⟨a,ha⟩ := proper
  have sub : S ⊆ group S f a := by
    by_contra no
    exact ha ⟨filter_subset _ _,no⟩
  have fe (i) (hi : i ∈ S) : f i = a := (mem_filter.mp (sub hi)).2
  have zero : shift v e S = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have empty : e i = ∅ := eq_empty_iff_forall_notMem.mpr fun k hk =>
      (safe.away i hi k hk).2.1 ((fe k (mem_filter.mp hk).1).trans (fe i hi).symm)
    simp [charge,empty]
  have tot : (∑ j, total v (group S f j)) = total v S := by
    rw [sum_eq_single a]
    · rw [show group S f a = S from Subset.antisymm (filter_subset _ _) sub]
    · intro j _ ne
      have empty : group S f j = ∅ := filter_eq_empty_iff.mpr fun i hi he =>
        ne (he.symm.trans (fe i hi))
      simp [empty,total]
    simp
  linarith only [count hf v S, targets rows hit adj, zero,eq,le,pos,tot]

end Transport

end
end LeanCH.DirectCapstone.LoadCollision

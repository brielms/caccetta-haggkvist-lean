import checkpoints.compromise_generic_20261201.cg_StarRoot

namespace CH.CompromiseGeneric.StarSampling
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Transpose the two rooted neighbourhood partitions. The free entries are
the total outdegree and indegree of the original root. -/
def Counts.swap (d h a : ℕ) (s : Counts) : Counts :=
  ⟨s.outA,d-(if a=0 then 1 else 0)-s.outA-s.inA,s.inA,
   s.outP,h-(if a=3 then 1 else 0)-s.outP-s.inP,s.inP⟩

theorem actual_swap (lo : ∀ v, ¬A v v) (di : ∀ v w, A v w → ¬A w v)
    (y u : V) (split : Bool) :
    actual A u y=(actual A y u).swap (outN A y).card (inN A y).card (tag A y split u) := by
  have o := root_parts lo di u (outN A y)
  have i := root_parts lo di u (inN A y)
  have co : u∈outN A y ↔ tag A y split u=0 := (mem_outN ..).trans (tag_zero ..).symm
  have ci : u∈inN A y ↔ tag A y split u=3 := (mem_inN ..).trans (tag_three di ..).symm
  rw [if_congr co rfl rfl] at o
  rw [if_congr ci rfl rfl] at i
  simp only [actual,Counts.swap]
  rw [inter_comm (outN A u) (outN A y),inter_comm (inN A u) (outN A y),
      inter_comm (outN A u) (inN A y),inter_comm (inN A u) (inN A y)]
  congr 1 <;> omega

omit [Fintype V] in
/-- An arbitrary antisymmetric score on ordered pairs has a root at which
its total is nonpositive. Diagonal terms vanish, so self-pairs are excluded. -/
theorem exists_exchange_root (R : Finset V) (live : R.Nonempty) (score : V → V → ℤ) :
    ∃ y∈R, (∑ u∈R.erase y, (score y u-score u y))≤0 := by
  classical
  have delete (y : V) (hy : y∈R) :
      (∑ u∈R.erase y, (score y u-score u y))=∑ u∈R, (score y u-score u y) := by
    simpa only [sub_self,add_zero] using sum_erase_add R (fun u => score y u-score u y) hy
  have total : (∑ y∈R, ∑ u∈R.erase y, (score y u-score u y))=0 := by
    rw [sum_congr rfl delete]
    simp only [sum_sub_distrib]
    rw [sum_comm (s:=R) (t:=R) (f:=score)]
    exact sub_self _
  by_contra! positive
  have strict := sum_pos (s:=R) positive live
  omega

end CH.CompromiseGeneric.StarSampling

/-- info: 'CH.CompromiseGeneric.StarSampling.actual_swap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.StarSampling.actual_swap

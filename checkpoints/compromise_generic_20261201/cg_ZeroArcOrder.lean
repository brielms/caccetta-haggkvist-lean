import checkpoints.compromise_generic_20261201.cg_ArcRanks
import checkpoints.compromise_generic_20261201.cg_ReturnPacking

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Missing adjacencies on either side of an arc consume actual returning
vertices, regardless of the two indegrees. -/
theorem arc_holes (g : RowReplacement.Regular A d) {y a : V} (edge : A y a) (narrow : (neutral A y).card<d) :
    outN A y∩neutral A a⊆mark A a true ∧ inN A a∩neutral A y⊆mark A y true := by
  have head := (mem_outN ..).mpr edge
  constructor
  · intro v hv
    obtain ⟨r,z⟩ := mem_inter.mp hv
    have overlap := row_overlap g r head
    obtain ⟨p,q⟩ := partition_sizes (fun x e => g.digon x x e e) g.digon y
    rw [g.degree] at p
    exact mem_filter.mpr ⟨z,Or.inr (card_pos.mp (by omega))⟩
  · intro v hv
    obtain ⟨p,z⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨z,Or.inr ⟨a,mem_inter.mpr ⟨(mem_outN ..).mpr ((mem_inN ..).mp p),head⟩⟩⟩

/-- A degree-free bound for any arc whose endpoints both have zero returns.
Their neutral populations need not be equal. -/
theorem zero_arc_order (g : RowReplacement.Regular A d) (small : SmallUpTo A d) {y a : V} (edge : A y a)
    (narrow : (neutral A y).card<d) (zy : mark A y true=∅) (za : mark A a true=∅) :
    5*d+2≤3*((neutral A y).card+(neutral A a).card) := by
  have ⟨m,n⟩ := arc_holes g edge narrow
  rw [zy] at n; rw [za] at m
  have mh := card_le_card m
  have nh := card_le_card n
  simp only [card_empty] at mh nh
  have rank := arc_rank_bounds g small edge narrow
  dsimp only at rank
  have clear : unmarked A y=neutral A y := by simp [unmarked,zy]
  have hit := row_hits_neutral (fun x e => g.digon x x e e) g.digon g.triangle d g.degree y ((mem_outN ..).mpr edge)
  have bound := rank.2.1 (clear ▸ hit)
  rw [zy,inter_empty,card_empty] at bound
  omega

/-- All vertices above the same density threshold with zero returns form
an independent set and their entire closed rows pack into the graph. -/
theorem dense_zero_bound (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (S : Finset V) (z : ℕ)
    (zero : ∀ u∈S, mark A u true=∅) (tight : ∀ u∈S, (neutral A u).card≤z) (narrow : z<d)
    (dense : 6*z<5*d+2) : S.card*(d+1)≤Fintype.card V := by
  have ind (u : V) (hu : u∈S) (v : V) (hv : v∈S) : ¬A u v := by
    intro e
    have lower := zero_arc_order g small e ((tight u hu).trans_lt narrow) (zero u hu) (zero v hv)
    have uy := tight u hu
    have vy := tight v hv
    omega
  have bound := independent_packing S ind (fun u hu _ _ _ => Or.inl (zero u hu))
  simpa only [g.degree,sum_const,smul_eq_mul] using bound

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.dense_zero_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.dense_zero_bound

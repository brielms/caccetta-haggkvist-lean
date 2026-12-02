import checkpoints.compromise_generic_20261201.cg_DensePairs
import checkpoints.compromise_generic_20261201.cg_PartialBudget

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Two incomparable vertices in a common carrier both omit its two distinguished
members. The degree correction works for arbitrary finite carriers and rows. -/
theorem overlap_omit_two {u v : V} {B : Finset V} (distinct : u≠v) (hu : u∈B) (hv : v∈B)
    (noUU : ¬A u u) (noUV : ¬A u v) (noVU : ¬A v u) (noVV : ¬A v v)
    (cu : outN A u⊆B) (cv : outN A v⊆B) :
    (outN A u).card+(outN A v).card+2≤B.card+(outN A u∩outN A v).card := by
  let C := (B.erase u).erase v
  have sub {w : V} (h : outN A w⊆B) (wu : ¬A w u) (wv : ¬A w v) : outN A w⊆C := by
    intro a ha
    exact mem_erase.mpr ⟨fun e => wv (e ▸ (mem_outN ..).mp ha),
      mem_erase.mpr ⟨fun e => wu (e ▸ (mem_outN ..).mp ha),h ha⟩⟩
  have ov := overlap_in (sub cu noUU noUV) (sub cv noVU noVV)
  have vm := mem_erase.mpr ⟨distinct.symm,hv⟩
  have n₁ := card_erase_add_one hu
  have n₂ := card_erase_add_one vm
  change ((B.erase u).erase v).card+1=(B.erase u).card at n₂
  dsimp [C] at ov
  omega

/-- A common parent of an incomparable pair has a smaller indegree ceiling
when the two vertices share few heads. -/
theorem common_parent_bound {d : ℕ} (g : RowReplacement.Regular A d) {p u v : V}
    (pu : A p u) (pv : A p v) (non : v∈neutral A u) :
    2*d+3+(inN A p).card≤Fintype.card V+(outN A u∩outN A v).card := by
  obtain ⟨vu,noVU,noUV⟩ := (RowReplacement.neutral_iff ..).mp non
  have ur := (mem_outN ..).mpr pu
  have vr := (mem_outN ..).mpr pv
  have ov := overlap_omit_two vu.symm (rows_available g.digon p ur) (rows_available g.digon p vr)
    (fun e => g.digon _ _ e e) noUV noVU (fun e => g.digon _ _ e e)
    (row_heads_available g.digon g.triangle p ur) (row_heads_available g.digon g.triangle p vr)
  rw [g.degree,g.degree] at ov
  have := (partition_sizes (fun a e => g.digon a a e e) g.digon p).2
  omega

/-- Inclusion-exclusion on the three outgoing rows of an independent triple.
Every selected vertex itself uses one additional place. -/
theorem independent_overlap_three {a b c : V} (lo : ∀ u, ¬A u u)
    (ab : b∈neutral A a) (ac : c∈neutral A a) (bc : c∈neutral A b) :
    (outN A a).card+(outN A b).card+(outN A c).card+3≤Fintype.card V+
      (outN A a∩outN A b).card+(outN A a∩outN A c).card+(outN A b∩outN A c).card := by
  obtain ⟨ba,ba',ab'⟩ := (RowReplacement.neutral_iff ..).mp ab
  obtain ⟨ca,ca',ac'⟩ := (RowReplacement.neutral_iff ..).mp ac
  obtain ⟨cb,cb',bc'⟩ := (RowReplacement.neutral_iff ..).mp bc
  let S := (outN A a∪outN A b)∪outN A c
  have aS : a∉S := by simp [S,lo,ba',ca']
  have bS : b∉S := by simp [S,lo,ab',cb']
  have cS : c∉S := by simp [S,lo,ac',bc']
  have cap := card_le_univ (insert a (insert b (insert c S)))
  rw [card_insert_of_notMem (by simp [ba.symm,ca.symm,aS]),
      card_insert_of_notMem (by simp [cb.symm,bS]),card_insert_of_notMem cS] at cap
  have p := card_union_add_card_inter (outN A a) (outN A b)
  have q := card_union_add_card_inter (outN A a∪outN A b) (outN A c)
  have upper := card_union_le (outN A a∩outN A c) (outN A b∩outN A c)
  rw [←union_inter_distrib_right] at upper
  dsimp [S] at cap
  omega

theorem unmarked_overlap_bound {d : ℕ} (g : RowReplacement.Regular A d) {p u v : V}
    (pu : u∈unmarked A p) (pv : v∈unmarked A p) (non : v∈neutral A u) :
    3*d+3≤Fintype.card V+(outN A u∩outN A v).card := by
  obtain ⟨vu,noVU,noUV⟩ := (RowReplacement.neutral_iff ..).mp non
  have ov := overlap_omit_two vu.symm (mem_union_left (inN A p) (mem_sdiff.mp pu).1)
    (mem_union_left (inN A p) (mem_sdiff.mp pv).1) (fun e => g.digon _ _ e e)
    noUV noVU (fun e => g.digon _ _ e e) (confined_unmarked pu) (confined_unmarked pv)
  have bound := card_union_le (neutral A p) (inN A p)
  rw [g.degree,g.degree] at ov
  obtain ⟨p0,p1⟩ := partition_sizes (fun w e => g.digon w w e e) g.digon p
  rw [g.degree] at p0
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.common_parent_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.common_parent_bound

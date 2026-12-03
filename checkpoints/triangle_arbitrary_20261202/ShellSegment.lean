import checkpoints.compromise_generic_20261201.cg_CompletedReturns

namespace CH.CompromiseGeneric.ShellSegment
open Finset CH.CompromiseSeven MaxRoot RowReplacement
variable {V : Type*} [DecidableEq V]

/-- Successive bounds on the number of outgoing edges crossing a partially retained shell. -/
def cost (q n : ℕ) : ℕ → ℕ
  | 0 => 0
  | h+1 => cost q n h + (n-h-1)/q

/-- Lower-degree theorems on the induced subsets of a shell replace the restriction
that its size be at most twice the cycle cutoff. Both the individual loss and its
sum are controlled for each requested size. -/
theorem segment {q : ℕ} (row : V → Finset V) (N : Finset V)
    (low : ∀ R ⊆ N, R.Nonempty → ∃ x ∈ R, (row x ∩ R).card ≤ (R.card-1)/q)
    (h : ℕ) (room : h ≤ N.card) :
    ∃ S ⊆ N, S.card = h ∧
      (∀ z ∈ S, (row z ∩ (N \ S)).card ≤ (N.card-1)/q) ∧
      ∑ z ∈ S, (row z ∩ (N \ S)).card ≤ cost q N.card h := by
  induction h with
  | zero => exact ⟨∅,empty_subset _,card_empty,by simp,by simp [cost]⟩
  | succ h ih =>
    obtain ⟨S,sub,sz,cap,total⟩ := ih (by omega)
    have size := card_sdiff_add_card_eq_card sub
    have ne : (N \ S).Nonempty := card_pos.mp (by omega)
    obtain ⟨x,mem,cheap⟩ := low (N \ S) sdiff_subset ne
    obtain ⟨xn,xs⟩ := mem_sdiff.mp mem
    have shrink : N \ insert x S ⊆ N \ S := by
      intro a ha
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1,fun hit => (mem_sdiff.mp ha).2 (mem_insert_of_mem hit)⟩
    have mono (z : V) : (row z ∩ (N \ insert x S)).card ≤ (row z ∩ (N \ S)).card := by
      apply card_le_card
      intro v hv
      exact mem_inter.mpr ⟨(mem_inter.mp hv).1,shrink (mem_inter.mp hv).2⟩
    have rate : ((N \ S).card-1)/q ≤ (N.card-1)/q :=
      Nat.div_le_div_right (by omega)
    refine ⟨insert x S,insert_subset xn sub,by rw [card_insert_of_notMem xs,sz],?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | old
      · exact (mono z).trans (cheap.trans rate)
      · exact (mono z).trans (cap z old)
    · rw [sum_insert xs,cost]
      have prev := (sum_le_sum (s := S) (fun z _ => mono z)).trans total
      have eq : (N \ S).card = N.card - h := by omega
      rw [eq] at cheap
      exact ((Nat.add_le_add ((mono x).trans cheap) prev)).trans_eq (Nat.add_comm ..)

variable [Fintype V] {A : V → V → Prop} [DecidableRel A]

/-- A strict second neighbor that does not return into the first row has many
heads beyond the first two rows. Marked vertices may absorb one head each. -/
theorem exterior_row {d q : ℕ} (g : Regular A d) (y : V)
    (B : Finset V) (inside : B ⊆ second A y)
    (clear : ∀ z ∈ B, Disjoint (outN A z) (outN A y))
    (low : ∃ z ∈ B, (outN A z ∩ B).card ≤ (B.card-1)/q) :
    ∃ z ∈ B, d ≤ (B.card-1)/q + ((second A y).card-B.card) +
        (outN A z \ (outN A y ∪ second A y)).card := by
  obtain ⟨z,hz,cheap⟩ := low
  refine ⟨z,hz,?_⟩
  have dis : outN A z ∩ outN A y = ∅ := disjoint_iff_inter_eq_empty.mp (clear z hz)
  have split := column_split A d g.degree y z
  rw [dis,card_empty,zero_add] at split
  have sub : outN A z ∩ second A y ⊆ (outN A z ∩ B) ∪ (second A y \ B) := by
    intro v hv
    by_cases vb : v ∈ B
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hv).1,vb⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_inter.mp hv).2,vb⟩)
  have ub := (card_le_card sub).trans (card_union_le _ _)
  have eq := card_sdiff_add_card_eq_card inside
  omega

end CH.CompromiseGeneric.ShellSegment

/-- info: 'CH.CompromiseGeneric.ShellSegment.segment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.ShellSegment.segment
/-- info: 'CH.CompromiseGeneric.ShellSegment.exterior_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.ShellSegment.exterior_row

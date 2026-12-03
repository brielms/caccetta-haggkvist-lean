import checkpoints.triangle_arbitrary_20261202.payment.MinimumReceiver

namespace CH.TrianglePayment.Receiver
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric.RowReplacement
open CH.CompromiseGeneric.WeightedSeymour
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Strict second neighbors in the induced graph, retaining the
intermediate vertex as well as the target. -/
def internalSecond (A : V → V → Prop) [DecidableRel A] (U : Finset V) (x : V) : Finset V :=
  (second A x∩U).filter (fun y => ∃a∈U,A x a ∧ A a y)

/-- Remove b and all its parents. For a retained root x the ordinary
payment changes by a completely determined amount. The extra term counts
retained strict second targets whose two-step paths go through the cut. -/
theorem receiver_account (di : ∀u v,A u v → ¬A v u) (tri : ∀u v w,A u v → A v w → ¬A w u)
    (b x : V) (outside : x≠b ∧ ¬A x b)
    (complete : ∀u,A u b → u∈neutral A x → u∈second A x) :
    let P := inN A b
    let U := univ \ insert b P
    let k := (outN A x∩P).card
    let β := if A b x ∨ (outN A x∩P).Nonempty then 1 else 0
    let extra := ((second A x∩U) \ internalSecond A U x).card
    (inN A x).card+(second A x).card+k =
      (inN A x∩U).card+(internalSecond A U x).card+P.card+β+extra ∧
      (outN A x).card = (outN A x∩U).card+k := by
  classical
  let P := inN A b
  let U := univ \ insert b P
  let D := inN A x ∪ second A x
  let B := A b x ∨ (outN A x∩P).Nonempty
  have nc : b∉P := fun h => di _ _ ((mem_inN ..).mp h) ((mem_inN ..).mp h)
  have moved (u : V) : u∉U ↔ u=b ∨ u∈P := by
    by_cases h : u = b <;> simp [U, h]
  have dp {u : V} (up : u∈P) : u∈D ↔ u∉outN A x := by
    have ne : u≠x := by rintro rfl; exact outside.2 ((mem_inN ..).mp up)
    constructor
    · intro hu hit
      rcases mem_union.mp hu with par|sec
      · exact di _ _ ((mem_inN ..).mp par) ((mem_outN ..).mp hit)
      · exact ((mem_second ..).mp sec).2.1 ((mem_outN ..).mp hit)
    · intro no
      by_cases par : A u x
      · exact mem_union_left _ ((mem_inN ..).mpr par)
      · exact mem_union_right _ (complete _ ((mem_inN ..).mp up)
          ((neutral_iff ..).mpr ⟨ne,par,fun h => no ((mem_outN ..).mpr h)⟩))
  have bd : b∈D ↔ B := by
    constructor
    · intro hb
      rcases mem_union.mp hb with par|sec
      · exact Or.inl ((mem_inN ..).mp par)
      · obtain ⟨_,_,a,xa,ab⟩ := (mem_second ..).mp sec
        exact Or.inr ⟨a,mem_inter.mpr ⟨(mem_outN ..).mpr xa,(mem_inN ..).mpr ab⟩⟩
    · rintro (par|⟨a,ha⟩)
      · exact mem_union_left _ ((mem_inN ..).mpr par)
      · exact mem_union_right _ ((mem_second ..).mpr ⟨outside.1.symm,outside.2,a,
          (mem_outN ..).mp (mem_inter.mp ha).1,(mem_inN ..).mp (mem_inter.mp ha).2⟩)
  have removed : (D\U).card=(P\outN A x).card+(if B then 1 else 0) := by
    have absent : b∉P\outN A x := fun h => nc (mem_sdiff.mp h).1
    by_cases h : B
    · have eq : D\U=insert b (P\outN A x) := by
        ext u; simp only [mem_sdiff,moved,mem_insert]
        by_cases ub : u=b
        · subst u; simp [bd.mpr h]
        · by_cases up : u∈P <;> simp [ub,up,dp]
      rw [eq,card_insert_of_notMem absent,ite_eq_left h]
    · have eq : D\U=P\outN A x := by
        ext u; simp only [mem_sdiff,moved]
        by_cases ub : u=b
        · subst u; simp [bd.not.mpr h,nc]
        · by_cases up : u∈P <;> simp [ub,up,dp]
      rw [eq,ite_eq_right h,Nat.add_zero]
  have splitOut : outN A x\U=outN A x∩P := by
    ext u; simp only [mem_sdiff,moved,mem_inter]
    constructor
    · rintro ⟨xu,rfl|up⟩
      · exact False.elim (outside.2 ((mem_outN ..).mp xu))
      · exact ⟨xu,up⟩
    · exact fun h => ⟨h.1,Or.inr h.2⟩
  have dis : Disjoint (inN A x) (second A x) := disjoint_left.mpr (fun _ par sec =>
    ((neutral_iff ..).mp (second_subset_neutral tri x sec)).2.1 ((mem_inN ..).mp par))
  have total : D.card=(inN A x).card+(second A x).card := card_union_of_disjoint dis
  have inside : (D∩U).card=(inN A x∩U).card+(second A x∩U).card := by
    rw [show D∩U=(inN A x∩U)∪(second A x∩U) from union_inter_distrib_right ..]
    exact card_union_of_disjoint (dis.mono inter_subset_left inter_subset_left)
  have nPart := card_sdiff_add_card_eq_card (show internalSecond A U x ⊆ second A x∩U from filter_subset _ _)
  have pPart := card_sdiff_add_card_inter P (outN A x)
  rw [inter_comm] at pPart
  have dPart := card_sdiff_add_card_inter D U
  rw [total,inside,removed] at dPart
  have oPart := card_sdiff_add_card_inter (outN A x) U
  rw [splitOut] at oPart
  change (inN A x).card+(second A x).card+(outN A x∩P).card =
    (inN A x∩U).card+(internalSecond A U x).card+P.card+(if B then 1 else 0)+
      ((second A x∩U) \ internalSecond A U x).card ∧
    (outN A x).card = (outN A x∩U).card+(outN A x∩P).card
  omega

/-- An ordinary induced compromise transfers at the very same retained
vertex if at most one third of the deleted block is in its outgoing row. -/
theorem transfer_same_vertex (di : ∀u v,A u v → ¬A v u) (tri : ∀u v w,A u v → A v w → ¬A w u)
    (b x : V) (outside : x≠b ∧ ¬A x b)
    (complete : ∀u,A u b → u∈neutral A x → u∈second A x) :
    let P := inN A b
    let U := univ\insert b P
    3*(outN A x∩P).card ≤ P.card+1 →
      2*(outN A x∩U).card ≤ (inN A x∩U).card+(internalSecond A U x).card →
      2*(outN A x).card ≤ (inN A x).card+(second A x).card := by
  dsimp only
  intro low paid
  obtain ⟨balance,degree⟩ := receiver_account di tri b x outside complete
  by_cases empty : (outN A x∩inN A b).Nonempty
  · rw [ite_eq_left (Or.inr empty)] at balance; omega
  · have z := not_nonempty_iff_eq_empty.mp empty
    rw [z,card_empty] at balance degree
    omega

end CH.TrianglePayment.Receiver

/--
info: 'CH.TrianglePayment.Receiver.transfer_same_vertex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CH.TrianglePayment.Receiver.transfer_same_vertex

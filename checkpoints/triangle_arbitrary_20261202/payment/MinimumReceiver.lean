import checkpoints.triangle_arbitrary_20261202.payment.FloorDescent
import checkpoints.compromise_generic_20261201.cg_IndegreeSwitch

namespace CH.TrianglePayment.Receiver
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric.RowReplacement
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Minimize one indegree over all vertices in all regular candidates on
the same vertex type. Both the carrier and the outdegree are preserved. -/
theorem minimum_receiver [Nonempty V] (g : Regular A d) :
    ∃(E : V → V → Prop) (_ : DecidableRel E) (b : V),Regular E d ∧
      ∀(F : V → V → Prop) [DecidableRel F],Regular F d → ∀x,(inN E b).card ≤ (inN F x).card := by
  classical
  let witness (k : ℕ) := ∃(F : V → V → Prop) (_ : DecidableRel F) (x : V),Regular F d ∧ (inN F x).card=k
  let b := Classical.choice (inferInstance : Nonempty V)
  have live : ∃k,witness k := ⟨_,A,inferInstance,b,g,rfl⟩
  obtain ⟨E,dec,u,reg,eq⟩ := Nat.find_spec live
  refine ⟨E,dec,u,reg,?_⟩
  intro F decF ok x
  exact eq ▸ Nat.find_min' live (show witness (inN F x).card from ⟨F,decF,x,ok,rfl⟩)

/-- A graph achieving the global minimum cannot perform a lowering
switch. Every parent of every vertex attaining this minimum receives a
two-step path from each neutral source. -/
theorem parents_reverse_full (g : Regular A d) {m : ℕ}
    (minimum : ∀(F : V → V → Prop) [DecidableRel F],Regular F d → ∀x,m ≤ (inN F x).card)
    {b u : V} (bm : (inN A b).card=m) (ub : A u b) {x : V} (n : u∈neutral A x) : u∈second A x := by
  by_contra miss
  obtain ⟨reg,drop⟩ := drop_donor g ub n miss
  have bound := minimum _ reg b
  omega

/-- At an energy maximum a missing reverse path forces the recipient to
have smaller indegree than the prescribed donor. -/
theorem reverse_full_on_nondecrease (g : Regular A d)
    (maximal : ∀(F : V → V → Prop) [DecidableRel F],Regular F d → energy F ≤ energy A)
    {u b x : V} (ub : A u b) (rank : (inN A b).card ≤ (inN A x).card) (n : u∈neutral A x) :
    u∈second A x := by
  by_contra miss
  obtain ⟨reg,_⟩ := drop_donor g ub n miss
  have strict := energy_switch ub ((neutral_iff ..).mp n).2.1 rank
  exact (not_lt_of_ge (maximal _ reg)) strict

/-- The parents of b that miss its head x are exactly those reached by
two-step paths from x with the intermediate vertex in the strict second
neighborhood of b. It is enough that b's parents receive a reverse path
whenever x is neutral to them. -/
theorem square_parents (g : Regular A d) {b x : V} (bx : A b x)
    (complete : ∀u,A u b → u∈neutral A x → u∈second A x) :
    inN A b \ inN A x =
      (outN A x∩second A b).biUnion (fun y => outN A y∩inN A b) := by
  ext u
  constructor
  · intro hu
    obtain ⟨ub,ux⟩ := mem_sdiff.mp hu
    have e := (mem_inN ..).mp ub
    have diff : u≠x := by rintro rfl; exact g.digon _ _ e bx
    have n := (neutral_iff ..).mpr ⟨diff,fun h => ux ((mem_inN ..).mpr h),g.triangle _ _ _ e bx⟩
    obtain ⟨_,_,y,xy,yu⟩ := (mem_second ..).mp (complete u e n)
    have yb : y≠b := by rintro rfl; exact g.digon _ _ bx xy
    exact mem_biUnion.mpr ⟨y,mem_inter.mpr ⟨(mem_outN ..).mpr xy,
      (mem_second ..).mpr ⟨yb,g.triangle _ _ _ yu e,x,bx,xy⟩⟩,mem_inter.mpr ⟨(mem_outN ..).mpr yu,ub⟩⟩
  · intro hu
    obtain ⟨y,hy,uy⟩ := mem_biUnion.mp hu
    exact mem_sdiff.mpr ⟨(mem_inter.mp uy).2,fun h => g.triangle _ _ _
      ((mem_outN ..).mp (mem_inter.mp hy).1) ((mem_outN ..).mp (mem_inter.mp uy).1) ((mem_inN ..).mp h)⟩

/-- A nondecreasing edge without a four-cycle in an energy maximizer
strictly enlarges the incoming set. Equal-indegree edges therefore lie
on directed squares. -/
theorem square_or_strict_growth (g : Regular A d)
    (maximal : ∀(F : V → V → Prop) [DecidableRel F],Regular F d → energy F ≤ energy A)
    {b x : V} (bx : A b x) (rank : (inN A b).card ≤ (inN A x).card) :
    (∃u y,A u b ∧ A x y ∧ A y u) ∨ inN A b ⊂ inN A x := by
  by_cases all : inN A b ⊆ inN A x
  · right
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨all,fun eq => ?_⟩
    have self : b∈inN A b := eq ▸ (mem_inN ..).mpr bx
    exact g.digon _ _ ((mem_inN ..).mp self) ((mem_inN ..).mp self)
  · obtain ⟨u,ub,miss⟩ := Finset.not_subset.mp all
    have cover := square_parents g bx (fun _ e n => reverse_full_on_nondecrease g maximal e rank n)
    have hit : u∈inN A b \ inN A x := mem_sdiff.mpr ⟨ub,miss⟩
    rw [cover] at hit
    obtain ⟨y,hy,yu⟩ := mem_biUnion.mp hit
    exact Or.inl ⟨u,y,(mem_inN ..).mp ub,(mem_outN ..).mp (mem_inter.mp hy).1,
      (mem_outN ..).mp (mem_inter.mp yu).1⟩

/-- At every global minimum each incoming edge lies on a directed square.
For every outgoing edge, all its unshared parents are paid by the displayed
union of ordinary strict second rows. -/
theorem minimum_structure [Nonempty V] (g : Regular A d) :
    ∃(E : V → V → Prop) (_ : DecidableRel E) (b : V),Regular E d ∧
      (∀(F : V → V → Prop) [DecidableRel F],Regular F d → ∀x,(inN E b).card ≤ (inN F x).card) ∧
      (∀u,E u b → ∃x y,E b x ∧ E x y ∧ E y u) ∧
      ∀x,E b x → inN E b \ inN E x =
        (outN E x∩second E b).biUnion (fun y => outN E y∩inN E b) := by
  obtain ⟨E,dec,b,reg,minimum⟩ := minimum_receiver g
  have full {u x} (ub : E u b) (n : u∈neutral E x) := parents_reverse_full reg minimum rfl ub n
  refine ⟨E,dec,b,reg,minimum,?_,fun x bx => square_parents reg bx (fun _ ub n => full ub n)⟩
  intro u ub
  have diff : ¬outN E b ⊆ outN E u := by
    intro below
    have eq := eq_of_subset_of_card_le below (by rw [reg.degree,reg.degree])
    have bb : b∈outN E b := eq ▸ (mem_outN ..).mpr ub
    exact reg.digon _ _ ((mem_outN ..).mp bb) ((mem_outN ..).mp bb)
  obtain ⟨x,bx,ux⟩ := Finset.not_subset.mp diff
  have arc := (mem_outN ..).mp bx
  have ne : u≠x := by rintro rfl; exact reg.digon _ _ ub arc
  have n := (neutral_iff ..).mpr ⟨ne,fun h => ux ((mem_outN ..).mpr h),reg.triangle _ _ _ ub arc⟩
  obtain ⟨_,_,y,xy,yu⟩ := (mem_second ..).mp (full ub n)
  exact ⟨x,y,arc,xy,yu⟩

end CH.TrianglePayment.Receiver

/-- info: 'CH.TrianglePayment.Receiver.minimum_structure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Receiver.minimum_structure

/-- info: 'CH.TrianglePayment.Receiver.square_or_strict_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Receiver.square_or_strict_growth

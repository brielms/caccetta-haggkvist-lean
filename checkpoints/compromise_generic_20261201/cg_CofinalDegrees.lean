import LeanCH.BR.BRClosedNeighborhoodRepair
import LeanCH.BR.Compose.FloorSix
import checkpoints.shen_extension.ReachTransition

namespace LeanCH.BR.CofinalDegrees
open Finset BRq2

/-- Substitute the boundary circulant of order q*s+1 at each original label. -/
def graph (G : CH.Digraph) (q s : ℕ) : CH.Digraph := fun a b =>
  let k := q*s+1
  if a/k = b/k then ClosedNeighborhoodRepair.graph q s (a%k) (b%k) else G (a/k) (b/k)

theorem quotient_free {G : CH.Digraph} {n q : ℕ} (free : QFree G (range n) q) (s : ℕ) :
    QFree (graph G q s) (range (n*(q*s+1))) q := by
  let k := q*s+1
  have kp : 0 < k := Nat.zero_lt_succ _
  refine qfree_of_quotient_blocks (fun a => a/k) ?_ ?_ free ?_
  · intro a ha
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul kp).mpr (mem_range.mp ha))
  · intro a b _ e
    by_cases h : a/k = b/k
    · exact Or.inl h
    · exact Or.inr (by simpa only [graph,← show k = q*s+1 from rfl,ite_eq_right h] using e)
  · intro i
    apply qfree_of_bounded_modular_steps (q := q) (N := k) (d := s) (by dsimp [k]; omega) (fun a => a%k)
    intro a ha b hb ab
    have same : a/k = b/k := (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
    have inner : ClosedNeighborhoodRepair.graph q s (a%k) (b%k) = true := by
      simpa only [graph,← show k = q*s+1 from rfl,ite_eq_left same] using ab
    obtain ⟨_,heads⟩ := of_decide_eq_true inner
    obtain ⟨j,hj,he⟩ := mem_image.mp heads
    obtain ⟨jp,js⟩ := mem_Icc.mp hj
    exact ⟨j,jp,js,by simpa only [Nat.ModEq,Nat.mod_mod] using he⟩

private theorem cell {k : ℕ} (kp : 0 < k) (u i : ℕ) (small : i < k) :
    (u*k+i)/k = u ∧ (u*k+i)%k = i := by
  constructor
  · rw [Nat.add_comm,Nat.add_mul_div_right _ _ kp,Nat.div_eq_of_lt small,zero_add]
  · simp [Nat.add_mod,Nat.mod_eq_of_lt small]

theorem raised_degree {G : CH.Digraph} {n d q s D : ℕ} (qp : 0 < q)
    (loops : CH.Loopless G n) (deg : CH.MinOutdegreeAtLeast G n d) (bound : D ≤ d*(q*s+1)+s) :
    CH.MinOutdegreeAtLeast (graph G q s) (n*(q*s+1)) D := by
  classical
  let k := q*s+1
  have kp : 0 < k := Nat.zero_lt_succ _
  intro a ha
  let u := a/k
  have hu : u < n := (Nat.div_lt_iff_lt_mul kp).mpr ha
  let R := (range n).filter (fun v => G u v = true)
  let E := R ×ˢ range k
  let I := ClosedNeighborhoodRepair.heads q s (a%k)
  let heads := E.image (fun t => t.1*k+t.2) ∪ I.image (fun j => u*k+j)
  have rem (j : ℕ) (hj : j ∈ I) : j < k := mem_range.mp (ClosedNeighborhoodRepair.heads_subset q s (a%k) hj)
  have extCell (t : ℕ × ℕ) (ht : t ∈ E) := cell kp t.1 t.2 (mem_range.mp (mem_product.mp ht).2)
  have other (t : ℕ × ℕ) (ht : t ∈ E) : t.1 ≠ u := by
    have arc := (mem_filter.mp (mem_product.mp ht).1).2
    intro e
    rw [e,loops _ hu] at arc
    contradiction
  have dis : Disjoint (E.image (fun t => t.1*k+t.2)) (I.image (fun j => u*k+j)) := by
    apply disjoint_left.mpr
    intro v he hi
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨j,hj,h⟩ := mem_image.mp hi
    exact other t ht ((extCell t ht).1.symm.trans ((congrArg (fun x => x/k) h.symm).trans (cell kp u j (rem _ hj)).1))
  have ec : (E.image (fun t => t.1*k+t.2)).card = E.card := by
    apply card_image_iff.mpr
    intro x hx y hy e
    exact Prod.ext ((extCell x hx).1.symm.trans ((congrArg (fun z => z/k) e).trans (extCell y hy).1))
      ((extCell x hx).2.symm.trans ((congrArg (fun z => z%k) e).trans (extCell y hy).2))
  have ic : (I.image (fun j => u*k+j)).card = s := by
    rw [card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
    exact ClosedNeighborhoodRepair.heads_card qp _
  have size : heads.card = R.card*k+s := by
    dsimp only [heads]; rw [card_union_of_disjoint dis,ec,ic,card_product,card_range]
  have dR : d ≤ R.card := Compose.FloorSix.out_card deg hu
  have enough : D ≤ heads.card := by rw [size]; exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_right k dR) s)
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq enough
  refine ⟨S.toList,by simpa using card,S.nodup_toList,?_⟩
  intro b hb
  rcases mem_union.mp (sub (mem_toList.mp hb)) with he | hi
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨inside,arc⟩ := mem_filter.mp (mem_product.mp ht).1
    have h := extCell t ht
    refine ⟨(Nat.div_lt_iff_lt_mul kp).mp (by rw [h.1]; exact mem_range.mp inside),?_⟩
    have ne : a/k ≠ t.1 := (other t ht).symm
    simpa only [graph,← show k = q*s+1 from rfl,h.1,ite_eq_right ne] using arc
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have h := cell kp u j (rem _ hj)
    refine ⟨(Nat.div_lt_iff_lt_mul kp).mp (by rw [h.1]; exact hu),?_⟩
    have inner : ClosedNeighborhoodRepair.graph q s (a%k) j = true := decide_eq_true ⟨Nat.mod_lt _ kp,hj⟩
    simpa only [graph,← show k = q*s+1 from rfl,h.1,h.2,u,ite_true,ite_eq_left_iff] using inner

/-- Closing this degree means closing every positive order up to the cutoff times the degree. -/
def Rung (q d : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → n ≤ q*d → ∀ G : CH.Digraph, CH.Loopless G n →
    CH.MinOutdegreeAtLeast G n d → CH.HasDirectedCycleAtMost G n q

/-- Exact transfer from an integer degree interval supplied by a boundary circulant. -/
theorem of_interval {q d s D : ℕ} (qp : 0 < q) (lower : d*(q*s+1) ≤ D)
    (upper : D ≤ d*(q*s+1)+s) (rung : Rung q D) : Rung q d := by
  intro n np nd G loops degree
  by_contra missing
  have free := quotient_free (qfree_of_noShort loops missing) s
  have pos : 0 < n*(q*s+1) := Nat.mul_pos np (Nat.zero_lt_succ _)
  have order : n*(q*s+1) ≤ q*D := calc
    _ ≤ (q*d)*(q*s+1) := Nat.mul_le_mul_right _ nd
    _ ≤ q*D := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left q lower
  have loop : CH.Loopless (graph G q s) (n*(q*s+1)) := by
    intro v hv
    cases edge : graph G q s v v with
    | false => rfl
    | true => exact False.elim (free v 1 (by decide) qp (.step (mem_range.mpr hv) edge (.refl v)))
  exact ShenReachTransition.no_cycle_of_free free (rung _ pos order _ loop (raised_degree qp loops degree upper))

/-- Any unbounded set of verified degrees at a fixed cutoff proves every positive
degree at that cutoff. A failure at degree d would propagate to every sufficiently
large D, since the successive degree intervals eventually overlap. -/
theorem of_cofinal {q : ℕ} (qp : 0 < q)
    (cofinal : ∀ N, ∃ D, N ≤ D ∧ Rung q D) {d : ℕ} (dp : 0 < d) : Rung q d := by
  let k := d*q
  have kp : 0 < k := Nat.mul_pos dp qp
  obtain ⟨D,high,rung⟩ := cofinal (d+k*k)
  let s := (D-d)/k
  have enough : k ≤ s := (Nat.le_div_iff_mul_le kp).mpr (by omega)
  have rem := Nat.mod_lt (D-d) kp
  have decomp := Nat.mod_add_div (D-d) k
  have id : d*(q*s+1) = k*s+d := by dsimp [k]; ring
  apply of_interval (s := s) qp _ _ rung
  · rw [id]; change (D-d)%k+k*s=D-d at decomp; omega
  · rw [id]; change (D-d)%k+k*s=D-d at decomp; omega

end LeanCH.BR.CofinalDegrees

/-- info: 'LeanCH.BR.CofinalDegrees.of_cofinal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CofinalDegrees.of_cofinal

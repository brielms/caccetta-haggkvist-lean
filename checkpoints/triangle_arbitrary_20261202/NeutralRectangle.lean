import checkpoints.triangle_arbitrary_20261202.extremal.OppositePathsCore
import checkpoints.shen_extension.LabelledCompromiseRecipe

namespace LeanCH.BR.TriangleRectangle
open Finset BRq2 CompromiseQuotaTransfer
open CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.TriangleExtremal.OppositePaths

/-- A bound on the size of both sets of intermediates at each neutral pair
would contradict the global count, including at the top order. -/
theorem opposite_sets [Fintype V] [DecidableEq V] [Nonempty V]
    {A : V → V → Prop} [DecidableRel A] {d : ℕ} (g : RowReplacement.Regular A d)
    (order : Fintype.card V ≤ 3*d) :
    ∃ u v, 3 ≤ (via A u v).card ∧ 3 ≤ (via A v u).card ∧
      d+3+(joint A u v).card ≤ (via A u v).card+(via A v u).card := by
  have dp : 0 < d := by have := Fintype.card_pos (α := V); omega
  have many : ∃ u v, v ∈ neutral A u ∧
      d+3+(joint A u v).card ≤ (via A u v).card+(via A v u).card := by
    by_contra! bad
    have h := order_of_pair_cap g (k := d+2) (fun u v hv => by have := bad u v hv; omega)
    have small : Fintype.card V-1-2*d ≤ d-1 := by omega
    have lim := h.trans (Nat.mul_le_mul_left (d+2) small)
    obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero dp.ne'
    simp only [Nat.succ_sub_one] at lim
    nlinarith only [lim]
  obtain ⟨u,v,_,h⟩ := many
  have width (a b : V) : (via A a b).card ≤ d :=
    (card_le_card inter_subset_left).trans_eq (g.degree a)
  exact ⟨u,v,by have := width v u; omega,by have := width u v; omega,h⟩

/-- A cross pair is nonadjacent in the original graph even if the two path
families were selected after discarding outgoing arcs. -/
theorem cross_in_supergraph {V : Type*} [Fintype V] [DecidableEq V]
    {A E : V → V → Prop} [DecidableRel E]
    (sub : ∀ x y, E x y → A x y) (di : ∀ x y, A x y → ¬ A y x)
    (tri : ∀ x y z, A x y → A y z → ¬ A z x)
    {u v x y : V} (hx : x ∈ via E u v) (hy : y ∈ via E v u) :
    x ≠ y ∧ ¬ A x y ∧ ¬ A y x := by
  have ux := sub _ _ ((mem_outN ..).mp (mem_inter.mp hx).1)
  have xv := sub _ _ ((mem_inN ..).mp (mem_inter.mp hx).2)
  have vy := sub _ _ ((mem_outN ..).mp (mem_inter.mp hy).1)
  have yu := sub _ _ ((mem_inN ..).mp (mem_inter.mp hy).2)
  exact ⟨by rintro rfl; exact di _ _ xv vy, tri _ _ _ yu ux, tri _ _ _ xv vy⟩

/-- At every degree and every order in the triangle range, either there is a
short directed cycle, or the original graph has two disjoint sets of at least
three vertices, of total size at least d+3, with no arc crossing either way. -/
theorem cycle_or_rectangle {n d : ℕ} (D : CH.Digraph) (pos : 0<n) (order : n≤3*d)
    (loop : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d) :
    CH.HasDirectedCycleAtMost D n 3 ∨
    ∃ X Y : Finset ℕ, X ⊆ range n ∧ Y ⊆ range n ∧ 3≤X.card ∧ 3≤Y.card ∧
      d+3≤X.card+Y.card ∧ Disjoint X Y ∧ ∀ x∈X, ∀ y∈Y, D x y=false ∧ D y x=false := by
  classical
  by_cases yes : CH.HasDirectedCycleAtMost D n 3
  · exact Or.inl yes
  right
  let U := range n
  have free := qfree_of_noShort loop yes
  obtain ⟨E,sub,rows⟩ := BRq3.exists_outEq (fun x (hx : x∈U) =>
    Compose.FloorSix.out_card degree (mem_range.mp hx))
  let A := adjacency D U
  let F := adjacency E U
  have di (x y : ↥U) (xy : A x y) (yx : A y x) : False :=
    free x.val 2 (by decide) (by decide) (.step y.property xy (.step x.property yx (.refl _)))
  have tri (x y z : ↥U) (xy : A x y) (yz : A y z) (zx : A z x) : False :=
    free x.val 3 (by decide) (by decide) (.step y.property xy (.step z.property yz (.step x.property zx (.refl _))))
  have leE (x y : ↥U) : F x y → A x y := sub x.val y.val
  have regular : RowReplacement.Regular F d := {
    digon := fun x y h k => di _ _ (leE _ _ h) (leE _ _ k)
    triangle := fun x y z h k l => tri _ _ _ (leE _ _ h) (leE _ _ k) (leE _ _ l)
    degree := fun x => by
      have hx := congrArg card (LabelledCompromiseRecipe.image_heads (D := E) x)
      rwa [card_image_of_injective _ Subtype.val_injective,rows x x.property] at hx }
  let : Nonempty ↥U := ⟨⟨0,mem_range.mpr pos⟩⟩
  obtain ⟨u,v,hx,hy,hs⟩ := opposite_sets regular (by simpa [U] using order)
  let X := via F u v
  let Y := via F v u
  have cross (x : ↥U) (xx : x∈X) (y : ↥U) (yy : y∈Y) :=
    cross_in_supergraph leE di tri xx yy
  have within (S : Finset ↥U) : S.image Subtype.val ⊆ range n := by
    rintro _ h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact a.property
  refine ⟨X.image Subtype.val,Y.image Subtype.val,within _,within _,?_,?_,?_,?_,?_⟩
  · simpa only [card_image_of_injective _ Subtype.val_injective] using hx
  · simpa only [card_image_of_injective _ Subtype.val_injective] using hy
  · simp only [card_image_of_injective _ Subtype.val_injective]
    change d+3≤(via F u v).card+(via F v u).card
    omega
  · apply disjoint_left.mpr
    intro a ax ay
    obtain ⟨x,xx,rfl⟩ := mem_image.mp ax
    obtain ⟨y,yy,eq⟩ := mem_image.mp ay
    exact (cross x xx y yy).1 (Subtype.ext eq.symm)
  · intro a ha b hb
    obtain ⟨x,xx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,yy,rfl⟩ := mem_image.mp hb
    exact ⟨Bool.eq_false_iff.mpr (cross x xx y yy).2.1,
      Bool.eq_false_iff.mpr (cross x xx y yy).2.2⟩

/-- An undirected nonedge is a pair of distinct labels joined in neither
direction. If the graph of nonedges contains no copy of K₃,₃, the full
triangle conclusion holds at every degree and every positive order n ≤ 3d. -/
theorem cycle_of_no_three_by_three {n d : ℕ} (D : CH.Digraph) (pos : 0<n) (order : n≤3*d)
    (loop : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n d)
    (noRectangle : ∀ X Y : Finset ℕ, X ⊆ range n → Y ⊆ range n → X.card=3 → Y.card=3 →
      Disjoint X Y → (∀ x∈X, ∀ y∈Y, D x y=false ∧ D y x=false) → False) :
    CH.HasDirectedCycleAtMost D n 3 := by
  rcases cycle_or_rectangle D pos order loop degree with yes | ⟨X,Y,hX,hY,sX,sY,_,dis,h⟩
  · exact yes
  · obtain ⟨S,hS,sizeS⟩ := exists_subset_card_eq sX
    obtain ⟨T,hT,sizeT⟩ := exists_subset_card_eq sY
    exact False.elim (noRectangle S T (hS.trans hX) (hT.trans hY) sizeS sizeT
      (dis.mono hS hT) (fun x hx y hy => h x (hS hx) y (hT hy)))

end LeanCH.BR.TriangleRectangle

/-- info: 'LeanCH.BR.TriangleRectangle.cycle_or_rectangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleRectangle.cycle_or_rectangle

/-- info: 'LeanCH.BR.TriangleRectangle.cycle_of_no_three_by_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleRectangle.cycle_of_no_three_by_three

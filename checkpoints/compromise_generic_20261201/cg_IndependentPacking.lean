import checkpoints.compromise_generic_20261201.cg_DensePairs
import checkpoints.compromise_generic_20261201.cg_ArcThreshold

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- On an independent set, it suffices that at least one endpoint of every
distinct pair has zero returning neutrals. Their closed out-neighbourhoods
then pack disjointly, with no uniformity assumption on their sizes. -/
theorem independent_packing (S : Finset V) (indep : ∀ u∈S, ∀ v∈S, ¬A u v)
    (zero : ∀ u∈S, ∀ v∈S, u≠v → mark A u true=∅ ∨ mark A v true=∅) :
    (∑ u∈S, ((outN A u).card+1)) ≤ Fintype.card V := by
  let B := fun u => insert u (outN A u)
  have dis : (S : Set V).PairwiseDisjoint B := by
    intro u hu v hv ne
    apply disjoint_left.mpr
    intro t ht jt
    rcases mem_insert.mp ht with e | ut
    · subst t
      rcases mem_insert.mp jt with eq | vu
      · exact ne eq
      · exact indep v hv u hu ((mem_outN ..).mp vu)
    rcases mem_insert.mp jt with e | vt
    · subst t
      exact indep u hu v hv ((mem_outN ..).mp ut)
    have both : (outN A u∩outN A v).Nonempty := ⟨t,mem_inter.mpr ⟨ut,vt⟩⟩
    rcases zero u hu v hv ne with zu | zv
    · exact (comparable_of_shared ne zu both).elim (indep u hu v hv) (indep v hv u hu)
    · exact (comparable_of_shared ne.symm zv ⟨t,mem_inter.mpr ⟨vt,ut⟩⟩).elim (indep v hv u hu) (indep u hu v hv)
  have size (u : V) (hu : u∈S) : (B u).card=(outN A u).card+1 :=
    card_insert_of_notMem (fun h => indep u hu u hu ((mem_outN ..).mp h))
  calc
    _ = ∑ u∈S, (B u).card := sum_congr rfl (fun u hu => (size u hu).symm)
    _ = (S.biUnion B).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_univ _

/-- Two zero-return vertices in an independent triple already force room for
all three disjoint closed rows. -/
theorem independent_three {u v x : V} (lo : ∀ t, ¬A t t) (uv : u≠v) (ux : u≠x) (vx : v≠x)
    (zu : mark A u true=∅) (zv : mark A v true=∅)
    (nuv : ¬(A u v ∨ A v u)) (nux : ¬(A u x ∨ A x u)) (nvx : ¬(A v x ∨ A x v)) :
    (outN A u).card+(outN A v).card+(outN A x).card+3≤Fintype.card V := by
  let S : Finset V := {u,v,x}
  have ind (a : V) (ha : a∈S) (b : V) (hb : b∈S) : ¬A a b := by
    simp only [S,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> first | exact lo _ | tauto
  have zeros (a : V) (ha : a∈S) (b : V) (hb : b∈S) (ab : a≠b) :
      mark A a true=∅ ∨ mark A b true=∅ := by
    simp only [S,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> tauto
  have pack := independent_packing S ind zeros
  have nu : u∉({v,x}:Finset V) := by simp [uv,ux]
  have nv : v∉({x}:Finset V) := by simp [vx]
  dsimp only [S] at pack
  rw [sum_insert nu,sum_insert nv,sum_singleton] at pack
  omega

/-- A parent pointing to a neutral has all its parents and all the neutral's
heads in the far side of the root. The two endpoints also use distinct places. -/
theorem parent_neutral_capacity {d : ℕ} (g : RowReplacement.Regular A d) {y u v : V}
    (zero : mark A y true=∅) (uy : A u y) (nv : v∈neutral A y) (uv : A u v) :
    (inN A u).card+d+2≤(neutral A y).card+(inN A y).card := by
  let C := farSide A y
  have inside : inN A u ⊆ C := by
    intro x hx
    by_cases p : A x y
    · exact mem_union_right _ ((mem_inN ..).mpr p)
    refine mem_union_left _ ((RowReplacement.neutral_iff ..).mpr ⟨?_,p,?_⟩)
    · rintro rfl
      exact g.digon _ _ uy ((mem_inN ..).mp hx)
    · exact fun yx => g.triangle u y x uy yx ((mem_inN ..).mp hx)
  have uc : u∈C := mem_union_right _ ((mem_inN ..).mpr uy)
  have vc : v∈C := mem_union_left _ nv
  have cap := arc_capacity (fun x e => g.digon x x e e) g.digon g.triangle uv C
  rw [inter_eq_left.mpr inside,inter_eq_left.mpr (neutral_heads y zero nv),g.degree,ite_eq_left uc,ite_eq_left vc] at cap
  exact cap.trans (card_union_le _ _)

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.independent_packing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.independent_packing
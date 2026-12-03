import checkpoints.compromise_generic_20261201.cg_TagRanks
import checkpoints.compromise_generic_20261201.cg_StarRoot

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Along an arc, each internal head of the target missing from the source's
row must be a neutral of the source. This controls the entire rank loss. -/
theorem rank_difference (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (S : Finset V) {u v : V} (uv : A u v) :
    (outN A v∩S).card+((outN A u∩S)\(outN A v∩S)).card≤(outN A u∩S).card+(neutral A u∩S).card := by
  let U := outN A u∩S
  let W := outN A v∩S
  have incl : W\U ⊆ neutral A u∩S := by
    intro x hx
    obtain ⟨wx,ux⟩ := mem_sdiff.mp hx
    obtain ⟨vx,xs⟩ := mem_inter.mp wx
    have e := (mem_outN ..).mp vx
    refine mem_inter.mpr ⟨(RowReplacement.neutral_iff ..).mpr ⟨?_,tri u v x uv e,?_⟩,xs⟩
    · rintro rfl; exact di _ _ uv e
    · intro a; exact ux (mem_inter.mpr ⟨(mem_outN ..).mpr a,xs⟩)
  have cap := card_le_card incl
  have a := card_sdiff_add_card_inter U W
  have b := card_sdiff_add_card_inter W U
  rw [inter_comm W U] at b
  change W.card+(U\W).card≤U.card+_
  omega

/-- With at most one incomparable vertex in the class, an arc which
does not decrease rank forces the target to dominate every other head. -/
theorem same_rank_heads (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (S : Finset V) {u v w : V} (uv : A u v) (vs : v∈S) (ws : w∈S) (uw : A u w) (wv : w≠v)
    (one : (neutral A u∩S).card≤1) (rank : (outN A u∩S).card≤(outN A v∩S).card) : A v w := by
  by_contra no
  let D := (outN A u∩S)\(outN A v∩S)
  have lost := rank_difference di tri S uv
  have cap : D.card≤1 := by dsimp [D]; omega
  have vD : v∈D := mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_outN ..).mpr uv,vs⟩,fun x =>
    (fun e => di v v e e) ((mem_outN ..).mp (mem_inter.mp x).1)⟩
  have wD : w∈D := mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_outN ..).mpr uw,ws⟩,fun x => no ((mem_outN ..).mp (mem_inter.mp x).1)⟩
  exact wv (card_le_one.mp cap w wD v vD)

/-- A rank fibre in an oriented graph without triangles has size at most
four if every vertex of the fibre has at most one hole in the ambient class. -/
theorem rank_fibre_four (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (S F : Finset V) (sub : F⊆S) (holes : ∀ u∈F, (neutral A u∩S).card≤1) (k : ℕ)
    (ranks : ∀ u∈F, (outN A u∩S).card=k) : F.card≤4 := by
  classical
  have out (u : V) (hu : u∈F) : (F.filter (A u)).card≤1 := by
    apply card_le_one.mpr
    intro v hv w hw
    by_contra diff
    obtain ⟨vf,uv⟩ := mem_filter.mp hv
    obtain ⟨wf,uw⟩ := mem_filter.mp hw
    have rankv := (ranks u hu).trans (ranks v vf).symm
    have rankw := (ranks u hu).trans (ranks w wf).symm
    have vw := same_rank_heads di tri S uv (sub vf) (sub wf) uw (Ne.symm diff) (holes u hu) rankv.le
    exact di _ _ vw (same_rank_heads di tri S uw (sub wf) (sub vf) uv diff (holes u hu) rankw.le)
  have split (u : V) (hu : u∈F) :
      F.card≤(F.filter (A u)).card+(F.filter (fun v => A v u)).card+2 := by
    have p := StarSampling.root_parts (fun x e => di x x e e) di u F
    have z := (card_le_card (inter_subset_inter (Subset.refl (neutral A u)) sub)).trans (holes u hu)
    have rows : F∩outN A u=F.filter (A u) := by ext; simp
    have pars : F∩inN A u=F.filter (fun v => A v u) := by ext; simp
    rw [rows,pars,inter_comm F (neutral A u),ite_eq_left hu] at p
    omega
  have edges : (∑ u∈F,(F.filter (A u)).card)=∑ v∈F,(F.filter (fun u => A u v)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have a := sum_le_sum (s:=F) (fun u hu => split u hu)
  have b := sum_le_sum (s:=F) (fun u hu => out u hu)
  simp only [sum_const,smul_eq_mul,sum_add_distrib,mul_one] at a b
  rw [←edges] at a
  by_contra! h
  nlinarith

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.rank_fibre_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.rank_fibre_four

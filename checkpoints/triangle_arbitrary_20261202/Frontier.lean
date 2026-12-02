import checkpoints.triangle_arbitrary_20261202.deletion.FixedShortfall
import checkpoints.triangle_arbitrary_20261202.extremal.BandSaturation

namespace LeanCH.BR.TriangleFrontier
open Finset BRq2 CH.CompromiseSeven CH.CompromiseGeneric.RowReplacement

private theorem label_count {N : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    ((univ : Finset (Fin N)).filter (fun x => P x.val)).card=((range N).filter P).card := by
  let S := (univ : Finset (Fin N)).filter (fun x => P x.val)
  have eq : S.map Fin.valEmbedding=(range N).filter P := by
    ext v
    constructor
    · intro hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨mem_range.mpr x.isLt,(mem_filter.mp hx).2⟩
    · intro hv
      obtain ⟨vn,pv⟩ := mem_filter.mp hv
      exact mem_map.mpr ⟨⟨v,mem_range.mp vn⟩,mem_filter.mpr ⟨mem_univ _,pv⟩,rfl⟩
  exact (card_map Fin.valEmbedding).symm.trans (congrArg card eq)

/-- Within a fixed indegree band, enough boundary vertices or large second
neighbourhoods at every vertex below the ceiling are the two surviving cases. -/
def alternatives {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (d lo hi : ℕ) : Prop :=
  d+1 ≤ (univ.filter (fun b => (inN A b).card=lo ∨ (inN A b).card=hi)).card+(hi-lo) ∨
  ∀ y, (inN A y).card<hi → Fintype.card V < 1+d+hi+(second A y).card

theorem band_alternatives {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    {d lo hi : ℕ} (g : Regular A d) (band : InBand A lo hi)
    (maximal : ∀ (F : V → V → Prop) [DecidableRel F], Regular F d → InBand F lo hi → rankScore F≤rankScore A) :
    alternatives A d lo hi := by
  by_cases big : d+1 ≤ (univ.filter (fun b => (inN A b).card=lo ∨ (inN A b).card=hi)).card+(hi-lo)
  · exact Or.inl big
  · refine Or.inr (fun y below => ?_)
    by_contra! small
    have lim := band_endpoints g band maximal y below small
    have floor := (band y).1
    omega

/-- A single remaining graph obligation implies every triangle rung, in the
original bounded-label formulation. The fixed band and order survive the
choice of extremal representative. -/
theorem all_rungs_of_extremal_cases
    (exclude : ∀ C : ℕ, ∃ B : ℕ, ∀ d≥B, ∀ n, 0<n → n+1=3*d →
      ∀ (A : Fin n → Fin n → Prop) [DecidableRel A], Regular A d →
      InBand A (d-C) (d+C) → alternatives A d (d-C) (d+C) → False)
    (r : ℕ) : CofinalDegrees.Rung 3 r := by
  apply NearRegular.of_one_shortfall (by decide) 1 _ r
  intro C
  obtain ⟨B,block⟩ := exclude C
  refine ⟨B,?_⟩
  intro d large n pos size G loop _ regular band
  by_contra missing
  let A (u v : Fin n) := G u.val v.val=true
  let decA : DecidableRel A := fun _ _ => inferInstanceAs (Decidable (_ = true))
  have safe := qfree_of_noShort loop missing
  have reg : Regular A d := {
    digon := fun u v e f => safe u.val 2 (by decide) (by decide)
      (.step (mem_range.mpr v.isLt) e (.step (mem_range.mpr u.isLt) f (.refl _)))
    triangle := fun u v w a b c => safe u.val 3 (by decide) (by decide)
      (.step (mem_range.mpr v.isLt) a (.step (mem_range.mpr w.isLt) b (.step (mem_range.mpr u.isLt) c (.refl _))))
    degree := fun u => (label_count (N:=n) (fun v => G u.val v=true)).trans (regular u.val u.isLt) }
  have inBand : InBand A (d-C) (d+C) := by
    intro u
    have eq : (inN A u).card=(NearRegular.parents G n u.val).card := label_count (fun v => G v u.val=true)
    rw [eq]
    have := band u.val u.isLt
    omega
  obtain ⟨E,dec,g,lim,maximal⟩ := exists_band_maximum reg inBand
  exact block d large n pos size E g lim (band_alternatives g lim maximal)

end LeanCH.BR.TriangleFrontier

/-- info: 'LeanCH.BR.TriangleFrontier.all_rungs_of_extremal_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleFrontier.all_rungs_of_extremal_cases

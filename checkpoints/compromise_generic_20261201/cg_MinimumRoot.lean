import checkpoints.compromise_generic_20261201.cg_RichRows
import checkpoints.compromise_generic_20261201.cg_MaximumCount

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

def maxima (A : V → V → Prop) [DecidableRel A] (h : ℕ) := univ.filter fun x => (inN A x).card=h

theorem Context.at_maximum (H : Context A s y) {v : V} (full : (inN A v).card=s.h) : Context A s v := by
  obtain ⟨p,q⟩ := partition_sizes H.loop H.reg.digon v
  rw [H.reg.degree] at p; rw [full,H.order] at q
  unfold Frame.pop at q
  exact ⟨H.reg,H.small,H.cap,full,by omega,H.zero,H.width⟩

theorem Context.rank_at_maximum (H : Context A s y) (narrow : s.z<s.d) {v : V} (full : (inN A v).card=s.h) :
    (outN A v∩maxima A s.h).card≤s.d-(3*(s.d-s.z)+1) := by
  have bound := (H.at_maximum full).rich_heads narrow
  have eq : (outN A v).filter (fun u => (inN A u).card=s.h)=outN A v∩maxima A s.h := by
    ext; simp [maxima]
  rwa [eq] at bound

/-- Choose a maximum root minimizing the number of its maximum-indegree heads.
Every maximum obeys the internal-rank bound and the chosen root also obeys the
one-third bound on the whole class. -/
theorem Context.minimum_root (H : Context A s y) (narrow : s.z<s.d) :
    let R := maxima A s.h
    ∃ w∈R, Context A s w ∧ 3*(outN A w∩R).card<R.card ∧
      ∀ u∈R, (outN A w∩R).card≤(outN A u∩R).card ∧ (outN A u∩R).card≤s.d-(3*(s.d-s.z)+1) := by
  let R := maxima A s.h
  have live : R.Nonempty := ⟨y,mem_filter.mpr ⟨mem_univ _,H.full⟩⟩
  obtain ⟨w,hw,least⟩ := exists_min_image R (fun u => (outN A u∩R).card) live
  obtain ⟨v,hv,small⟩ := H.small_on_maxima narrow R live (fun _ h => (mem_filter.mp h).2)
  have le := least v hv
  exact ⟨w,hw,H.at_maximum (mem_filter.mp hw).2,by change 3*(outN A w∩R).card<R.card; omega,
    fun u hu => ⟨least u hu,H.rank_at_maximum narrow (mem_filter.mp hu).2⟩⟩

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.minimum_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.minimum_root
import checkpoints.compromise_generic_20261201.cg_PartnerInjection
import checkpoints.compromise_generic_20261201.cg_PartnerDeficit

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- The path threshold may vary with the partner's actual indegree. At a
collision both roots see the same indegree. Adding their inequalities
bounds the common row even if their numbers of paths differ. -/
theorem injective_local_partners (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (S : Finset V) (f : V → V) {z t : ℕ}
    (width : ∀ u∈S, (neutral A u).card≤z) (narrow : z<d)
    (single : ∀ u∈S, mark A u true={f u})
    (neutral_bound : ∀ u∈S, ∀ v∈neutral A u, (outN A v∩outN A u).card≤t)
    (limits : ∀ u∈S, let j := (inN A (f u)).card
      let k := (inN A (f u)∩outN A u).card
      j+t<2*k ∧ j+3*z<2*k+2*d+1) : Set.InjOn f S := by
  have non {u : V} (hu : u∈S) : f u∈neutral A u := (mem_filter.mp
    (show f u∈mark A u true by rw [single u hu]; exact mem_singleton_self _)).1
  have arc {u v : V} (hu : u∈S) (hv : v∈S) (e : A u v) (same : f u=f v) :
      (outN A v∩outN A u).card+2*d+1≤3*z := by
    have n := non hv
    rw [←same] at n
    exact (same_partner_arc g small e ((width u hu).trans_lt narrow) (single u hu) n).trans (Nat.mul_le_mul_left 3 (width v hv))
  intro u hu v hv same
  by_contra diff
  obtain ⟨p,pa⟩ := limits u hu
  obtain ⟨q,qa⟩ := limits v hv
  rw [←same] at q qa
  have both := same_terminal_paths (A:=A) u v (f u)
  by_cases e : A v u
  · have := arc hv hu e same.symm; omega
  by_cases e' : A u v
  · have h := arc hu hv e' same
    rw [inter_comm] at h
    omega
  have b := neutral_bound v hv u ((RowReplacement.neutral_iff (A:=A) v u).mpr ⟨diff,e',e⟩)
  omega

/-- Injectivity follows from either a neutral-overlap bound or the adjacent
root budget. All path counts, indegrees, overlaps and neutral widths are free. -/
theorem injective_visible_partners (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (S : Finset V) (f : V → V) {z k j t : ℕ}
    (width : ∀ u∈S, (neutral A u).card≤z) (narrow : z<d)
    (single : ∀ u∈S, mark A u true={f u})
    (paths : ∀ u∈S, k≤(inN A (f u)∩outN A u).card) (cap : ∀ u∈S, (inN A (f u)).card≤j)
    (neutral_bound : ∀ u∈S, ∀ v∈neutral A u, (outN A v∩outN A u).card≤t)
    (neutral_gap : j+t<2*k) (arc_gap : j+3*z<2*k+2*d+1) : Set.InjOn f S := by
  apply injective_local_partners g small S f width narrow single neutral_bound
  intro u hu
  have := paths u hu
  have := cap u hu
  dsimp only
  omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.injective_visible_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.injective_visible_partners

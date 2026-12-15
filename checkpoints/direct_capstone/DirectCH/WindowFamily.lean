import checkpoints.direct_capstone.DirectCH.CyclicWidth

/-! # Selecting a representative in each block of a circular layout -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window
open Endpoint
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {D : V → V → Prop} [DecidableRel D] {B : I → I → Prop} [DecidableRel B]
    {w : V → ℝ} {c : V → I}

theorem weighted_iff [Nonempty V] :
    (∀ p : V → ℝ, (∀ i, 0 ≤ p i) →
      ∃ i, p i + 3 * (∑ j ∈ outN D i, p j) ≤ ∑ j, p j) ↔ Law D := by
  refine ⟨fun h => ?_,fun law _ => law.weighted⟩
  have test (p : V → ℝ) (np : ∀ i, 0 ≤ p i) : ∃ i, 0 ≤ ∑ j, Donor.initial D i j * p j := by
    obtain ⟨i,le⟩ := h p np
    exact ⟨i,by rw [Donor.initial_eval]; exact sub_nonneg.mpr le⟩
  obtain ⟨p,np,one,cols⟩ := (Endpoint.minimax (Donor.initial D)).mp test
  exact ⟨p,np,one,fun j => by simpa only [Donor.initial_sum one] using cols j⟩

def cell (c : V → I) (i : I) := univ.filter (fun j => c j = i)

/-- One selected row per block is enough. Both its choice and
the partition may depend on the weight. -/
def Picks (D : V → V → Prop) [DecidableRel D] (B : I → I → Prop) (c : V → I)
    (w : V → ℝ) : Prop :=
  ∀ i, ∃ u, c u = i ∧
    w u + 3 * (∑ v ∈ outN D u ∩ cell c i, w v) ≤ ∑ v ∈ cell c i, w v ∧
    ∀ v, D u v → c v ≠ i → B i (c v)

theorem Picks.compare (sel : Picks D B c w) (nw : ∀ i, 0 ≤ w i) (i : I) :
    ∃ u, c u = i ∧ w u + 3 * (∑ v ∈ outN D u, w v) ≤
      marginal c w i + 3 * ∑ j ∈ outN B i, marginal c w j := by
  obtain ⟨u,ui,small,hit⟩ := sel i
  refine ⟨u,ui,?_⟩
  have mass : marginal c w i = ∑ v ∈ cell c i, w v := by rw [cell,sum_filter]; rfl
  have ext : (∑ j ∈ outN B i, marginal c w j) =
      ∑ v ∈ univ.filter (fun v => B i (c v)), w v := by
    unfold marginal
    rw [sum_comm,sum_filter]
    exact sum_congr rfl fun v _ => by simp [mem_outN]
  rw [mass,ext]
  let T := outN D u
  have sub : T \ cell c i ⊆ univ.filter (fun v => B i (c v)) := by
    intro v hv
    obtain ⟨edge,away⟩ := mem_sdiff.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hit v (mem_outN.mp edge)
      (fun e => away (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have bound := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nw j)
  change w u + 3 * (∑ v ∈ T, w v) ≤ _
  change w u + 3 * (∑ v ∈ T ∩ cell c i, w v) ≤ _ at small
  linarith only [bound,small,sum_inter_add_sum_sdiff T (cell c i) w]

theorem Picks.row (sel : Picks D B c w) (law : Law B) (nw : ∀ i, 0 ≤ w i) :
    ∃ u, w u + 3 * (∑ v ∈ outN D u, w v) ≤ ∑ v, w v := by
  obtain ⟨i,le⟩ := law.weighted (marginal_nonneg c nw)
  obtain ⟨u,_,small⟩ := sel.compare nw i
  rw [marginal_sum] at le
  exact ⟨u,small.trans le⟩

/-- The price theorem is hereditary through substitution. All cross
arcs may be thinned independently and the internal laws may differ. -/
theorem Law.blocks [Nonempty V] (outer : Law B)
    (cross : ∀ u v, D u v → c u ≠ c v → B (c u) (c v))
    (inside : ∀ i, Law (fun u v : ↥(cell c i) => D u v)) : Law D := by
  apply weighted_iff.mp
  intro w nw
  have sel : Picks D B c w := by
    intro i
    obtain ⟨u,le⟩ := (inside i).weighted (w := fun v => w v) (fun v => nw v)
    have eq := (mem_filter.mp u.property).2
    refine ⟨u,eq,?_,fun v e h => ?_⟩
    · have part : (∑ v ∈ outN D u ∩ cell c i, w v) =
          ∑ v ∈ outN (fun u v : ↥(cell c i) => D u v) u, w v := by
        rw [inter_comm]
        have inter : cell c i ∩ outN D u = (cell c i).filter (D u) := by
          ext v
          simp [mem_outN]
        rw [inter,sum_filter,← sum_coe_sort]
        simp only [outN,sum_filter]
      rw [part,← sum_coe_sort (cell c i) w]
      exact le
    rw [← eq]
    exact cross _ _ e (fun e' => h (e'.symm.trans eq))
  exact sel.row outer nw

theorem Picks.narrow {n : ℕ} {G : Fin n → Fin n → Prop} [DecidableRel G]
    {c : V → Fin n} (sel : Picks D G c w) (hn : 0 < n) (hf : IsQFree G 3)
    (small : Narrow G) (nw : ∀ i, 0 ≤ w i) :
    ∃ u, w u + 3 * (∑ v ∈ outN D u, w v) ≤ ∑ v, w v :=
  sel.row (law_of_narrow hn hf small) nw

end Window

end
end LeanCH.DirectCapstone.SquareLift

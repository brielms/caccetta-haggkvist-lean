import checkpoints.compromise_generic_20261201.cg_VisiblePartners

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- At order at most 3d, an adjacent pair with the same partner shares at
most d-7 heads. Each selected partner must have deficit at least four,
while the path counts may vary with that partner's actual indegree. -/
theorem first_ceiling_local_partners {t : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (large : 6≤d) (order : Fintype.card V≤3*d) (cap : ∀ u, (inN A u).card≤d+1)
    (zero : (univ.filter fun u => (inN A u).card=d+1 ∧ mark A u true=∅).card≤2)
    (overlap : ∀ u, (inN A u).card=d+1 → ∀ v∈neutral A u, (outN A v∩outN A u).card≤t)
    (live : ∀ u, (inN A u).card=d+1 → mark A u true≠∅ →
      ∃ x, mark A u true={x} ∧ (inN A x).card≤d-4 ∧
       (inN A x).card+t<2*(inN A x∩outN A u).card ∧
       (inN A x).card+d≤2*(inN A x∩outN A u).card+6) : False := by
  classical
  let M := univ.filter fun u => (inN A u).card=d+1
  let Z := univ.filter fun u => (inN A u).card=d+1 ∧ mark A u true=∅
  let S := M\Z
  have zs : Z⊆M := fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩
  have full {u : V} (hu : u∈S) : (inN A u).card=d+1 := (mem_filter.mp (mem_sdiff.mp hu).1).2
  have ne {u : V} (hu : u∈S) : mark A u true≠∅ := fun eq => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨mem_univ _,full hu,eq⟩)
  let f := fun u => if hu : u∈S then (live u (full hu) (ne hu)).choose else u
  have data {u : V} (hu : u∈S) : mark A u true={f u} ∧ (inN A (f u)).card≤d-4 ∧
      (inN A (f u)).card+t<2*(inN A (f u)∩outN A u).card ∧
      (inN A (f u)).card+d≤2*(inN A (f u)∩outN A u).card+6 := by
    simpa [f,hu] using (live u (full hu) (ne hu)).choose_spec
  have width {u : V} (hu : u∈S) : (neutral A u).card≤d-2 := by
    have parts := partition_sizes (fun v e => g.digon v v e e) g.digon u
    have deg := g.degree u
    have inc := full hu
    omega
  have uniq := injective_local_partners g small S f (z:=d-2) (t:=t)
    (fun _ hu => width hu) (by omega) (fun _ hu => (data hu).1)
    (fun u hu => overlap u (full hu)) (by
      intro u hu
      obtain ⟨_,_,near,adjacent⟩ := data hu
      dsimp only
      omega)
  have total := card_sdiff_add_card_eq_card zs
  change S.card+Z.card=M.card at total
  change Z.card≤2 at zero
  have many := WeightedSeymour.max_count_lower g (by omega) order cap
  change 2*(3*d+1-Fintype.card V)<M.card at many
  apply WeightedSeymour.incompatible_partners g.degree cap S f uniq (m:=3) (z:=2)
    (fun _ hu => (data hu).2.1) (show 3≤M.card by omega) (show M.card≤S.card+2 by omega) (by decide)
  rw [show d-(d-4)=4 by omega]; decide

/-- A triangle-row exclusion for every degree at least six. At the first
possible indegree ceiling, at most two zero-return maxima can be tolerated.
Each other maximum must have a single partner of deficit at least four and
at least d-4 two-step paths to that partner. The neutral-overlap hypothesis
only requires an upper bound of d-5. -/
theorem first_ceiling_partners (g : RowReplacement.Regular A d) (small : SmallUpTo A d)
    (large : 6≤d) (order : Fintype.card V≤3*d) (cap : ∀ u, (inN A u).card≤d+1)
    (zero : (univ.filter fun u => (inN A u).card=d+1 ∧ mark A u true=∅).card≤2)
    (overlap : ∀ u, (inN A u).card=d+1 → ∀ v∈neutral A u, (outN A v∩outN A u).card≤d-5)
    (live : ∀ u, (inN A u).card=d+1 → mark A u true≠∅ →
      ∃ x, mark A u true={x} ∧ d-4≤(inN A x∩outN A u).card ∧ (inN A x).card≤d-4) : False := by
  apply first_ceiling_local_partners g small large order cap zero overlap
  intro u full ne
  obtain ⟨x,one,paths,inc⟩ := live u full ne
  exact ⟨x,one,inc,by omega,by omega⟩

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.first_ceiling_partners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.first_ceiling_partners

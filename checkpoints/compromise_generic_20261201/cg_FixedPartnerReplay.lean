import checkpoints.compromise_generic_20261201.cg_FixedPartnerScore
import checkpoints.compromise_generic_20261201.cg_RootSquares
import checkpoints.compromise_generic_20261201.cg_TripleWitness
import checkpoints.compromise_generic_20261201.cg_RowReplacement

namespace CH.CompromiseGeneric.FixedPartner
open Finset CH.CompromiseSeven BudgetTable Four PairMoment MaxRoot
open CH.CompromiseEleven.Flags (mode sampleKey)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

theorem excludes (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (y : V)
    (max : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V)
    (t : ℕ) (exact_ : ∀ u∈mark A y true, (outN A u∩outN A y).card=t)
    (base : ℕ → Row) (w : ℕ → ℤ) (fs : ℕ → Factors)
    (checks : ∀ p : Fin 256, FullFour.checkPalette (score (rootShape A y true) t base w (fun p => dot (fs p)))
      (admit (rootShape A y true)) p.val=true) : False := by
  let B := univ.erase y
  let s := rootShape A y true
  let col := tag A y true
  let f := forms t w
  let c := fun (T : Finset V) => ∑ v∈T, ∑ u∈T.erase v, rawTerm (adj:=A) (extensions s) f col (T.erase v) u v
  let corr := fourScore (affineTerm (extensions s) f)
  have lo := fun u e => g.digon u u e e
  apply excludes_root_adjusted lo g.digon g.triangle d g.degree small y max room true base fs c corr checks
  · have parts := partition_sizes lo g.digon y
    have size : B.card=s.degree+s.neutrals+s.maxIn := by
      dsimp [B,s,rootShape]; rw [card_erase_of_mem (mem_univ y),card_univ]; omega
    apply affine_nonpos B s f col size
    intro T ht u hu
    let k := sampleKey A col T u
    by_cases mark_ : col u=1
    · have hits := exact_ u ((tag_one y u true).mp mark_)
      have one (v : V) : mode A u v=1 ↔ A u v := by unfold mode; split_ifs <;> simp_all
      have head : B.filter (fun v => col v=0 ∧ mode A u v=1)=outN A u∩outN A y := by
        ext v
        simp only [mem_filter,mem_inter,mem_outN,one]
        have row := tag_zero (adj:=A) y v true
        change v∈B ∧ col v=0 ∧ A u v ↔ A u v ∧ A y v
        exact ⟨fun h => ⟨h.2.2,row.mp h.2.1⟩,fun h => ⟨mem_erase.mpr ⟨by rintro rfl; exact lo _ h.2,mem_univ _⟩,row.mpr h.2,h.1⟩⟩
      simp only [f,forms,mark_,ite_true,Bool.and_eq_true,beq_iff_eq,true_and,
        ←sum_filter,sum_const,nsmul_eq_mul,head,hits]
      ring_nf; omega
    · simp [f,forms,mark_]
  · exact score_on_four lo g.digon _ f col

end CH.CompromiseGeneric.FixedPartner

/-- info: 'CH.CompromiseGeneric.FixedPartner.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.FixedPartner.excludes

import checkpoints.compromise_generic_20261201.cg_PortScore
import checkpoints.compromise_generic_20261201.cg_FixedPartnerReplay

namespace CH.CompromiseGeneric.Ports
open Finset CH.CompromiseSeven BudgetTable Four PairMoment MaxRoot
open CH.CompromiseEleven.Flags (mode sampleKey)

theorem forms_le {V : Type*} (B : Finset V) (col rel : V → ℕ) (a k : ℕ) (ps : List Port) (w : ℕ → Port → Weight)
    (bounds : ∀ p∈ps, a=p.source → p.low≤(B.filter (fun x => p.accept (col x) (rel x))).card ∧
      (B.filter (fun x => p.accept (col x) (rel x))).card≤p.high) :
    (forms ps w).bias k a+∑ x∈B,(forms ps w).rate k a (col x) (rel x)≤0 := by
  induction ps with
  | nil => simp [forms]
  | cons p ps ih =>
    have rest := ih (fun q h => bounds q (List.mem_cons_of_mem p h))
    have term : constant p (w k p) a+∑ x∈B,effect p (w k p) a (col x) (rel x)≤0 := by
      by_cases e : a=p.source
      · obtain ⟨lo,hi⟩ := bounds p List.mem_cons_self e
        have lower := mul_le_mul_of_nonneg_right (show (p.low:ℤ)≤((B.filter fun x => p.accept (col x) (rel x)).card:ℤ) by exact_mod_cast lo)
          (show 0≤((w k p).lower:ℤ) by positivity)
        have upper := mul_le_mul_of_nonneg_right (show ((B.filter fun x => p.accept (col x) (rel x)).card:ℤ)≤p.high by exact_mod_cast hi)
          (show 0≤((w k p).upper:ℤ) by positivity)
        simp only [constant,effect,e,beq_self_eq_true,ite_true,Bool.true_and,←sum_filter,sum_const,nsmul_eq_mul]
        linarith only [lower,upper]
      · simp [constant,effect,e]
    simp only [forms,List.map_cons,List.sum_cons,sum_add_distrib] at rest ⊢
    linarith only [term,rest]

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Each certified population interval may depend on the source colour.
The multipliers vary freely over rooted triples. -/
theorem excludes (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (y : V)
    (max : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V)
    (ps : List Port) (bounds : ∀ u∈univ.erase y, ∀ p∈ps, tag A y true u=p.source →
      let C := (univ.erase y).filter (fun x => p.accept (tag A y true x) (mode A u x))
      p.low≤C.card ∧ C.card≤p.high)
    (base : ℕ → Row) (w : ℕ → Port → Weight) (fs : ℕ → Factors)
    (checks : ∀ p : Fin 256, FullFour.checkPalette (score (rootShape A y true) base ps w (fun p => dot (fs p)))
      (admit (rootShape A y true)) p.val=true) : False := by
  let B := univ.erase y
  let s := rootShape A y true
  let col := tag A y true
  let f := forms ps w
  let c := fun (T : Finset V) => ∑ v∈T, ∑ u∈T.erase v, rawTerm (adj:=A) (extensions s) f col (T.erase v) u v
  let corr := fourScore (affineTerm (extensions s) f)
  have lo := fun u e => g.digon u u e e
  apply excludes_root_adjusted lo g.digon g.triangle d g.degree small y max room true base fs c corr checks
  · have parts := partition_sizes lo g.digon y
    have size : B.card=s.degree+s.neutrals+s.maxIn := by
      dsimp [B,s,rootShape]; rw [card_erase_of_mem (mem_univ y),card_univ]; omega
    apply affine_nonpos B s f col size
    intro T ht u hu
    exact forms_le B col (mode A u) (col u) (sampleKey A col T u) ps w (bounds u ((mem_powersetCard.mp ht).1 hu))
  · exact score_on_four lo g.digon _ f col

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.excludes

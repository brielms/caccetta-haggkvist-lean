import checkpoints.compromise_generic_20261201.cg_PortCounts

namespace CH.CompromiseGeneric.Ports
open Finset CH.CompromiseSeven BudgetTable Four PairMoment MaxRoot
open CH.CompromiseEleven.Flags (mode sampleKey)

def gated (enable : ℕ → Port → Bool) (weights : ℕ → Port → Weight) (k : ℕ) (p : Port) : Weight :=
  if enable k p then weights k p else ⟨0,0⟩

theorem gated_forms_le {V : Type*} (B : Finset V) (col m : V → ℕ) (a k : ℕ) (ps : List Port)
    (enable : ℕ → Port → Bool) (weights : ℕ → Port → Weight)
    (bounds : ∀ p∈ps, a=p.source → enable k p=true →
       p.low≤(B.filter (fun x => p.accept (col x) (m x))).card ∧ (B.filter (fun x => p.accept (col x) (m x))).card≤p.high) :
    (forms ps (gated enable weights)).bias k a+∑ x∈B,(forms ps (gated enable weights)).rate k a (col x) (m x)≤0 := by
  induction ps with
  | nil => simp [forms]
  | cons p ps ih =>
    have rest := ih (fun q h => bounds q (List.mem_cons_of_mem p h))
    have thisPort : constant p (gated enable weights k p) a+∑ x∈B,effect p (gated enable weights k p) a (col x) (m x)≤0 := by
      by_cases on : enable k p=true
      · have one := forms_le B col m a k [p] (gated enable weights) (fun q h e => by
          simp only [List.mem_singleton] at h; subst q; exact bounds p List.mem_cons_self e on)
        simpa only [forms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using one
      · simp [gated,on,constant,effect]
    simp only [forms,List.map_cons,List.sum_cons,sum_add_distrib] at rest ⊢
    linarith only [rest,thisPort]

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Population bounds may be activated by the entire rooted triple, including
a visible incoming edge at the source. The colour and the interval are free. -/
theorem excludes_gated (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (y : V)
    (max : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V)
    (ps : List Port) (enable : ℕ → Port → Bool)
    (bounds : ∀ T∈(univ.erase y).powersetCard 3, ∀ u∈T, ∀ p∈ps, tag A y true u=p.source →
      enable (sampleKey A (tag A y true) T u) p=true → p.low≤population A y u p ∧ population A y u p≤p.high)
    (base : ℕ → Row) (w : ℕ → Port → Weight) (fs : ℕ → Factors)
    (checks : ∀ p : Fin 256, FullFour.checkPalette
      (score (rootShape A y true) base ps (gated enable w) (fun p => dot (fs p))) (admit (rootShape A y true)) p.val=true) : False := by
  let B := univ.erase y
  let s := rootShape A y true
  let col := tag A y true
  let f := forms ps (gated enable w)
  let c := fun (T : Finset V) => ∑ v∈T, ∑ u∈T.erase v, rawTerm (adj:=A) (extensions s) f col (T.erase v) u v
  let corr := fourScore (affineTerm (extensions s) f)
  have lo := fun u e => g.digon u u e e
  apply excludes_root_adjusted lo g.digon g.triangle d g.degree small y max room true base fs c corr checks
  · have parts := partition_sizes lo g.digon y
    have size : B.card=s.degree+s.neutrals+s.maxIn := by
      dsimp [B,s,rootShape]; rw [card_erase_of_mem (mem_univ y),card_univ]; omega
    apply affine_nonpos B s f col size
    intro T ht u hu
    exact gated_forms_le B col (mode A u) (col u) (sampleKey A col T u) ps enable w (bounds T ht u hu)
  · exact score_on_four lo g.digon _ f col

end CH.CompromiseGeneric.Ports

/-- info: 'CH.CompromiseGeneric.Ports.excludes_gated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Ports.excludes_gated

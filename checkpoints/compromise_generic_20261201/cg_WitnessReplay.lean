import checkpoints.compromise_generic_20261201.cg_WitnessScore
import checkpoints.compromise_generic_20261201.cg_RootSquares
import checkpoints.compromise_generic_20261201.cg_TripleWitness

namespace CH.CompromiseGeneric.WitnessBudget
open Finset CH.CompromiseSeven BudgetTable Four PairMoment MaxRoot
open CH.CompromiseEleven.Flags (mode sampleKey)

theorem addition_le {V : Type*} (B : Finset V) (col m : V → ℕ) (s : Shape) (w : ℕ → Row) (k a : ℕ)
    (bounds : extra s k a=true →
      3*((B.filter (fun x => m x=2 ∧ col x≠3)).card:ℤ)+2*((B.filter (fun x => m x=1 ∧ col x=0)).card:ℤ)+
        (if a=3 then 1 else 4)≤3*(s.neutrals:ℤ) ∧ 0<(B.filter (fun x => m x=1 ∧ col x=0)).card) :
    (addition s w).bias k a+∑ x∈B,(addition s w).rate k a (col x) (m x)≤0 := by
  by_cases on : extra s k a=true
  · obtain ⟨cap,hit⟩ := bounds on
    have b := mul_le_mul_of_nonneg_right cap (show 0≤((w k).budget:ℤ) by positivity)
    have h := mul_le_mul_of_nonneg_right (show (1:ℤ)≤(B.filter (fun x => m x=1 ∧ col x=0)).card by omega)
      (show 0≤((w k).hit:ℤ) by positivity)
    simp only [addition,on,ite_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,sum_add_distrib,
      ←sum_filter,sum_const,nsmul_eq_mul]
    linarith only [b,h]
  · simp [addition,on]

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- Witness-activated row budgets can be summed against any integer pair
squares. The sampled triple supplies the head even at a parent of the root. -/
theorem excludes (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v m, A u v → A v m → ¬A m u)
    (d : ℕ) (reg : ∀ u, (outN A u).card=d) (small : SmallUpTo A d) (y : V)
    (max : ∀ u, (inN A u).card≤(inN A y).card) (room : 5≤Fintype.card V) (split : Bool)
    (w : ℕ → Row) (fs : ℕ → Factors) (checks : ∀ p : Fin 256, FullFour.checkPalette
      (score (rootShape A y split) w (fun p => dot (fs p))) (admit (rootShape A y split)) p.val=true) : False := by
  let B : Finset V := univ.erase y
  let s := rootShape A y split
  let col := tag A y split
  let f := addition s w
  let c := fun (T : Finset V) => ∑ v∈T,∑ u∈T.erase v,rawTerm (adj:=A) (extensions s) f col (T.erase v) u v
  let inc := fourScore (affineTerm (extensions s) f)
  apply excludes_root_adjusted lo di tri d reg small y max room split w fs c inc
  · have eq : score s w (fun p => dot (fs p))=(fun a b c v ab ac av bc bv cv =>
        netScore s w (fun p => dot (fs p)) a b c v ab ac av bc bv cv+inc a b c v ab ac av bc bv cv) := by
      funext a b c v ab ac av bc bv cv
      simp only [score,netScore,inc,f,fourScore,witnessTerm]; abel
    simpa only [eq] using (show ∀ p : Fin 256, FullFour.checkPalette (score s w (fun p => dot (fs p))) (admit s) p.val=true from checks)
  · have parts := partition_sizes lo di y
    have size : B.card=s.degree+s.neutrals+s.maxIn := by
      dsimp [B,s,rootShape]; rw [card_erase_of_mem (mem_univ y),card_univ]; omega
    apply affine_nonpos B s f col size
    intro T ht u hu
    obtain ⟨sub,three⟩ := mem_powersetCard.mp ht
    apply addition_le
    intro act
    let k := sampleKey A col T u
    have seen : TwoGroup.sees k 0=true := by
      simp only [extra,Bool.and_eq_true] at act; exact act.2
    obtain ⟨v,hv,uv,vr⟩ := TwoGroup.actual_head di col T three
      (fun x _ => by dsimp [col,tag]; split_ifs <;> decide) hu seen
    have row (x : V) : col x=0 ↔ x∈outN A y := (tag_zero y x split).trans (mem_outN ..).symm
    have par (x : V) : col x=3 ↔ x∈inN A y := (tag_three di y x split).trans (mem_inN ..).symm
    have avail (x : V) (xb : x∈B) : col x≠3 ↔ x∈available A y := by
      simp only [available,mem_sdiff,show x∈univ.erase y from xb,true_and]; exact not_congr (par x)
    have one (x : V) : mode A u x=1 ↔ A u x := by unfold mode; split_ifs <;> simp_all
    have two (x : V) : mode A u x=2 ↔ A x u := by unfold mode; split_ifs <;> simp_all
    have head : B.filter (fun x => mode A u x=1 ∧ col x=0)=outN A u∩outN A y := by
      ext x; simp only [mem_filter,one,row,mem_inter,mem_outN]
      exact ⟨And.right,fun h => ⟨(mem_sdiff.mp (rows_available di y ((mem_outN ..).mpr h.2))).1,h⟩⟩
    have parent : B.filter (fun x => mode A u x=2 ∧ col x≠3)=inN A u∩available A y := by
      ext x; simp only [mem_filter,two,mem_inter,mem_inN]
      exact ⟨fun h => ⟨h.2.1,(avail x h.1).mp h.2.2⟩,fun h =>
        ⟨(mem_sdiff.mp h.2).1,h.1,(avail x (mem_sdiff.mp h.2).1).mpr h.2⟩⟩
    have hit : (outN A u∩outN A y).Nonempty := ⟨v,mem_inter.mpr ⟨(mem_outN ..).mpr uv,(row v).mp vr⟩⟩
    have budget := MaxRoot.budget lo di tri d reg small y u hit
    rw [head,parent]
    refine ⟨?_,card_pos.mpr hit⟩
    change 3*((inN A u∩available A y).card:ℤ)+2*((outN A u∩outN A y).card:ℤ)+
      (if col u=3 then 1 else 4)≤3*((neutral A y).card:ℤ)
    by_cases p : col u=3
    · have out := (avail u (sub hu)).not.mp (not_not.mpr p)
      simp only [ite_eq_right out] at budget
      rw [ite_eq_left p]; exact_mod_cast budget
    · rw [ite_eq_left ((avail u (sub hu)).mp p)] at budget
      rw [ite_eq_right p]; exact_mod_cast budget
  · exact score_on_four lo di _ f col

end CH.CompromiseGeneric.WitnessBudget

/-- info: 'CH.CompromiseGeneric.WitnessBudget.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WitnessBudget.excludes
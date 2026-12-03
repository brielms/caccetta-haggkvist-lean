import checkpoints.compromise_fifteen_20261202.ff_Order44
import checkpoints.compromise_fifteen_20261202.cases.n45_d15_h17_rpooled_checks
import checkpoints.compromise_fifteen_20261202.cases.n45_d15_h18_rpooled_checks
import checkpoints.compromise_generic_20261201.cg_ReturnProfiles

namespace LeanCH.BR.CompromiseFifteenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven

/-- At the final order it suffices to check the positive return counts and
the integer neighbourhood polynomial in the zero-return frame. -/
theorem of_return_certificates
    (positive : ∀ r, 0<r → r≤13 → MaxRoot.Certificate ⟨15,16,13,r,true⟩)
    (w : ℕ → BudgetTable.Row) (f : ℕ → PairMoment.Factors) (ws : List StarSampling.Weight)
    (fit : ∀ t ∈ ws, t.pattern.length≤3) (support : ∀ t ∈ ws, ∀ i ∈ t.pattern, i∈[1,2,7,8,10,11])
    (states : ∀ a, a=0 ∨ a=2 ∨ a=3 → ∀ x y v j : Fin 17, StarSampling.stateCheck 15 16 13 a x y v j ws=true)
    (table : ∀ p : Fin 256, FullFour.checkPalette (fun a b c e ab ac ae bc be ce =>
      PairMoment.netScore ⟨15,16,13,0,true⟩ w (fun i => PairMoment.dot (f i)) a b c e ab ac ae bc be ce +
      StarSampling.sampleScore 44 ws a b c e ab ac ae bc be ce)
      (BudgetTable.admit ⟨15,16,13,0,true⟩) p.val=true) :
    ∀ {n : ℕ} (D : CH.Digraph), 0<n → n≤45 → CH.Loopless D n →
      CH.MinOutdegreeAtLeast D n 15 → CH.HasDirectedCycleAtMost D n 3 := by
  intro n D pos high loops degree
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply MaximumExclusion.triangle_of_maximum_exclusion (by decide) (by decide) (by decide) (by decide) (by decide)
  intro V _ _ _ A _ size lo di tri reg small y largest low upper partition
  rcases (show (inN A y).card=16 ∨ (inN A y).card=17 ∨ (inN A y).card=18 by omega) with hp | hp | hp
  · have nz : (MaxRoot.neutral A y).card=13 := by omega
    apply MaxRoot.excludes_return_profiles lo di tri 15 reg small y largest (by omega) hp nz (by decide) _ positive
    refine ⟨w,f,ws,fit,support,?_,table⟩
    intro a s hs
    exact StarSampling.eval_of_tables (by decide : 15<17) (by decide : 16<17) (by decide : 13<17) s ws hs states
  · have nz : (MaxRoot.neutral A y).card=12 := by omega
    apply MaxRoot.excludes_certificate lo di tri 15 reg small y largest (by omega) false
      (s:=⟨15,17,12,12,false⟩) (by simp [MaxRoot.rootShape,MaxRoot.mark_pooled,reg,hp,nz])
    exact Or.inr ⟨Cases.n45_d15_h17_rpooled.weights,Cases.n45_d15_h17_rpooled.factors,Cases.n45_d15_h17_rpooled.checked⟩
  · have nz : (MaxRoot.neutral A y).card=11 := by omega
    apply MaxRoot.excludes_certificate lo di tri 15 reg small y largest (by omega) false
      (s:=⟨15,18,11,11,false⟩) (by simp [MaxRoot.rootShape,MaxRoot.mark_pooled,reg,hp,nz])
    exact Or.inl ⟨Cases.n45_d15_h18_rpooled.weights,Cases.n45_d15_h18_rpooled.checked⟩

end LeanCH.BR.CompromiseFifteenOrder

/-- info: 'LeanCH.BR.CompromiseFifteenOrder.of_return_certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseFifteenOrder.of_return_certificates

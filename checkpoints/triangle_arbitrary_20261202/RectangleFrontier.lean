import checkpoints.triangle_arbitrary_20261202.StrongFrontier
import checkpoints.triangle_arbitrary_20261202.extremal.OppositePaths
import checkpoints.triangle_arbitrary_20261202.payment.SixSupport

namespace LeanCH.BR.TriangleFrontier
open Finset CH.CompromiseSeven CH.CompromiseGeneric.RowReplacement CH.CompromiseGeneric.MaxRoot
open CH.TriangleExtremal.OppositePaths

/-- All hypotheses of the remaining exclusion concern one graph. The two
intermediate sets consist of actual paths through the same two endpoints. -/
theorem all_rungs_of_rectangle_cases
    (exclude : ∀ C : ℕ, ∃ B : ℕ, ∀ d≥B, ∀ n, 0<n → n+1=3*d →
      ∀ (A : Fin n → Fin n → Prop) [DecidableRel A], Regular A d →
      InBand A (d-C) (d+C) → alternatives A d (d-C) (d+C) →
      (∀ S : Finset (Fin n), S.Nonempty → (∀ x∈S, ∀ y, A x y → y∈S) → S=univ) →
      ((∃ z, (inN A z).card+2<d) ∨
        6≤(univ.filter fun z => (inN A z).card+2=d ∧ second A z=neutral A z).card) →
      ∀ u v, v∈neutral A u →
        d+4+(joint A u v).card≤(via A u v).card+(via A v u).card →
        2*(outN A u∩outN A v).card+(joint A u v).card+4≤d →
        4+(joint A u v).card≤(via A u v).card →
        4+(joint A u v).card≤(via A v u).card →
        (∀ a∈via A u v, ∀ b∈via A v u, b∈neutral A a) → False)
    (r : ℕ) : CofinalDegrees.Rung 3 r := by
  apply all_rungs_of_strong_cases _ r
  intro C
  obtain ⟨B,finish⟩ := exclude C
  refine ⟨B,?_⟩
  intro d large n pos size A inst g band cases strong _
  let : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨u,v,hv,mass,heads,left,right,off⟩ := rectangle_budget g (by simpa using size)
  apply finish d large n pos size A g band cases strong _ u v hv mass heads left right off
  by_cases floor : ∀ z, d≤(inN A z).card+2
  · exact Or.inr (CH.TrianglePayment.six_tight_rows_one_below g (by omega)
      (by simpa using size) floor strong)
  · push Not at floor
    exact Or.inl floor

end LeanCH.BR.TriangleFrontier

/-- info: 'LeanCH.BR.TriangleFrontier.all_rungs_of_rectangle_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleFrontier.all_rungs_of_rectangle_cases

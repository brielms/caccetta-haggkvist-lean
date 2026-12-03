import checkpoints.compromise_generic_20261201.cg_ReturnProfiles
import checkpoints.compromise_generic_20261201.cg_ThirteenTenths

namespace LeanCH.BR.MaximumExclusion
open CH.CompromiseGeneric CH.CompromiseSeven CofinalDegrees

/-- At every degree one may mix ordinary pooled certificates with a complete
split by return counts. The general indegree bound handles the upper sector. -/
theorem rung_of_local_profiles {d : ℕ} (two : 2≤d)
    (previous : ∀ k, 0<k → k≤(d-1)/3+1 → Rung 3 k)
    (profiles : ∀ h z, d<h → 3*h+4≤4*d → 1+d+z+h=3*d → 10*h+9<13*d →
      Pooled d h z ∨ (MaxRoot.ZeroProfile d h z ∧ ∀ r, 0<r → r≤z → MaxRoot.Certificate ⟨d,h,z,r,true⟩)) :
    Rung 3 d := by
  apply rung_of_exclusion_prefix two previous
  intro V _ _ _ A _ size lo di tri reg small y largest rich upper part
  let h := (inN A y).card
  let z := (MaxRoot.neutral A y).card
  have bound := indegree_thirteen_tenths two size lo di tri reg small y
  rcases profiles h z rich (by omega) part bound with pool | ⟨zero,pos⟩
  · apply MaxRoot.excludes_certificate lo di tri d reg small y largest (by omega) false (s:=⟨d,h,z,z,false⟩)
      (by simp [MaxRoot.rootShape,MaxRoot.mark_pooled,reg,h,z])
    exact pool
  · exact MaxRoot.excludes_return_profiles lo di tri d reg small y largest (by omega)
      (rfl : (inN A y).card=h) (rfl : (MaxRoot.neutral A y).card=z) (by omega) zero pos

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.rung_of_local_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.rung_of_local_profiles

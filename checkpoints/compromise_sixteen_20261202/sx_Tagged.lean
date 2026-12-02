import checkpoints.compromise_sixteen_20261202.sx_Positive
import checkpoints.compromise_generic_20261201.cg_TagRungs

namespace LeanCH.BR.CompromiseSixteenOrder
open CH.CompromiseGeneric CH.CompromiseSeven

theorem triangle_of_tagged (tagged : Tagged.Certificate ⟨16,17,14⟩) {n : ℕ} (D : CH.Digraph) (pos : 0<n)
    (high : n≤48) (loops : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n 16) : CH.HasDirectedCycleAtMost D n 3 := by
  apply OrderExtension.of_top_order pos high _ D loops degree
  apply MaximumExclusion.triangle_of_maximum_exclusion (by decide) (by decide) (by decide) (by decide) (by decide)
  intro V _ _ _ A _ size lo di tri reg small y largest rich upper part
  by_cases top : 18≤(inN A y).card
  · apply MaxRoot.excludes_certificate lo di tri 16 reg small y largest (by omega) false
      (s:=⟨16,(inN A y).card,(MaxRoot.neutral A y).card,(MaxRoot.neutral A y).card,false⟩)
      (by simp [MaxRoot.rootShape,MaxRoot.mark_pooled,reg])
    exact high_top upper part top
  have full : (inN A y).card=17 := by omega
  exact MaximumExclusion.excludes_tagged_frame ⟨di,tri,reg⟩ small (by omega) y
    (fun v => (largest v).trans_eq full) full (by omega)
    (by decide) positive_returns tagged

end LeanCH.BR.CompromiseSixteenOrder
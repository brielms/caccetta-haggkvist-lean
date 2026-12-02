import checkpoints.compromise_generic_20261201.cg_TagExclusion
import checkpoints.compromise_generic_20261201.cg_MaximumReturns
import checkpoints.compromise_generic_20261201.cg_InductiveRungs

namespace CH.CompromiseGeneric.Tagged

def Certificate (s : Frame) : Prop :=
  ∃ (w : ℕ → Weights) (g : PairMoment.Gram) (fs : ℕ → PairMoment.Factors) (idx : ℕ → ℕ → ℕ),
    (∀ p x z, g p x z=PairMoment.dot (fs p) (idx p x) (idx p z)) ∧
    ∀ a b c d, a≤b → b≤c → c≤d → d<6 → palette s true (score s w g 0) a b c d=true

end CH.CompromiseGeneric.Tagged

namespace LeanCH.BR.MaximumExclusion
open Finset CH.CompromiseGeneric CH.CompromiseSeven

/-- At a maximum, positive return counts may use the four original colours,
while the zero-return certificate distinguishes vertices of maximum indegree. -/
theorem excludes_tagged_frame {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
    {d h z : ℕ} (g : RowReplacement.Regular A d) (small : SmallUpTo A d) (room : 5≤Fintype.card V)
    (y : V) (cap : ∀ v, (inN A v).card≤h) (full : (inN A y).card=h) (neut : (MaxRoot.neutral A y).card=z)
    (width : z≤d) (positive : ∀ r, 0<r → r≤z → MaxRoot.Certificate ⟨d,h,z,r,true⟩)
    (tagged : Tagged.Certificate ⟨d,h,z⟩) : False := by
  have lo := fun x e => g.digon x x e e
  obtain ⟨p,q⟩ := MaxRoot.partition_sizes lo g.digon y
  rw [g.degree,neut] at p; rw [full] at q
  have H : Tagged.Context A ⟨d,h,z⟩ y := ⟨g,small,cap,full,neut,
    MaxRoot.all_maxima_zero (d:=d) (h:=h) (z:=z) lo g.digon g.triangle g.degree small room cap (by omega) positive,width⟩
  obtain ⟨w,gram,fs,idx,gram_ok,checks⟩ := tagged
  exact H.excludes (by change 4≤d+h+z; omega) w gram fs idx gram_ok checks

/-- An induction step with free degree. Each possible maximum indegree may
use a pooled exclusion or a separate tagged certificate at zero returns. -/
theorem rung_of_tagged_prefix {d : ℕ} (two : 2≤d) (previous : ∀ k, 0<k → k≤(d-1)/3+1 → CofinalDegrees.Rung 3 k)
    (tables : ∀ h z, d<h → 3*h+5*d+4≤3*(3*d) → 1+d+z+h=3*d →
      Pooled d h z ∨ ((∀ r, 0<r → r≤z → MaxRoot.Certificate ⟨d,h,z,r,true⟩) ∧ Tagged.Certificate ⟨d,h,z⟩)) :
    CofinalDegrees.Rung 3 d := by
  apply rung_of_exclusion_prefix two previous
  intro V _ _ _ A _ size lo di tri reg small y largest rich upper part
  rcases tables _ _ rich upper part with pooled | ⟨positive,tagged⟩
  · apply MaxRoot.excludes_certificate lo di tri d reg small y largest (by omega) false
      (s:=⟨d,(inN A y).card,(MaxRoot.neutral A y).card,(MaxRoot.neutral A y).card,false⟩)
      (by simp [MaxRoot.rootShape,MaxRoot.mark_pooled,reg])
    exact pooled
  · exact excludes_tagged_frame ⟨di,tri,reg⟩ small (by omega) y largest rfl rfl (by omega) positive tagged

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.rung_of_tagged_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.rung_of_tagged_prefix
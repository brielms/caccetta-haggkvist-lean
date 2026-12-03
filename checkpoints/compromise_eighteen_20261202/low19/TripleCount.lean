import checkpoints.compromise_generic_20261201.cg_PairedReplay

namespace CH.CompromiseEighteen.Low19
open Finset
variable {V : Type*}

def total3 (D : Finset V) (f : V → V → V → ℤ) :=
  ∑ u∈D, ∑ v∈D, ∑ w∈D, f u v w

theorem total3_tail (D : Finset V) (f : V → V → V → ℤ) :
    total3 D (fun u v w => f u w v)=total3 D f := by
  unfold total3
  exact sum_congr rfl fun _ _ => sum_comm

theorem total3_head (D : Finset V) (f : V → V → V → ℤ) :
    total3 D (fun u v w => f v u w)=total3 D f := by
  exact sum_comm

def sym3 (f : V → V → V → ℤ) (u v w : V) :=
  f u v w + f u w v + f v u w + f v w u + f w u v + f w v u

theorem total3_sym (D : Finset V) (f : V → V → V → ℤ) :
    total3 D (sym3 f)=6*total3 D f := by
  have uvw := total3_tail D f
  have vuw := total3_head D f
  have vwu := (total3_head D (fun u v w => f u w v)).trans uvw
  have wuv := (total3_tail D (fun u v w => f v u w)).trans vuw
  have wvu := (total3_tail D (fun u v w => f v w u)).trans vwu
  unfold total3 sym3 at *
  simp only [sum_add_distrib] at *
  linarith only [uvw,vuw,vwu,wuv,wvu]

/-- Rooted bounds with one remaining vertex imply a contradiction when the
six ordered scores are nonnegative on every triple and positive on one. -/
theorem triple_excludes (D : Finset V) (f : V → V → V → ℤ)
    (rooted : ∀ u∈D, ∀ v∈D, ∑ w∈D, f u v w≤0)
    (nonnegative : ∀ u∈D, ∀ v∈D, ∀ w∈D, 0≤sym3 f u v w)
    (positive : ∃ u∈D, ∃ v∈D, ∃ w∈D, 0<sym3 f u v w) : False := by
  obtain ⟨u,hu,v,hv,w,hw,yes⟩ := positive
  have nonpos : total3 D f≤0 := sum_nonpos fun a ha => sum_nonpos (rooted a ha)
  have pos : 0<total3 D (sym3 f) := by
    apply sum_pos' (fun a ha => sum_nonneg fun b hb => sum_nonneg (nonnegative a ha b hb))
    refine ⟨u,hu,sum_pos' (fun b hb => sum_nonneg (nonnegative u hu b hb)) ?_⟩
    exact ⟨v,hv,sum_pos' (nonnegative u hu v hv) ⟨w,hw,yes⟩⟩
  rw [total3_sym] at pos
  omega

end CH.CompromiseEighteen.Low19

/-- info: 'CH.CompromiseEighteen.Low19.triple_excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseEighteen.Low19.triple_excludes

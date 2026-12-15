import checkpoints.direct_capstone.DirectCH.GapTariff
import checkpoints.direct_capstone.DirectCH.ContactWeighted
import checkpoints.direct_capstone.DirectCH.PathBalance

/-! # A deterministic change of head mass paid from degree variance -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift.Shortfall
open Finset
open scoped Classical
noncomputable section

open PathPrune Duplex DiagonalRepair SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w v a x y : V → ℝ} {h f : V → V → ℝ} {c d : ℝ} {r : ℕ}


/-- Weighted indegree minus weighted outdegree. -/
def drift (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :=
  inLoad D w i - outLoad D w i

/-- u must be positive and cover all deficits. -/
def tilt (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : ℝ) (i : V) :=
  w i * (1 + drift D w i / u)

def credit (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : ℝ) :=
  2 * (∑ i, w i * drift D w i ^ 2) / u

omit [DecidableEq V] in
theorem tilt_mass (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : ℝ) :
    ∑ i, tilt D w u i = ∑ i, w i := by
  have zero : ∑ i, w i * drift D w i = 0 := by
    simp only [drift,inLoad,outLoad,mul_sub,sum_sub_distrib,sub_eq_zero,inN,outN,sum_filter,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> simp [mul_comm]
  simp only [tilt,mul_add,mul_one,← mul_div_assoc,sum_add_distrib,← sum_div,zero,zero_div,add_zero]

variable {u : ℝ}

theorem tilt_gain (hf : IsQFree D 3) (flat : ∀ j, slack D w j = d) (u : ℝ) :
    gain D w (tilt D w u) = gain D w w + credit D w u := by
  have row (j) : inLoad D w j - nonEdgeLoad D w j = 2 * drift D w j + d := by
    have eq : nonEdgeLoad D w j = ∑ k ∈ SeymourCuts.holes D j, w k := by
      simp [nonEdgeLoad,SeymourCuts.holes,sum_filter,ne_comm]
    rw [eq,← flat j]
    unfold drift slack inLoad outLoad
    linarith only [SeymourCuts.mass hf w j]
  have gain' (a : V → ℝ) : gain D w a =
      (∑ j, a j * (2 * drift D w j)) + (∑ j, a j) * d := by
    change Concessions.linear D w w a = _
    rw [Concessions.linear_sum]
    simp_rw [row,mul_add,sum_add_distrib,← sum_mul]
  rw [gain',gain',tilt_mass,add_right_comm _ (_ * d) (credit D w u)]
  apply congrArg (· + (∑ j, w j) * d)
  unfold credit
  rw [mul_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold tilt; ring

/-- A cut test with a prescribed formula for the demands. No choice
of a routing or second system of coverage rates is needed. -/
def TiltCuts (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (u : ℝ) : Prop :=
  ∃ h, Law D w w h ∧ Priced D w (tilt D w u) h (credit D w u)

theorem TiltCuts.repairs (cut : TiltCuts D w u) (hf : IsQFree D 3)
    (flat : ∀ j, slack D w j = d) (pos : 0 < u) (cap : ∀ j, -drift D w j ≤ u) :
    Repairs D w := by
  obtain ⟨h,L,ok⟩ := cut
  have nn (j) : 0 ≤ tilt D w u j := by
    apply mul_nonneg (L.pw j).le
    have le := (le_div_iff₀ pos).mpr (show -1 * u ≤ drift D w j by linarith only [cap j])
    linarith only [le]
  obtain ⟨p,P,b⟩ := (priced_iff_route L nn).mp ok
  refine ⟨h,L,_,p,P,tilt_mass D w u,?_⟩
  rw [tilt_gain hf flat]
  exact add_le_add le_rfl b

variable [Nonempty V]

def scale (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) :=
  univ.sup' univ_nonempty fun i => -drift D w i

omit [DecidableEq V] in
theorem scale_cap (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (j : V) :
    -drift D w j ≤ scale D w :=
  le_sup' (fun i => -drift D w i) (mem_univ j)

theorem scale_first (F : UnitLoads.ShiftFirst D 3) : 1 < scale D (forward D) := by
  by_contra! sm
  apply F.no_base_three (fun j => (forward_exact F j).1)
  intro i
  have lo := (scale_cap D (forward D) i).trans sm
  unfold drift inLoad outLoad at lo
  linarith only [SeymourCuts.mass F.free (forward D) i,lo,(forward_exact F i).2]

theorem first_tilt (F : UnitLoads.ShiftFirst D 3)
    (win : TiltCuts D (forward D) (scale D (forward D))) : False :=
  no_repair F (win.repairs F.free (d := 1) (fun j => (forward_exact F j).2)
    (zero_lt_one.trans (scale_first F)) (scale_cap D _))

end
end LeanCH.DirectCapstone.SquareLift.Shortfall

namespace LeanCH.DirectCapstone
open Finset PathPrune UnitLoads SquareLift.Shortfall

theorem literal_CH3_of_tilt_cuts {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n)
    (deg : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {D : Fin n → Fin n → Prop} [DecidableRel D]
    (sub : ∀ i j, D i j → chAdj G n i j) (reg : ∀ i, (outN D i).card = r)
    {u : ℝ} (pos : 0 < u) (cap : ∀ j, -drift D (fun _ => 1) j ≤ u)
    (win : TiltCuts D (fun _ => 1) u) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr loop deg
  intro _ free _
  have hf := isQFree_mono sub free
  have flat (j) : slack D (fun _ => 1) j = 1 + 3 * (r : ℝ) - n := by
    simp [slack,reg]
  have le := sub_nonpos.mpr ((win.repairs hf flat pos cap).small hf)
  rw [excess hf] at le
  apply le.not_gt
  refine sum_pos (fun j _ => ?_) univ_nonempty
  change 0 < 1 * slack D (fun _ => 1) j
  rw [one_mul,flat]
  exact sub_pos.mpr (by exact_mod_cast (show n < 1 + 3 * r by omega))

theorem literal_CH3_of_degree_tilt
    (test : ∀ m, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D] [Nonempty (Fin m)],
      ShiftFirst D 3 → ShortReturnComplete D 3 →
        TiltCuts D (forward D) (scale D (forward D)) ∨
        TiltCuts (revAdj D) (forward (revAdj D)) (scale (revAdj D) (forward (revAdj D)))) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH3_of_mass_routing
  intro m hm D _ first sat
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact False.elim ((test m hm D first sat).elim (first_tilt first) (first_tilt first.reverse))

end LeanCH.DirectCapstone

import LeanCH.BR.BRWeightedPressureFrontier
import LeanCH.BR.BRForcedOutSaturation

namespace LeanCH.BR.ExtDenseTightBoundary
open Finset BRq2 BRq3 BR45 BRsub BRsGen WeightedSD Compose.Boundary

theorem incoming {q r : ℕ} (hq : 1 ≤ q) (br : BoundaryRegular q r)
    {D : CH.Digraph} {V : Finset ℕ} (hf : QFree D V q) (ord : V.card = q * r+1)
    (hm : ∀ x ∈ V, r ≤ (outN D V x).card) : ∀ x ∈ V, (inN D V x).card=r := by
  obtain ⟨n,sub⟩ := BRsGen35.exists_range V
  let F := BRsGen35.resD D V
  have loop : CH.Loopless F n := by
    intro x _
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨hx,_,e'⟩ := BRsGen35.resD_eq.mp e
    exact loopfree hf hq hx e'
  have eqO (x : ℕ) (hx : x ∈ V) : outN F V x = outN D V x := by
    ext y
    simp only [mem_outN,F,BRsGen35.resD_eq]
    tauto
  have eqI (x : ℕ) (hx : x ∈ V) : inN F V x = inN D V x := by
    ext y
    simp only [mem_inN,F,BRsGen35.resD_eq]
    tauto
  have h := BR37.induced_regular_in br sub ord loop (qfree_restriction_no_short hf n)
    (fun x hx => by change r ≤ (outN F V x).card; rw [eqO x hx]; exact hm x hx)
  intro x hx
  rw [←eqI x hx]
  exact h x hx

/-- Boundary regularity fixes the last two balls uniformly, even at dense parameters. -/
theorem terminal_balls {q r : ℕ} (hq : 1 ≤ q) (br : BoundaryRegular q r)
    {D : CH.Digraph} {V : Finset ℕ} (hf : QFree D V q) (ord : V.card = q * r+1)
    (hm : ∀ x ∈ V, r ≤ (outN D V x).card) (u : ℕ) (uv : u ∈ V) :
    (ball D V u (q-1)).card=(q-1)*r+1 ∧ ball D V u q=V := by
  classical
  have sat := sat_of_forced_out_regular
    (fun E ef em => boundary_regular_out_on_set br ef (fun x hx => loopfree ef hq hx) ord em) hf hm
  have inc := incoming hq br hf ord hm
  have count := card_inN_of_satQ hq hf sat uv
  rw [inc u uv,ord] at count
  have arith : (q-1)*r+r=q*r := by
    simpa [Nat.add_mul] using congrArg (fun i : ℕ => i*r) (show q-1+1=q by omega)
  refine ⟨by omega,Subset.antisymm ball_subset ?_⟩
  intro z zv
  by_cases reached : z ∈ ball D V u (q-1)
  · exact ball_mono_radius (by omega) reached
  have zI : z ∈ inN D V u := by
    rw [inN_eq_of_satQ hq hf sat uv]
    exact mem_sdiff.mpr ⟨zv,reached⟩
  by_contra no
  have sub : inN D V z ⊆ (inN D V u).erase z := by
    intro y ym
    have yv := (mem_inN.mp ym).1
    apply mem_erase.mpr
    refine ⟨fun same => loopfree hf hq zv (same ▸ (mem_inN.mp ym).2),?_⟩
    rw [inN_eq_of_satQ hq hf sat uv]
    refine mem_sdiff.mpr ⟨yv,fun hit => no ?_⟩
    exact ball_mono_radius (by omega : q-1+1 ≤ q) (ball_step hit zv (mem_inN.mp ym).2)
  have le := card_le_card sub
  have sz := card_erase_add_one zI
  rw [inc z zv] at le
  rw [inc u uv] at sz
  omega

theorem boundary_iff_terminal_floor {q r : ℕ} (hq : 1 ≤ q) :
    BoundaryRegular q r ↔ BBall q r := by
  refine ⟨?_,br_of_bball hq⟩
  intro br D free deg u uv
  have h := (terminal_balls hq br free (card_range _) (fun x hx => (deg x hx).ge) u uv).1
  rw [h,Nat.mul_comm]

/-- At cutoff three these terminal balls and the ordinary degree account for every radius. -/
theorem exact_three {r : ℕ} (br : BoundaryRegular 3 r) {D : CH.Digraph} {V : Finset ℕ}
    (hf : QFree D V 3) (ord : V.card = 3 * r+1) (hm : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ∀ u ∈ V, ∀ j ≤ 3, (ball D V u j).card=1+j*r := by
  classical
  intro u uv j hj
  have deg := boundary_regular_out_on_set br hf (fun x hx => loopfree hf (by decide) hx) ord hm
  obtain ⟨two,three⟩ := terminal_balls (by decide : 1 ≤ 3) br hf ord hm u uv
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl | rfl | rfl | rfl
  · have eq : ball D V u 0={u} := by
      ext v
      rw [mem_singleton]
      exact ⟨eq_of_mem_ball_zero,fun e => e.symm ▸ self_mem_ball uv⟩
    simp [eq]
  · have eq : ball D V u 1=insert u (outN D V u) := by ext v; rw [mem_ball_one uv,mem_insert]
    rw [eq,card_insert_of_notMem (fun hu => loopfree hf (by decide) uv (mem_outN.mp hu).2),deg u uv]
    omega
  · change (ball D V u 2).card=2*r+1 at two
    omega
  · rw [three,ord]; omega

theorem exact_three_iff {r : ℕ} : BoundaryRegular 3 r ↔
    ∀ (D : CH.Digraph) (V : Finset ℕ), QFree D V 3 → V.card=3*r+1 →
      (∀ x ∈ V, r ≤ (outN D V x).card) → ∀ u ∈ V, ∀ j ≤ 3, (ball D V u j).card=1+j*r := by
  refine ⟨fun br _ _ free ord hm => exact_three br free ord hm,?_⟩
  intro all
  apply br_of_bball (by decide)
  intro D free deg u uv
  have h := all D _ free (card_range _) (fun x hx => (deg x hx).ge) u uv 2 (by decide)
  change r*2+1 ≤ (ball D _ u 2).card
  omega

theorem exact_three_through_seven {r : ℕ} (pos : 1 ≤ r) (bounded : r ≤ 7)
    {D : CH.Digraph} {V : Finset ℕ} (hf : QFree D V 3) (ord : V.card = 3 * r+1)
    (hm : ∀ x ∈ V, r ≤ (outN D V x).card) :
    ∀ u ∈ V, ∀ j ≤ 3, (ball D V u j).card=1+j*r := by
  apply exact_three _ hf ord hm
  by_cases one : r=1
  · subst r; exact SmallBR.br_one
  exact boundary_regular_outside_pressure_region (by decide) (by omega)
    (fun h => (by omega : ¬ 8 ≤ r) (h.2.2.1 rfl))

/-- info: 'LeanCH.BR.ExtDenseTightBoundary.terminal_balls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_balls
/-- info: 'LeanCH.BR.ExtDenseTightBoundary.boundary_iff_terminal_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms boundary_iff_terminal_floor
/-- info: 'LeanCH.BR.ExtDenseTightBoundary.exact_three_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_three_iff
/-- info: 'LeanCH.BR.ExtDenseTightBoundary.exact_three_through_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_three_through_seven
end LeanCH.BR.ExtDenseTightBoundary



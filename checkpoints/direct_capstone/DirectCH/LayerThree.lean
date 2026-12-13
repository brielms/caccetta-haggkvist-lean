import checkpoints.direct_capstone.DirectCH.LayerShell

/-! # Literal CH at three from threshold counts across a cut -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {A Y : Finset V} {r p : ℕ}

theorem strong_cut [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y) (peel : Peel D A (fun _ => 0))
    (two : 2 ≤ Y.card) (ent : Entered D Y) :
    3 * Y.card ≤ 2 * (lost D A Y + misses D A Y) := by
  rw [← leak_sum]
  exact strong_budget hf deg size dis peel (sink_toll hf peel) two ent

theorem strong_small_cut [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (dis : Disjoint A Y) (peel : Peel D A (fun _ => 0))
    (small : Y.card ≤ r) (ent : Entered D Y) :
    Y.card + (Y.card - 1) ≤ lost D A Y + misses D A Y := by
  by_cases h : r + Y.card ≤ Fintype.card V
  · have front : Front D A (r + Y.card + A.card - Fintype.card V) :=
      fun _ le => Peel.front peel _ (by omega)
    rw [← leak_sum]
    exact entered_budget hf deg size dis front (sink_toll hf peel) small ent
  have big := PathPrune.order_342702 hf deg
  omega

end
end LeanCH.DirectCapstone.RankOrder

namespace LeanCH.DirectCapstone
open Finset RankOrder

theorem literal_CH3_of_group_cut {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A Y : Finset (Fin n)} (dis : Disjoint A Y)
    (peel : Peel (chAdj G n) A (fun _ => 0))
    (cheap : lost (chAdj G n) A Y + misses (chAdj G n) A Y < Y.card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact cheap.not_ge (group_cut hf deg sz dis peel)

theorem literal_CH3_of_strong_group_cut {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {A Y : Finset (Fin n)} (dis : Disjoint A Y)
    (peel : Peel (chAdj G n) A (fun _ => 0)) (two : 2 ≤ Y.card)
    (ent : Entered (chAdj G n) Y)
    (cheap : 2 * (lost (chAdj G n) A Y + misses (chAdj G n) A Y) < 3 * Y.card ∨
      Y.card ≤ r ∧ lost (chAdj G n) A Y + misses (chAdj G n) A Y < Y.card + (Y.card - 1)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  rcases cheap with low | ⟨small, low⟩
  · exact low.not_ge (strong_cut hf deg sz dis peel two ent)
  exact low.not_ge (strong_small_cut hf deg sz dis peel small ent)

theorem literal_CH3_of_acyclic_shell {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {Y : Finset (Fin n)} (sparse : SparseGroup (chAdj G n) Y)
    (peel : Peel (chAdj G n) (shell (chAdj G n) Y) (fun _ => 0)) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  exact shell_cycle hf deg sz sparse peel

theorem literal_CH3_of_terminal_group {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (size : n ≤ 3 * r)
    {B Y : Finset (Fin n)}
    (peel : Peel (chAdj G n) (univ \ B) (fun _ => 0))
    (join : ∀ z ∈ B \ Y, ∀ y ∈ Y, chAdj G n z y)
    (sparse : SparseGroup (chAdj G n) Y) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply wheel_bridge hn hr hloop hmin
  intro _ hf deg
  have sz : Fintype.card (Fin n) ≤ 3 * r := by simpa only [Fintype.card_fin] using size
  apply shell_cycle hf deg sz sparse
  exact fun S inc => peel S (inc.trans (terminal_shell hf join))

end LeanCH.DirectCapstone

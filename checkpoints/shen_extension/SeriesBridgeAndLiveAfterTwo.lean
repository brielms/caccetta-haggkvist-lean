import checkpoints.shen_extension.TwoHeadRepairLanes
import checkpoints.shen_extension.OneParentReroot
import LeanCH.BR.BRWeightedStrictPrime

/-!
# Series-Bridge Laws, Cap-Free `live_after_two`, and `PaidSole` Cycle Bound

All-`q` structural theorems attacking Factor 1 Kind 1 (`∃ h ∈ V, 1 < q^2 * w h`, 4/16 leaves)
of the CH Capstone frontier (zero `sorry`, zero `native_decide`, `autoImplicit = false`):

1. **Series-Bridge Equivalences (`out_singleton_forces_in_singleton`, `in_singleton_forces_out_singleton`):**
   On any `QFree E V q` digraph with `SmallerSmallRow q V.card` and strict primal/dual witnesses
   `(w, p)`, every out-degree-1 vertex forces its sole head to have in-degree 1, and dually:
   `outN E V r = {y} ↔ inN E V y = {r}`.
2. **Cap-Free `live_after_two` and `at_row_no_cap` (ALL `q ≥ 3`, ZERO `q^2 * w ≤ 1` cap):**
   Inside `TwoHeadRepairLanes.at_row`, `live_after_two` never needed `∀ a, q^2 * w a ≤ 1`.
   Since `r ∈ region q E V a` already implies `E r a ≠ true`, `outN E (V \ {a, y}) r = ∅` forces
   `outN E V r = {y} ⊆ outN E V i`, so `strict_no_outgoing_domination` forces `r = i`,
   contradicting `x ∈ outN E (V \ R) i` with `x ≠ y`.
3. **Sharp Series-Bridge Weight Floors (`series_bridge_weight_floors`, ALL `q ≥ 3`):**
   Any series bridge `outN E V r = {y}` on a saturated strict dual source forces BOTH
   `((q + 1) * c - q) ≤ (q^2 - q + 1) * w r` and `((q + 1) * c - q) ≤ (q^2 - q + 1) * p y`,
   strictly sharpening `ParentReturnDeposit.singleton_heavy` from `max (w r) (w y)` to individual
   vertex lower bounds `w r > 1 / (q^2 - q + 1) > 1 / q^2` and `p y > 1 / (q^2 - q + 1) > 1 / q^2`.
4. **All-`q` `PaidSole` Directed-Cycle Bound (`paid_sole_cycle_bound`, `paid_sole_cycle_not_all_singleton`):**
   If every vertex `a ∈ V` has a `PaidSole` parent `j a`, the functional digraph `a ↦ j a`
   contains a directed cycle `C ⊆ V` of length `L = C.card ≥ q + 1` satisfying
   `L * (c - 1) + ∑ a ∈ C, mass ((inN E V a).erase (j a)) w ≤ ((q : ℚ) - 2) * mass C w`.
   In particular, when `1 < c`, not every vertex of `C` can have in-degree 1 (`inN E V a = {j a}`).
-/

set_option autoImplicit false

namespace LeanCH.BR.Closure.SeriesBridgeAndLiveAfterTwo

open Finset BRq2 BRq3 BR45 WeightedSD LabelledLeakageCapacity
open TwoHeadRepairLanes SoleExitWeightGap OneParentReroot

private theorem sat_reverse {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    (hsat : BRsub.Sat q E V) : BRsub.Sat q (fun x y => E y x) V := by
  intro v hv z hz hnot
  obtain ⟨_, k, hk, hw⟩ := mem_ball.mp (hsat z hz v hv hnot)
  exact mem_ball.mpr ⟨hz, k, hk, hw.reverse_of_mem hz⟩

private theorem outN_nonempty_of_strict_row {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} {v : ℕ}
    (wp : ∀ u ∈ V, 0 < w u) (wm : mass V w = 1) (high : 1 < c)
    (hrow : WeightedSD.row q E V w v = c) (vv : v ∈ V) :
    (outN E V v).Nonempty := by
  by_contra! empty
  rw [WeightedSD.row, outW_eq_mass, empty] at hrow
  have hle : w v ≤ mass V w := single_le_sum (fun u hu => (wp u hu).le) vv
  simp only [mass, sum_empty, mul_zero, add_zero] at hrow
  linarith

/-! ### Section 1: Series-Bridge Equivalences -/

/-- Under `SmallerSmallRow` and a strict column dual `p`, an out-degree-1 vertex `r` (`outN r = {y}`)
forces its unique head `y` to have in-degree 1 (`inN y = {r}`). -/
theorem out_singleton_forces_in_singleton {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {p : ℕ → ℚ} {r y : ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (pp : ∀ v ∈ V, 0 ≤ p v) (cols : ∀ v ∈ V, mass V p < WeightedSD.col q E V p v)
    (rv : r ∈ V) (_yv : y ∈ V) (one : outN E V r = {y}) :
    inN E V y = {r} := by
  have ry : E r y = true := (mem_outN.mp (one ▸ mem_singleton_self y)).2
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_inN.mpr ⟨rv, ry⟩))
  intro u hu
  obtain ⟨uv, uy⟩ := mem_inN.mp hu
  apply mem_singleton.mpr
  by_contra ne
  apply strict_no_outgoing_domination small free p pp cols rv uv (Ne.symm ne)
  intro v hv hrv
  have vy : v = y := mem_singleton.mp (one ▸ mem_outN.mpr ⟨mem_of_mem_erase hv, hrv⟩)
  exact vy ▸ uy

/-- Exact dual: under `SmallerSmallRow` and a strict row witness `w`, an in-degree-1 vertex `y`
(`inN y = {r}`) forces its unique parent `r` to have out-degree 1 (`outN r = {y}`). -/
theorem in_singleton_forces_out_singleton {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {r y : ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (wp : ∀ v ∈ V, 0 ≤ w v) (rows : ∀ v ∈ V, mass V w < WeightedSD.row q E V w v)
    (_rv : r ∈ V) (yv : y ∈ V) (one : inN E V y = {r}) :
    outN E V r = {y} := by
  have ry : E r y = true := (mem_inN.mp (one ▸ mem_singleton_self r)).2
  apply Subset.antisymm _ (singleton_subset_iff.mpr (mem_outN.mpr ⟨yv, ry⟩))
  intro z hz
  obtain ⟨zv, rz⟩ := mem_outN.mp hz
  apply mem_singleton.mpr
  by_contra ne
  apply strict_no_incoming_domination (small.induced free) w wp rows yv zv (Ne.symm ne)
  intro v hv hvy
  have vr : v = r := mem_singleton.mp (one ▸ mem_inN.mpr ⟨mem_of_mem_erase hv, hvy⟩)
  exact vr ▸ rz

/-! ### Section 2: Cap-Free Replacement of `TwoHeadRepairLanes.live_after_two` and `at_row` -/

/-- **Zero-`cap` replacement of `TwoHeadRepairLanes.live_after_two` inside `at_row`:**
for any inner row `r ∈ region q E V a` and any two distinct exits `x, y ∈ outN E (V \ region q E V a) i`
from `i ∈ region q E V a`, deleting `{a, y}` leaves `r` with at least one out-neighbor —
requiring **no** `∀ v, q^2 * w v ≤ 1` bound whatsoever. -/
theorem live_after_two_no_cap {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w p : ℕ → ℚ} {c : ℚ} {a i x y r : ℕ}
    (hq : 3 ≤ q) (free : QFree E V q) (sat : BRsub.Sat q E V) (small : SmallerSmallRow q V.card)
    (wp : ∀ v ∈ V, 0 < w v) (pp : ∀ v ∈ V, 0 < p v) (wm : mass V w = 1) (pm : mass V p = 1)
    (high : 1 < c) (rows : ∀ v ∈ V, WeightedSD.row q E V w v = c)
    (cols : ∀ v ∈ V, WeightedSD.col q E V p v = c)
    (av : a ∈ V) (ir : i ∈ region q E V a)
    (xhit : x ∈ outN E (V \ region q E V a) i) (yhit : y ∈ outN E (V \ region q E V a) i)
    (xy : x ≠ y) (rr : r ∈ region q E V a) :
    (outN E (V \ {a, y}) r).Nonempty := by
  classical
  by_contra! dead
  have rv : r ∈ V := BRsub.ballSet_subset rr
  have iv : i ∈ V := BRsub.ballSet_subset ir
  have ra : E r a ≠ true := ((saturated_region (by omega : 2 ≤ q) free sat av rv).mp rr).2
  have sub : outN E V r ⊆ {y} := by
    intro k hk
    obtain ⟨kv, rk⟩ := mem_outN.mp hk
    apply mem_singleton.mpr
    by_contra ky
    have ka : k ≠ a := fun eq => ra (eq ▸ rk)
    have hit : k ∈ outN E (V \ {a, y}) r :=
      mem_outN.mpr ⟨mem_sdiff.mpr ⟨kv, by simp [ka, ky]⟩, rk⟩
    simp [dead] at hit
  obtain ⟨k₀, hk₀⟩ := outN_nonempty_of_strict_row wp wm high (rows r rv) rv
  have ky₀ : k₀ = y := mem_singleton.mp (sub hk₀)
  have rone : outN E V r = {y} := Subset.antisymm sub (singleton_subset_iff.mpr (ky₀ ▸ hk₀))
  have hiy : E i y = true := (mem_outN.mp yhit).2
  have ri : r = i := by
    by_contra ne
    apply strict_no_outgoing_domination small free p (fun v hv => (pp v hv).le)
      (fun v hv => by rw [pm, cols v hv]; exact high) rv iv ne
    intro v hv hrv
    have vy : v = y := mem_singleton.mp (rone ▸ mem_outN.mpr ⟨mem_of_mem_erase hv, hrv⟩)
    exact vy ▸ hiy
  subst ri
  have hxin : x ∈ outN E V r :=
    mem_outN.mpr ⟨(mem_sdiff.mp (outN_subset xhit)).1, (mem_outN.mp xhit).2⟩
  exact xy (mem_singleton.mp (rone ▸ hxin))

/-- **Cap-free `TwoHeadRepairLanes.at_row`:** constructs `OpposedFrom q E V w a i` from any
two-exit inner row `(a, i)` using `live_after_two_no_cap` (no `q^2 * w ≤ 1` cap needed). -/
theorem at_row_no_cap {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w p : ℕ → ℚ} {c : ℚ} {a i : ℕ}
    (hq : 3 ≤ q) (free : QFree E V q) (sat : BRsub.Sat q E V) (small : SmallerSmallRow q V.card)
    (wp : ∀ v ∈ V, 0 < w v) (pp : ∀ v ∈ V, 0 < p v) (wm : mass V w = 1) (pm : mass V p = 1)
    (high : 1 < c) (rows : ∀ v ∈ V, WeightedSD.row q E V w v = c)
    (cols : ∀ v ∈ V, WeightedSD.col q E V p v = c)
    (av : a ∈ V) (ir : i ∈ region q E V a)
    (size : 2 ≤ (outN E (V \ region q E V a) i).card) :
    OpposedFrom q E V w a i := by
  classical
  let H := outN E V a
  let R := region q E V a
  let O := outN E (V \ R) i
  change 2 ≤ O.card at size
  have rs : R ⊆ V := BRsub.ballSet_subset
  have hl : H.Nonempty := by obtain ⟨h, hh, _⟩ := BRsub.mem_ballSet.mp ir; exact ⟨h, hh⟩
  have head (x : ℕ) (xx : x ∈ O) :
      x ∈ V ∧ x ∉ R ∧ x ≠ a ∧ E x a = true ∧ E i x = true := by
    obtain ⟨xd, edge⟩ := mem_outN.mp xx
    obtain ⟨xv, xr⟩ := mem_sdiff.mp xd
    have roots : a ∈ V.filter (fun v => i ∈ region q E V v ∧ x ∉ region q E V v) :=
      mem_filter.mpr ⟨av, ir, xr⟩
    rw [crossing (by omega : 2 ≤ q) free sat (rs ir) xv edge] at roots
    have xa := (mem_outN.mp (mem_sdiff.mp roots).1).2
    exact ⟨xv, xr, fun eq => loopfree free (by omega) av (eq ▸ xa), xa, edge⟩
  have notH : i ∉ H := by
    intro ih
    obtain ⟨x, xx⟩ := card_pos.mp (show 0 < O.card by omega)
    obtain ⟨xv, xr, _, _, edge⟩ := head x xx
    exact xr (BRsub.mem_ballSet.mpr ⟨i, ih, ball_mono_radius (by omega : 1 ≤ q - 2) (ball_of_adj xv edge)⟩)
  obtain ⟨z, zp, heavy, low, seeds⟩ := open_seeds hq (H := H) outN_subset ir notH free w wp
  have ar : a ∉ R := fun e => (saturated_region (by omega) free sat av av |>.mp e).1 rfl
  have make (x : ℕ) (xx : x ∈ O) (y : ℕ) (yy : y ∈ O) (ne : x ≠ y) : Lane q E V H R a x y z := by
    obtain ⟨xv, xr, xa, _, _⟩ := head x xx
    obtain ⟨yv, yr, ya, _, _⟩ := head y yy
    have cut : ({a, y} : Finset ℕ) ⊆ V \ R := insert_subset (mem_sdiff.mpr ⟨av, ar⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨yv, yr⟩))
    have hs : H ⊆ V \ {a, y} := by
      intro h hh
      have rh : h ∈ R := BRsub.subset_ballSet (Y := H) outN_subset hh
      exact mem_sdiff.mpr ⟨rs rh, fun hk => (mem_sdiff.mp (cut hk)).2 rh⟩
    exact lane hq free small ya.symm cut (by simp [xv, xa, ne]) xr hs hl rfl
      (fun r rr => live_after_two_no_cap hq free sat small wp pp wm pm high rows cols av ir xx yy ne rr)
      z zp heavy
  refine ⟨z, low, fun x xx => seeds x (mem_outN.mpr ⟨(head x xx).1, (head x xx).2.2.2.2⟩), ?_⟩
  intro x xx y yy ne
  refine ⟨make x xx y yy ne, make y yy x xx ne.symm, ?_⟩
  rintro t ⟨left, right⟩
  exact no_join (x := x) (mem_singleton_self _) (by simp)
    (singleton_subset_iff.mpr (by simp [(head y yy).1, (head y yy).2.2.1, ne.symm])) left right

/-! ### Section 3: Sharp Individual-Vertex Weight Floors on Any Series Bridge -/

private theorem series_bridge_primal_floor {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w p : ℕ → ℚ} {c : ℚ} {r y : ℕ}
    (hq : 3 ≤ q) (free : QFree E V q) (sat : BRsub.Sat q E V) (small : SmallerSmallRow q V.card)
    (wp : ∀ v ∈ V, 0 < w v) (wm : mass V w = 1) (high : 1 < c)
    (rows : ∀ v ∈ V, WeightedSD.row q E V w v = c) (cols : ∀ v ∈ V, WeightedSD.col q E V p v = c)
    (rv : r ∈ V) (yv : y ∈ V) (oneOut : outN E V r = {y}) (oneIn : inN E V y = {r}) :
    ((q : ℚ) + 1) * c - q ≤ ((q : ℚ) ^ 2 - q + 1) * w r ∧ 1 < (q : ℚ) ^ 2 * w r := by
  have ry : E r y = true := (mem_outN.mp (oneOut ▸ mem_singleton_self y)).2
  have ylive : (outN E V y).Nonempty := outN_nonempty_of_strict_row wp wm high (rows y yv) yv
  obtain ⟨i, ir, _, all⟩ := PortParentInvariant.common_leaking_row hq free yv ⟨r, rv, ry⟩ ylive
    small w wp (wm ▸ high) rows
  obtain ⟨_, bill⟩ := all r rv ry
  rw [(PortParentInvariant.same_ball (d := q - 2) free yv rv ry (by omega)).2] at bill
  change c - mass (region q E V y) w ≤ q * mass (outN E (V \ region q E V y) i) w at bill
  have ilive : (outN E (V \ region q E V y) i).Nonempty := by
    by_contra! empty
    rw [empty] at bill
    have le : mass (region q E V y) w ≤ 1 :=
      wm ▸ mass_mono (BRsub.ballSet_subset : region q E V y ⊆ V) (fun v hv => (wp v hv).le)
    simp only [mass, sum_empty, mul_zero] at bill
    change c - mass (region q E V y) w ≤ 0 at bill
    linarith
  have hacc := (singleton_accounts (by omega : 2 ≤ q) free sat yv oneIn ir ilive bill p (cols y yv)).2.2.1
  rw [wm] at hacc
  have hrowr : w r + (q : ℚ) * w y = c := by
    simpa [WeightedSD.row, outW_eq_mass, oneOut, mass] using rows r rv
  have hq0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  have hq3 : (3 : ℚ) ≤ q := by exact_mod_cast hq
  have hmul := mul_le_mul_of_nonneg_left hacc hq0
  have hfloor : ((q : ℚ) + 1) * c - q ≤ ((q : ℚ) ^ 2 - q + 1) * w r := by
    nlinarith only [hmul, hrowr]
  have hwr_pos : 0 < w r := wp r rv
  have hgt : 1 < (q : ℚ) ^ 2 * w r := by
    have h1 : 1 < ((q : ℚ) + 1) * c - q := by nlinarith only [high, hq3]
    have h2 : ((q : ℚ) ^ 2 - q + 1) * w r < (q : ℚ) ^ 2 * w r := by nlinarith only [hq3, hwr_pos]
    linarith
  exact ⟨hfloor, hgt⟩

/-- **Sharp Series-Bridge Weight Floors (ALL `q ≥ 3`):**
any out-degree-1 vertex `r` (`outN r = {y}`) on a saturated strict dual source forces
`inN y = {r}`, `w r ≥ ((q + 1) * c - q) / (q^2 - q + 1) > 1 / q^2`, and
`p y ≥ ((q + 1) * c - q) / (q^2 - q + 1) > 1 / q^2`. -/
theorem series_bridge_weight_floors {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w p : ℕ → ℚ} {c : ℚ} {r y : ℕ}
    (hq : 3 ≤ q) (free : QFree E V q) (sat : BRsub.Sat q E V) (small : SmallerSmallRow q V.card)
    (wp : ∀ v ∈ V, 0 < w v) (pp : ∀ v ∈ V, 0 < p v) (wm : mass V w = 1) (pm : mass V p = 1)
    (high : 1 < c) (rows : ∀ v ∈ V, WeightedSD.row q E V w v = c)
    (cols : ∀ v ∈ V, WeightedSD.col q E V p v = c)
    (rv : r ∈ V) (yv : y ∈ V) (oneOut : outN E V r = {y}) :
    inN E V y = {r} ∧
      ((q : ℚ) + 1) * c - q ≤ ((q : ℚ) ^ 2 - q + 1) * w r ∧
      ((q : ℚ) + 1) * c - q ≤ ((q : ℚ) ^ 2 - q + 1) * p y ∧
      1 < (q : ℚ) ^ 2 * w r ∧ 1 < (q : ℚ) ^ 2 * p y := by
  have oneIn : inN E V y = {r} :=
    out_singleton_forces_in_singleton free small (fun v hv => (pp v hv).le)
      (fun v hv => by rw [pm, cols v hv]; exact high) rv yv oneOut
  have hprimal := series_bridge_primal_floor hq free sat small wp wm high rows cols rv yv oneOut oneIn
  have hdual := series_bridge_primal_floor (E := fun u v => E v u) (w := p) (p := w)
    hq free.reverse (sat_reverse sat) small pp pm high cols rows yv rv oneIn oneOut
  exact ⟨oneIn, hprimal.1, hdual.1, hprimal.2, hdual.2⟩

/-! ### Section 4: All-`q` Directed-Cycle Bound Under Universal `PaidSole` -/

private theorem walk_iter_rev {E : CH.Digraph} {V : Finset ℕ} (j : ℕ → ℕ)
    (hjV : ∀ a ∈ V, j a ∈ V) (hjE : ∀ a ∈ V, E (j a) a = true) {u₀ : ℕ} (hu₀ : u₀ ∈ V) :
    ∀ k : ℕ, Walk (fun x y => E y x) V u₀ (j^[k] u₀) k
  | 0 => .refl u₀
  | k + 1 => by
    have hmem : ∀ t : ℕ, j^[t] u₀ ∈ V := by
      intro t
      induction t with
      | zero => exact hu₀
      | succ m ih => rw [Function.iterate_succ_apply']; exact hjV _ ih
    have ih := walk_iter_rev j hjV hjE hu₀ k
    have hstep : E (j (j^[k] u₀)) (j^[k] u₀) = true := hjE _ (hmem k)
    rw [Function.iterate_succ_apply']
    exact ih.snoc (hjV _ (hmem k)) hstep

/-- **All-`q` `PaidSole` Directed-Cycle Inequality (`q ≥ 2`):**
if every vertex `a ∈ V` admits a `PaidSole` parent `j a`, then the reverse functional graph
`a ↦ j a` contains a directed cycle `C ⊆ V` of length `L = C.card ≥ q + 1` satisfying
`L * (c - 1) + ∑ a ∈ C, mass ((inN E V a).erase (j a)) w ≤ ((q : ℚ) - 2) * mass C w`. -/
theorem paid_sole_cycle_bound {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ}
    (hq : 2 ≤ q) (free : QFree E V q) (sat : BRsub.Sat q E V) (hv : V.Nonempty)
    (wm : mass V w = 1)
    (all : ∀ a ∈ V, ∃ j, PaidSole q E V w c a j) :
    ∃ (j : ℕ → ℕ) (C : Finset ℕ),
      C ⊆ V ∧ q + 1 ≤ C.card ∧
      (∀ a ∈ C, j a ∈ C ∧ E (j a) a = true) ∧
      Set.InjOn j (↑C : Set ℕ) ∧
      (C.card : ℚ) * (c - 1) + ∑ a ∈ C, mass ((inN E V a).erase (j a)) w ≤
        ((q : ℚ) - 2) * mass C w := by
  classical
  let j : ℕ → ℕ := fun a => if ha : a ∈ V then (all a ha).choose else a
  have hpaid (a : ℕ) (ha : a ∈ V) : PaidSole q E V w c a (j a) := by
    simpa only [j, dite_eq_left ha] using (all a ha).choose_spec
  have hpb (a : ℕ) (ha : a ∈ V) := parent_bill hq free sat ha (hpaid a ha)
  have hjV (a : ℕ) (ha : a ∈ V) : j a ∈ V := (mem_inN.mp (hpb a ha).1).1
  have hjE (a : ℕ) (ha : a ∈ V) : E (j a) a = true := (mem_inN.mp (hpb a ha).1).2
  obtain ⟨v₀, hv₀⟩ := hv
  have hfV : ∀ t : ℕ, j^[t] v₀ ∈ V := by
    intro t
    induction t with
    | zero => exact hv₀
    | succ m ih => rw [Function.iterate_succ_apply']; exact hjV _ ih
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ m : ℕ, j^[m + d] v₀ = j^[m] v₀ := by
    have hlt : V.card < (range (V.card + 1)).card := by rw [card_range]; omega
    obtain ⟨a, _, b, _, hab, hval⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to (f := fun k => j^[k] v₀) hlt (fun k _ => hfV k)
    rcases lt_or_gt_of_ne hab with hlt' | hgt'
    · exact ⟨b - a, by omega, a, by rw [Nat.add_sub_of_le hlt'.le]; exact hval.symm⟩
    · exact ⟨a - b, by omega, b, by rw [Nat.add_sub_of_le hgt'.le]; exact hval⟩
  let L := Nat.find hex
  have hLspec := Nat.find_spec hex
  have hLpos : 0 < L := hLspec.1
  obtain ⟨m₀, hm₀⟩ := hLspec.2
  let u₀ := j^[m₀] v₀
  have hu₀ : u₀ ∈ V := hfV m₀
  have hgL : j^[L] u₀ = u₀ := by
    dsimp only [u₀]
    rw [← Function.iterate_add_apply, Nat.add_comm]
    exact hm₀
  have hginj : Set.InjOn (fun t => j^[t] u₀) (↑(range L) : Set ℕ) := by
    intro s hs t ht heq
    have hs' : s < L := mem_range.mp hs
    have ht' : t < L := mem_range.mp ht
    by_contra hne
    rcases lt_or_gt_of_ne hne with hst | hts
    · apply Nat.find_min hex (show t - s < L by omega)
      refine ⟨by omega, m₀ + s, ?_⟩
      dsimp only [u₀] at heq
      rw [show m₀ + s + (t - s) = t + m₀ by omega, Function.iterate_add_apply,
        show m₀ + s = s + m₀ by omega, Function.iterate_add_apply]
      exact heq.symm
    · apply Nat.find_min hex (show s - t < L by omega)
      refine ⟨by omega, m₀ + t, ?_⟩
      dsimp only [u₀] at heq
      rw [show m₀ + t + (s - t) = s + m₀ by omega, Function.iterate_add_apply,
        show m₀ + t = t + m₀ by omega, Function.iterate_add_apply]
      exact heq
  let C : Finset ℕ := (range L).image (fun t => j^[t] u₀)
  have hCcard : C.card = L := by rw [card_image_of_injOn hginj, card_range]
  have hCsub : C ⊆ V := by
    intro a ha
    obtain ⟨t, _, rfl⟩ := mem_image.mp ha
    dsimp only [u₀]
    rw [← Function.iterate_add_apply]
    exact hfV (t + m₀)
  have hLge : q + 1 ≤ L := by
    by_contra! hle
    have hwalk := walk_iter_rev j hjV hjE hu₀ L
    rw [hgL] at hwalk
    exact free.reverse u₀ L hLpos (by omega) hwalk
  have hCclosed (a : ℕ) (ha : a ∈ C) : j a ∈ C ∧ E (j a) a = true := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    have ht' : t < L := mem_range.mp ht
    refine ⟨?_, hjE _ (hCsub ha)⟩
    rw [← Function.iterate_succ_apply' j t u₀]
    by_cases hlt : t + 1 < L
    · exact mem_image.mpr ⟨t + 1, mem_range.mpr hlt, rfl⟩
    · have heqL : t.succ = L := by omega
      rw [heqL, hgL]
      exact mem_image.mpr ⟨0, mem_range.mpr hLpos, rfl⟩
  have hCinj : Set.InjOn j (↑C : Set ℕ) := by
    intro a ha b hb heq
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ha
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
    have hs' : s < L := mem_range.mp hs
    have ht' : t < L := mem_range.mp ht
    have hstep : j^[s + 1] u₀ = j^[t + 1] u₀ := by
      simpa only [Function.iterate_succ_apply'] using heq
    by_cases hsl : s + 1 < L <;> by_cases htl : t + 1 < L
    · have hst := hginj (mem_range.mpr hsl) (mem_range.mpr htl) hstep
      have : s = t := by omega
      subst this; rfl
    · have hte : t + 1 = L := by omega
      rw [hte, hgL] at hstep
      have hs0 := hginj (mem_range.mpr hsl) (mem_range.mpr hLpos) hstep
      omega
    · have hse : s + 1 = L := by omega
      rw [hse, hgL] at hstep
      have ht0 := hginj (mem_range.mpr hLpos) (mem_range.mpr htl) hstep
      omega
    · have : s = t := by omega
      subst this; rfl
  have hCimg : C.image j = C := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      exact (hCclosed a ha).1
    · rw [card_image_of_injOn hCinj]
  have hsum_shift : (∑ a ∈ C, w (j a)) = mass C w := by
    have h1 : (∑ b ∈ C.image j, w b) = ∑ a ∈ C, w (j a) :=
      sum_image (fun x hx y hy hxy => hCinj hx hy hxy)
    rw [← h1, hCimg]
    rfl
  have hsum_bill :
      (∑ a ∈ C, (c - 1 + w a + mass ((inN E V a).erase (j a)) w)) ≤
        ∑ a ∈ C, ((q : ℚ) - 1) * w (j a) := by
    apply sum_le_sum
    intro a ha
    have hbill := (hpb a (hCsub ha)).2
    rwa [wm] at hbill
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hsum_bill
  rw [hsum_shift] at hsum_bill
  change (C.card : ℚ) * (c - 1) + mass C w + ∑ a ∈ C, mass ((inN E V a).erase (j a)) w ≤
    ((q : ℚ) - 1) * mass C w at hsum_bill
  refine ⟨j, C, hCsub, hCcard ▸ hLge, hCclosed, hCinj, ?_⟩
  linarith

/-- On any universal-`PaidSole` directed cycle `C` of a strict dual source (`1 < c`), not every
vertex on `C` can have in-degree 1: at least one vertex `a ∈ C` satisfies `2 ≤ (inN E V a).card`. -/
theorem paid_sole_cycle_not_all_singleton {q : ℕ} {E : CH.Digraph} {V : Finset ℕ}
    {w : ℕ → ℚ} {c : ℚ} {j : ℕ → ℕ} {C : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (wp : ∀ v ∈ V, 0 < w v) (wm : mass V w = 1) (high : 1 < c)
    (rows : ∀ v ∈ V, WeightedSD.row q E V w v = c)
    (hCsub : C ⊆ V) (hCge : q + 1 ≤ C.card)
    (hCclosed : ∀ a ∈ C, j a ∈ C ∧ E (j a) a = true)
    (hCinj : Set.InjOn j (↑C : Set ℕ)) :
    ∃ a ∈ C, 2 ≤ (inN E V a).card := by
  classical
  by_contra! hsmall
  have hsingle : ∀ a ∈ C, inN E V a = {j a} := by
    intro a ha
    have hmem : j a ∈ inN E V a := mem_inN.mpr ⟨hCsub (hCclosed a ha).1, (hCclosed a ha).2⟩
    have hle : (inN E V a).card ≤ 1 := by have := hsmall a ha; omega
    have hpos : 0 < (inN E V a).card := card_pos.mpr ⟨j a, hmem⟩
    obtain ⟨u, hu⟩ := card_eq_one.mp (by omega : (inN E V a).card = 1)
    have hja : j a = u := mem_singleton.mp (hu ▸ hmem)
    exact hja ▸ hu
  have hCimg : C.image j = C := by
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
      exact (hCclosed a ha).1
    · rw [card_image_of_injOn hCinj]
  have hrow_each (a : ℕ) (ha : a ∈ C) : w (j a) + (q : ℚ) * w a = c := by
    have hout : outN E V (j a) = {a} :=
      in_singleton_forces_out_singleton free small (fun v hv => (wp v hv).le)
        (fun v hv => by rw [wm, rows v hv]; exact high) (hCsub (hCclosed a ha).1) (hCsub ha) (hsingle a ha)
    simpa [WeightedSD.row, outW_eq_mass, hout, mass] using rows (j a) (hCsub (hCclosed a ha).1)
  have hsum : (∑ a ∈ C, (w (j a) + (q : ℚ) * w a)) = ∑ _a ∈ C, c :=
    sum_congr rfl hrow_each
  have hsum_shift : (∑ a ∈ C, w (j a)) = mass C w := by
    have h1 : (∑ b ∈ C.image j, w b) = ∑ a ∈ C, w (j a) :=
      sum_image (fun x hx y hy hxy => hCinj hx hy hxy)
    rw [← h1, hCimg]
    rfl
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  rw [hsum_shift] at hsum
  change mass C w + (q : ℚ) * mass C w = (C.card : ℚ) * c at hsum
  have hmass_le : mass C w ≤ 1 := wm ▸ mass_mono hCsub (fun v hv => (wp v hv).le)
  have hmass_nonneg : 0 ≤ mass C w := mass_nonneg (fun v hv => (wp v (hCsub hv)).le)
  have hCge_q : ((q : ℚ) + 1) ≤ (C.card : ℚ) := by exact_mod_cast hCge
  have hCpos : (0 : ℚ) < (C.card : ℚ) := by
    have : 0 < C.card := by omega
    exact_mod_cast this
  nlinarith

#print axioms out_singleton_forces_in_singleton
#print axioms in_singleton_forces_out_singleton
#print axioms live_after_two_no_cap
#print axioms at_row_no_cap
#print axioms series_bridge_weight_floors
#print axioms paid_sole_cycle_bound
#print axioms paid_sole_cycle_not_all_singleton

end LeanCH.BR.Closure.SeriesBridgeAndLiveAfterTwo

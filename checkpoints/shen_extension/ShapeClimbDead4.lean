import checkpoints.shen_extension.ShapeClimbDead3
import checkpoints.shen_extension.DipCost
import checkpoints.shen_extension.DelayedDip

/-!
# Dead profiles from flat runs and dips, and the climb with them

`Dead4 q r degrees fs ws last` is `Dead3` or one of three layer patterns read off the slots
`slot ws last i = |L (i + 1)|` of a ball around a root of out-degree exactly `r`:

* `FlatRun`: `h ≥ 1` slots equal to `r`, then a slot `< r`, with `r < q` and `h + 1 ≤ q`
  (`FlatPersist.flat_persist`; the old `Equal` pattern also needs `r / 2 + h ≤ q`).
* `UnitDip`: `g ≥ 1` slots equal to `r`, a slot `r + 1`, then a slot `≤ r - 1`, with `r + 2 ≤ q`,
  `g + 2 ≤ q` (`DipCost.unit_dip_false`).
* `WideDip`: `g ≥ 1` slots equal to `r`, a slot `w`, then a slot `≤ r - c`, with `r + w < q c + 1`
  for a degree `c ∈ 1 :: 2 :: degrees` (`DipCost.wide_dip_order` with `DipCost.order_one`,
  `DipCost.order_two`, `DipCost.order_of_noHost`), `r + 2 ≤ q`, `g + 2 ≤ q`.
* `Delayed`: `g ≥ 1` slots equal to `r`, a slot `r + 1`, `b ≥ 1` slots equal to `r`, then a slot
  `≤ r - 1`, with `r + b + 2 ≤ q`, `g + b + 3 ≤ q` (`DelayedDip.delayed_dip_false`).

`dead4_false` is the soundness of the checker; `advance4`, `climb4`, `layers4`, `layers4_sound`
repeat the climb of `ShapeClimbDead3` with `Dead4`. Everything is generic in `q` and `r`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ShapeClimbDead4
open Finset BRq2 BRq3 BypassRepair MixedRadiusCompletion RecursivePrefixBudget
open ShapeClimbRoot ShapeClimbDead ShapeClimb ShapeClimbDead2 ShapeClimbDead3 ReachCapacity
open DotTwoPassShellTransport (layer shell layer_subset)

/-- `h ≥ 1` slots of width `r`, then a narrower slot (`FlatPersist.flat_persist`). -/
def FlatRun (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ h ∈ range (ws.length + 1), 0 < h ∧ (∀ i ∈ range h, slot ws last i = r) ∧
    slot ws last h < r ∧ 0 < r ∧ r < q ∧ h + 1 ≤ q

/-- `g ≥ 1` slots of width `r`, a slot `r + 1`, a slot `≤ r - 1` (`DipCost.unit_dip_false`). -/
def UnitDip (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ g ∈ range ws.length, 1 ≤ g ∧ (∀ i ∈ range g, slot ws last i = r) ∧
    slot ws last g = r + 1 ∧ slot ws last (g + 1) + 1 ≤ r ∧ 0 < r ∧ r + 2 ≤ q ∧ g + 2 ≤ q

/-- `g ≥ 1` slots of width `r`, a slot `w`, a slot `≤ r - c` with `r + w ≤ q c`
(`DipCost.wide_dip_order`). -/
def WideDip (q r : ℕ) (degrees ws : List ℕ) (last : ℕ) : Prop :=
  ∃ g ∈ range ws.length, 1 ≤ g ∧ (∀ i ∈ range g, slot ws last i = r) ∧
    (∃ c ∈ 1 :: 2 :: degrees, slot ws last (g + 1) + c ≤ r ∧ r + slot ws last g < q * c + 1) ∧
    0 < r ∧ r + 2 ≤ q ∧ g + 2 ≤ q

/-- `g ≥ 1` slots of width `r`, a slot `r + 1`, `b ≥ 1` slots of width `r`, a slot `≤ r - 1`
(`DelayedDip.delayed_dip_false`). -/
def Delayed (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ g ∈ range ws.length, ∃ b ∈ range ws.length, 1 ≤ g ∧ 1 ≤ b ∧ g + b < ws.length ∧
    (∀ i ∈ range g, slot ws last i = r) ∧ slot ws last g = r + 1 ∧
    (∀ t ∈ range b, slot ws last (g + 1 + t) = r) ∧ slot ws last (g + b + 1) + 1 ≤ r ∧
    0 < r ∧ r + b + 2 ≤ q ∧ g + b + 3 ≤ q

def New4P (q r : ℕ) (degrees ws : List ℕ) (last : ℕ) : Prop :=
  FlatRun q r ws last ∨ UnitDip q r ws last ∨ WideDip q r degrees ws last ∨ Delayed q r ws last

section
variable (q r : ℕ) (degrees ws : List ℕ) (last : ℕ)
instance : Decidable (FlatRun q r ws last) := by unfold FlatRun; infer_instance
instance : Decidable (UnitDip q r ws last) := by unfold UnitDip; infer_instance
instance : Decidable (WideDip q r degrees ws last) := by unfold WideDip; infer_instance
instance : Decidable (Delayed q r ws last) := by unfold Delayed; infer_instance
instance : Decidable (New4P q r degrees ws last) := by unfold New4P; infer_instance
end

def New4 (q r : ℕ) (degrees ws : List ℕ) (last : ℕ) : Bool := decide (New4P q r degrees ws last)

def Dead4 (q r : ℕ) (degrees fs ws : List ℕ) (last : ℕ) : Bool :=
  Dead3 q r degrees fs ws last || New4 q r degrees ws last

section sound
variable {D : CH.Digraph} {V : Finset ℕ} {q r u : ℕ} {ws : List ℕ} {last : ℕ}

/-- Heads of the shifted layers `L i = layer (i + 1)`. -/
theorem step_of (free : QFree D V q) (hu : u ∈ V) {n : ℕ} (time : n + 2 ≤ q) :
    ∀ i, i ≤ n → ∀ v ∈ layer D V (i + 1) u, ∀ x ∈ outN D V v,
      ∃ j, j ≤ i + 1 ∧ x ∈ layer D V (j + 1) u := by
  intro i hi v hv x hx
  obtain ⟨j, h1, h2, hj⟩ := head_mem free hu (i := i + 1) (by omega) (by omega) hv hx
  exact ⟨j - 1, by omega, by rwa [Nat.sub_add_cancel h1]⟩

theorem flat_run_dead (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) (p : FlatRun q r ws last) : False := by
  obtain ⟨h, hh, pos, run, short, hr, hq, time⟩ := p
  rw [mem_range] at hh
  have cap := FlatPersist.flat_persist (D := D) (V := V) (q := q) (r := r) (h := h)
    (fun i => layer D V (i + 1) u) free hr hq time pos (fun _ => layer_subset)
    (fun i hi => by rw [slot_eq (last := last) exact (by omega)]; exact run i (mem_range.mpr hi))
    (fun i _ => layer_disjoint (by omega))
    (fun i _ v hv => deg v (layer_subset hv))
    (fun i hi => step_of free hu (n := h - 1) (by omega) i (by omega))
  have := slot_le exact bound (i := h) (by omega)
  omega

theorem unit_dip_dead (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) (p : UnitDip q r ws last) : False := by
  obtain ⟨g, hg, g1, run, wide, dip, hr, hq, time⟩ := p
  rw [mem_range] at hg
  have cg := slot_eq (last := last) exact hg
  have cd := slot_le exact bound (i := g + 1) (by omega)
  exact DipCost.unit_dip_false (D := D) (V := V) (q := q) (r := r) (g := g)
    (fun i => layer D V (i + 1) u) free hr hq time g1 (fun _ => layer_subset)
    (fun i hi => by rw [slot_eq (last := last) exact (by omega)]; exact run i (mem_range.mpr hi))
    (by rw [cg, wide]) (by omega)
    (fun i _ v hv => deg v (layer_subset hv)) (step_of free hu time)
    (fun _ x hx => by
      obtain ⟨p, pm, px⟩ := parent_mem hu (i := g) g1 hx
      exact ⟨p, by rwa [Nat.sub_add_cancel g1], px⟩)

theorem order_of_mem {q : ℕ} {degrees : List ℕ} (lower : ∀ t ∈ degrees, NoHost q t)
    (hq : 1 ≤ q) {c : ℕ} (hc : c ∈ 1 :: 2 :: degrees) : Order q c (q * c + 1) := by
  rcases List.mem_cons.mp hc with rfl | hc
  · simpa using DipCost.order_one q
  rcases List.mem_cons.mp hc with rfl | hc
  · simpa [Nat.mul_comm] using DipCost.order_two hq
  · exact DipCost.order_of_noHost (lower c hc)

theorem wide_dip_dead (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    {degrees : List ℕ} (lower : ∀ t ∈ degrees, NoHost q t)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) (p : WideDip q r degrees ws last) :
    False := by
  obtain ⟨g, hg, g1, run, ⟨c, hc, dip, big⟩, hr, hq, time⟩ := p
  rw [mem_range] at hg
  have cg := slot_eq (last := last) exact hg
  have cd := slot_le exact bound (i := g + 1) (by omega)
  have key := DipCost.wide_dip_order (D := D) (V := V) (q := q) (r := r) (g := g) (c := c)
    (fun i => layer D V (i + 1) u) free hr hq time g1 (fun _ => layer_subset)
    (fun i hi => by rw [slot_eq (last := last) exact (by omega)]; exact run i (mem_range.mpr hi))
    (fun i _ v hv => deg v (layer_subset hv)) (step_of free hu time)
    (fun _ x hx => by
      obtain ⟨p, pm, px⟩ := parent_mem hu (i := g) g1 hx
      exact ⟨p, by rwa [Nat.sub_add_cancel g1], px⟩)
    (show (layer D V (g + 1 + 1) u).card + c ≤ r by omega)
    (order_of_mem lower (by omega) hc)
  change q * c + 1 ≤ r + (layer D V (g + 1) u).card at key
  omega

theorem delayed_dead (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) (p : Delayed q r ws last) : False := by
  obtain ⟨g, -, b, -, g1, b1, len, run, wide, flat, dip, hr, hq, time⟩ := p
  have cg := slot_eq (last := last) exact (i := g) (by omega)
  have cd := slot_le exact bound (i := g + b + 1) (by omega)
  exact DelayedDip.delayed_dip_false (D := D) (V := V) (q := q) (r := r) (g := g) (b := b)
    (fun i => layer D V (i + 1) u) free hr hq time g1 b1 (fun _ => layer_subset)
    (fun i hi => by rw [slot_eq (last := last) exact (by omega)]; exact run i (mem_range.mpr hi))
    (by rw [cg, wide])
    (fun t t1 tb => by
      rw [slot_eq (last := last) exact (by omega)]
      have := flat (t - 1) (mem_range.mpr (by omega))
      rwa [show g + 1 + (t - 1) = g + t by omega] at this)
    (by omega)
    (fun i _ v hv => deg v (layer_subset hv)) (step_of free hu (n := g + b) (by omega))
    (fun x hx => by
      obtain ⟨p, pm, px⟩ := parent_mem hu (i := g) g1 hx
      exact ⟨p, by rwa [Nat.sub_add_cancel g1], px⟩)

theorem new4_false (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    {degrees : List ℕ} (lower : ∀ t ∈ degrees, NoHost q t)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last) (p : New4P q r degrees ws last) :
    False := by
  rcases p with p | p | p | p
  · exact flat_run_dead free deg hu exact bound p
  · exact unit_dip_dead free deg hu exact bound p
  · exact wide_dip_dead free deg hu lower exact bound p
  · exact delayed_dead free deg hu exact bound p

/-- **Soundness of the checker with the flat-run and dip patterns.** -/
theorem dead4_false {degrees fs : List ℕ} (free : QFree D V q)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hu : u ∈ V) (root : (outN D V u).card = r) (lower : ∀ t ∈ degrees, NoHost q t)
    (floors : ∀ j, Floor q r j (fs.getD j 0))
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last)
    (dead : Dead4 q r degrees fs ws last = true) : False := by
  rcases Bool.or_eq_true_iff.mp dead with d | d
  · exact dead3_false free deg hu root lower floors exact bound d
  · exact new4_false free deg hu lower exact bound (of_decide_eq_true d)

end sound

/-! ### The climb with `Dead4` -/

def deadAll4 (q r : ℕ) (degrees fs : List ℕ) (k x c F : ℕ) : Bool :=
  (splits r k (x - 1 - c)).all
    (fun ws => !good fs k ws || Dead4 q r degrees fs (ws ++ [c]) (F - x))

def CanRaise4 (q r k : ℕ) (fs : List ℕ) (F : ℕ) (bank : List Comparison) : Prop :=
  ∀ x ∈ Icc (fs.getD (k + 1) 0) F, ∀ c ∈ range (x - fs.getD k 0 + 1),
    (bank.any (fun b => decide (Pass x c F r b.degree (q * b.degree + 1) (b.left + b.right))) ||
      deadAll4 q r (bank.map Comparison.degree) fs k x c F) = true

instance {q r k fs F bank} : Decidable (CanRaise4 q r k fs F bank) := by
  unfold CanRaise4
  infer_instance

theorem advance4 {q r k F : ℕ} {fs : List ℕ} {bank : List Comparison}
    (floors : ∀ i, Floor q r i (fs.getD i 0)) (time : k + 2 ≤ q)
    (narrow : F < fs.getD (k + 1) 0 + r)
    (sound : ∀ b ∈ bank, Valid q b ∧ b.degree ≤ r ∧ NoHost q b.degree)
    (check : CanRaise4 q r k fs F bank) : Floor q r (k + 2) (F + 1) := by
  intro D V free deg u hu
  obtain ⟨E, -, -, root, degE, freeE, balls⟩ := exact_root (deg u hu) free deg
  refine le_trans ?_ (card_le_card (balls (k + 2)))
  by_contra! small
  have prev := floors k E V freeE degE u hu
  have start := floors (k + 1) E V freeE degE u hu
  have inc : (ball E V u (k + 1)).card ≤ (ball E V u (k + 2)).card :=
    card_le_card (ball_mono_radius (by omega))
  have lay : (ball E V u (k + 1)).card = (layer E V (k + 1) u).card + (ball E V u k).card :=
    card_ball_succ k
  have sh : (ball E V u (k + 2)).card = (layer E V (k + 2) u).card + (ball E V u (k + 1)).card :=
    card_ball_succ (k + 1)
  have shl : shell E V (k + 1) u = layer E V (k + 2) u := by
    simp only [shell, layer, show k + 2 - 1 = k + 1 by omega]
  have hc := check (ball E V u (k + 1)).card (mem_Icc.mpr ⟨start, by omega⟩)
    (layer E V (k + 1) u).card (mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp hc with pass | dead
  · obtain ⟨b, hb, pass⟩ := List.any_eq_true.mp pass
    obtain ⟨⟨left, right⟩, fit, lower⟩ := sound b hb
    obtain ⟨G, Q, hG, _, hL, quad, cap⟩ := prefix_completion (by omega : q / 2 + (q - q / 2) ≤ q)
      (order_of_noHost lower) left right fit freeE degE hu time (by rw [shl]; omega)
    exact pass_false (F := F) (card_erase_add_one (self_mem_ball hu)) (by rw [shl]; omega)
      hG hL quad cap (of_decide_eq_true pass)
  · set ws := (List.range k).map (fun j => (layer E V (j + 1) u).card) with hws
    have len : ws.length = k := by simp [hws]
    have exact : ∀ i < ws.length, (layer E V (i + 1) u).card = ws.getD i 0 :=
      fun i hi => (widths_getD (by omega)).symm
    have size := ball_card_take hu exact (n := k) len.ge
    rw [List.take_of_length_le (by omega)] at size
    have mem : ws ∈ splits r k ((ball E V u (k + 1)).card - 1 - (layer E V (k + 1) u).card) := by
      refine mem_splits len (by omega) (fun pos => ?_)
      rw [widths_getD pos]
      exact layer_one_card freeE (by omega) hu root
    have ok : good fs k ws = true := by
      refine List.all_eq_true.mpr (fun j hj => decide_eq_true ?_)
      rw [List.mem_range] at hj
      rw [← ball_card_take hu exact (by omega)]
      exact floors j E V freeE degE u hu
    have d := List.all_eq_true.mp dead ws mem
    rw [ok, Bool.not_true, Bool.false_or] at d
    refine dead4_false freeE degE hu root (degrees := bank.map Comparison.degree) ?_ floors ?_ ?_ d
    · intro t ht
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
      exact (sound b hb).2.2
    · intro i hi
      rw [List.length_append, len, List.length_singleton] at hi
      rcases Nat.lt_or_ge i k with h | h
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact exact i (by omega)
      · obtain rfl : i = k := by omega
        rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.sub_self]
        rfl
    · rw [List.length_append, len, List.length_singleton]
      show (layer E V (k + 2) u).card ≤ _
      omega

def climb4 (q r k : ℕ) (fs : List ℕ) (bank : List Comparison) (value fuel : ℕ) : ℕ :=
  match fuel with
  | 0 => value
  | fuel + 1 => if CanRaise4 q r k fs value bank then climb4 q r k fs bank (value + 1) fuel else value

theorem climb4_sound {q r k fs bank} (floors : ∀ i, Floor q r i (fs.getD i 0))
    (time : k + 2 ≤ q) (sound : ∀ b ∈ bank, Valid q b ∧ b.degree ≤ r ∧ NoHost q b.degree)
    (fuel value : ℕ) (start : Floor q r (k + 2) value)
    (budget : value + fuel ≤ fs.getD (k + 1) 0 + r) :
    Floor q r (k + 2) (climb4 q r k fs bank value fuel) := by
  induction fuel generalizing value with
  | zero => exact start
  | succ n ih =>
    simp only [climb4]
    split
    next check => exact ih _ (advance4 floors time (by omega) sound check) (by omega)
    next => exact start

/-- The floors at radii `0 … k + 1` with the flat-run and dip patterns. -/
def layers4 (q r : ℕ) (bank : List Comparison) : ℕ → List ℕ
  | 0 => [1, r + 1]
  | k + 1 =>
    let fs := layers4 q r bank k
    fs ++ [climb4 q r k fs bank (fs.getD (k + 1) 0) r]

theorem layers4_sound {q r bank} (hq : 1 ≤ q)
    (sound : ∀ b ∈ bank, Valid q b ∧ b.degree ≤ r ∧ NoHost q b.degree) (k : ℕ) (time : k + 1 ≤ q) :
    (layers4 q r bank k).length = k + 2 ∧ ∀ i, Floor q r i ((layers4 q r bank k).getD i 0) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun i => ?_⟩
    match i with
    | 0 => exact fun D V _ _ u hu => card_pos.mpr ⟨u, self_mem_ball hu⟩
    | 1 =>
      intro D V free deg u hu
      change r + 1 ≤ (ball D V u 1).card
      rw [ReachLedger.ball_one free hq hu]
      have := deg u hu
      omega
    | i + 2 => simpa [layers4] using (floor_zero : Floor q r (i + 2) 0)
  | succ k ih =>
    obtain ⟨len, floors⟩ := ih (by omega)
    have top := climb4_sound (bank := bank) floors time sound r ((layers4 q r bank k).getD (k + 1) 0)
      (fun D V free deg u hu => (floors (k + 1) D V free deg u hu).trans
        (card_le_card (ball_mono_radius (Nat.le_succ (k + 1))))) le_rfl
    refine ⟨by simp [layers4, len], fun i => ?_⟩
    simp only [layers4]
    rcases Nat.lt_or_ge i (k + 2) with h | h
    · rw [List.getD_append _ _ _ _ (by omega)]
      exact floors i
    · rcases Nat.eq_or_lt_of_le h with rfl | h
      · rw [List.getD_append_right _ _ _ _ (by omega), len, Nat.sub_self]
        exact top
      · rw [List.getD_eq_default _ _ (by simp [len]; omega)]
        exact floor_zero

#print axioms flat_run_dead
#print axioms unit_dip_dead
#print axioms wide_dip_dead
#print axioms delayed_dead
#print axioms dead4_false
#print axioms layers4_sound

end LeanCH.BR.ShapeClimbDead4

-- Compiled in import order by checkpoints/shen_extension/check_capstone.sh.
import checkpoints.r10_20261128.claude_Diag2
import checkpoints.shen_extension.ShapeClimbX
import checkpoints.shen_extension.ShapeClimbDead4

/-!
# Registration of the flat-prefix and unit-wide payment laws in the layer-profile climb (claude, 29 Nov)

## The bridge (`bfs`)

The climb (`ShapeClimbX.SoundX`) sees a root `u ∈ V` of out-degree exactly `r` in a `q`-free
digraph of minimum out-degree `r`, through the layers `layer D V i u = ball i \ ball (i - 1)`
(`i ≥ 1`; note `layer D V 0 u = ∅`). The payment laws of claude_PayExcess2/3/7, claude_Tsmall
and claude_Diag2 are stated for a sequence `L` with `L 0 ∋ u` and walks `u → L i` of length `i`.
`bfs D V u i` is `{u}` at `i = 0` and `layer D V i u` from `i = 1`. Every hypothesis of those laws
is supplied by the climb:

* `bfs_sub`: `L i ⊆ V`;
* `bfs_disj`: pairwise disjoint (also `u0 : u ∈ L 0`);
* `bfs_depth`: a walk of length exactly `i` from `u` to each vertex of `L i`;
* `bfs_step`: heads of `L i` (`1 ≤ i`, `i + 1 ≤ q`) lie in `L 1 … L (i+1)`;
* `bfs_pred`: BFS predecessors, `z ∈ L i` (`1 ≤ i`) has a parent in `L (i-1)`;
* quota: minimum out-degree `r` on all of `V` (the climb's `deg`);
* widths: `|L i| = slot ws last (i - 1)` for `1 ≤ i ≤ |ws|`, `≤` at `i = |ws| + 1`.

The climb does NOT supply: out-regularity (only the root has out-degree exactly `r`), nor any
minimal-counterexample hypothesis (`ch`). The laws registered here need neither.

## The laws, as profile laws (conclusion `False` from a dip `|L (k+1)| ≤ r - 1`)

* `flat_prefix_no_dip` (laws 1 and 2 together): `3 ≤ r ≤ q`, `2 ≤ k < q`, `|L 1| = … = |L (k-1)| = r`,
  `|L k| ≤ q`. From `clean_payment` (`r + 2 ≤ q`), `cv_slack1` (`q = r + 1`), `cv_diag_full`
  (`q = r`; there `|L k| ≤ q = r` and `k + 1 ≤ r` are `narrow` and `k < q`).
* `unit_no_dip` (law 3): `unit_payment`.
* `multi_no_dip` (law 4): `multi_payment`.

Generic in `q`, `r`, `k`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeReg
open Finset BRq2 BRq3 ShapeClimbRoot ShapeClimbDead ShapeClimbX ShapeClimbDead4
open DotTwoPassShellTransport (layer shell layer_subset)

/-! ### The bridge -/

open Classical in
/-- BFS layers with the root as layer `0`. -/
noncomputable def bfs (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) (i : ℕ) : Finset ℕ :=
  if i = 0 then {u} else layer D V i u

section bridge
variable {D : CH.Digraph} {V : Finset ℕ} {q u : ℕ}

theorem bfs_zero : bfs D V u 0 = {u} := by simp [bfs]


theorem bfs_pos {i : ℕ} (h : i ≠ 0) : bfs D V u i = layer D V i u := by simp [bfs, h]

theorem bfs_u0 : u ∈ bfs D V u 0 := by rw [bfs_zero]; exact mem_singleton_self u

theorem bfs_sub (hu : u ∈ V) : ∀ i, bfs D V u i ⊆ V := by
  intro i
  by_cases h : i = 0
  · subst h; rw [bfs_zero]; exact singleton_subset_iff.mpr hu
  · rw [bfs_pos h]; exact layer_subset

theorem u_not_layer {i : ℕ} (_h : i ≠ 0) : u ∉ layer D V i u := by
  intro m
  obtain ⟨b, nb⟩ := mem_layer.mp m
  exact nb (mem_ball.mpr ⟨(mem_ball.mp b).1, 0, Nat.zero_le _, .refl u⟩)

theorem bfs_disj : ∀ i j, i ≠ j → Disjoint (bfs D V u i) (bfs D V u j) := by
  intro i j ne
  by_cases hi : i = 0
  · subst hi
    rw [bfs_zero, bfs_pos (Ne.symm ne), disjoint_singleton_left]
    exact u_not_layer (Ne.symm ne)
  by_cases hj : j = 0
  · subst hj
    rw [bfs_zero, bfs_pos hi, disjoint_singleton_right]
    exact u_not_layer hi
  rw [bfs_pos hi, bfs_pos hj]
  exact layer_disjoint' ne

theorem bfs_depth : ∀ i, ∀ x ∈ bfs D V u i, Walk D V u x i := by
  intro i x hx
  by_cases hi : i = 0
  · subst hi
    rw [bfs_zero, mem_singleton] at hx
    subst hx; exact .refl x
  rw [bfs_pos hi] at hx
  obtain ⟨b, nb⟩ := mem_layer.mp hx
  obtain ⟨-, j, ji, w⟩ := mem_ball.mp b
  rcases Nat.lt_or_ge j i with lt | ge
  · exact absurd (mem_ball.mpr ⟨(mem_ball.mp b).1, j, by omega, w⟩) nb
  · rwa [show i = j by omega]

theorem bfs_step (free : QFree D V q) (hu : u ∈ V) :
    ∀ i, 1 ≤ i → i + 1 ≤ q → ∀ v ∈ bfs D V u i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ bfs D V u j := by
  intro i hi time v hv x hx
  rw [bfs_pos (by omega)] at hv
  obtain ⟨j, j1, ji, hj⟩ := head_mem free hu hi time hv hx
  exact ⟨j, ji, by rwa [bfs_pos (by omega)]⟩

theorem bfs_pred (free : QFree D V q) (hq : 1 ≤ q) (hu : u ∈ V) :
    ∀ i, 1 ≤ i → ∀ z ∈ bfs D V u i, ∃ p ∈ bfs D V u (i - 1), D p z = true := by
  intro i hi z hz
  rw [bfs_pos (by omega)] at hz
  by_cases h1 : i = 1
  · subst h1
    rw [layer_one free hq hu] at hz
    exact ⟨u, by simp [bfs_zero], (mem_outN.mp hz).2⟩
  obtain ⟨p, pm, arc⟩ := parent_mem hu (i := i - 1) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  exact ⟨p, by rwa [bfs_pos (by omega)], arc⟩

/-- Widths: `|L i| = slot ws last (i - 1)` for `1 ≤ i ≤ |ws|`. -/
theorem bfs_card_eq {ws : List ℕ} {last : ℕ}
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    {i : ℕ} (i1 : 1 ≤ i) (h : i ≤ ws.length) : (bfs D V u i).card = slot ws last (i - 1) := by
  rw [bfs_pos (by omega)]
  have := slot_eq (last := last) exact (i := i - 1) (by omega)
  rwa [Nat.sub_add_cancel i1] at this

/-- Widths: `|L i| ≤ slot ws last (i - 1)` for `1 ≤ i ≤ |ws| + 1`. -/
theorem bfs_card_le {ws : List ℕ} {last : ℕ}
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last)
    {i : ℕ} (i1 : 1 ≤ i) (h : i ≤ ws.length + 1) : (bfs D V u i).card ≤ slot ws last (i - 1) := by
  rw [bfs_pos (by omega)]
  have := slot_le exact bound (i := i - 1) (by omega)
  rwa [Nat.sub_add_cancel i1] at this

end bridge

#print axioms bfs_disj
#print axioms bfs_depth
#print axioms bfs_step
#print axioms bfs_pred

/-! ### Law 1 + 2: flat prefix, top of width `≤ q`, no dip, on every row `3 ≤ r ≤ q` -/

open ClaudeDiag2 in
/-- **Flat-prefix no-dip law.** `3 ≤ r ≤ q`, `2 ≤ k < q`, flat `L 1 … L (k-1)`, `|L k| ≤ q`,
`L (k-1)`, `L k` disjoint, BFS depth walks, heads, predecessors on `L k`, out-degree `≥ r` on
`L 1 … L k`: `|L (k+1)| ≥ r`. -/
theorem flat_prefix_payment {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    r ≤ (L (k+1)).card := by
  rcases (by omega : r + 2 ≤ q ∨ q = r + 1 ∨ q = r) with h | h | h
  · exact clean_payment L free sub r3 h k2 kq depth size narrow disj quota step pred
  · subst h
    obtain ⟨z, zm, hz⟩ := cv_slack1 L free sub r3 k2 kq depth size narrow disj
      (fun i a b => quota i a b.le) step pred
    exact (quota k (by omega) le_rfl z zm).trans (card_le_card hz)
  · subst h
    obtain ⟨z, zm, hz⟩ := cv_diag_full L free sub r3 le_rfl k2 (by omega) depth size narrow disj
      (fun i a b => quota i a b.le) step pred
    exact (quota k (by omega) le_rfl z zm).trans (card_le_card hz)

/-- **Flat-prefix no-dip law, profile form.** The profile `(r^{k-1}, ≤ q, ≤ r - 1)` is impossible
on every row `3 ≤ r ≤ q`, `2 ≤ k < q`. -/
theorem flat_prefix_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kq : k < q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  have := flat_prefix_payment L free sub r3 rq k2 kq depth size narrow disj quota step pred
  omega

#print axioms flat_prefix_no_dip

attribute [aesop safe forward (immediate := [free, sub, r3, rq, k2, kq, depth, size, narrow, disj,
  quota, step, pred, dip]) (rule_sets := [CHGraphFamilies])] flat_prefix_no_dip

/-! ### Law 3: one unit-wide layer anywhere -/

open ClaudeDiag2 in
/-- **Unit no-dip law.** `unit_payment` in profile form: `2 ≤ r`, `1 ≤ m ≤ k < q`,
`r + (k - m) + 2 ≤ q`, `|L i| = r` on `1 … k` except `|L m| = r + 1`: no dip at `k + 1`. -/
theorem unit_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k m u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (m1 : 1 ≤ m) (mk : m ≤ k)
    (kq : k < q) (H : r + (k - m) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → i ≠ m → (L i).card = r) (wide : (L m).card = r + 1)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  have := unit_payment L free sub r2 m1 mk kq H depth size wide quota step pred
  omega

#print axioms unit_no_dip

attribute [aesop safe forward (immediate := [free, sub, r2, m1, mk, kq, H, depth, size, wide,
  quota, step, pred, dip]) (rule_sets := [CHGraphFamilies])] unit_no_dip

/-! ### Law 4: several non-adjacent unit-wide layers -/

open ClaudeDiag2 in
/-- **Multi-unit no-dip law.** `multi_payment` in profile form. -/
theorem multi_no_dip {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r2 : 2 ≤ r) (rq : r + 2 ≤ q) (k1 : 1 ≤ k)
    (kq : k < q)
    (e : ℕ → ℕ) (unit : ∀ i, e i ≤ 1)
    (sep : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → 2 ≤ i ∧ e (i - 1) = 0)
    (slackW : ∀ i, 1 ≤ i → i ≤ k → e i = 1 → r + (k - i) + 2 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i ≤ k → (L i).card = r + e i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ i, 1 ≤ i → i ≤ k → ∀ z ∈ L i, ∃ p ∈ L (i - 1), D p z = true)
    (dip : (L (k + 1)).card + 1 ≤ r) : False := by
  have := multi_payment L free sub r2 rq k1 kq e unit sep slackW depth size quota step pred
  omega

#print axioms multi_no_dip

attribute [aesop safe forward (immediate := [free, sub, r2, rq, k1, kq, e, unit, sep, slackW, depth,
  size, quota, step, pred, dip]) (rule_sets := [CHGraphFamilies])] multi_no_dip

/-! ### The climb patterns -/

/-- Law 1 + 2. Slots `r, …, r` (`k - 1` of them; slot `0` is layer `1`), slot `k - 1` (layer `k`)
`≤ q`, slot `k` (layer `k + 1`) `≤ r - 1`, `2 ≤ k ≤ |ws|`, `3 ≤ r ≤ q`, `k < q`. -/
def CleanP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 2 ≤ k ∧ (∀ i ∈ range (k - 1), slot ws last i = r) ∧
    slot ws last (k - 1) ≤ q ∧ slot ws last k + 1 ≤ r ∧ 3 ≤ r ∧ r ≤ q ∧ k < q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (CleanP q r ws last) := by
  unfold CleanP; infer_instance

def cleanPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (CleanP q r ws last)

theorem cleanPat_sound (q r : ℕ) : SoundX q r (cleanPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k2, run, narrow, dip, r3, rq, kq⟩ := of_decide_eq_true h
  rw [mem_range] at km
  refine flat_prefix_no_dip (bfs D V u) free (bfs_sub hu) r3 rq k2 kq (fun i _ => bfs_depth i)
    (fun i i1 ik => by
      rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega)))
    ((bfs_card_eq (last := last) exact (by omega) (by omega)).trans_le narrow)
    (bfs_disj _ _ (by omega))
    (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (bfs_pred free (by omega) hu k (by omega))
    ((Nat.add_le_add_right (bfs_card_le exact bound (by omega) (by omega)) 1).trans dip)

#print axioms cleanPat_sound

/-- Law 3. Slots `r` on `0 … k - 1` except slot `m - 1` (layer `m`) `= r + 1`, slot `k` `≤ r - 1`,
`1 ≤ m ≤ k ≤ |ws|`, `2 ≤ r`, `r + (k - m) + 2 ≤ q`, `k < q`. -/
def UnitP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), ∃ m ∈ range (k + 1), 1 ≤ m ∧
    (∀ i ∈ range k, i + 1 ≠ m → slot ws last i = r) ∧ slot ws last (m - 1) = r + 1 ∧
    slot ws last k + 1 ≤ r ∧ 2 ≤ r ∧ r + (k - m) + 2 ≤ q ∧ k < q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (UnitP q r ws last) := by
  unfold UnitP; infer_instance

def unitPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (UnitP q r ws last)

theorem unitPat_sound (q r : ℕ) : SoundX q r (unitPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, m, mm, m1, run, wide, dip, r2, H, kq⟩ := of_decide_eq_true h
  rw [mem_range] at km mm
  refine unit_no_dip (bfs D V u) free (bfs_sub hu) r2 m1 (by omega) kq H (fun i _ => bfs_depth i)
    (fun i i1 ik im => by
      rw [bfs_card_eq (last := last) exact i1 (by omega)]; exact run (i - 1) (mem_range.mpr (by omega)) (by omega))
    (by rw [bfs_card_eq (last := last) exact m1 (by omega)]; exact wide)
    (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (fun i i1 _ => bfs_pred free (by omega) hu i i1)
    ((Nat.add_le_add_right (bfs_card_le exact bound (by omega) (by omega)) 1).trans dip)

#print axioms unitPat_sound

/-- Law 4. Slots on `0 … k - 1` in `{r, r + 1}`; a slot `i` of width `r + 1` (layer `i + 1`) has
`1 ≤ i`, slot `i - 1 = r` and `r + (k - (i + 1)) + 2 ≤ q`; slot `k` `≤ r - 1`; `1 ≤ k ≤ |ws|`,
`2 ≤ r`, `r + 2 ≤ q`, `k < q`. -/
def MultiP (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  ∃ k ∈ range (ws.length + 1), 1 ≤ k ∧
    (∀ i ∈ range k, slot ws last i = r ∨ slot ws last i = r + 1) ∧
    (∀ i ∈ range k, slot ws last i = r + 1 →
      1 ≤ i ∧ slot ws last (i - 1) = r ∧ r + (k - (i + 1)) + 2 ≤ q) ∧
    slot ws last k + 1 ≤ r ∧ 2 ≤ r ∧ r + 2 ≤ q ∧ k < q

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (MultiP q r ws last) := by
  unfold MultiP; infer_instance

def multiPat (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool := decide (MultiP q r ws last)

theorem multiPat_sound (q r : ℕ) : SoundX q r (multiPat q r) := by
  classical
  intro D V u ws last free deg hu root exact bound h
  obtain ⟨k, km, k1, two, wideC, dip, r2, rq, kq⟩ := of_decide_eq_true h
  rw [mem_range] at km
  let e : ℕ → ℕ := fun j => if 1 ≤ j ∧ j ≤ k then slot ws last (j - 1) - r else 0
  have eAt : ∀ j, 1 ≤ j → j ≤ k → e j = slot ws last (j - 1) - r := fun j a b => ite_eq_left ⟨a, b⟩
  have two' : ∀ j, 1 ≤ j → j ≤ k → slot ws last (j - 1) = r ∨ slot ws last (j - 1) = r + 1 :=
    fun j a b => two (j - 1) (mem_range.mpr (by omega))
  have e1 : ∀ j, 1 ≤ j → j ≤ k → e j = 1 → slot ws last (j - 1) = r + 1 := by
    intro j a b ej
    rw [eAt j a b] at ej
    rcases two' j a b with h | h <;> omega
  refine multi_no_dip (bfs D V u) free (bfs_sub hu) r2 rq k1 kq e ?_ ?_ ?_ (fun i _ => bfs_depth i)
    ?_ (fun i _ _ v hv => deg v (bfs_sub hu i hv))
    (fun i i1 ik => bfs_step free hu i i1 (by omega))
    (fun i i1 _ => bfs_pred free (by omega) hu i i1)
    ((Nat.add_le_add_right (bfs_card_le exact bound (by omega) (by omega)) 1).trans dip)
  · intro j
    by_cases hj : 1 ≤ j ∧ j ≤ k
    · rw [eAt j hj.1 hj.2]; rcases two' j hj.1 hj.2 with h | h <;> omega
    · simp only [e, ite_eq_right hj]; omega
  · intro j a b ej
    obtain ⟨i1, prev, -⟩ := wideC (j - 1) (mem_range.mpr (by omega)) (e1 j a b ej)
    refine ⟨by omega, ?_⟩
    rw [eAt (j - 1) (by omega) (by omega), show j - 1 - 1 = j - 1 - 1 from rfl, prev, Nat.sub_self]
  · intro j a b ej
    obtain ⟨-, -, sl⟩ := wideC (j - 1) (mem_range.mpr (by omega)) (e1 j a b ej)
    rwa [Nat.sub_add_cancel a] at sl
  · intro j a b
    rw [bfs_card_eq (last := last) exact a (by omega), eAt j a b]
    rcases two' j a b with h | h <;> omega

#print axioms multiPat_sound

/-- The three new patterns. -/
def newPat (q r : ℕ) (ws : List ℕ) (l : ℕ) : Bool :=
  cleanPat q r ws l || multiPat q r ws l || unitPat q r ws l

theorem newPat_sound (q r : ℕ) : SoundX q r (newPat q r) := by
  intro D V u ws last free deg hu root exact bound h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact cleanPat_sound q r D V u ws last free deg hu root exact bound h
    · exact multiPat_sound q r D V u ws last free deg hu root exact bound h
  · exact unitPat_sound q r D V u ws last free deg hu root exact bound h

#print axioms newPat_sound

end LeanCH.BR.ClaudeReg

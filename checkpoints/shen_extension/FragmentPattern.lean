import checkpoints.shen_extension.Floors7Row
import checkpoints.shen_extension.ShapeClimbX

/-!
# The fragment budget as a dead pattern of the reach climb

Generic in `q`, `r`, the widths and the floor lists.

Setting (`ShapeClimbX.SoundX`): `D` is `q`-free on `V` with minimum out-degree `r`, the root `u`
has exact layer widths `ws = [w_1, …, w_k]` and at most `last` labels in layer `k + 1`,
`k + 1 ≤ q`, `last + 2 ≤ r`. The fragment is the punctured ball `F = pb D V u k`
(`Floors7Row.pb`), `N = Σ ws` labels. Every row keeps `d = r - last ≥ 2` heads in `F`
(`Floors7Row.pb_keep`); `t = d - 2`. Rows of layers `1 … k - 1` keep all their (at least `r`)
heads (`Floors7Row.pb_full`).

Row floors (`base`, row of layer `m + 1`, radius `ρ`, `1 ≤ ρ ≤ q`), each a proved lemma:

* `2ρ + t` (`FragmentBudget.ordinary_floor`);
* `9 + (d - 3)` at `ρ = 3`, `11 + (d - 3)` at `ρ = 4`, when `6 ≤ q`, `d ≥ 3`
  (`FullRow.ordinary_rows`);
* `lo d ρ - 1` for any list `lo d` of floors at degree `d` (the fragment is a `q`-free graph of
  minimum out-degree `d`);
* inner rows (`m + 1 < k`): `r + 3 + t` at `ρ ≥ 3` (`r + 2 ≤ 2q`) and `r + 5 + t` at `ρ ≥ 4`
  (`r + 5 ≤ 2q`), when `r + 1 + t ≤ N` (`full_floor_ge`, `full_row_ge`: `full_floor`/`full_row`
  for rows with at least `r` heads, by deleting the surplus arcs of that one row);
* the global floor `gs ρ - 1` when `m + 1 + ρ ≤ k`, and `gs ρ - 1 - last` when
  `m + 1 + ρ = k + 1` (`Floors7Row.pb_reach_in`, `pb_reach`), for any list `gs` of floors at
  degree `r`.

`flo m ρ` is the largest of these over the radii `1 … ρ` (`reach` grows with the radius).

Tests, radii `(i, q - i)`, `1 ≤ i ≤ q / 2` (`FullRow.class_budget`):

* `S0`: `Σ_m w_m (flo m i + flo m (q - i)) ≤ N (N - 1)`;
* the outer layer: either no row of layer `k` has a head in layers `1 … k - 1` (then layer `k`
  is a `q`-free graph of minimum out-degree `d`, so `w_k ≥ ordO`: `2q + 1`
  (`Profile54.two_order`) or any `lo d ρ`), or one row `y` of layer `k` has a head `x` in an
  inner layer: `reach_ρ y ≥ reach_{ρ-1} x + 1` (`arc_reach`), and `S1` (the budget with that one
  row raised to `fy`) holds.

`fragX q r gs lo ws last` is true when one of the tests fails; `fragX_sound`:
`SoundX q r (fragX q r gs lo)` given `∀ i, Floor q r i (gs.getD i 0)` and
`∀ d i, Floor q d i ((lo d).getD i 0)`. Minimum out-degree form: usable in every `layersX` and
`layersA` climb.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.FragmentPattern
open Finset BRq2 BRq3 MixedRadiusCompletion
open DotTwoPassShellTransport (layer layer_subset)
open ShapeClimbRoot (mem_layer)
open Profile54 (reach)
open Floors7Row (pb pb_sub pb_mono pb_card)

variable {D : CH.Digraph} {q : ℕ}

/-! ### Rows with at least `r` heads -/

/-- `D` with the arcs out of `x` restricted to `H`. -/
def restrictArcs (D : CH.Digraph) (x : ℕ) (H : Finset ℕ) : CH.Digraph :=
  fun a b => D a b && (decide (a ≠ x) || decide (b ∈ H))

theorem restrict_arc {x : ℕ} {H : Finset ℕ} {a b : ℕ} (h : restrictArcs D x H a b = true) :
    D a b = true := by
  simp only [restrictArcs, Bool.and_eq_true] at h
  exact h.1

theorem restrict_free {x : ℕ} {H W : Finset ℕ} (free : QFree D W q) :
    QFree (restrictArcs D x H) W q :=
  fun a l h1 h2 w => free a l h1 h2 (walk_sub (fun _ _ h => restrict_arc h) w)

theorem restrict_out_other {x v : ℕ} {H W : Finset ℕ} (hv : v ≠ x) :
    outN (restrictArcs D x H) W v = outN D W v := by
  ext w
  simp [outN, restrictArcs, hv]

theorem restrict_out_self {x : ℕ} {H W : Finset ℕ} (hH : H ⊆ outN D W x) :
    outN (restrictArcs D x H) W x = H := by
  ext w
  constructor
  · intro hw
    obtain ⟨-, h⟩ := mem_outN.mp hw
    simp only [restrictArcs, ne_eq, not_true_eq_false, decide_false, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  · intro hw
    obtain ⟨a, b⟩ := mem_outN.mp (hH hw)
    refine mem_outN.mpr ⟨a, ?_⟩
    simp [restrictArcs, b, hw]

theorem restrict_ball {x : ℕ} {H W : Finset ℕ} {v i : ℕ} :
    ball (restrictArcs D x H) W v i ⊆ ball D W v i := by
  intro w hw
  obtain ⟨wW, j, hj, wk⟩ := mem_ball.mp hw
  exact mem_ball.mpr ⟨wW, j, hj, walk_sub (fun _ _ h => restrict_arc h) wk⟩

/-- A floor proved for rows with exactly `r` heads holds for rows with at least `r` heads. -/
theorem of_exact {F : Finset ℕ} {t r i x a : ℕ} (free : QFree D F q) (hrt : 2 + t ≤ r)
    (deg : ∀ v ∈ F, 2 + t ≤ (outN D F v).card) (full : r ≤ (outN D F x).card)
    (core : ∀ E : CH.Digraph, QFree E F q → (∀ v ∈ F, 2 + t ≤ (outN E F v).card) →
      (outN E F x).card = r → a ≤ reach E F i x) : a ≤ reach D F i x := by
  classical
  obtain ⟨H, HS, Hc⟩ := exists_subset_card_eq full
  have h := core (restrictArcs D x H) (restrict_free free) (fun v hv => by
      by_cases e : v = x
      · rw [e, restrict_out_self HS, Hc]; exact hrt
      · rw [restrict_out_other e]; exact deg v hv)
    (by rw [restrict_out_self HS, Hc])
  exact h.trans (card_le_card (erase_subset_erase x restrict_ball))

/-- `FragmentBudget.full_floor` for a row with at least `r` heads. -/
theorem full_floor_ge {F : Finset ℕ} {t r i x : ℕ} (free : QFree D F q) (hi3 : 3 ≤ i) (hi : i ≤ q)
    (hr : r + 2 ≤ 2 * q) (hN : r + 1 + t ≤ F.card) (deg : ∀ v ∈ F, 2 + t ≤ (outN D F v).card)
    (hrt : 2 + t ≤ r) (hx : x ∈ F) (full : r ≤ (outN D F x).card) : r + 3 + t ≤ reach D F i x :=
  of_exact free hrt deg full (fun _ fr dg ex => FragmentBudget.full_floor fr hi3 hi hr hN dg hx ex)

/-- `FullRow.full_row` for a row with at least `r` heads. -/
theorem full_row_ge {F : Finset ℕ} {t r i x : ℕ} (free : QFree D F q) (hi4 : 4 ≤ i)
    (hr : r + 5 ≤ 2 * q) (hN : r + 1 + t ≤ F.card) (deg : ∀ v ∈ F, 2 + t ≤ (outN D F v).card)
    (hrt : 2 + t ≤ r) (hx : x ∈ F) (full : r ≤ (outN D F x).card) : r + 5 + t ≤ reach D F i x :=
  of_exact free hrt deg full (fun _ fr dg ex => FullRow.full_row fr hi4 hr hN dg hx ex)

/-- An arc `y → x`: `reach_ρ y ≥ reach_{ρ-1} x + 1` (`1 ≤ ρ ≤ q`). -/
theorem arc_reach {F : Finset ℕ} (free : QFree D F q) {x y ρ : ℕ} (hx : x ∈ F)
    (arc : D y x = true) (h1 : 1 ≤ ρ) (hρ : ρ ≤ q) : reach D F (ρ - 1) x + 1 ≤ reach D F ρ y := by
  have sub : ball D F x (ρ - 1) ⊆ (ball D F y ρ).erase y := by
    intro v hv
    obtain ⟨vF, j, hj, w⟩ := mem_ball.mp hv
    have w' : Walk D F y v (j + 1) := .step hx arc w
    refine mem_erase.mpr ⟨fun e => ?_, mem_ball.mpr ⟨vF, j + 1, by omega, w'⟩⟩
    rw [e] at w'
    exact free y (j + 1) (by omega) (by omega) w'
  have c := card_le_card sub
  have e := Profile54.card_ball_erase (D := D) (W := F) (k := ρ - 1) hx
  unfold reach
  omega

/-! ### The pattern -/

theorem foldr_max_le {l : List ℕ} {b M : ℕ} (hb : b ≤ M) (h : ∀ a ∈ l, a ≤ M) :
    l.foldr max b ≤ M := by
  induction l with
  | nil => exact hb
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem foldr_min_le {l : List ℕ} {b a : ℕ} (ha : a ∈ l) : l.foldr min b ≤ a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

/-- Ordinary rows at degree three (`FullRow.ordinary_rows`). -/
def ordT (q r last ρ : ℕ) : ℕ :=
  if 6 ≤ q ∧ last + 3 ≤ r then
    (if ρ = 3 then 9 + (r - last - 3) else if ρ = 4 then 11 + (r - last - 3) else 0)
  else 0

/-- Inner rows (`full_floor_ge`, `full_row_ge`). -/
def fullT (q r : ℕ) (ws : List ℕ) (last m ρ : ℕ) : ℕ :=
  if m + 1 < ws.length ∧ r + 1 + (r - last - 2) ≤ ws.sum then
    (if 4 ≤ ρ ∧ r + 5 ≤ 2 * q then r + 5 + (r - last - 2)
     else if 3 ≤ ρ ∧ r + 2 ≤ 2 * q then r + 3 + (r - last - 2) else 0)
  else 0

/-- Global floors of the row (`pb_reach_in`, `pb_reach`). -/
def globT (gs ws : List ℕ) (last m ρ : ℕ) : ℕ :=
  if m + 1 + ρ ≤ ws.length then gs.getD ρ 0 - 1
  else if m + 1 + ρ = ws.length + 1 then gs.getD ρ 0 - 1 - last else 0

/-- The floor of `reach_ρ` of a row of layer `m + 1`. -/
def base (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last m ρ : ℕ) : ℕ :=
  max (2 * ρ + (r - last - 2)) (max (ordT q r last ρ) (max ((lo (r - last)).getD ρ 0 - 1)
    (max (fullT q r ws last m ρ) (globT gs ws last m ρ))))

/-- The best floor over the radii `1 … ρ`. -/
def flo (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last m ρ : ℕ) : ℕ :=
  ((List.range ρ).map (fun s => base q r gs lo ws last m (s + 1))).foldr max 0

/-- The least inner floor at radius `σ`. -/
def minIn (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last σ : ℕ) : ℕ :=
  ((List.range (ws.length - 1)).map (fun m => flo q r gs lo ws last m σ)).foldr min
    (flo q r gs lo ws last 0 σ)

/-- The floor of an outer row with a head in an inner layer. -/
def fy (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last ρ : ℕ) : ℕ :=
  max (flo q r gs lo ws last (ws.length - 1) ρ)
    (if 2 ≤ ρ then minIn q r gs lo ws last (ρ - 1) + 1 else 0)

/-- The plain budget sum. -/
def S0 (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last i j : ℕ) : ℕ :=
  ∑ m ∈ range ws.length, ws.getD m 0 * (flo q r gs lo ws last m i + flo q r gs lo ws last m j)

/-- The budget sum with one outer row raised. -/
def S1 (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last i j : ℕ) : ℕ :=
  ∑ m ∈ range ws.length, (if m + 1 = ws.length then ws.getD m 0 - 1 else ws.getD m 0) *
    (flo q r gs lo ws last m i + flo q r gs lo ws last m j) +
    (fy q r gs lo ws last i + fy q r gs lo ws last j)

/-- The order floor of a closed outer layer. -/
def ordO (q r : ℕ) (lo : ℕ → List ℕ) (last : ℕ) : ℕ :=
  ((List.range (q + 1)).map (fun ρ => (lo (r - last)).getD ρ 0)).foldr max (2 * q + 1)

/-- The width of the outer layer. -/
def wk (ws : List ℕ) : ℕ := ws.getD (ws.length - 1) 0

/-- Some pair of radii `(i, q - i)`, `1 ≤ i ≤ q/2`, breaks the budget `S`. -/
def pairs (q : ℕ) (S : ℕ → ℕ → ℕ) (N : ℕ) : Bool :=
  (List.range (q / 2)).any (fun i => decide (N * (N - 1) < S (i + 1) (q - (i + 1))))

/-- **The fragment pattern.** -/
def fragX (q r : ℕ) (gs : List ℕ) (lo : ℕ → List ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  decide (1 ≤ ws.length ∧ ws.length + 1 ≤ q ∧ last + 2 ≤ r) &&
    (pairs q (S0 q r gs lo ws last) ws.sum ||
      (decide (1 ≤ wk ws ∧ wk ws < ordO q r lo last) &&
        (decide (ws.length = 1) || pairs q (S1 q r gs lo ws last) ws.sum)))

theorem pairs_pick {q N : ℕ} {S : ℕ → ℕ → ℕ} (h : pairs q S N = true) :
    ∃ i, 1 ≤ i ∧ i ≤ q - i ∧ N * (N - 1) < S i (q - i) := by
  obtain ⟨a, ha, hd⟩ := List.any_eq_true.mp h
  rw [List.mem_range] at ha
  exact ⟨a + 1, by omega, by omega, of_decide_eq_true hd⟩

/-! ### Soundness -/

section root
variable {V : Finset ℕ} {u : ℕ}

theorem layer_pb {m x : ℕ} (hu : u ∈ V) (_hm : 1 ≤ m) (hx : x ∈ layer D V m u) :
    x ∈ pb D V u m := by
  obtain ⟨xb, xn⟩ := mem_layer.mp hx
  refine mem_erase.mpr ⟨fun e => xn ?_, xb⟩
  rw [e]
  exact self_mem_ball hu

theorem exists_layer (hu : u ∈ V) : ∀ {n x : ℕ}, x ∈ pb D V u n → ∃ m < n, x ∈ layer D V (m + 1) u
  | 0, x, hx => by
    obtain ⟨xu, xb⟩ := mem_erase.mp hx
    rw [ShapeClimbRoot.ball_zero_eq hu] at xb
    exact absurd (mem_singleton.mp xb) xu
  | n + 1, x, hx => by
    obtain ⟨xu, xb⟩ := mem_erase.mp hx
    by_cases h : x ∈ ball D V u n
    · obtain ⟨m, hm, hl⟩ := exists_layer hu (mem_erase.mpr ⟨xu, h⟩)
      exact ⟨m, by omega, hl⟩
    · exact ⟨n, by omega, mem_layer.mpr ⟨xb, by simpa using h⟩⟩

theorem pb_card_sum {ws : List ℕ} (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0) :
    (pb D V u ws.length).card = ws.sum := by
  have c := pb_card (D := D) (u := u) (m := ws.length) hu
  have s := ShapeClimbDead.ball_card_take hu exact (n := ws.length) le_rfl
  rw [List.take_of_length_le le_rfl] at s
  omega

theorem base_floor {r last : ℕ} {ws gs : List ℕ} {lo : ℕ → List ℕ}
    (hg : ∀ i, Floor q r i (gs.getD i 0)) (hlo : ∀ d i, Floor q d i ((lo d).getD i 0))
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last)
    (hk : ws.length + 1 ≤ q) (hd : last + 2 ≤ r)
    {m ρ x : ℕ} (hm : m < ws.length) (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ q)
    (hx : x ∈ layer D V (m + 1) u) :
    base q r gs lo ws last m ρ ≤ reach D (pb D V u ws.length) ρ x := by
  have frF : QFree D (pb D V u ws.length) q := free.mono_set pb_sub
  have exits : (ball D V u (ws.length + 1)).card - (ball D V u ws.length).card ≤ last := by
    have := ShapeClimbRoot.card_ball_succ (D := D) (V := V) (u := u) ws.length
    omega
  have keepF : ∀ v ∈ pb D V u ws.length, r - last ≤ (outN D (pb D V u ws.length) v).card := by
    intro v hv
    have := Floors7Row.pb_keep free hu (m := ws.length) (m' := ws.length + 1) rfl hk hv
    have := deg v (pb_sub hv)
    omega
  have hxa : x ∈ pb D V u (m + 1) := layer_pb hu (by omega) hx
  have hxF : x ∈ pb D V u ws.length := pb_mono (by omega) hxa
  have NF := pb_card_sum hu exact
  unfold base
  refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
  · exact FragmentBudget.ordinary_floor frF hρ1 hρ
      (fun v hv => by have := keepF v hv; omega) hxF
  · unfold ordT
    split_ifs with h1 h2 h3
    · subst h2
      exact (FullRow.ordinary_rows frF h1.1 (fun v hv => by have := keepF v hv; omega) hxF).1
    · subst h3
      exact (FullRow.ordinary_rows frF h1.1 (fun v hv => by have := keepF v hv; omega) hxF).2
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · have a := hlo (r - last) ρ D (pb D V u ws.length) frF keepF x hxF
    have b := Profile54.card_ball_erase (D := D) (W := pb D V u ws.length) (k := ρ) hxF
    unfold reach
    omega
  · unfold fullT
    split_ifs with h1 h2 h3
    · have e := Floors7Row.pb_full free hu (m := m + 1) (m' := ws.length) (by omega) (by omega) hxa
      have := deg x (pb_sub hxa)
      exact full_row_ge frF h2.1 h2.2 (by omega) (fun v hv => by have := keepF v hv; omega)
        (by omega) hxF (by rw [e]; exact this)
    · have e := Floors7Row.pb_full free hu (m := m + 1) (m' := ws.length) (by omega) (by omega) hxa
      have := deg x (pb_sub hxa)
      exact full_floor_ge frF h3.1 hρ h3.2 (by omega) (fun v hv => by have := keepF v hv; omega)
        (by omega) hxF (by rw [e]; exact this)
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · unfold globT
    split_ifs with h1 h2
    · have a := Floors7Row.pb_reach_in free hu (a := m + 1) (j := ρ) (m := ws.length) hxa h1
        (by omega)
      have b := hg ρ D V free deg x (pb_sub hxa)
      omega
    · have a := Floors7Row.pb_reach free hu (m := ws.length) (m' := ws.length + 1) rfl hxa
        (by omega) (by omega) hρ1
      have b := hg ρ D V free deg x (pb_sub hxa)
      omega
    · exact Nat.zero_le _

theorem flo_floor {r last : ℕ} {ws gs : List ℕ} {lo : ℕ → List ℕ}
    (hg : ∀ i, Floor q r i (gs.getD i 0)) (hlo : ∀ d i, Floor q d i ((lo d).getD i 0))
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last)
    (hk : ws.length + 1 ≤ q) (hd : last + 2 ≤ r)
    {m ρ x : ℕ} (hm : m < ws.length) (hρ : ρ ≤ q) (hx : x ∈ layer D V (m + 1) u) :
    flo q r gs lo ws last m ρ ≤ reach D (pb D V u ws.length) ρ x := by
  unfold flo
  refine foldr_max_le (Nat.zero_le _) (fun a ha => ?_)
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
  rw [List.mem_range] at hs
  exact (base_floor hg hlo free deg hu exact bound hk hd hm (by omega) (by omega) hx).trans
    (FragmentBudget.reach_mono (by omega))

/-- The class budget over the layers, one set `Y` of rows taken out with its own floor. -/
theorem class_sum {r last : ℕ} {ws gs : List ℕ} {lo : ℕ → List ℕ}
    (hg : ∀ i, Floor q r i (gs.getD i 0)) (hlo : ∀ d i, Floor q d i ((lo d).getD i 0))
    (free : QFree D V q) (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (hu : u ∈ V)
    (exact : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    (bound : (layer D V (ws.length + 1) u).card ≤ last)
    (hk : ws.length + 1 ≤ q) (hd : last + 2 ≤ r) {i j : ℕ} (hij : i + j ≤ q)
    (Y : Finset ℕ) (fY : ℕ) (YF : Y ⊆ pb D V u ws.length)
    (hY : ∀ y ∈ Y, fY ≤ reach D (pb D V u ws.length) i y + reach D (pb D V u ws.length) j y) :
    ∑ m ∈ range ws.length, (layer D V (m + 1) u \ Y).card *
        (flo q r gs lo ws last m i + flo q r gs lo ws last m j) + Y.card * fY ≤
      ws.sum * (ws.sum - 1) := by
  classical
  have frF : QFree D (pb D V u ws.length) q := free.mono_set pb_sub
  have cb := FullRow.class_budget (ι := ℕ) (I := range (ws.length + 1))
    (C := fun m => if m < ws.length then layer D V (m + 1) u \ Y else Y)
    (f := fun m => if m < ws.length then
      flo q r gs lo ws last m i + flo q r gs lo ws last m j else fY)
    frF hij
    (fun m _ => by
      split_ifs with h
      · exact sdiff_subset.trans (fun v hv => pb_mono (by omega) (layer_pb hu (by omega) hv))
      · exact YF)
    (fun m hm l hl ne => by
      rw [mem_range] at hm hl
      split_ifs with h1 h2 h2
      · rcases Nat.lt_or_gt_of_ne ne with h | h
        · exact (FragmentBudget.layer_disj (by omega)).mono sdiff_subset sdiff_subset
        · exact (FragmentBudget.layer_disj (by omega)).symm.mono sdiff_subset sdiff_subset
      · exact disjoint_sdiff_self_left
      · exact disjoint_sdiff_self_right
      · omega)
    (fun m _ x hx => by
      split_ifs with h
      · rw [ite_eq_left h] at hx
        have l := (mem_sdiff.mp hx).1
        have a := flo_floor hg hlo free deg hu exact bound hk hd h (by omega) l (ρ := i)
        have b := flo_floor hg hlo free deg hu exact bound hk hd h (by omega) l (ρ := j)
        omega
      · rw [ite_eq_right h] at hx
        exact hY x hx)
  have e : ∀ m ∈ range ws.length,
      (if m < ws.length then layer D V (m + 1) u \ Y else Y).card *
        (if m < ws.length then flo q r gs lo ws last m i + flo q r gs lo ws last m j else fY) =
      (layer D V (m + 1) u \ Y).card *
        (flo q r gs lo ws last m i + flo q r gs lo ws last m j) := by
    intro m hm
    rw [ite_eq_left (mem_range.mp hm), ite_eq_left (mem_range.mp hm)]
  rw [sum_range_succ, sum_congr rfl e, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
    pb_card_sum hu exact] at cb
  exact cb

end root

/-- **Soundness of the fragment pattern** (minimum out-degree form). -/
theorem fragX_sound (q r : ℕ) {gs : List ℕ} {lo : ℕ → List ℕ}
    (hg : ∀ i, Floor q r i (gs.getD i 0)) (hlo : ∀ d i, Floor q d i ((lo d).getD i 0)) :
    ShapeClimbX.SoundX q r (fragX q r gs lo) := by
  intro D V u ws last free deg hu _root exact bound h
  classical
  unfold fragX at h
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hk1, hk, hd⟩, h⟩ := h
  rcases Bool.or_eq_true_iff.mp h with h0 | h1
  · obtain ⟨i, -, hij, lt⟩ := pairs_pick h0
    have cs := class_sum hg hlo free deg hu exact bound hk hd (i := i) (j := q - i) (by omega) ∅ 0 (empty_subset _)
      (by simp)
    simp only [sdiff_empty, card_empty, zero_mul, add_zero] at cs
    have e : ∑ m ∈ range ws.length, (layer D V (m + 1) u).card *
        (flo q r gs lo ws last m i + flo q r gs lo ws last m (q - i)) =
        S0 q r gs lo ws last i (q - i) := by
      unfold S0
      exact sum_congr rfl (fun m hm => by rw [exact m (mem_range.mp hm)])
    omega
  · rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨w1, wlt⟩, h1⟩ := h1
    have Oc : (layer D V ws.length u).card = wk ws := by
      have := exact (ws.length - 1) (by omega)
      rw [show ws.length - 1 + 1 = ws.length by omega] at this
      exact this
    have frF : QFree D (pb D V u ws.length) q := free.mono_set pb_sub
    by_cases back : ∃ y ∈ layer D V ws.length u, ∃ x ∈ outN D V y, x ∈ pb D V u (ws.length - 1)
    · obtain ⟨y, hy, x, hxo, hxin⟩ := back
      obtain ⟨m', hm', hxl⟩ := exists_layer hu hxin
      rcases Bool.or_eq_true_iff.mp h1 with h1 | h1
      · have := of_decide_eq_true h1
        omega
      obtain ⟨i, hi, hij, lt⟩ := pairs_pick h1
      have hyl : y ∈ layer D V (ws.length - 1 + 1) u := by
        rw [show ws.length - 1 + 1 = ws.length by omega]; exact hy
      have hxF : x ∈ pb D V u ws.length := pb_mono (by omega) hxin
      have hyF : y ∈ pb D V u ws.length := layer_pb hu (by omega) hy
      have arc : D y x = true := (mem_outN.mp hxo).2
      have fyb : ∀ ρ, 1 ≤ ρ → ρ ≤ q →
          fy q r gs lo ws last ρ ≤ reach D (pb D V u ws.length) ρ y := by
        intro ρ h1ρ hρ
        unfold fy
        refine max_le (flo_floor hg hlo free deg hu exact bound hk hd (by omega) hρ hyl) ?_
        split_ifs with h2
        · have a : minIn q r gs lo ws last (ρ - 1) ≤ flo q r gs lo ws last m' (ρ - 1) :=
            foldr_min_le (List.mem_map.mpr ⟨m', List.mem_range.mpr hm', rfl⟩)
          have b := flo_floor hg hlo free deg hu exact bound hk hd (by omega) (by omega) hxl
            (ρ := ρ - 1)
          have c := arc_reach frF hxF arc h1ρ hρ
          omega
        · exact Nat.zero_le _
      have cs := class_sum hg hlo free deg hu exact bound hk hd (i := i) (j := q - i) (by omega) {y}
        (fy q r gs lo ws last i + fy q r gs lo ws last (q - i))
        (singleton_subset_iff.mpr hyF)
        (fun y' hy' => by
          rw [mem_singleton.mp hy']
          have := fyb i hi (by omega)
          have := fyb (q - i) (by omega) (by omega)
          omega)
      have e : ∑ m ∈ range ws.length, (layer D V (m + 1) u \ {y}).card *
          (flo q r gs lo ws last m i + flo q r gs lo ws last m (q - i)) =
          ∑ m ∈ range ws.length, (if m + 1 = ws.length then ws.getD m 0 - 1 else ws.getD m 0) *
          (flo q r gs lo ws last m i + flo q r gs lo ws last m (q - i)) := by
        refine sum_congr rfl (fun m hm => ?_)
        have hm := mem_range.mp hm
        split_ifs with e
        · rw [card_sdiff_of_subset (singleton_subset_iff.mpr (by rw [e]; exact hy)),
            card_singleton, exact m hm]
        · rw [sdiff_singleton_eq_erase, erase_eq_of_notMem (fun h => disjoint_left.mp
            (FragmentBudget.layer_disj (D := D) (V := V) (u := u) (show m + 1 < ws.length by omega))
            h hy), exact m hm]
      rw [e, card_singleton, one_mul] at cs
      unfold S1 at lt
      omega
    · push Not at back
      have keepO : ∀ y ∈ layer D V ws.length u,
          r - last ≤ (outN D (layer D V ws.length u) y).card := by
        intro y hy
        have yk : y ∈ pb D V u ws.length := layer_pb hu (by omega) hy
        have cover : outN D V y ⊆ layer D V ws.length u ∪ layer D V (ws.length + 1) u := by
          intro w hw
          have wp := Floors7Row.pb_heads free hu (m := ws.length) (m' := ws.length + 1) rfl hk
            yk hw
          obtain ⟨wu, wb⟩ := mem_erase.mp wp
          by_cases wk' : w ∈ ball D V u ws.length
          · exact mem_union_left _
              (mem_layer.mpr ⟨wk', fun wk1 => back y hy w hw (mem_erase.mpr ⟨wu, wk1⟩)⟩)
          · exact mem_union_right _ (mem_layer.mpr ⟨wb, by simpa using wk'⟩)
        have := FragmentBudget.keep_le cover
        have := deg y (layer_subset hy)
        omega
      have ne : (layer D V ws.length u).Nonempty := card_pos.mp (by omega)
      have frO : QFree D (layer D V ws.length u) q := free.mono_set layer_subset
      have big : ordO q r lo last ≤ (layer D V ws.length u).card := by
        unfold ordO
        refine foldr_max_le ?_ ?_
        · exact Profile54.two_order frO (by omega) ne (fun v hv => by have := keepO v hv; omega)
        · intro a ha
          obtain ⟨ρ, -, rfl⟩ := List.mem_map.mp ha
          obtain ⟨y0, hy0⟩ := ne
          exact (hlo (r - last) ρ D _ frO keepO y0 hy0).trans (card_le_card ball_subset)
      omega

#print axioms full_floor_ge
#print axioms full_row_ge
#print axioms arc_reach
#print axioms base_floor
#print axioms class_sum
#print axioms fragX_sound

end LeanCH.BR.FragmentPattern

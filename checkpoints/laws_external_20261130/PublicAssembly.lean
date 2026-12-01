import checkpoints.laws_external_20261130.results.ext_inbox_degree_assembly
import checkpoints.laws_external_20261130.results.ext_inbox_paired_induction
import checkpoints.laws_external_20261130.results.ext_inbox_acyclic_discount
import checkpoints.laws_external_20261130.results.ext_inbox_ramp_credit
import checkpoints.laws_external_20261130.results.ext_inbox_flat_suffix_pattern
import checkpoints.laws_external_20261130.results.ext_inbox_prefix_level
import checkpoints.laws_external_20261130.results.ext_inbox_prefix_realization

/-!
# Successor assembly, paired induction, acyclic shells, ramp prices, retained suffix,
# joint levels and the all-prefix rule

`D` is a digraph and `V` a vertex set with no closed walk of length `1..q` inside it
(`QFree D V q`). `bfs D V u i` is the `i`-th BFS layer from `u` and `puncture D V u i`
the union of layers `1..i`. The conclusion `∀ D W, W.Nonempty → … → q * r < W.card` is
CH at cutoff `q` and minimum out-degree `r`. All statements are generic in `q`, `r`, `k`.

* `ch_of_successor_floors`: CH at `(q, r)` follows from the successor step at every depth
  `k + 2` beyond `ExtDeepFloor.K q r` up to `q − ⌊q/2⌋`, on `r`-regular graphs with the
  exact ball floors at all smaller radii; the top odd radius gets a one-unit allowance.
* `ch_of_direct_or_joint`: the same, with each successor step supplied either by the
  arithmetic test `ExtInboxDegreeAssembly.Direct` or by a joint level certificate
  `ExtInboxJointLevel.Level` for a sound width rule.
* `ch_of_paired_checks`: the paired induction. A bounded-excess check with the sharper
  loss `e − (q − r)` and a large-excess check with loss `e + allowance` give CH.
* `acyclic_shell_retained_order`, `acyclic_second_shell`: if the terminal shell
  `L (k+1)` is acyclic and the successor has deficit `t`, any `h` retained shell rows
  with `|L (k+1)| + d ≤ r + h` give `q d < |puncture k| + h + h (d − t)`.
* `position_pair_price`: each earlier radius `i` is charged at its own position on the
  terminal ramp, `2r − (f (i+1) − f i)` per unit of signed excess.
* `retained_suffix_order`, `retained_suffix_flat_until_last_two`,
  `retained_suffix_pattern_sound`: smaller-degree CH on the retained suffix of a flat
  prefix, and the resulting first-failure law and width rule.
* `joint_level_successor_floor`: a joint level certificate gives the successor floor.
* `all_prefix_rule_sound`, `all_prefix_fast_eq`, `all_prefix_level_floor`: the rule that
  tests every prefix of a width word is sound, equals its fast form, and its level
  certificates give the successor floor.
-/

namespace LeanCH.Results

section
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.ExtTightDipAndWindow
  LeanCH.BR.ExtMarkedPuncture

theorem ch_of_successor_floors {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q)
    (succ : ∀ k, ExtDeepFloor.K q r < k + 2 → k + 2 ≤ q - q / 2 →
      ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
        (∀ v ∈ V, (outN D V v).card = r) →
        (∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card) →
        (puncture D V u (k + 1)).card = r * (k + 1) + e →
        r ≤ (bfs D V u (k + 2)).card +
          (e + if q % 2 = 1 ∧ k + 2 = q - q / 2 then 1 else 0)) :
    ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, r ≤ (outN D W v).card) → QFree D W q → q * r < W.card := by
  exact ExtInboxDegreeAssembly.ch_of_successors r2 rq succ

theorem ch_of_direct_or_joint {rule : List ℕ → ℕ → Bool} {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (sound : ∀ (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) (ws : List ℕ) (last : ℕ), QFree D V q →
      (∀ v ∈ V, r ≤ (outN D V v).card) → u ∈ V → (outN D V u).card = r →
      (∀ i < ws.length, (DotTwoPassShellTransport.layer D V (i + 1) u).card = ws.getD i 0) →
      (DotTwoPassShellTransport.layer D V (ws.length + 1) u).card ≤ last →
      rule ws last = true → False)
    (cert : ∀ k, ExtDeepFloor.K q r < k + 2 → k + 2 ≤ q - q / 2 →
      ExtInboxDegreeAssembly.Direct q r k (if q % 2 = 1 ∧ k + 2 = q - q / 2 then 1 else 0) ∨
      ∃ T C, 1 ≤ k ∧ k + 3 ≤ q ∧ 2 * r ≤ C * (C + 1) ∧ C + T ≤ r ∧ r + T + 1 ≤ q ∧
        (r + 2 * T ≤ q + 1 ∨ T ≤ 2 ∨ (5 ≤ r ∧ T ≤ 3) ∨ (11 ≤ r ∧ T ≤ 4)) ∧
        k + C + 2 * T ≤ q ∧
        ExtInboxJointLevel.Level rule q r k (if q % 2 = 1 ∧ k + 2 = q - q / 2 then 1 else 0) T)
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card) :
    ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, r ≤ (outN D W v).card) → QFree D W q → q * r < W.card := by
  exact ExtInboxDegreeAssembly.ch_of_mixed r3 rq sound cert ind

theorem ch_of_paired_checks {q r c : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q)
    (bounded : ∀ k, k + 2 ≤ q - q / 2 →
      ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
        (∀ v ∈ V, (outN D V v).card = r) →
        (∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card) →
        (∀ j, j < k + 2 → ∀ i, j = i + 1 → ∀ w ∈ V, ∀ x, x ≤ c →
          (puncture D V w i).card = r * i + x → min r (q - x) ≤ (bfs D V w j).card) →
        (puncture D V u (k + 1)).card = r * (k + 1) + e →
        e ≤ c → r ≤ (bfs D V u (k + 2)).card + (e - (q - r)))
    (large : ∀ k, ExtDeepFloor.K q r < k + 2 → k + 2 ≤ q - q / 2 →
      ∀ {D : CH.Digraph} {V : Finset ℕ} {u e : ℕ}, QFree D V q → u ∈ V →
        (∀ v ∈ V, (outN D V v).card = r) →
        (∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card) →
        (∀ j, j < k + 2 → ∀ i, j = i + 1 → ∀ w ∈ V, ∀ x, x ≤ c →
          (puncture D V w i).card = r * i + x → min r (q - x) ≤ (bfs D V w j).card) →
        (puncture D V u (k + 1)).card = r * (k + 1) + e →
        c < e → r ≤ (bfs D V u (k + 2)).card +
          (e + if q % 2 = 1 ∧ k + 2 = q - q / 2 then 1 else 0)) :
    ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, r ≤ (outN D W v).card) → QFree D W q → q * r < W.card := by
  exact ExtInboxPairedInduction.ch_of_paired r2 rq bounded large

-- The arithmetic test and the joint level predicate are decidable.
example (q r k a : ℕ) : Decidable (ExtInboxDegreeAssembly.Direct q r k a) := inferInstance
example (rule : List ℕ → ℕ → Bool) (q r k a T : ℕ) :
    Decidable (ExtInboxJointLevel.Level rule q r k a T) := inferInstance

theorem acyclic_shell_retained_order {D : CH.Digraph} {V : Finset ℕ} {u q r k h d t : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 2 ≤ q)
    (acyclic : QFree D (bfs D V u (k + 1)) (bfs D V u (k + 1)).card)
    (hd : 1 ≤ d) (hpos : 1 ≤ h) (hsize : h ≤ (bfs D V u (k + 1)).card)
    (width : (bfs D V u (k + 1)).card + d ≤ r + h) (tpos : 1 ≤ t)
    (short : (bfs D V u (k + 2)).card + t ≤ r)
    (ch : ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card) :
    q * d < (puncture D V u k).card + h + h * (d - t) := by
  exact ExtInboxAcyclicDiscount.retained_order free hu deg kq acyclic hd hpos hsize width tpos
    short ch

theorem acyclic_second_shell {D : CH.Digraph} {V : Finset ℕ} {u q r d e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (q3 : 3 ≤ q) (d1 : 1 ≤ d) (dr : d ≤ r)
    (first : (puncture D V u 1).card = r) (second : (bfs D V u 2).card = r + e)
    (acyclic : QFree D (bfs D V u 2) (bfs D V u 2).card)
    (short : (bfs D V u 3).card + d ≤ r)
    (ch : ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card) :
    q * d < r + e + d := by
  exact ExtInboxAcyclicDiscount.second_shell free hu deg q3 d1 dr first second acyclic short ch

theorem position_pair_price {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N d loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (half : 2 * k ≤ q) (time : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (size : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (dq : d ≤ q)
    (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (low : ∀ v ∈ V, ∀ i, i < k + 2 → r * i ≤ (puncture D V v i).card)
    (previous : (puncture D V u k).card = r * k + x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    let h := max 1 (N + d - r)
    let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - ((h + h * (d - (loss + 1)) + (N - q) : ℕ) : ℤ) +
      ((N : ℤ) - r)
    let f : ℕ → ℤ := fun i => max 0 (H - (r : ℤ) * ((k : ℤ) - i))
    (r : ℤ) * (∑ i ∈ range k, f (i + 1)) + (x : ℤ) * f k +
      (∑ i ∈ range k, (((puncture D V u i).card : ℤ) - (r : ℤ) * i) *
        (2 * (r : ℤ) - (f (i + 1) - f i))) ≤
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + (x : ℤ) ^ 2 - x + 2 * ((N : ℤ) - r) * x := by
  exact ExtInboxRampCredit.weighted_cost free hu deg half time width np size safe d2 dr dq win dk
    short low previous terminal

theorem retained_suffix_order {D : CH.Digraph} {V : Finset ℕ} {u q r J K d e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rpos : 0 < r) (start : 1 ≤ J) (span : J ≤ K) (time : K + 1 ≤ q)
    (clock : r + (K - J) + 1 ≤ q) (flat : ∀ i, 1 ≤ i → i ≤ J → (bfs D V u i).card = r)
    (terminal : (puncture D V u K).card = r * K + e)
    (loss : (bfs D V u (K + 1)).card + d ≤ r)
    (cert : ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card) :
    q * d < r * (K - J + 1) + e := by
  exact ExtInboxFlatSuffix.suffix_order free hu deg rpos start span time clock flat terminal loss
    cert

theorem retained_suffix_flat_until_last_two {D : CH.Digraph} {V : Finset ℕ}
    {u q r k x e a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hr : 5 ≤ r) (slack : r + 3 ≤ q) (k2 : 2 ≤ k) (time : k + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (pen : (bfs D V u k).card = r + x) (top : (bfs D V u (k + 1)).card + x = r + e)
    (prev : (puncture D V u k).card = r * k + x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (three : ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, 3 ≤ (outN D' W v).card) → QFree D' W q → q * 3 < W.card)
    (four : ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, 4 ≤ (outN D' W v).card) → QFree D' W q → q * 4 < W.card) :
    r ≤ (bfs D V u (k + 2)).card + e + a := by
  exact ExtInboxFlatSuffix.flat_until_last_two free hu deg hr slack k2 time flat pen top prev
    terminal three four

theorem retained_suffix_pattern_sound {q r : ℕ}
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card) :
    ∀ (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) (ws : List ℕ) (last : ℕ), QFree D V q →
      (∀ v ∈ V, r ≤ (outN D V v).card) → u ∈ V → (outN D V u).card = r →
      (∀ i < ws.length, (DotTwoPassShellTransport.layer D V (i + 1) u).card = ws.getD i 0) →
      (DotTwoPassShellTransport.layer D V (ws.length + 1) u).card ≤ last →
      ExtInboxFlatSuffixPattern.suffixPat q r ws last = true → False := by
  exact ExtInboxFlatSuffixPattern.suffixPat_sound ind

theorem joint_level_successor_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (rule : List ℕ → ℕ → Bool)
    (sound : ∀ (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) (ws : List ℕ) (last : ℕ), QFree D V q →
      (∀ v ∈ V, r ≤ (outN D V v).card) → u ∈ V → (outN D V u).card = r →
      (∀ i < ws.length, (DotTwoPassShellTransport.layer D V (i + 1) u).card = ws.getD i 0) →
      (DotTwoPassShellTransport.layer D V (ws.length + 1) u).card ≤ last →
      rule ws last = true → False)
    (cert : ExtInboxJointLevel.Level rule q r k a T) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ z ∈ V, (outN D V z).card = r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (k1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2) (time : k + 3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r) (slack : r + T + 1 ≤ q)
    (prices : r + 2 * T ≤ q + 1 ∨ T ≤ 2 ∨ (5 ≤ r ∧ T ≤ 3) ∨ (11 ≤ r ∧ T ≤ 4))
    (clock : k + C + 2 * T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    r ≤ (bfs D V u (k + 2)).card + (e + a) := by
  exact ExtInboxJointLevel.level_floor rule sound cert free hu reg r3 rq strip k1 half time ind
    tri fit slack prices clock low terminal

theorem all_prefix_rule_sound {q r : ℕ}
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card) :
    ∀ (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) (ws : List ℕ) (last : ℕ), QFree D V q →
      (∀ v ∈ V, r ≤ (outN D V v).card) → u ∈ V → (outN D V u).card = r →
      (∀ i < ws.length, (DotTwoPassShellTransport.layer D V (i + 1) u).card = ws.getD i 0) →
      (DotTwoPassShellTransport.layer D V (ws.length + 1) u).card ≤ last →
      ExtInboxPrefixC2.rule q r ws last = true → False := by
  exact ExtInboxPrefixC2.rule_sound ind

theorem all_prefix_fast_eq (q r : ℕ) : ExtInboxPrefixFast.fast q r = ExtInboxPrefixC2.rule q r :=
  ExtInboxPrefixRealization.fast_eq q r

theorem all_prefix_level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (cert : ExtInboxJointLevel.Level (ExtInboxPrefixC2.rule q r) q r k a T)
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ z ∈ V, (outN D V z).card = r)
    (r3 : 3 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (k1 : 1 ≤ k) (half : k + 2 ≤ q - q / 2) (time : k + 3 ≤ q)
    (ind : ∀ d, 1 ≤ d → d < r → ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, d ≤ (outN D' W v).card) → QFree D' W q → q * d < W.card)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r) (slack : r + T + 1 ≤ q)
    (prices : r + 2 * T ≤ q + 1 ∨ T ≤ 2 ∨ (5 ≤ r ∧ T ≤ 3) ∨ (11 ≤ r ∧ T ≤ 4))
    (clock : k + C + 2 * T ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    r ≤ (bfs D V u (k + 2)).card + (e + a) := by
  exact ExtInboxPrefixC2.level_floor cert free hu reg r3 rq strip k1 half time ind tri fit slack
    prices clock low terminal

end

end LeanCH.Results

/-- info: 'LeanCH.Results.ch_of_successor_floors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_of_successor_floors
/-- info: 'LeanCH.Results.ch_of_direct_or_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_of_direct_or_joint
/-- info: 'LeanCH.Results.ch_of_paired_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_of_paired_checks
/-- info: 'LeanCH.Results.acyclic_shell_retained_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.acyclic_shell_retained_order
/-- info: 'LeanCH.Results.acyclic_second_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.acyclic_second_shell
/-- info: 'LeanCH.Results.position_pair_price' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.position_pair_price
/-- info: 'LeanCH.Results.retained_suffix_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.retained_suffix_order
/-- info: 'LeanCH.Results.retained_suffix_flat_until_last_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.retained_suffix_flat_until_last_two
/-- info: 'LeanCH.Results.retained_suffix_pattern_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.retained_suffix_pattern_sound
/-- info: 'LeanCH.Results.joint_level_successor_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.joint_level_successor_floor
/-- info: 'LeanCH.Results.all_prefix_rule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.all_prefix_rule_sound
/-- info: 'LeanCH.Results.all_prefix_fast_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.all_prefix_fast_eq
/-- info: 'LeanCH.Results.all_prefix_level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.all_prefix_level_floor

import checkpoints.laws_external_20261130.results.ext_inbox_pair_credit
import checkpoints.laws_external_20261130.results.ext_inbox_excursion_level
import checkpoints.laws_external_20261130.results.ext_inbox_geometric_level
import checkpoints.laws_external_20261130.results.ext_inbox_window_peak
import checkpoints.laws_external_20261130.results.ext_l1_four_registered
import checkpoints.laws_external_20261130.results.ext_l2_raw_multiplicity
import checkpoints.laws_external_20261130.results.ext_dense_first_second

/-!
# Strip-induction levels, local windows, returning rows and Law (D) at cutoff three

`D` is a digraph and `V` a vertex set with no closed walk of length `1..q` inside it
(`QFree D V q`). `bfs D V u i` is the `i`-th BFS layer from `u` and `puncture D V u i`
the union of layers `1..i` (the punctured ball). The signed excess at depth `i` is
`|puncture D V u i| − r·i`. All statements are generic in `q` and `r`.

* `failure_pays_earlier_excess`: at a short successor layer (`|L (k+2)| + loss < r`),
  with all-root ball floors before depth `k + 2`, the pair bill pays `r` times the sum
  of every earlier signed excess, including excursions that were repaid later:
  `r · Σ_{i<k} X_i ≤ r k (r − 1) + 2 r k e + x² − x + 2 (N − r) x`, where `x`, `e` are
  the excesses at depths `k`, `k + 1` and `N = |L (k+1)|`.
* `excursion_level_floor`, `geometric_level_floor`: soundness of the decidable level
  predicates `ExtInboxExcursionLevel.Level q r k a T cap` and
  `ExtInboxGeometricLevel.Level q r k a T`. If the predicate holds, then in every
  `q`-free `r`-regular graph on the strip `r ≤ q ≤ 2r − 6`, with CH at all smaller
  degrees and all-root ball floors, the successor layer satisfies
  `r ≤ |L (k+2)| + e + a` for every terminal excess `e` and every signed history.
* `local_window_no_dip`: if every signed excess before depth `K` is at most `T` and the
  window prices hold (`r + 2T ≤ q + 1`, or `T ≤ 2`, or `T ≤ 3` with `r ≥ 5`, or `T ≤ 4`
  with `r ≥ 11`, the last two from the height-three and height-four windows), then no
  layer up to `K` has fewer than `r` vertices.
* `no_dip_height_four_prices`: the same induction with an explicit run price per closed
  run, where runs of height three (`r ≥ 5`) and four (`r ≥ 11`) pay one unit.
* `returning_rows`, `violation_returning_rows`: a shell of width `w < q + d − l` whose
  successor has deficit `d` has at least `min(w, d − l)` rows with more than `l` heads in
  the earlier punctured ball; a failed floor needs `min(w, d)` returning rows.
* `tight_boundary_iff_exact_growth_three`: boundary regularity at cutoff three and degree
  `r` holds iff every `3`-free graph of order `3r + 1` and minimum out-degree `r` has
  balls of exactly `1 + j·r` vertices for `j ≤ 3`.
* `law_D_tight_first_subdiagonal_small`: two-sided Law (D) for `r = q + 1` at tight order
  `q (q + 1) + 1` and minimum out-degree `q + 1`, at the proved cutoffs `q = 3, 4`.
-/

namespace LeanCH.Results

section
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.ExtTightDipAndWindow
  LeanCH.BR.ExtMarkedPuncture

theorem failure_pays_earlier_excess {D : CH.Digraph} {V : Finset ℕ} {u q r k e x N d loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (half : 2 * k ≤ q) (time : k + 2 ≤ q)
    (width : (bfs D V u (k + 1)).card = N) (np : 0 < N) (size : N ≤ 2 * q)
    (safe : 1 ≤ loss ∨ N ≤ q) (d2 : 2 ≤ d) (dr : d ≤ r) (dq : d ≤ q)
    (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + loss < r)
    (low : ∀ v ∈ V, ∀ i, i < k + 2 → r * i ≤ (puncture D V v i).card)
    (previous : (puncture D V u k).card = r * k + x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    (r : ℤ) * (∑ i ∈ range k, (((puncture D V u i).card : ℤ) - (r : ℤ) * i)) ≤
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * r * k * e + (x : ℤ) ^ 2 - x + 2 * ((N : ℤ) - r) * x := by
  have area := ExtInboxPairCredit.area_cost free hu deg half time width np size safe d2 dr dq
    win dk short low previous terminal
  have ramp_nonneg : ∀ i, 0 ≤ ExtPairSharp.ramp (ExtPairSharp.height q r k loss N d) r k i :=
    fun _ => le_max_left _ _
  have pos : 0 ≤ ExtInboxPairCredit.demand q r k loss N d x := by
    simp only [ExtInboxPairCredit.demand]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun i _ => ramp_nonneg (i + 1)))
      (mul_nonneg (Nat.cast_nonneg _) (ramp_nonneg k))
  exact (le_add_of_nonneg_left pos).trans area

theorem excursion_level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C cap : ℕ}
    (cert : ExtInboxExcursionLevel.Level q r k a T cap) (free : QFree D V q) (hu : u ∈ V)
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
    r ≤ (bfs D V u (k + 2)).card + (e + a) :=
  ExtInboxExcursionLevel.level_floor cert free hu reg r3 rq strip k1 half time ind tri fit slack
    prices clock low terminal

theorem geometric_level_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e a T C : ℕ}
    (cert : ExtInboxGeometricLevel.Level q r k a T) (free : QFree D V q) (hu : u ∈ V)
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
    r ≤ (bfs D V u (k + 2)).card + (e + a) :=
  ExtInboxGeometricLevel.level_floor cert free hu reg r3 rq strip k1 half time ind tri fit slack
    prices clock low terminal

-- Both level predicates are decidable.
example (q r k a T cap : ℕ) : Decidable (ExtInboxExcursionLevel.Level q r k a T cap) :=
  inferInstance
example (q r k a T : ℕ) : Decidable (ExtInboxGeometricLevel.Level q r k a T) := inferInstance

theorem local_window_no_dip {D : CH.Digraph} {V : Finset ℕ} {u q r K T C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (r3 : 3 ≤ r) (first : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (peak : ∀ j < K, (puncture D V u j).card ≤ r * j + T)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + T ≤ r) (slack : r + T + 1 ≤ q)
    (prices : r + 2 * T ≤ q + 1 ∨ T ≤ 2 ∨ (5 ≤ r ∧ T ≤ 3) ∨ (11 ≤ r ∧ T ≤ 4))
    (clock : K - 2 + C + 2 * T ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  ExtInboxWindowPeak.no_dip free hu deg r3 first time peak tri fit slack prices clock

theorem no_dip_height_four_prices {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r) (slack : r + X + 1 ≤ q)
    (runs : ∀ B P, 1 ≤ B → B < P → P < K → (bfs D V u B).card = r →
      (∀ i, B < i → i ≤ P → r < (bfs D V u i).card) →
      (r + (∑ i ∈ Icc B P, ((bfs D V u i).card - r)) + max 1 (P - B - 1) ≤ q ∨
        5 ≤ r ∧ P = B + 3 ∧ r + (∑ i ∈ Icc B P, ((bfs D V u i).card - r)) + 1 ≤ q) ∨
        11 ≤ r ∧ P = B + 4 ∧ r + (∑ i ∈ Icc B P, ((bfs D V u i).card - r)) + 1 ≤ q)
    (clock : K - 2 + C + 2 * X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  ExtL1FourRegistered.no_dip_of_four_prices free hu degree r3 root time mass tri fit slack runs
    clock

theorem returning_rows {D : CH.Digraph} {V : Finset ℕ} {u q r j d l : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : j + 2 ≤ q)
    (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (deficit : d + (bfs D V u (j + 2)).card ≤ r)
    (size : (bfs D V u (j + 1)).card < q + (d - l)) :
    min (bfs D V u (j + 1)).card (d - l) ≤
      ((bfs D V u (j + 1)).filter fun z => l < (outN D (puncture D V u j) z).card).card :=
  ExtL2RawMultiplicity.raw_rows free hu time deg deficit size

theorem violation_returning_rows {D : CH.Digraph} {V : Finset ℕ} {u q r j E A : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : j + 2 ≤ q)
    (deg : ∀ z ∈ V, r ≤ (outN D V z).card)
    (account : A + (bfs D V u (j + 1)).card = E + r)
    (bad : (bfs D V u (j + 2)).card < min r (q - E)) :
    min (bfs D V u (j + 1)).card (r - (bfs D V u (j + 2)).card) ≤
      ((bfs D V u (j + 1)).filter fun z => 0 < (outN D (puncture D V u j) z).card).card :=
  ExtL2RawMultiplicity.violation_rows free hu time deg account bad

end

section
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3

theorem tight_boundary_iff_exact_growth_three {r : ℕ} :
    Compose.Boundary.BoundaryRegular 3 r ↔
      ∀ (D : CH.Digraph) (V : Finset ℕ), QFree D V 3 → V.card = 3 * r + 1 →
        (∀ x ∈ V, r ≤ (outN D V x).card) → ∀ u ∈ V, ∀ j ≤ 3, (ball D V u j).card = 1 + j * r :=
  ExtDenseTightBoundary.exact_three_iff

theorem law_D_tight_first_subdiagonal_small {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (cut : q = 3 ∨ q = 4) (free : QFree D V q) (order : V.card = q * (q + 1) + 1)
    (deg : ∀ x ∈ V, q + 1 ≤ (outN D V x).card) :
    (∀ v ∈ V, ∃ s ∈ outN D V v, ∀ x ∈ outN D V v, x ≠ s → D s x = true) ∧
    (∀ v ∈ V, ∃ s ∈ outN (fun x y => D y x) V v,
      ∀ x ∈ outN (fun x y => D y x) V v, x ≠ s → D x s = true) :=
  ExtDenseTightBoundary.tight_first_dense_dominance cut free order deg

end

end LeanCH.Results

/-- info: 'LeanCH.Results.failure_pays_earlier_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.failure_pays_earlier_excess
/-- info: 'LeanCH.Results.excursion_level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.excursion_level_floor
/-- info: 'LeanCH.Results.geometric_level_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.geometric_level_floor
/-- info: 'LeanCH.Results.local_window_no_dip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.local_window_no_dip
/-- info: 'LeanCH.Results.no_dip_height_four_prices' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.no_dip_height_four_prices
/-- info: 'LeanCH.Results.returning_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.returning_rows
/-- info: 'LeanCH.Results.violation_returning_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.violation_returning_rows
/-- info: 'LeanCH.Results.tight_boundary_iff_exact_growth_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.tight_boundary_iff_exact_growth_three
/-- info: 'LeanCH.Results.law_D_tight_first_subdiagonal_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.law_D_tight_first_subdiagonal_small

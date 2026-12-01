import checkpoints.laws_external_20261130.results.ext_cycle_excursion
import checkpoints.laws_external_20261130.results.ext_diag_two_fans
import checkpoints.laws_external_20261130.results.ext_d3_exact_dominance

/-!
# Excursion payment, the two-unit diagonal fan and Law (D) on the strip

`D` is a digraph and `V` a vertex set with no closed walk of length `1..q` inside it
(`QFree D V q`). `bfs D V u i` is the `i`-th BFS layer from `u`, and
`Tl D V (bfs D V u) k` the tail closure of layer `k` (the vertices of layer `k` that
return to it). All statements are generic in `q` and `r`.

* `excursion_payment`: if every out-degree in `V` is at least `r ≤ q`, layer `k`
  has width `w`, its tail closure has `a < w` vertices and the next layer is a dip
  `t < r`, then `w + t ≥ q + r + a`.
* `two_unit_diagonal_fan`: after a flat prefix of layers of width `r`, a layer of
  width `r + 2` at depth `k ≤ ⌈r/2⌉` followed by a dip forces the dip to have
  exactly `r − 1` vertices and at least `r` rows of the wide layer to point to all
  of it (`r ≥ 10`, `r ≤ q`, and `q ≥ 14` or `r = 12`).
* `law_D_strip_exact_growth`: at order `q·r + 1` with `2 ≤ q`, `1 ≤ r ≤ q`, if
  every ball of radius `i ≤ q` has exactly `1 + i·r` vertices, then in `D` and in
  its reverse every row has a vertex pointing to all other members of that row.
-/

namespace LeanCH.Results

section
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.ExtTightDipAndWindow
  LeanCH.BR.ClaudeLawS6

theorem excursion_payment {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (short : (bfs D V u (k + 1)).card < r)
    (proper : (Tl D V (bfs D V u) k).card < (bfs D V u k).card) :
    q + r + (Tl D V (bfs D V u) k).card ≤ (bfs D V u k).card + (bfs D V u (k + 1)).card :=
  ExtCycleExcursion.proper_core_pays free hu deg rq short proper

theorem two_unit_diagonal_fan {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (range : 14 ≤ q ∨ r = 12)
    (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (top : (bfs D V u k).card = r + 2) (dip : (bfs D V u (k + 1)).card < r) :
    (bfs D V u (k + 1)).card + 1 = r ∧ ∃ G ⊆ bfs D V u k, r ≤ G.card ∧
      ∀ x ∈ G, ∀ z ∈ bfs D V u (k + 1), D x z = true :=
  ExtDiagonalTwoFans.two_excess_fans free hu deg r10 rq range k2 half flat top dip

end

section
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3

theorem law_D_strip_exact_growth {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (growth : ∀ v ∈ V, ∀ i ≤ q, (ball D V v i).card = 1 + i * r)
    (free : QFree D V q) (order : V.card = q * r + 1)
    (q2 : 2 ≤ q) (r1 : 1 ≤ r) (rq : r ≤ q) :
    (∀ v ∈ V, ∃ s ∈ outN D V v, ∀ x ∈ outN D V v, x ≠ s → D s x = true) ∧
    (∀ v ∈ V, ∃ s ∈ outN (fun x y => D y x) V v,
      ∀ x ∈ outN (fun x y => D y x) V v, x ≠ s → D x s = true) :=
  ExtD3Dominance.law_D_strip growth free order q2 r1 rq

end

end LeanCH.Results

/-- info: 'LeanCH.Results.excursion_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.excursion_payment
/-- info: 'LeanCH.Results.two_unit_diagonal_fan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.two_unit_diagonal_fan
/-- info: 'LeanCH.Results.law_D_strip_exact_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.law_D_strip_exact_growth

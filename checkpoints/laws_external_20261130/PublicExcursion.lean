import checkpoints.laws_external_20261130.results.ext_cycle_excursion
import checkpoints.laws_external_20261130.results.ext_diag_two_fans
import checkpoints.laws_external_20261130.results.ext_d3_exact_dominance
import checkpoints.laws_external_20261130.results.ext_d3_first_subdiagonal
import checkpoints.laws_external_20261130.results.ext_l2_signed
import checkpoints.laws_external_20261130.results.ext_capstone_degree
import checkpoints.laws_external_20261130.results.ext_l2_triangular_return
import checkpoints.laws_external_20261130.results.ext_l2_deficit_order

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
* `law_D_first_subdiagonal_exact_growth`: the same conclusion for `r = q + 1`,
  `q ≥ 3`, at order `q·(q + 1) + 1`.
* `history_before_all_tail_dip`: let `E` be the signed excess of the BFS layers,
  `E j + |L (j+1)| = E (j+1) + r`, and suppose every dip before radius `K` follows a
  layer that is not entirely tail-closed. If `r + E K + 2 ≤ 2q`, then every earlier
  excess is at most `E K + 1` and every earlier dip has exactly `r − 1` vertices.
* `single_return_triangle`: a shell `B` of width at most `r + e` whose vertices all
  reach `b` inside `B`, where `b` points back into an acyclically ranked core `A`
  closed up to `B` and containing a parent of `b`, forces
  `|A| ≥ h(h+1)/2 + 2` (`triangle h + 2`) whenever `h ≤ r`, `e + h + 1 ≤ q`.
* `puncture_deficit`: if CH holds at cutoff `q` and degree `m` and the punctured
  ball of radius `k < q` has at most `q·m` vertices, the next layer has more than
  `r − m` vertices.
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

theorem history_before_all_tail_dip {D : CH.Digraph} {V : Finset ℕ} {u q r K : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (q3 : 3 ≤ q)
    (E : ℕ → ℕ) (account : ∀ j, j < K → E j + (bfs D V u (j + 1)).card = E (j + 1) + r)
    (root : r ≤ (bfs D V u 1).card)
    (prior : ∀ j, 1 ≤ j → j + 1 ≤ K → (bfs D V u (j + 1)).card < r →
      (Tl D V (bfs D V u) j).card < (bfs D V u j).card)
    (small : r + E K + 2 ≤ 2 * q) :
    ∀ j, j ≤ K → E j ≤ E K + 1 ∧
      (1 ≤ j → (bfs D V u j).card < r → (bfs D V u j).card + 1 = r) :=
  ExtL2Signed.first_all_tail_history free hu deg rq (by omega)
    (ExtCapstoneDegree.capstone_degree (by omega) q3 (by omega)) E account root prior small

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

theorem law_D_first_subdiagonal_exact_growth {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (growth : ∀ v ∈ V, ∀ i ≤ q, (ball D V v i).card = 1 + i * (q + 1))
    (free : QFree D V q) (order : V.card = q * (q + 1) + 1) (q3 : 3 ≤ q) :
    (∀ v ∈ V, ∃ s ∈ outN D V v, ∀ x ∈ outN D V v, x ≠ s → D s x = true) ∧
    (∀ v ∈ V, ∃ s ∈ outN (fun x y => D y x) V v,
      ∀ x ∈ outN (fun x y => D y x) V v, x ≠ s → D x s = true) :=
  ExtD3Dominance.law_D_first_subdiagonal growth free order q3

end

section
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.ExtTightDipAndWindow
  LeanCH.BR.ExtMarkedPuncture

theorem single_return_triangle {D : CH.Digraph} {V A B : Finset ℕ} {a b q r e h : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (bv : B ⊆ V)
    (rank : ℕ → ℕ) (up : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (closed : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (width : B.card ≤ r + e) (allReach : ∀ x ∈ B, ∃ j, Walk D B x b j)
    (am : a ∈ A) (bm : b ∈ B) (back : D b a = true)
    (parent : ∃ p ∈ A, D p b = true) (hr : h ≤ r) (time : e + h + 1 ≤ q) (room : h + 2 ≤ q) :
    ExtL2TriangleReturn.triangle h + 2 ≤ A.card :=
  ExtL2TriangleReturn.single_return free av bv rank up closed deg width allReach am bm back
    parent hr time room

theorem puncture_deficit {D : CH.Digraph} {V : Finset ℕ} {u q r k m : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : k + 1 ≤ q)
    (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (ch : ∀ (D' : CH.Digraph) (W : Finset ℕ), W.Nonempty →
      (∀ v ∈ W, m ≤ (outN D' W v).card) → QFree D' W q → q * m < W.card)
    (ne : (puncture D V u k).Nonempty) (area : (puncture D V u k).card ≤ q * m) :
    r < (bfs D V u (k + 1)).card + m :=
  ExtL2DeficitOrder.puncture_deficit free hu time deg ch ne area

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
/-- info: 'LeanCH.Results.law_D_first_subdiagonal_exact_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.law_D_first_subdiagonal_exact_growth
/-- info: 'LeanCH.Results.history_before_all_tail_dip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.history_before_all_tail_dip
/-- info: 'LeanCH.Results.single_return_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.single_return_triangle
/-- info: 'LeanCH.Results.puncture_deficit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.puncture_deficit

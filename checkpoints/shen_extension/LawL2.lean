import checkpoints.shen_extension.ThirtySix

/-!
# The second law (L2): reach form

L2 (`ThirtySix.HeadLaw D V 9 0 4`): at `(r, q) = (9, 4)`, a row `u` with second layer `8` whose
nine heads all have second layer `≤ 9` has at least three unordered radius-two gap pairs among its
heads. SAT-supported (see the report); not proved here.

This file proves that the gap count among the heads is fixed by the forward reach among them, so
L2 is a statement about a single sum:

* `local_ledger` (generic in `q`, radii `i + j ≤ q`, any `S ⊆ V`): the radius-`(i, j)` ledger
  restricted to `S`:
  `∑_{x∈S} |gap i j x ∩ S| + ∑_{x∈S} |B i x ∩ S| + ∑_{x∈S} |B j x ∩ S| = |S| (|S| + 1)`.
* `headGaps_reach`: at a root `u` of a `4`-free digraph,
  `headGaps u + 2 ∑_{x ∈ X} |B 2 x ∩ X| = |X| (|X| + 1)` with `X = outN u`.
* `ReachLaw`: the reach form of L2 — the heads of such a root reach at most `33` ordered pairs
  of other heads within two steps (`∑_{x∈X} |B 2 x ∩ X| ≤ 42`, the `9` diagonal terms included).
* `headLaw_iff_reach`: `ReachLaw D V ↔ HeadLaw D V 9 0 4` for regular degree `9`.
* `no36_reach`: order 36 is excluded by Law A and `ReachLaw`.

Open (the remaining goal), with a paper identity: for a head `x` of `u` (`X`, `Y`, `Z` the
layers `1, 2, 3` of `u`), `ρ x = |B 2 x ∩ X| - 1` equals `w x + 1 + missY x - LZ x`, where
`missY x` counts the labels of `Y` beyond two steps of `x` and `LZ x = |layer 2 x ∩ Z|`. So
`ReachLaw` says `∑_x (LZ x - missY x) ≥ ∑_x w x - 24`: the heads' second layers must hold
enough third-layer labels of `u`. SAT: the extremal configurations (three gap pairs) have six
heads with one internal head heading all of `Y` (`LZ = 8`) and three heads with `6, 7, 8`
internal heads (`LZ = 4, 3, 2`), no return from `Y` to `X`, and every head at `w = 9`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.LawL2
open Finset BRq2 BRq3 FifthStripAll RigidHost LoopCollar
open DotTwoPassShellTransport (layer)
open ReachLedger (gap mem_gap)
open ThirtySix (headGaps HeadLaw LawA)

variable {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}

/-- One row of the restricted ledger. -/
theorem local_row {i j : ℕ} (free : QFree D V q) (hij : i + j ≤ q) {S : Finset ℕ} (sv : S ⊆ V)
    {x : ℕ} (hx : x ∈ S) :
    (gap D V i j x ∩ S).card + (ball D V x i ∩ S).card + (reverseBall D V x j ∩ S).card =
      S.card + 1 := by
  classical
  have g : gap D V i j x ∩ S = S \ (ball D V x i ∪ reverseBall D V x j) := by
    ext y
    simp only [ReachLedger.gap, mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨_, h⟩, s⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨⟨sv s, h⟩, s⟩⟩
  have part := card_sdiff_add_card_inter S (ball D V x i ∪ reverseBall D V x j)
  rw [inter_union_distrib_left] at part
  have un := card_union_add_card_inter (S ∩ ball D V x i) (S ∩ reverseBall D V x j)
  have meet : (S ∩ ball D V x i) ∩ (S ∩ reverseBall D V x j) = {x} := by
    rw [← inter_inter_distrib_left, ReachLedger.ball_inter_reverse free hij (sv hx)]
    exact inter_singleton_of_mem hx
  rw [meet, card_singleton] at un
  rw [g, inter_comm (ball D V x i), inter_comm (reverseBall D V x j)]
  omega

/-- Reverse balls inside `S`, summed, are forward balls inside `S`. -/
theorem sum_reverse_inter {j : ℕ} {S : Finset ℕ} (sv : S ⊆ V) :
    ∑ x ∈ S, (reverseBall D V x j ∩ S).card = ∑ y ∈ S, (ball D V y j ∩ S).card := by
  classical
  have e1 : ∀ x ∈ S, reverseBall D V x j ∩ S = S.filter (fun y => x ∈ ball D V y j) := by
    intro x _
    ext y
    simp only [mem_inter, mem_filter, reverseBall]
    exact ⟨fun ⟨⟨_, h⟩, s⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨⟨sv s, h⟩, s⟩⟩
  have e2 : ∀ y ∈ S, ball D V y j ∩ S = S.filter (fun x => x ∈ ball D V y j) := by
    intro y _
    ext x
    simp only [mem_inter, mem_filter]
    tauto
  calc ∑ x ∈ S, (reverseBall D V x j ∩ S).card
      = ∑ x ∈ S, (S.filter (fun y => x ∈ ball D V y j)).card :=
        sum_congr rfl (fun x hx => by rw [e1 x hx])
    _ = ∑ y ∈ S, (S.filter (fun x => x ∈ ball D V y j)).card := by
        simp only [card_filter]
        exact sum_comm
    _ = ∑ y ∈ S, (ball D V y j ∩ S).card := sum_congr rfl (fun y hy => by rw [e2 y hy])

/-- **The restricted ledger.** For any `S ⊆ V` and `i + j ≤ q`. -/
theorem local_ledger {i j : ℕ} (free : QFree D V q) (hij : i + j ≤ q) {S : Finset ℕ}
    (sv : S ⊆ V) :
    ∑ x ∈ S, (gap D V i j x ∩ S).card + ∑ x ∈ S, (ball D V x i ∩ S).card +
      ∑ x ∈ S, (ball D V x j ∩ S).card = S.card * (S.card + 1) := by
  have rows := sum_congr rfl (fun x hx => local_row (i := i) (j := j) free hij sv hx)
  rw [sum_add_distrib, sum_add_distrib, sum_reverse_inter sv, sum_const, smul_eq_mul] at rows
  exact rows

/-- **Gaps among the heads are fixed by the reach among them.** -/
theorem headGaps_reach (free : QFree D V 4) {u : ℕ} :
    headGaps D V u + 2 * ∑ x ∈ outN D V u, (ball D V x 2 ∩ outN D V u).card =
      (outN D V u).card * ((outN D V u).card + 1) := by
  have L := local_ledger (i := 2) (j := 2) free (by norm_num) (outN_subset (D := D) (W := V) (y := u))
  unfold headGaps
  omega

/-- **L2, reach form.** A row with second layer `8` whose heads all have second layer `≤ 9`:
its heads reach at most `33` ordered pairs of other heads within two steps. -/
def ReachLaw (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∀ u ∈ V, (layer D V 2 u).card + 1 = 9 → (∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9) →
    ∑ x ∈ outN D V u, (ball D V x 2 ∩ outN D V u).card ≤ 42

theorem headLaw_iff_reach (free : QFree D V 4) (reg : ∀ v ∈ V, (outN D V v).card = 9) :
    ReachLaw D V ↔ HeadLaw D V 9 0 4 := by
  constructor
  · intro law u hu h8 caps _ gaps
    have e := headGaps_reach free (u := u)
    rw [reg u hu] at e
    have := law u hu h8 caps
    omega
  · intro law u hu h8 caps
    by_contra big
    push Not at big
    have e := headGaps_reach free (u := u)
    rw [reg u hu] at e
    refine law u hu h8 caps (le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_))) (by omega)
    intro x hx h10
    have := caps x hx
    omega

/-- **Order 36 from Law A and the reach form of L2.** -/
theorem no36_reach (free : QFree D V 4) (reg : ∀ v ∈ V, (outN D V v).card = 9)
    (n : V.card = 36) (lawA : LawA D V) (law : ReachLaw D V) : False :=
  ThirtySix.no36 free reg n lawA ((headLaw_iff_reach free reg).mp law)

#print axioms local_ledger
#print axioms headGaps_reach
#print axioms headLaw_iff_reach
#print axioms no36_reach
end LeanCH.BR.LawL2

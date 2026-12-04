import checkpoints.shen_extension.BypassDegreeDescent
import checkpoints.shen_extension.ParentBankPeel

/-!
# The top order of a cutoff: `n = q · r`

A counterexample at `(n, r)` with cutoff `q = ⌈n/r⌉` extends, by adding `q·r - n` source
vertices (`ParentBankPeel.pad`), to a counterexample on exactly `q·r` vertices with the same
degree and the same cutoff. So the open region is a set of pairs `(q, r)`: an order `n` is open
only if the top order `q·r` of its cutoff is.

* `bad_top`: the padded counterexample, as a literal child.
* `terminal_top`, `from_root_minimal_top`: the minimal counterexample of
  `BypassDegreeDescent.from_root_minimal`, chosen at its top order. Padding keeps the cutoff and
  the degree, which are all the selection reads.
* `ch_of_top`: the cycle bound at `q·r` gives it at every order of that cutoff.
-/

set_option linter.style.longLine false

namespace LeanCH.BR.TopOrder
open Finset BRq2 BRq3 BR45 CHRuleCatalog BypassRepair BypassDegreeDescent

private theorem arcless (n b : ℕ) : ¬CH.HasDirectedCycleAtMost (fun _ _ => false) n b := by
  rintro ⟨vs, cyc, -⟩
  match vs, cyc with
  | [], h => exact h
  | _ :: [], h => exact h.1 rfl
  | _ :: _ :: _, h => exact Bool.false_ne_true h.2.2.2.1.1

/-- Every order is at most its cutoff times the degree. -/
theorem le_cut (c : Input) (pos : 0 < c.s) : c.n ≤ cutoff c * c.s := by
  show c.n ≤ CH.ceilDiv c.n c.s * c.s
  unfold CH.ceilDiv
  have := Nat.lt_div_mul_add (a := c.n + c.s - 1) pos
  omega

/-- **Padding to the top order.** A counterexample has a child with the same degree and cutoff
on exactly `cutoff · degree` vertices. -/
theorem bad_top (p : Input) (bad : Bad p) :
    ∃ c : Input, Child p c ∧ Bad c ∧ c.s = p.s ∧ c.n = cutoff p * p.s ∧ cutoff c = cutoff p := by
  have free : QFree p.D (range p.n) (cutoff p) := qfree_of_noShort bad.loopless bad.missing
  have deg : ∀ v ∈ range p.n, p.s ≤ (outN p.D (range p.n) v).card :=
    fun v hv => Compose.FloorSix.out_card bad.degree (mem_range.mp hv)
  have cover : p.n ≤ cutoff p * p.s := le_cut p bad.degree_pos
  have order := bad.order
  have pos := bad.degree_pos
  have hq : 1 ≤ cutoff p := by
    by_contra h
    have zero : cutoff p = 0 := by omega
    rw [zero, Nat.zero_mul] at cover
    omega
  obtain ⟨E, W, card, efree, edeg⟩ := ParentBankPeel.pad (n := cutoff p * p.s) free
    (nonempty_range_iff.mpr (by omega)) deg (by rw [card_range]; exact cover)
  have live : W.Nonempty := card_pos.mp (by rw [card]; exact Nat.mul_pos hq pos)
  obtain ⟨c, _, child, cs, cn, cap, -⟩ :=
    host_child p pos hq live (by rw [card]) efree edeg
  have bc : Bad c := bad_child bad child
  refine ⟨c, child, bc, cs, by rw [cn, card], Nat.le_antisymm cap ?_⟩
  have top := le_cut c bc.degree_pos
  rw [cn, card, cs] at top
  exact Nat.le_of_mul_le_mul_right top pos

/-- The terminal counterexample of the descent (least cutoff, then least degree at that
cutoff), taken at its top order. -/
theorem terminal_top (p : Input) (bp : Bad p) :
    ∃ c : Input, Relation.ReflTransGen Child p c ∧ Bad c ∧ c.n = cutoff c * c.s ∧
      ∀ d : Input, Child c d → cutoff c ≤ cutoff d ∧ (cutoff c = cutoff d → c.s ≤ d.s) := by
  classical
  let Q := fun k => ∃ c : Input, Relation.ReflTransGen Child p c ∧ Bad c ∧ cutoff c = k
  have nonempty : ∃ k, Q k := ⟨_, p, .refl, bp, rfl⟩
  let k := Nat.find nonempty
  obtain ⟨first, via, bad, atK⟩ : Q k := Nat.find_spec nonempty
  let R := fun r => ∃ c : Input, Relation.ReflTransGen Child p c ∧ Bad c ∧ cutoff c = k ∧ c.s = r
  have degrees : ∃ r, R r := ⟨_, first, via, bad, atK, rfl⟩
  obtain ⟨c0, path0, bc0, ck0, cr0⟩ := Nat.find_spec degrees
  obtain ⟨c, edge0, bc, cs, cn, cq⟩ := bad_top c0 bc0
  have path := path0.tail edge0
  have ck : cutoff c = k := cq.trans ck0
  have cr : c.s = Nat.find degrees := cs.trans cr0
  refine ⟨c, path, bc, by rw [cn, cq, cs], fun d edge => ⟨?_, ?_⟩⟩
  · rw [ck]
    exact Nat.find_min' nonempty ⟨d, path.tail edge, bad_child bc edge, rfl⟩
  · intro same
    rw [cr]
    exact Nat.find_min' degrees ⟨d, path.tail edge, bad_child bc edge, same.symm.trans ck, rfl⟩

/-- `BypassDegreeDescent.from_root_minimal` with the selected input at its top order
`n = cutoff · degree`. -/
theorem from_root_minimal_top (remaining : ∀ root : Input, Bad root → ∀ c : Input,
    Relation.ReflTransGen Child root c → Bad c → ReducedCutoff c.n c.s →
    ¬OneLossCutoffDescent.Window c.n c.s (cutoff c) → NoHost (cutoff c) (c.s-1) →
    MinimalChild c → c.n = cutoff c * c.s →
    CH.HasDirectedCycleAtMost c.D c.n (cutoff c)) : CH.CaccettaHaggkvistConjecture := by
  apply RootFamilyEntry.from_root
  intro root original p parentPath bp _ _
  exfalso
  obtain ⟨c, path, bc, top, least⟩ := terminal_top p bp
  obtain ⟨three, six, reg⟩ := remaining_from_run c bc
  have window : ¬OneLossCutoffDescent.Window c.n c.s (cutoff c) := by
    intro w
    obtain ⟨d, edge, _, _, _, less⟩ := OneLossCutoffDescent.descends bc (by omega) w
    have := (least d edge).1
    omega
  have parity : cutoff c % 2 = 1 ∨ cutoff c < c.s := by
    by_contra h
    push Not at h
    obtain ⟨d, edge, _, _, _, _, less⟩ := SATBoundaryPilot.even_bad_descends bc
      (k := cutoff c / 2) (by omega) h.2 (by omega)
    exact (Nat.not_lt_of_ge (least d edge).1) less
  have upper : cutoff c ≤ 2*c.s-7 := by
    obtain ⟨_, _, _, _⟩ | ⟨_, _⟩ := reg <;> omega
  have none : NoHost (cutoff c) (c.s-1) := by
    intro E U live room free deg
    obtain ⟨d, _, edge, dr, _, limit, _⟩ :=
      host_child c (by omega : 0 < c.s-1) (by omega) live room free deg
    obtain ⟨low, atSame⟩ := least d edge
    have := atSame (Nat.le_antisymm low limit)
    omega
  exact bc.missing
    (remaining root original c (parentPath.trans path) bc ⟨upper, parity⟩ window none ⟨least⟩ top)

/-- **The top order decides its cutoff.** If every loopless digraph on `q·r` vertices with
minimum outdegree `r` has a directed cycle of length at most `q`, so does every one on
`1 ≤ n ≤ q·r` vertices. -/
theorem ch_of_top {n r q : ℕ} (D : CH.Digraph) (order : 0 < n) (positive : 0 < r)
    (le : n ≤ q * r) (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r)
    (top : ∀ E : CH.Digraph, CH.Loopless E (q*r) → CH.MinOutdegreeAtLeast E (q*r) r →
      CH.HasDirectedCycleAtMost E (q*r) q) :
    CH.HasDirectedCycleAtMost D n q := by
  by_contra missing
  have free : QFree D (range n) q := qfree_of_noShort loopless missing
  have deg : ∀ v ∈ range n, r ≤ (outN D (range n) v).card :=
    fun v hv => Compose.FloorSix.out_card degree (mem_range.mp hv)
  have hq : 1 ≤ q := by
    by_contra h
    have zero : q = 0 := by omega
    rw [zero, Nat.zero_mul] at le
    omega
  obtain ⟨E, W, card, efree, edeg⟩ := ParentBankPeel.pad (n := q * r) free
    (nonempty_range_iff.mpr (by omega)) deg (by rw [card_range]; exact le)
  have live : W.Nonempty := card_pos.mp (by rw [card]; exact Nat.mul_pos hq positive)
  let p : Input := ⟨q * r, r, fun _ _ => false⟩
  have cp : cutoff p = q := by
    show CH.ceilDiv (q * r) r = q
    unfold CH.ceilDiv
    rw [Nat.add_sub_assoc (by omega), Nat.mul_comm, Nat.mul_add_div positive,
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  obtain ⟨c, _, child, cs, cn, cap, -⟩ := host_child p positive (by rw [cp]; exact hq) live
    (by rw [cp, card]) (by rw [cp]; exact efree) edeg
  have cq : cutoff c = q := by
    refine Nat.le_antisymm (cp ▸ cap) ?_
    have top' := le_cut c child.degree_pos
    rw [cn, card, cs] at top'
    exact Nat.le_of_mul_le_mul_right top' positive
  obtain ⟨m, s, F⟩ := c
  dsimp only at cs cn
  subst cs
  rw [card] at cn
  subst cn
  have hit : CH.HasDirectedCycleAtMost F (q * s) (cutoff ⟨q * s, s, F⟩) := by
    rw [cq]
    exact top F child.loopless child.degree
  exact arcless _ _ (child.pullback hit)

/-- info: 'LeanCH.BR.TopOrder.bad_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bad_top
/-- info: 'LeanCH.BR.TopOrder.terminal_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms terminal_top
/-- info: 'LeanCH.BR.TopOrder.from_root_minimal_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_root_minimal_top
/-- info: 'LeanCH.BR.TopOrder.ch_of_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ch_of_top

end LeanCH.BR.TopOrder

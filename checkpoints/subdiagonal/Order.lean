import checkpoints.subdiagonal.RowPacking
import checkpoints.subdiagonal.RetainedJump
import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.shen_extension.BypassRepair

namespace LeanCH.BR.RowPacking
open Finset BRq2 BRq3 BypassRepair

/-- Apply a packing deletion at each degree above a known lower quota.
Passing to a minimum-order host at that degree supplies the incoming arcs. -/
theorem iterated_order {q d a h : ℕ} (hq : 2 ≤ q) (hd : 0 < d) (base : NoHost q d)
    (time : a * (h + 1) ≤ q) (e : ℕ) {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) (live : V.Nonempty)
    (deg : ∀ x ∈ V, d + e ≤ (outN D V x).card)
    (size : V.card < a + 2 ^ h) : q * d + (a + 1) * e < V.card := by
  induction e generalizing D V with
  | zero =>
    simp only [Nat.add_zero, Nat.mul_zero] at *
    exact lt_of_not_ge fun cap => base D V live cap free deg
  | succ e ih =>
    obtain ⟨X, le⟩ := ShenMinimumOrder.exists_source free deg live
    have parent (v) (hv : v ∈ X.V) : ∃ w ∈ X.V, X.D w v = true := by
      obtain ⟨w, wv, edge, _⟩ := ShenCycleSuccessor.fixed_parent X hq (by omega) hv
      exact ⟨w, wv, edge⟩
    obtain ⟨B, bv, count, sparse⟩ := exists_sparse X.free X.nonempty parent (le.trans_lt size) time
    let W := X.V \ B
    have nonempty : W.Nonempty := by
      by_contra hempty
      have allB : X.V ⊆ B := by
        intro v vv
        by_contra vb
        exact hempty ⟨v, mem_sdiff.mpr ⟨vv, vb⟩⟩
      obtain ⟨x, xv⟩ := X.nonempty
      have inc : outN X.D X.V x ⊆ outN X.D B x := fun y hy =>
        mem_outN.mpr ⟨allB (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
      have row := (X.degree x xv).trans ((card_le_card inc).trans (sparse x xv))
      omega
    have sub : W ⊆ X.V := sdiff_subset
    have smaller := ih (X.free.mono_set sub) nonempty (degree_after_delete X.degree sparse)
      ((card_le_card sub).trans_lt (le.trans_lt size))
    have counts : W.card + B.card = X.V.card := card_sdiff_add_card_eq_card bv
    rw [Nat.mul_succ]
    omega

end LeanCH.BR.RowPacking

namespace LeanCH.Results
open Finset LeanCH.BR LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- The degree-`d` diagonal theorem as a lower-degree induction input. -/
theorem noHost_of_le_cutoff {q d : ℕ} (low : d ≤ q) : BypassRepair.NoHost q d :=
  fun D V ne cap free deg => (above_diagonal_all low D V ne deg free).not_ge cap

/-- All lower-degree inputs to the RelV sum follow from the diagonal theorem
when the listed auxiliary degrees lie strictly below the cutoff. -/
theorem retained_degrees_of_lt_cutoff {q : ℕ} {ds : List ℕ} (limit : ∀ d ∈ ds, d < q) :
    LeanCH.AboveDiagonal.RetainedDegrees q ds :=
  fun d hd => ⟨limit d hd, fun _ _ md => above_diagonal_all (md.trans (limit d hd).le)⟩

/-- CH below the diagonal wherever sparse deletions reach the degree-`q` theorem. -/
theorem ch_of_packing_window {n r a h : ℕ} (D : CH.Digraph) (hn : 0 < n)
    (hq : 2 ≤ CH.ceilDiv n r) (below : CH.ceilDiv n r ≤ r)
    (time : a * (h + 1) ≤ CH.ceilDiv n r) (size : n < a + 2 ^ h)
    (window : n ≤ CH.ceilDiv n r ^ 2 + (a + 1) * (r - CH.ceilDiv n r))
    (loopless : CH.Loopless D n) (degree : CH.MinOutdegreeAtLeast D n r) :
    CH.HasDirectedCycleAtMost D n (CH.ceilDiv n r) := by
  let q := CH.ceilDiv n r
  by_contra missing
  have bound := RowPacking.iterated_order hq (by omega : 0 < q)
    (noHost_of_le_cutoff (le_refl q)) time (r-q) (qfree_of_noShort loopless missing)
    (show (range n).Nonempty from ⟨0, mem_range.mpr hn⟩)
    (fun x hx => by
      rw [show q + (r-q) = r by dsimp [q]; omega]
      exact Compose.FloorSix.out_card degree (mem_range.mp hx))
    (by simpa only [card_range] using size)
  rw [card_range] at bound
  change n ≤ q ^ 2 + (a+1) * (r-q) at window
  rw [pow_two] at window
  exact bound.not_ge window

end LeanCH.Results

/-- info: 'LeanCH.BR.RowPacking.exists_sparse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.BR.RowPacking.exists_sparse
/-- info: 'LeanCH.Results.ch_of_packing_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Results.ch_of_packing_window

import checkpoints.laws_external_20261130.results.ext_next_return

namespace LeanCH.BR.ExtFlatTerminalDonors
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ClaudeLawS6

/-- In an acyclic shell a terminal cut preserves every old head of every
selected row. A row that misses a successor therefore pays one unit more
than the width shortfall. -/
theorem donors {D : CH.Digraph} {V : Finset ℕ} {u q r m b f delta a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (mq : m + 2 ≤ q) (small : (bfs D V u (m + 1)).card ≤ q)
    (width : (bfs D V u (m + 2)).card + delta ≤ r) (positive : 1 ≤ delta)
    (bigger : delta + 1 ≤ b) (br : b ≤ r) (f1 : 1 ≤ f)
    (fw : f ≤ (bfs D V u (m + 1)).card) (fit : (bfs D V u (m + 1)).card + b ≤ r + f)
    (ch : ExtRowInduction.CHdegAt q b)
    (bill : (puncture D V u m).card + f + f*(b - (delta + 1)) + a ≤ q * b + 1) :
    ∃ G ⊆ bfs D V u (m+1), a ≤ G.card ∧
      ∀ x ∈ G, ∀ z ∈ bfs D V u (m+2), D x z=true := by
  classical
  let P := puncture D V u m
  let W := bfs D V u (m+1)
  let N := bfs D V u (m+2)
  have wv : W ⊆ V := bfs_sub hu _
  obtain ⟨S,sw,sc,_,spill⟩ := ExtWideSegment.cheap_segment (by omega : 1 ≤ q)
    (free.mono_set wv) (by change W.card ≤ q at small; omega) f fw
  have kept (x : ℕ) (xs : x ∈ S) (y : ℕ) (yw : y ∈ W) (edge : D x y=true) : y ∈ S := by
    by_contra no
    have nonzero := card_pos.mpr (show (outN D (W \ S) x).Nonempty from
      ⟨y,mem_outN.mpr ⟨mem_sdiff.mpr ⟨yw,no⟩,edge⟩⟩)
    have le := Finset.single_le_sum (f := fun z => (outN D (W \ S) z).card)
      (fun _ _ => Nat.zero_le _) xs
    change W.card ≤ q at small
    omega
  let Z := P ∪ S
  let G := S.filter fun x => ∀ z ∈ N, D x z=true
  have cover (x : ℕ) (xs : x ∈ S) : outN D V x ⊆ outN D Z x ∪ outN D N x := by
    intro y yo
    have xp : x ∈ puncture D V u (m+1) := by rw [puncture_succ]; exact mem_union_right _ (sw xs)
    have step := puncture_step (k := m+1) free hu mq xp yo
    rw [puncture_succ (k := m+1),puncture_succ (k := m)] at step
    rcases mem_union.mp step with old | fresh
    · rcases mem_union.mp old with yp | yw
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ yp,(mem_outN.mp yo).2⟩)
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ (kept x xs y yw (mem_outN.mp yo).2),
          (mem_outN.mp yo).2⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨fresh,(mem_outN.mp yo).2⟩)
  have size (x : ℕ) (xs : x ∈ S) : r ≤ (outN D Z x).card+(outN D N x).card :=
    (degree x (wv (sw xs))).trans ((card_le_card (cover x xs)).trans (card_union_le _ _))
  have fresh (x : ℕ) : outN D N x ⊆ N := fun _ hy => (mem_outN.mp hy).1
  change N.card+delta ≤ r at width
  have old (x : ℕ) (xs : x ∈ S) : delta ≤ (outN D Z x).card := by
    have := size x xs
    have := card_le_card (fresh x)
    omega
  have lower := ExtNextReturn.cut_cost (H := ∅) (p := 0) free hu degree mq (d := b)
    (by intro j j1 jl v vm vn; simpa [outN] using br) (by omega) f1
    (empty_subset _) rfl (by simp) S sw sc fit ch
    (fun x xs => by simpa [P,Z] using positive.trans (old x xs))
  simp only [Nat.sub_zero,sdiff_empty] at lower
  change q*b < P.card+f+∑ x ∈ S, (b-(outN D Z x).card) at lower
  have bound (x : ℕ) (xs : x ∈ S) :
      b-(outN D Z x).card ≤ b-(delta+1)+(if x ∈ G then 1 else 0) := by
    have minimum := old x xs
    split
    · omega
    next absent =>
      have proper : outN D N x ≠ N := by
        intro eq
        apply absent
        exact mem_filter.mpr ⟨xs,fun z zn => (mem_outN.mp (eq.symm ▸ zn)).2⟩
      have few := card_lt_card (ssubset_of_subset_of_ne (fresh x) proper)
      have := size x xs
      omega
  have total := sum_le_sum bound
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),sc,←card_filter] at total
  have gs := card_le_card (show S.filter (fun x => x ∈ G) ⊆ G from fun _ hx => (mem_filter.mp hx).2)
  change P.card+f+f*(b-(delta+1))+a ≤ q*b+1 at bill
  exact ⟨G,(filter_subset _ _).trans sw,by omega,fun _ xg => (mem_filter.mp xg).2⟩

#print axioms donors
end LeanCH.BR.ExtFlatTerminalDonors

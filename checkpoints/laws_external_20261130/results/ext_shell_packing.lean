import checkpoints.laws_external_20261130.results.ext_one_rise_gap
import checkpoints.laws_external_20261130.results.ext_row_wide_discount

namespace LeanCH.BR.ExtShellPacking
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6

/-- A deleted shell can cost heads only at its own layer and its preceding
layer when later vertices cannot return to it. Add all saved vertices, but
charge each row only the two deletions it can see. -/
theorem packed_wide_floor {D : CH.Digraph} {V chosen : Finset ℕ} {H : ℕ → Finset ℕ}
    {u q r k d h e : ℕ} (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (kq : k + 2 ≤ q)
    (early : ∀ i ∈ chosen, 1 ≤ i ∧ i < k) (loc : ∀ i ∈ chosen, H i ⊆ bfs D V u i)
    (later : ∀ i ∈ chosen, ∀ j, i < j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H i, D v x ≠ true)
    (loss : ∀ j, 1 ≤ j → j < k → d + (if j ∈ chosen then (H j).card else 0)
                              + (if j + 1 ∈ chosen then (H (j + 1)).card else 0) ≤ r)
    (d1 : 1 ≤ d) (h1 : 1 ≤ h) (top : (bfs D V u (k + 1)).card ≤ 2 * q)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (∑ i ∈ chosen, (H i).card) + h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let U := chosen.biUnion H
  let piece := fun i => if i ∈ chosen then H i else ∅
  have room {i} (ii : i ∈ chosen) {x} (hx : x ∈ H i) := loc i ii hx
  have size : U.card=∑ i ∈ chosen, (H i).card :=
    card_biUnion (fun i hi j hj ne => (bfs_disj (D := D) (V := V) (u := u) i j ne).mono (loc i hi) (loc j hj))
  apply ExtRowWideDiscount.row_floor (H := U) free hu deg kq _ d1 h1 allow _ size _ top keep fit ch bill
  · intro j lo hi v vj _
    have sub : outN D U v ⊆ piece j ∪ piece (j+1) := by
      intro x xo
      obtain ⟨xu,arc⟩ := mem_outN.mp xo
      obtain ⟨i,ii,xi⟩ := mem_biUnion.mp xu
      have low : j ≤ i := by
        by_contra! bad
        exact later i ii j bad (by omega) v vj x xi arc
      have xl := room ii xi
      have xv := bfs_sub hu i xl
      obtain ⟨t,tj,xt⟩ := bfs_step free hu j lo (by omega) v vj x (mem_outN.mpr ⟨xv,arc⟩)
      have eq : t=i := by
        by_contra ne
        exact disjoint_left.mp (bfs_disj t i ne) xt xl
      rcases (show i=j ∨ i=j+1 by omega) with rfl | rfl
      · exact mem_union_left _ (by simpa [piece,ii] using xi)
      · exact mem_union_right _ (by simpa [piece,ii] using xi)
    have lim := (card_le_card sub).trans (card_union_le _ _)
    have counts (i : ℕ) : (piece i).card=(if i ∈ chosen then (H i).card else 0) := by
      by_cases ii : i ∈ chosen <;> simp [piece,ii]
    rw [counts,counts] at lim
    have := loss j lo hi
    omega
  · intro x hx
    obtain ⟨i,ii,xi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨(early i ii).1,(early i ii).2.le⟩,room ii xi⟩
  · intro j lo hi v vj x xu
    obtain ⟨i,ii,xi⟩ := mem_biUnion.mp xu
    exact later i ii j ((early i ii).2.trans_le lo) hi v vj x xi

/-- The small-top specialization of the same packing inequality. -/
theorem packed_floor {D : CH.Digraph} {V chosen : Finset ℕ} {H : ℕ → Finset ℕ}
    {u q r k d h e : ℕ} (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (kq : k + 2 ≤ q)
    (early : ∀ i ∈ chosen, 1 ≤ i ∧ i < k) (loc : ∀ i ∈ chosen, H i ⊆ bfs D V u i)
    (later : ∀ i ∈ chosen, ∀ j, i < j → j ≤ k + 1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H i, D v x ≠ true)
    (loss : ∀ j, 1 ≤ j → j < k → d + (if j ∈ chosen then (H j).card else 0)
                              + (if j + 1 ∈ chosen then (H (j + 1)).card else 0) ≤ r)
    (d1 : 1 ≤ d) (h1 : 1 ≤ h) (top : (bfs D V u (k + 1)).card ≤ q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (∑ i ∈ chosen, (H i).card) + h + h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  apply packed_wide_floor free hu deg kq early loc later loss d1 h1 (by omega) (Or.inl top) keep fit ch
  omega

/-- Construct every deletion from an acyclic closed set of a BFS layer.
The sizes may vary by layer and adjacent selected layers are allowed. -/
theorem packed_core_wide_floor {D : CH.Digraph} {V chosen : Finset ℕ} {C : ℕ → Finset ℕ} {p : ℕ → ℕ}
    {u q r k d h e : ℕ} (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (kq : k + 2 ≤ q)
    (early : ∀ i ∈ chosen, 1 ≤ i ∧ i < k) (loc : ∀ i ∈ chosen, C i ⊆ bfs D V u i)
    (scale : ∀ i ∈ chosen, (C i).card ≤ q) (sizes : ∀ i ∈ chosen, p i ≤ (C i).card)
    (rows : ∀ i ∈ chosen, ∀ y ∈ C i, outN D V y ⊆ C i ∪ bfs D V u (i + 1))
    (after : ∀ i ∈ chosen, (bfs D V u (i + 1)).card ≤ r)
    (time : ∀ i ∈ chosen, p i + (k - i) + 1 ≤ q)
    (loss : ∀ j, 1 ≤ j → j < k → d + (if j ∈ chosen then p j else 0)
                              + (if j + 1 ∈ chosen then p (j + 1) else 0) ≤ r)
    (d1 : 1 ≤ d) (h1 : 1 ≤ h) (top : (bfs D V u (k + 1)).card ≤ 2 * q)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (∑ i ∈ chosen, p i) + h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  have pick (i : ℕ) : ∃ H : Finset ℕ, i ∈ chosen → H ⊆ C i ∧ H.card=p i ∧
      ∀ j, i<j → j ≤ k+1 → ∀ v ∈ bfs D V u j, ∀ x ∈ H, D v x ≠ true := by
    by_cases ii : i ∈ chosen
    · obtain ⟨H,hc,hp,blind⟩ := ExtFirstShellDiscount.protected_in_core free hu deg (loc i ii)
        (free.mono_set ((loc i ii).trans (bfs_sub hu _))) (by omega) (scale i ii) (sizes i ii)
        (rows i ii) (after i ii)
      refine ⟨H,fun _ => ⟨hc,hp,?_⟩⟩
      intro j ij jk
      have := time i ii
      exact blind j (by omega) (by omega)
    · exact ⟨∅,fun im => (ii im).elim⟩
  choose H spec using pick
  have price (i : ℕ) : (if i ∈ chosen then (H i).card else 0)=(if i ∈ chosen then p i else 0) := by
    by_cases ii : i ∈ chosen
    · simp [ii,(spec i ii).2.1]
    · simp [ii]
  apply packed_wide_floor (H := H) free hu deg kq early (fun i ii => (spec i ii).1.trans (loc i ii))
    (fun i ii => (spec i ii).2.2) (fun j lo hi => by rw [price,price]; exact loss j lo hi)
    d1 h1 top allow keep fit ch
  simpa only [sum_congr rfl (fun i ii => (spec i ii).2.1)] using bill

/-- The small-top specialization of the same packing inequality. -/
theorem packed_core_floor {D : CH.Digraph} {V chosen : Finset ℕ} {C : ℕ → Finset ℕ} {p : ℕ → ℕ}
    {u q r k d h e : ℕ} (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (kq : k + 2 ≤ q)
    (early : ∀ i ∈ chosen, 1 ≤ i ∧ i < k) (loc : ∀ i ∈ chosen, C i ⊆ bfs D V u i)
    (scale : ∀ i ∈ chosen, (C i).card ≤ q) (sizes : ∀ i ∈ chosen, p i ≤ (C i).card)
    (rows : ∀ i ∈ chosen, ∀ y ∈ C i, outN D V y ⊆ C i ∪ bfs D V u (i + 1))
    (after : ∀ i ∈ chosen, (bfs D V u (i + 1)).card ≤ r)
    (time : ∀ i ∈ chosen, p i + (k - i) + 1 ≤ q)
    (loss : ∀ j, 1 ≤ j → j < k → d + (if j ∈ chosen then p j else 0)
                              + (if j + 1 ∈ chosen then p (j + 1) else 0) ≤ r)
    (d1 : 1 ≤ d) (h1 : 1 ≤ h) (top : (bfs D V u (k + 1)).card ≤ q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (∑ i ∈ chosen, p i) + h + h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  apply packed_core_wide_floor free hu deg kq early loc scale sizes rows after time loss d1 h1 (by omega) (Or.inl top) keep fit ch
  omega

#print axioms packed_wide_floor
#print axioms packed_core_wide_floor
#print axioms packed_floor
#print axioms packed_core_floor
end LeanCH.BR.ExtShellPacking


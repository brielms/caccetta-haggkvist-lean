import checkpoints.laws_external_20261130.results.ext_shell_packing
import checkpoints.laws_external_20261130.results.ext_tail_vector

namespace LeanCH.BR.ExtShellPacking
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6 ExtTailVector

/-- Number of vertices that can be taken from a raw shell using only widths.
The root is excluded from the preceding order. -/
def capacity (q r i earlier previous width : ℕ) : ℕ :=
  if i=1 then width else width-closureCap q r earlier previous width (certifiedDegrees q r)

/-- Instantiate the packing from BFS widths, with no supplied cores or arcs. -/
theorem bfs_packed_wide_floor {D : CH.Digraph} {V chosen : Finset ℕ} {p : ℕ → ℕ}
    {u q r k d h e : ℕ} (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (rq : r ≤ q) (kq : k + 2 ≤ q)
    (early : ∀ i ∈ chosen, 1 ≤ i ∧ i < k)
    (small : ∀ i ∈ chosen, (bfs D V u i).card ≤ q)
    (sizes : ∀ i ∈ chosen, p i ≤ capacity q r i (puncture D V u (i - 2)).card
        (bfs D V u (i - 1)).card (bfs D V u i).card)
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
  let L := bfs D V u
  let C := fun i => if i=1 then L i else Yc D V L i
  have sub (i : ℕ) : C i ⊆ L i := by
    by_cases one : i=1
    · simp [C,one]
    · simp only [C, ite_eq_right one]; exact sdiff_subset
  apply packed_core_wide_floor (C := C) free hu deg kq early (fun i _ => sub i)
    (fun i ii => (card_le_card (sub i)).trans (small i ii)) _ _ after time loss d1 h1 top allow keep fit ch bill
  · intro i ii
    have num := sizes i ii
    by_cases one : i=1
    · simpa [C,L,one,capacity] using num
    · obtain ⟨i1,ik⟩ := early i ii
      have cap := certified_closure_cap (k := i-2) free hu (by omega) rq deg
      have restore : i-2+2=i := by omega
      have pred : i-2+1=i-1 := by omega
      rw [restore,pred] at cap
      have cut := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := i))
      simp only [capacity,ite_eq_right one] at num
      change (Tl D V L i).card ≤ _ at cap
      change p i ≤ (if i=1 then L i else Yc D V L i).card
      rw [ite_eq_right one]
      change (Yc D V L i).card+(Tl D V L i).card=(L i).card at cut
      change p i ≤ (L i).card - _ at num
      omega
  · intro i ii y yc
    by_cases one : i=1
    · subst i
      simp only [C,ite_eq_left rfl] at yc ⊢
      intro z yz
      obtain ⟨t,two,zt⟩ := bfs_step free hu 1 le_rfl (by omega) y yc z yz
      rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl | rfl | rfl
      · rw [bfs_zero,mem_singleton] at zt
        subst z
        exact (free u 2 (by decide) (by omega) ((bfs_depth 1 y yc).snoc hu (mem_outN.mp yz).2)).elim
      · exact mem_union_left _ zt
      · exact mem_union_right _ zt
    · simp only [C,ite_eq_right one] at yc ⊢
      exact Yc_closed yc

/-- The small-top specialization of the same packing inequality. -/
theorem bfs_packed_floor {D : CH.Digraph} {V chosen : Finset ℕ} {p : ℕ → ℕ}
    {u q r k d h e : ℕ} (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card) (rq : r ≤ q) (kq : k + 2 ≤ q)
    (early : ∀ i ∈ chosen, 1 ≤ i ∧ i < k)
    (small : ∀ i ∈ chosen, (bfs D V u i).card ≤ q)
    (sizes : ∀ i ∈ chosen, p i ≤ capacity q r i (puncture D V u (i - 2)).card
        (bfs D V u (i - 1)).card (bfs D V u i).card)
    (after : ∀ i ∈ chosen, (bfs D V u (i + 1)).card ≤ r)
    (time : ∀ i ∈ chosen, p i + (k - i) + 1 ≤ q)
    (loss : ∀ j, 1 ≤ j → j < k → d + (if j ∈ chosen then p j else 0)
                              + (if j + 1 ∈ chosen then p (j + 1) else 0) ≤ r)
    (d1 : 1 ≤ d) (h1 : 1 ≤ h) (top : (bfs D V u (k + 1)).card ≤ q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (∑ i ∈ chosen, p i) + h + h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  apply bfs_packed_wide_floor free hu deg rq kq early small sizes after time loss d1 h1 (by omega) (Or.inl top) keep fit ch
  omega

#print axioms bfs_packed_wide_floor
#print axioms bfs_packed_floor
end LeanCH.BR.ExtShellPacking


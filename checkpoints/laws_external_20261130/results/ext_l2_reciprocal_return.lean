import checkpoints.laws_external_20261130.results.ext_l2_signed_forward
import checkpoints.laws_external_20261130.results.ext_reach_power

namespace LeanCH.BR.ExtL2ReciprocalReturn
open Finset BRq2 BRq3 ExtTightDipAndWindow ClaudeLawS6 ExtL2SignedForward ExtReachPower

/-- If a returning row misses at most one vertex at the long radius,
it has no internal predecessor. If all rows return, their short routes
to half the shell would force a reciprocal pair. -/
theorem reciprocal_floor {D : CH.Digraph} {V B T : Finset ℕ} {r q t l H : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (ne : B.Nonempty) (size : B.card ≤ q)
    (deg : ∀ z ∈ B, r ≤ (outN D V z).card)
    (long : l+2 ≤ q) (short : 2*(t+1) ≤ q) (half : 2*H ≤ B.card)
    (land : ∀ z ∈ B, ¬outN D V z ⊆ B ∪ T →
      ∃ x ∈ V, D z x=true ∧ missed D V x l B ≤ 1 ∧ missed D V x t B ≤ H) :
    r ≤ T.card := by
  classical
  let N := B.filter (fun z => outN D V z ⊆ B ∪ T)
  by_cases nn : N.Nonempty
  · obtain ⟨z,zn,sink⟩ := exists_sink (free.mono_set ((filter_subset _ _).trans bv)) nn
      ((card_le_card (show N ⊆ B from filter_subset _ _)).trans size)
    obtain ⟨zb,closed⟩ := mem_filter.mp zn
    apply (deg z zb).trans (card_le_card ?_)
    intro y yo
    rcases mem_union.mp (closed yo) with yb | yt
    · by_cases yc : outN D V y ⊆ B ∪ T
      · exact (sink y (mem_filter.mpr ⟨yb,yc⟩) (mem_outN.mp yo).2).elim
      obtain ⟨x,xv,yx,one,_⟩ := land y yb yc
      exact (isolated_return free bv xv yb yx long one z zb (mem_outN.mp yo).2).elim
    exact yt
  obtain ⟨z,zb,cap⟩ := power_two_traversals free short ne
  have raw : ¬outN D V z ⊆ B ∪ T := fun escape => nn ⟨z,mem_filter.mpr ⟨zb,escape⟩⟩
  obtain ⟨x,xv,zx,_,bound⟩ := land z zb raw
  have inc : B ∩ ball D V x t ⊆ outN (power D V (t+1)) B z := by
    intro y yh
    obtain ⟨yb,hit⟩ := mem_inter.mp yh
    obtain ⟨_,m,mt,path⟩ := mem_ball.mp hit
    have route : Walk D V z y (m+1) := .step xv zx path
    have neq : z≠y := by
      rintro rfl
      exact free z _ (by omega) (by omega) route
    exact mem_outN.mpr ⟨yb,by simpa [power] using ⟨neq,m+1,by omega,by omega,route⟩⟩
  have sum := card_sdiff_add_card_inter B (ball D V x t)
  have count := card_le_card inc
  unfold missed at bound
  omega

/-- At terminal excess zero, a violation must have a small intervening
core or a returning row with no head in any earlier clean core. -/
theorem zero_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ} (E : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ a ∈ V, r ≤ (outN D V a).card)
    (r6 : 6 ≤ r) (rq : r ≤ q) (k1 : 1 ≤ k)
    (room : 2*(k+2) ≤ q ∨ (2*(k+1) ≤ q ∧ (bfs D V u 1).card ≤ r))
    (account : ∀ i<k, E i+(bfs D V u (i+1)).card=E (i+1)+r)
    (history : ∀ i ≤ k, E i ≤ 1) (terminal : E k=0)
    (floors : ∀ i, 2 ≤ i → i < k → E i+(r-1)/2 < (Yc D V (bfs D V u) i).card)
    (landings : ∀ z ∈ bfs D V u k, ¬outN D V z ⊆ bfs D V u k ∪ bfs D V u (k+1) →
      ∃ j, 1 ≤ j ∧ j < k ∧ ∃ x ∈ Yc D V (bfs D V u) j, D z x=true) :
    r ≤ (bfs D V u (k+1)).card := by
  classical
  let L := bfs D V u
  let H := (r-1)/2
  have width (i : ℕ) (pos : 1 ≤ i) (ik : i ≤ k) : (L i).card ≤ r+E i := by
    obtain ⟨p,ep⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
    subst i
    have a := account p (by omega)
    change E p+(L (p+1)).card=E (p+1)+r at a
    change (L (p+1)).card ≤ r+E (p+1)
    omega
  have earlier := account (k-1) (by omega)
  rw [show k-1+1=k by omega,terminal] at earlier
  have hist := history (k-1) (by omega)
  change E (k-1)+(L k).card=0+r at earlier
  have ne : (L k).Nonempty := card_pos.mp (by omega)
  apply reciprocal_floor (B := L k) (t := q/2-1) (l := q-2) (H := H) free (bfs_sub hu _) ne
    (by omega) (fun z zb => deg z (bfs_sub hu _ zb)) (by omega) (by omega) (by dsimp [H]; omega)
  intro z zb raw
  obtain ⟨j,j1,jk,x,xc,zx⟩ := landings z zb raw
  have xa := (show Yc D V L j ⊆ L j from sdiff_subset) xc
  refine ⟨x,bfs_sub hu j xa,zx,?_⟩
  let n := k-(j+1)
  have eqk : j+1+n=k := by dsimp [n]; omega
  have wj := width j j1 (by omega)
  have hj := history j (by omega)
  have sub := card_le_card (show Yc D V L j ⊆ L j from sdiff_subset)
  have get (C a : ℕ) (ch : C ≤ H) (time : n ≤ a)
      (capacity : (Yc D V L j).card ≤ (C+1)*(a-n)) : missed D V x a (L k) ≤ C := by
    have bound := landing (u := u) (n := n) (t := a-n) (C := C) E free hu deg rq (by omega)
      xc wj (by change (L j).card ≤ q+1; omega) capacity (account j jk)
      (fun h hh => account (j+1+h) (by omega))
      (fun h hh => by
        have a := width (j+1+h) (by omega) (by omega)
        have b := history (j+1+h) (by omega)
        change (L (j+1+h)).card ≤ q+1
        omega)
      (fun h hh => by have f := floors (j+1+h) (by omega) (by omega); change E (j+1+h)+H < _ at f; omega)
    rw [eqk,terminal,Nat.sub_add_cancel time] at bound
    simpa [L] using bound
  constructor
  · apply get 1 (q-2) (by dsimp [H]; omega) (by omega)
    omega
  · apply get H (q/2-1) le_rfl (by omega)
    by_cases clock : 3 ≤ q/2-1-n
    · have enough := Nat.mul_le_mul_left (H+1) clock
      dsimp [H] at enough ⊢
      omega
    have jj : j=1 := by omega
    have base : (bfs D V u 1).card ≤ r := by omega
    have wa : (L j).card ≤ r := by simpa [jj,L] using base
    have clock : 2 ≤ q/2-1-n := by omega
    have enough := Nat.mul_le_mul_left (H+1) clock
    dsimp [H] at enough ⊢
    omega

#print axioms reciprocal_floor
/-- info: 'LeanCH.BR.ExtL2ReciprocalReturn.zero_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zero_floor
end LeanCH.BR.ExtL2ReciprocalReturn


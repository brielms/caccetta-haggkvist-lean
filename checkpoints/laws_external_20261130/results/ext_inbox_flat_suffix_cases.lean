import checkpoints.laws_external_20261130.results.ext_inbox_flat_suffix_order
import checkpoints.laws_external_20261130.results.ext_capstone_degree

namespace LeanCH.BR.ExtInboxFlatSuffix
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtRowInduction

/-- Any first failure on the strip with slack at least three has strictly
positive area before the last two endpoint indices. The two endpoint excesses
x,e and the allowance a are free. Only degree-three and degree-four CH enter. -/
theorem flat_until_last_two {D : CH.Digraph} {V : Finset ℕ} {u q r k x e a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hr : 5 ≤ r) (slack : r + 3 ≤ q) (k2 : 2 ≤ k) (time : k + 2 ≤ q)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    (pen : (bfs D V u k).card = r + x) (top : (bfs D V u (k + 1)).card + x = r + e)
    (prev : (puncture D V u k).card = r * k + x)
    (terminal : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (three : CHdegAt q 3) (four : CHdegAt q 4) :
    r ≤ (bfs D V u (k+2)).card+e+a := by
  classical
  by_contra! fail
  have endFlat : ∀ i, 1 ≤ i → i ≤ k-1 → (bfs D V u i).card = r :=
    fun i lo hi => flat i lo (by omega)
  have KJ : k+1-(k-1)=2 := by omega
  have JJ : k-(k-1)=1 := by omega
  by_cases big : 3 ≤ e
  · have h := suffix_order (J := k-1) (K := k+1) free hu deg (by omega) (by omega)
      (by omega) (by omega) (by omega) endFlat terminal (show (bfs D V u (k+2)).card+4 ≤ r by omega) four
    rw [KJ] at h
    omega
  by_cases eq : e=2
  · have h := suffix_order (J := k-1) (K := k+1) free hu deg (by omega) (by omega)
      (by omega) (by omega) (by omega) endFlat terminal (show (bfs D V u (k+2)).card+3 ≤ r by omega) three
    rw [KJ] at h
    omega
  by_cases decline : e < x
  · by_cases narrow : r+x ≤ q
    · have t := one_top (k := k-1) free hu deg (by omega) (by omega) (by omega)
        (by omega) endFlat (by rwa [show k-1+1=k by omega,pen])
      rw [show k-1+2=k+1 by omega] at t
      omega
    have h := suffix_order (J := k-1) (K := k) free hu deg (by omega) (by omega)
      (by omega) (by omega) (by omega) endFlat prev (show (bfs D V u (k+1)).card+3 ≤ r by omega) three
    rw [JJ] at h
    omega
  by_cases xzero : x=0
  · have f : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card=r := by
      intro i lo hi
      by_cases ik : i=k
      · subst i; omega
      · exact flat i lo (by omega)
    have floor := one_top free hu deg (by omega) (by omega) (by omega) time f (by omega)
    omega
  have ux : x=1 := by omega
  have ue : e=1 := by omega
  have sizes (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ k+1) (diff : i ≠ k) :
      (bfs D V u i).card=r := by
    by_cases past : i=k+1
    · subst i; omega
    · exact flat i lo (by omega)
  have pred (i : ℕ) (ip : 1 ≤ i) (_ik : i ≤ k+1) (z : ℕ) (zm : z ∈ bfs D V u i) :
      ∃ p ∈ bfs D V u (i-1), D p z=true := by
    by_cases first : i=1
    · subst i
      obtain ⟨p,path,_,edge⟩ := (bfs_depth 1 z zm).unsnoc
      have ep := BRq3.walk_zero path
      exact ⟨p,by simp [bfs_zero,← ep],edge⟩
    · exact ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ i-1)
        (by rwa [show i-1+1=i by omega])
  have floor := ClaudeLawS2.unit_payment (q := q) (m := k) (k := k+1)
    (bfs D V u) free (bfs_sub hu) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun i _ => bfs_depth i) sizes (by omega)
    (fun i _ _ v vm => deg v (bfs_sub hu i vm))
    (fun i ip ik => bfs_step free hu i ip (by omega)) pred
  change r ≤ (bfs D V u (k+2)).card at floor
  omega

#print axioms flat_until_last_two

/-- The actual signed prefix in a first-failure context spends at least one
unit before k. Its smaller-degree inputs are the closed degree 3 and 4 laws. -/
theorem positive_charged_area {D : CH.Digraph} {V : Finset ℕ} {u q r k a : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hr : 5 ≤ r) (slack : r + 3 ≤ q) (k2 : 2 ≤ k) (time : k + 2 ≤ q)
    (X : ℕ → ℕ) (count : ∀ i, i ≤ k + 1 → (puncture D V u i).card = r * i + X i)
    (fail : (bfs D V u (k + 2)).card + X (k + 1) + a < r) :
    0 < ∑ i ∈ range k, X i := by
  classical
  by_contra! empty
  have zero (i : ℕ) (ik : i < k) : X i=0 := by
    have pay := single_le_sum (f := X) (fun _ _ => Nat.zero_le _) (mem_range.mpr ik)
    omega
  have step (i : ℕ) (ik : i ≤ k) :
      X i+(bfs D V u (i+1)).card = r+X (i+1) := by
    have b : (puncture D V u (i+1)).card = (puncture D V u i).card+(bfs D V u (i+1)).card := by
      rw [puncture_card,puncture_card,sum_Icc_succ_top (by omega)]
    rw [count (i+1) (by omega),count i (by omega),Nat.mul_succ] at b
    omega
  have predecessor (i : ℕ) (lo : 1 ≤ i) (ik : i ≤ k) :
      (bfs D V u i).card = r+X i := by
    have s := step (i-1) (by omega)
    rw [show i-1+1=i by omega,zero (i-1) (by omega)] at s
    simpa using s
  apply fail.not_ge
  exact flat_until_last_two free hu deg hr slack k2 time
    (fun i ip ik => by rw [predecessor i ip ik.le,zero i ik,Nat.add_zero])
    (predecessor k (by omega) le_rfl) (by have := step k le_rfl; omega)
    (count k (by omega)) (count (k+1) le_rfl)
    (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
    (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))

#print axioms positive_charged_area
end LeanCH.BR.ExtInboxFlatSuffix

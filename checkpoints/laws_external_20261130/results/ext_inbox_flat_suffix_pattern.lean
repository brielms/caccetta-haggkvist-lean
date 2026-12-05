import checkpoints.laws_external_20261130.results.ext_inbox_flat_suffix_cases

namespace LeanCH.BR.ExtInboxFlatSuffixPattern
open Finset BRq2 BRq3 ShapeClimbDead ShapeClimbX ExtTightDipAndWindow ExtMarkedPuncture
open ExtRowInduction ExtInboxFlatSuffix

private def Fits (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := fun i => slot ws last (i-1)
  let P := fun i => ∑ j ∈ Icc 1 i, w j
  let flat := fun J => ∀ j ∈ Icc 1 J, w j=r
  3 ≤ r ∧ ∃ K ∈ Icc 1 ws.length, K+1 ≤ q ∧ w (K+1)<r ∧
    ((2 ≤ K ∧ r+2 ≤ q ∧ flat (K-1) ∧ w K ≤ q) ∨
    (let d := min (r-1) (r-w (K+1))
     let e := P K-r*K
     r*K ≤ P K ∧ ∃ J ∈ Icc 1 K, r+(K-J)+1 ≤ q ∧ flat J ∧ r*(K-J+1)+e ≤ q*d) ∨
    (let k := K-1
     let x := P k-r*k
     let e := P K-r*K
     5 ≤ r ∧ r+3 ≤ q ∧ 2 ≤ k ∧ flat (k-1) ∧
       r*k ≤ P k ∧ r*K ≤ P K ∧ w k=r+x ∧ w K+x=r+e ∧ w (K+1)+e<r))

private instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Fits q r ws last) := by
  unfold Fits
  infer_instance

def suffixPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Fits q r ws last)

/-- Each finite word rejected by suffixPat contradicts its graph realization,
including when the final slot is only an upper bound for the successor. -/
theorem suffixPat_sound {q r : ℕ} (ind : ∀ d, 1 ≤ d → d < r → CHdegAt q d) :
    SoundX q r (suffixPat q r) := by
  intro D V u ws last free degree hu _ observed bound hit
  let w := fun i => slot ws last (i-1)
  let P := fun i => ∑ j ∈ Icc 1 i, w j
  obtain ⟨r3,K,km,time,dip,choice⟩ := of_decide_eq_true hit
  obtain ⟨kp,kl⟩ := mem_Icc.mp km
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) : (bfs D V u i).card=w i := by
    have ix : i-1 < ws.length := by omega
    have row := observed (i-1) ix
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [w,slot,List.getD_eq_getElem?_getD,ix]
  have order {i : ℕ} (il : i ≤ ws.length) : (puncture D V u i).card=P i := by
    rw [puncture_card]
    exact sum_congr rfl (fun j jm => exactWidth (mem_Icc.mp jm).1 ((mem_Icc.mp jm).2.trans il))
  have upper : (bfs D V u (K+1)).card ≤ w (K+1) := by
    by_cases obs : K+1 ≤ ws.length
    · exact (exactWidth (by omega) obs).le
    · rw [show K=ws.length by omega]
      simpa [bfs_pos (Nat.succ_ne_zero _),w,slot,List.getD_eq_default] using bound
  have getFlat {J : ℕ} (jl : J ≤ ws.length) (hs : ∀ j ∈ Icc 1 J, w j=r)
      (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ J) : (bfs D V u i).card=r :=
    (exactWidth lo (hi.trans jl)).trans (hs i (mem_Icc.mpr ⟨lo,hi⟩))
  change w (K+1)<r at dip
  rcases choice with top | cut | zero
  · obtain ⟨k2,slack,flat,top⟩ := top
    have next := one_top (k := K-1) free hu degree r3 slack (by omega) (by omega)
      (getFlat (by omega) flat) (by rw [show K-1+1=K by omega,exactWidth kp kl]; exact top)
    rw [show K-1+2=K+1 by omega] at next
    omega
  · obtain ⟨nonneg,J,jm,clock,flat,cheap⟩ := cut
    obtain ⟨jp,jk⟩ := mem_Icc.mp jm
    let d := min (r-1) (r-w (K+1))
    let e := P K-r*K
    change r*K ≤ P K at nonneg
    change r*(K-J+1)+e ≤ q*d at cheap
    exact cheap.not_gt (suffix_order free hu degree (by omega) jp jk time clock
      (getFlat (by omega) flat) (show (puncture D V u K).card=r*K+e by rw [order kl]; dsimp [e]; omega)
      (show (bfs D V u (K+1)).card+d ≤ r by dsimp [d]; omega)
      (ind d (by dsimp [d]; omega) (by dsimp [d]; omega)))
  · obtain ⟨r5,slack,k2,flat,lo1,lo2,w1,w2,fail⟩ := zero
    let k := K-1
    let x := P k-r*k
    let e := P K-r*K
    have eq : k+1=K := by dsimp [k]; omega
    change r*k ≤ P k at lo1
    change r*K ≤ P K at lo2
    change w k=r+x at w1
    change w K+x=r+e at w2
    change w (K+1)+e<r at fail
    change 2 ≤ k at k2
    have klen : k ≤ ws.length := by omega
    have floor := flat_until_last_two (k := k) (x := x) (e := e) (a := 0) free hu degree
      r5 slack k2 (by omega) (fun i ip ik => getFlat (by omega : k-1 ≤ ws.length) flat i ip (by omega))
      ((exactWidth (by omega) klen).trans w1)
      (by rw [eq,exactWidth kp kl]; exact w2)
      (by rw [order klen]; dsimp [x]; omega)
      (by rw [eq,order kl]; dsimp [e]; omega)
      (ind 3 (by decide) (by omega)) (ind 4 (by decide) (by omega))
    rw [show k+2=K+1 by omega] at floor
    omega

#print axioms suffixPat_sound
end LeanCH.BR.ExtInboxFlatSuffixPattern

import checkpoints.laws_external_20261130.results.ext_inbox_joint_level

namespace LeanCH.BR.ExtInboxPrefixWindow
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtInboxWindowPeak
open DotTwoPassShellTransport (layer)

def width (ws : List ℕ) (i : ℕ) := ws.getD (i-1) 0
def mass (ws : List ℕ) (j : ℕ) := ∑ i ∈ range j, ws.getD i 0

def requiredC (r : ℕ) :=
  let n := Nat.sqrt (2*r)
  if 2*r ≤ n*(n+1) then n else n+1

def peak (r : ℕ) (ws : List ℕ) :=
  ((List.range (ws.length+1)).map fun i => mass ws i - r*i).foldl max 0

def paid (q r K C T : ℕ) : Prop :=
  3 ≤ r ∧ K+1 ≤ q ∧ 2*r ≤ C*(C+1) ∧ C+T ≤ r ∧ r+T+1 ≤ q ∧ K-2+C+2*T ≤ q

instance (q r K C T : ℕ) : Decidable (paid q r K C T) := by unfold paid; infer_instance

def PeakBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let T := peak r ws
  last < r ∧
  paid q r (ws.length+1) (requiredC r) T ∧ Prices q r T ∧
  ∀ j : Fin (ws.length+1), mass ws j.val ≤ r*j.val+T

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (PeakBlock q r ws last) := by
  unfold PeakBlock Prices; infer_instance

def RunBlock (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  last < r ∧
  let m := ∑ i ∈ Icc 1 ws.length, (width ws i-r)
  paid q r (ws.length+1) (requiredC r) m ∧
  ∀ B ∈ Icc 1 ws.length, ∀ P ∈ Icc (B+1) ws.length,
    width ws B=r → (∀ i ∈ Icc (B+1) P, r < width ws i) →
    let s := ∑ i ∈ Icc B P, (width ws i-r)
    ((r+s+max 1 (P-B-1) ≤ q ∨ 5 ≤ r ∧ P=B+3 ∧ r+s+1 ≤ q) ∨ 11 ≤ r ∧ P=B+4 ∧ r+s+1 ≤ q)

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (RunBlock q r ws last) := by
  unfold RunBlock; infer_instance

theorem observed_width {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ}
    (obs : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    {j : ℕ} (j1 : 1 ≤ j) (jl : j ≤ ws.length) : (bfs D V u j).card=width ws j := by
  have h := obs (j-1) (by omega)
  rw [show j-1+1=j by omega] at h
  rw [bfs_pos (by omega)]
  exact h

theorem observed_mass {D : CH.Digraph} {V : Finset ℕ} {u : ℕ} {ws : List ℕ}
    (obs : ∀ i < ws.length, (layer D V (i + 1) u).card = ws.getD i 0)
    {j : ℕ} (jl : j ≤ ws.length) : (puncture D V u j).card=mass ws j := by
  induction j with
  | zero => simp [mass,puncture]
  | succ j ih =>
    rw [ExtFloorDepth.next_card,ih (by omega),bfs_pos (by omega),obs j (by omega)]
    simp [mass,sum_range_succ]

def windowRule (q r : ℕ) (ws : List ℕ) (last : ℕ) : Bool :=
  decide (PeakBlock q r ws last) || decide (RunBlock q r ws last)

theorem windowRule_sound (q r : ℕ) : ShapeClimbX.SoundX q r (windowRule q r) := by
  intro D V u ws last free deg hu root obs bound hit
  have first : (bfs D V u 1).card=r := by
    have q1 : 1 ≤ q := by
      rcases Bool.or_eq_true_iff.mp hit with h|h
      · have h' := of_decide_eq_true h
        exact (show 1 ≤ q by have := h'.2.1.2.1; omega)
      · have h' := of_decide_eq_true h
        exact (show 1 ≤ q by have := h'.2.1.2.1; omega)
    rw [bfs_pos one_ne_zero]
    exact ShapeClimbRoot.layer_one_card free q1 hu root
  have ub : (bfs D V u (ws.length+1)).card ≤ last := by simpa [bfs_pos (Nat.succ_ne_zero ws.length)] using bound
  rcases Bool.or_eq_true_iff.mp hit with ph|rh
  · obtain ⟨short,⟨r3,time,tri,fit,slack,clock⟩,prices,uniform⟩ := of_decide_eq_true ph
    have floor := no_dip (K := ws.length+1) free hu deg r3 first time
      (fun j hj => (observed_mass obs (by omega : j ≤ ws.length)).le.trans (uniform ⟨j,hj⟩))
      tri fit slack prices clock (ws.length+1) (by omega) le_rfl
    omega
  · obtain ⟨short,⟨r3,time,tri,fit,slack,clock⟩,runs⟩ := of_decide_eq_true rh
    let M := ∑ i ∈ Icc 1 ws.length, (width ws i-r)
    have equalSum {B P : ℕ} (lo : 1 ≤ B) (hi : P ≤ ws.length) :
        ∑ i ∈ Icc B P, ((bfs D V u i).card-r) = ∑ i ∈ Icc B P, (width ws i-r) := by
      apply sum_congr rfl
      intro i im
      rw [observed_width obs (lo.trans (mem_Icc.mp im).1) ((mem_Icc.mp im).2.trans hi)]
    have allRuns : ExtL1FourRegistered.RunsPay4 (bfs D V u) q r (ws.length+1) := by
      intro B P b1 bp pk flat wide
      have pr : P ≤ ws.length := by omega
      have h := runs B (mem_Icc.mpr ⟨b1,by omega⟩) P (mem_Icc.mpr ⟨by omega,pr⟩)
        ((observed_width obs b1 (by omega)).symm.trans flat)
        (fun i hi => by
          have hr := mem_Icc.mp hi
          rw [← observed_width obs (by omega) (by omega)]
          exact wide i (by omega) hr.2)
      simpa only [equalSum b1 pr] using h
    have sumM : (∑ i ∈ Icc 1 (ws.length+1-1), ((bfs D V u i).card-r)) ≤ M := by
      rw [Nat.add_sub_cancel,equalSum (B := 1) (P := ws.length) le_rfl le_rfl]
    have floor := ExtL1FourRegistered.no_dip_of_four_prices (K := ws.length+1) (X := M)
      free hu deg r3 first time sumM tri fit slack allRuns clock
      (ws.length+1) (by omega) le_rfl
    omega

/-- Test the actual successor of each proper prefix. The full prefix uses
the upper bound supplied by the caller. -/
def closePrefixes (rule : List ℕ → ℕ → Bool) (ws : List ℕ) (last : ℕ) : Bool :=
  rule ws last || decide (∃ i : Fin ws.length, rule (ws.take i.val) (ws.getD i.val 0)=true)

theorem closePrefixes_sound {q r : ℕ} {rule : List ℕ → ℕ → Bool} (sound : ShapeClimbX.SoundX q r rule) :
    ShapeClimbX.SoundX q r (closePrefixes rule) := by
  intro D V u ws last free deg hu root obs bound hit
  rcases Bool.or_eq_true_iff.mp hit with direct|older
  · exact sound D V u ws last free deg hu root obs bound direct
  obtain ⟨i,old⟩ := of_decide_eq_true older
  have len : (ws.take i.val).length=i.val := by simp
  apply sound D V u (ws.take i.val) (ws.getD i.val 0) free deg hu root _ _ old
  · intro j hj
    have ji : j < i.val := by omega
    rw [obs j (ji.trans i.isLt),List.getD_eq_getElem _ _ (ji.trans i.isLt),List.getD_eq_getElem _ _ hj]
    simp
  · rw [len,obs i.val i.isLt]

/-- info: 'LeanCH.BR.ExtInboxPrefixWindow.windowRule_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms windowRule_sound
/-- info: 'LeanCH.BR.ExtInboxPrefixWindow.closePrefixes_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms closePrefixes_sound
end LeanCH.BR.ExtInboxPrefixWindow

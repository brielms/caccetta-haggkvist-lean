import checkpoints.above_diagonal.DPFloor

namespace LeanCH.AboveDiagonal
open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-- A retained jump of size `d` already pays the largest possible DP step.
After that jump every transition has its exceptional flag set to false,
so the iteration can use auxiliary degree `d + 1` independently of `r`. -/
private theorem raw_of_retained_jump {F : CH.Digraph} {U : Finset ℕ} {z q r d a t : ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (pref : ∀ s ≤ min t a, r * s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ a → t * r + d ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d < q) (known : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m) (aq : a ≤ q) :
    dpRawT1 q r d a d t ≤ (puncture F U z a).card := by
  unfold dpRawT1
  split
  next atPrefix => simpa only [Nat.mul_comm] using pref a (by omega)
  next after =>
    have step := dpStep_le_d q d (if 1 ≤ t then (t-1)*r else 0) (t*r) (decide (1 ≤ t))
    dsimp only
    rw [max_eq_right (Nat.add_le_add_left step (t*r))]
    have prev : t*r ≤ (puncture F U z t).card := by
      simpa only [Nat.mul_comm] using pref t (by omega)
    have iter := dpIter_sound (r := d+1) free hz deg d2 (by omega) (by omega)
      (fun m hm ml => known m hm (by omega)) (a-(t+1)) (t+1) (t*r) (t*r+d) false
      (by omega) (fun _ => by simpa using prev) (jump (by omega)) (by omega) (by simp)
    rwa [show t + 1 + (a-(t+1)) = a by omega] at iter

theorem dpMonotone_of_retained_jump {F : CH.Digraph} {U : Finset ℕ} {z q r d a t : ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (pref : ∀ s ≤ min t a, r * s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ a → t * r + d ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dr : d ≤ r) (dq : d < q)
    (known : ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m) (aq : a ≤ q) :
    dpMonotoneT1 q r d a d t ≤ (puncture F U z a).card := by
  induction t with
  | zero => exact raw_of_retained_jump free hz deg pref jump d2 dq known aq
  | succ t ih =>
    apply max_le
    · apply ih (fun s hs => pref s (by omega))
      intro fit
      have bound := pref (t+1) (by omega)
      rw [Nat.mul_succ, Nat.mul_comm r t] at bound
      omega
    · exact raw_of_retained_jump free hz deg pref jump d2 dq known aq

/-- The fixed-cutoff CH inputs used by a list of auxiliary degrees in the layer sum. -/
def RetainedDegrees (q : ℕ) (ds : List ℕ) : Prop :=
  ∀ d ∈ ds, d < q ∧ ∀ m, 1 ≤ m → m ≤ d → CHdegAt q m

end LeanCH.AboveDiagonal

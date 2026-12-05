import checkpoints.laws_external_20261130.results.ext_pair_moments
import checkpoints.laws_external_20261130.results.ext_pair_closed

namespace LeanCH.BR.ExtPairBoundary
open Finset ExtDeepFloor ExtPairSharp ExtPairMoments

/-- Lower bound for k whenever a level survives the existing depth cutoff,
uniform over degrees r ≤ R. -/
def firstDepth (q R : ℕ) := 1+((q+1)/2)*(q/2)/R

def Certificate (q R d t z : ℕ) : Prop :=
  2*R-2 ≤ q ∨
    16 ≤ q ∧ (q-q/2-2 < firstDepth q R ∨ 2 ≤ d ∧ d ≤ (q+1)/2 ∧ 2*d-5 ≤ q ∧ d ≤ firstDepth q R+2 ∧
    1 ≤ t ∧ t ≤ firstDepth q R ∧ 1 ≤ z ∧ z ≤ firstDepth q R ∧
    Moments R (q/2+2) (q-q/2-2) d t z)

instance (q R d t z : ℕ) : Decidable (Certificate q R d t z) := by
  unfold Certificate; infer_instance

private theorem no_high {q r k : ℕ} (deep : K q r < k + 2) (half : k + 2 ≤ q - q / 2) :
    ¬ (r ≤ 3 ∨ q ≤ 6 ∨ 2*r-2 ≤ q) := by
  intro high
  unfold K at deep
  rw [ite_eq_left high] at deep
  omega

private theorem firstDepth_le {q r R k : ℕ} (rq : r ≤ q) (rr : r ≤ R) (q16 : 16 ≤ q)
    (deep : K q r < k + 2) (half : k + 2 ≤ q - q / 2) : firstDepth q R ≤ k := by
  let m := (q+1)/2
  have core := no_high deep half
  have mr : m ≤ r := by dsimp only [m]; omega
  have m4 : 4 ≤ m := by dsimp only [m]; omega
  have q2 : q ≤ 2*m := by dsimp only [m]; omega
  have sq : 2*r-1 ≤ m*m := by
    have prod := Nat.mul_le_mul_right m m4
    omega
  have rest : q-m=q/2 := by dsimp only [m]; omega
  have valid : 2 ≤ m ∧ m ≤ r ∧ 2*m-5 ≤ q ∧ 2*r-1 ≤ m*m :=
    ⟨by omega,mr,by dsimp only [m]; omega,sq⟩
  unfold K at deep
  rw [min_eq_right mr,ite_eq_right core,ite_eq_left valid] at deep
  unfold ExtFloorDepth.depth at deep
  change min (q-q/2) (min q (2+m*(q-m)/r)) < k+2 at deep
  rw [rest] at deep
  have div := Nat.div_le_div_left (a:=m*(q/2)) rr (by omega : 0<r)
  change 1+m*(q/2)/R ≤ k
  omega

/-- The two polynomial checks at R simultaneously certify all smaller
degrees on this cutoff, with d,t,z independent of the level and endpoints. -/
theorem region_of_certificate {q r R d t z : ℕ} (rq : r ≤ q) (rr : r ≤ R)
    (cert : Certificate q R d t z) : PairRegion q r := by
  intro k deep half e x _
  have core := no_high deep half
  rcases cert with high | ⟨q16,branch⟩
  · omega
  have first := firstDepth_le rq rr q16 deep half
  rcases branch with tooDeep|⟨d2,dm,win,dc,t1,tc,z1,zc,score⟩
  · omega
  have dr : d ≤ r := by omega
  refine ⟨⟨d,by omega⟩,d2,by change d ≤ k.val+2; omega,win,?_⟩
  let N := r+e.val-x.val
  have er := e.isLt
  have bound := x.isLt
  have np : 0<N := by dsimp only [N]; omega
  have upper : N ≤ r+e.val := Nat.sub_le _ _
  have ends : (x.val:ℤ)+((N:ℤ)-r)=e.val := by dsimp only [N]; omega
  exact level_margin (N:=N) (x:=x.val) rq rr (by omega) (by omega : k.val ≤ q-q/2-2)
    (by omega : q/2+2 ≤ q-k.val) (tc.trans first) (zc.trans first) t1 z1 d2 np
    upper er ends score

private theorem q_large_moments (q : ℕ) (large : 232 ≤ q) :
    Moments q (q/2+2) (q-q/2-2) (q/4+1) 16 29 := by
  let v := q/4-58
  have casesQ : q=4*v+232 ∨ q=4*v+233 ∨ q=4*v+234 ∨ q=4*v+235 := by dsimp only [v]; omega
  rcases casesQ with h|h|h|h
  all_goals
    have d : q/4+1=v+59 := by omega
    rw [d]
  · rw [show q/2+2=2*v+118 by omega,show q-q/2-2=2*v+114 by omega,h]
    unfold Moments; push_cast; refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Int.natCast_nonneg v,sq_nonneg (v:ℤ)]
  · rw [show q/2+2=2*v+118 by omega,show q-q/2-2=2*v+115 by omega,h]
    unfold Moments; push_cast; refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Int.natCast_nonneg v,sq_nonneg (v:ℤ)]
  · rw [show q/2+2=2*v+119 by omega,show q-q/2-2=2*v+115 by omega,h]
    unfold Moments; push_cast; refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Int.natCast_nonneg v,sq_nonneg (v:ℤ)]
  · rw [show q/2+2=2*v+119 by omega,show q-q/2-2=2*v+116 by omega,h]
    unfold Moments; push_cast; refine ⟨?_,?_,?_,?_⟩ <;> nlinarith only [Int.natCast_nonneg v,sq_nonneg (v:ℤ)]

theorem region_q_ge_232 {q r : ℕ} (rq : r ≤ q) (large : 232 ≤ q) : PairRegion q r := by
  apply region_of_certificate (R:=q) (d:=q/4+1) (t:=16) (z:=29) rq rq
  right
  let m := (q+1)/2
  let d := q/4
  have first : d+1 ≤ firstDepth q q := by
    have l : 2*d ≤ m := by dsimp only [d,m]; omega
    have h : 2*d ≤ q/2 := by dsimp only [d]; omega
    have sum : m+q/2=q := by dsimp only [m]; omega
    have prod : d*q ≤ m*(q/2) := by
      calc
        d*q = d*(m+q/2) := congrArg (d*·) sum.symm
        _ ≤ m*(q/2) := by nlinarith only [Nat.mul_le_mul_right (q/2) l,Nat.mul_le_mul_left m h]
    have div := (Nat.le_div_iff_mul_le (by omega : 0<q)).mpr prod
    change d+1 ≤ 1+m*(q/2)/q; omega
  dsimp only [d] at first
  refine ⟨by omega,Or.inr ?_⟩
  exact ⟨by omega,by omega,by omega,by omega,by decide,by omega,by decide,by omega,q_large_moments q large⟩

theorem exact_diagonal_threshold (b : ℕ) :
    (∀ r, b ≤ r → PairRegion r r) ↔ 232 ≤ b := by
  constructor
  · intro all
    by_contra! h
    exact ExtPairClosed.diagonal_231_fails (all 231 (by omega))
  · intro hb r hr
    exact region_q_ge_232 le_rfl (by omega)

#print axioms region_of_certificate
#print axioms region_q_ge_232
#print axioms exact_diagonal_threshold
end LeanCH.BR.ExtPairBoundary

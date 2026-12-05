import checkpoints.laws_external_20261130.results.ext_pair_sharp

namespace LeanCH.BR.ExtPairMoments
open Finset ExtDeepFloor ExtPairSharp

private theorem linear_sum (c r : ℤ) (t : ℕ) :
    2*(∑ j ∈ range t, (c+r*j))=2*c*t+r*t*((t:ℤ)-1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,Nat.cast_succ]; linarith only [ih]

/-- Use only the last t layers. The linear minorant is allowed to be
negative in the first of those layers. -/
theorem last_layers (H : ℤ) (r k t : ℕ) (tk : t ≤ k) :
    (t:ℤ)*(2*H-(r:ℤ)*((t:ℤ)-1)) ≤ 2*∑ i ∈ range k, ramp H r k (i+1) := by
  let f := fun i => ramp H r k (i+1)
  let c := H-(r:ℤ)*((t:ℤ)-1)
  have part := sum_range_add f (k-t) t
  rw [Nat.sub_add_cancel tk] at part
  have nonneg : 0 ≤ ∑ i ∈ range (k-t), f i :=
    sum_nonneg (fun i _ => le_max_left _ _)
  have small : (∑ j ∈ range t, (c+(r:ℤ)*j)) ≤ ∑ j ∈ range t, f (k-t+j) := by
    apply sum_le_sum
    intro j _
    change c+(r:ℤ)*j ≤ max 0 (H-(r:ℤ)*((k:ℤ)-((k-t+j+1:ℕ):ℤ)))
    apply le_trans _ (le_max_right _ _)
    dsimp only [c]; push_cast [Nat.cast_sub tk]; apply le_of_eq; ring
  change _ ≤ 2*∑ i ∈ range k, f i
  have eq := linear_sum c r t
  dsimp only [c] at eq
  linarith only [part,nonneg,small,eq]

/-- A single completion degree gives a quadratic gain for small final
excess, or a height exceeding the second uniform threshold. -/
theorem height_cases {q r k e N d a R : ℕ} (rq : r ≤ q) (rr : r ≤ R)
    (a0 : a ≤ q - k) (d2 : 2 ≤ d) (np : 0 < N) (nr : N ≤ r + e) (er : e < r) :
    (d:ℤ)*((a:ℤ)-d)+(e:ℤ)^2 ≤ height q r k e N d ∨
    (d:ℤ)*a-d-R ≤ height q r k e N d := by
  let n : ℤ := (N:ℤ)-r
  let loss : ℤ := (N-q:ℕ)
  let h := max 1 (N+d-r)
  have hh : (h:ℤ)=max 1 ((d:ℤ)+n) := by dsimp only [h,n]; omega
  have dd : ((d-(e+1):ℕ):ℤ)=max 0 ((d:ℤ)-(e+1)) := by omega
  have lost : loss ≤ max 0 n := by dsimp only [loss,n]; omega
  have ne : n ≤ (e:ℤ) := by dsimp only [n]; omega
  have nmin : 1-(r:ℤ) ≤ n := by dsimp only [n]; omega
  have base : (d:ℤ)*a ≤ (d:ℤ)*((q-k:ℕ):ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast a0) (Int.natCast_nonneg d)
  have eq : height q r k e N d=(d:ℤ)*((q-k:ℕ):ℤ)-
      max 1 ((d:ℤ)+n)*(1+max 0 ((d:ℤ)-(e+1)))+n-loss := by
    unfold height
    change ((d*(q-k):ℕ):ℤ)-((h+h*(d-(e+1))+(N-q):ℕ):ℤ)+n=_
    push_cast only [Nat.cast_mul,Nat.cast_add]
    rw [hh,dd]; dsimp only [loss]; ring
  rw [eq]
  by_cases one : (d:ℤ)+n ≤ 1
  · right
    rw [max_eq_left one]
    have zero : n ≤ 0 := by omega
    rw [max_eq_left zero] at lost
    have cap : 1+max 0 ((d:ℤ)-(e+1)) ≤ d := by omega
    linarith
  rw [max_eq_right (by omega : 1 ≤ (d:ℤ)+n)]
  by_cases wide : (d:ℤ) ≤ e+1
  · right
    rw [max_eq_left (by omega : (d:ℤ)-(e+1) ≤ 0)]
    have cap : loss ≤ R := by omega
    linarith
  left
  rw [max_eq_right (by omega : 0 ≤ (d:ℤ)-(e+1))]
  by_cases neg : n ≤ 0
  · rw [max_eq_left neg] at lost
    have s := mul_nonneg (show 0 ≤ -n by omega) (show 0 ≤ (d:ℤ)-e-1 by omega)
    have u := mul_nonneg (Int.natCast_nonneg e) (show 0 ≤ (d:ℤ)-e by omega)
    linarith only [lost,base,s,u]
  rw [max_eq_right (by omega : 0 ≤ n)] at lost
  have s := mul_nonneg (show 0 ≤ (e:ℤ)-n by omega) (show 0 ≤ (d:ℤ)-e by omega)
  linarith only [lost,base,s]

/-- A compact arithmetic certificate. R is an upper bound for r,
b for the level k, and a is a lower bound for q-k. -/
def Moments (R a b d t z : ℕ) : Prop :=
  let B := (d:ℤ)*((a:ℤ)-d)
  let C := (d:ℤ)*a-d-R
  2*(R:ℤ) ≤ B ∧ 2*(R:ℤ) ≤ C ∧
    0 < 2*(t:ℤ)^2*B-R*(t:ℤ)^2*((t:ℤ)-1)-2*t*b*((R:ℤ)-1)-2*(b:ℤ)^2 ∧
    0 < 2*(z:ℤ)*C-R*z*((z:ℤ)-1)-2*b*(3*(R:ℤ)-3)

instance (R a b d t z : ℕ) : Decidable (Moments R a b d t z) := by
  unfold Moments; infer_instance

/-- The two lower estimates use only a constant number of layers. Completing
the square in e makes the first polynomial uniform over all endpoints. -/
theorem level_margin {q r k e N x R a b d t z : ℕ}
    (rq : r ≤ q) (rr : r ≤ R) (r1 : 1 ≤ r) (kb : k ≤ b) (a0 : a ≤ q - k)
    (tk : t ≤ k) (zk : z ≤ k) (t1 : 1 ≤ t) (z1 : 1 ≤ z) (d2 : 2 ≤ d)
    (np : 0 < N) (nr : N ≤ r + e) (er : e < r) (endEq : (x : ℤ) + ((N : ℤ) - r) = e)
    (cert : Moments R a b d t z) :
    let f := ramp (height q r k e N d) r k
    (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+(x:ℤ)^2-x+2*((N:ℤ)-r)*x <
      (r:ℤ)*(∑ i ∈ range k, f (i+1))+(x:ℤ)*f k := by
  let H := height q r k e N d
  let B := (d:ℤ)*((a:ℤ)-d)
  let C := (d:ℤ)*a-d-R
  let f := ramp H r k
  let S := ∑ i ∈ range k, f (i+1)
  obtain ⟨bpos,cpos,first,second⟩ := cert
  change 2*(R:ℤ) ≤ B at bpos
  change 2*(R:ℤ) ≤ C at cpos
  change 0 < 2*(t:ℤ)^2*B-R*(t:ℤ)^2*((t:ℤ)-1)-2*t*b*((R:ℤ)-1)-2*(b:ℤ)^2 at first
  change 0 < 2*(z:ℤ)*C-R*z*((z:ℤ)-1)-2*b*(3*(R:ℤ)-3) at second
  have casesH : B+(e:ℤ)^2 ≤ H ∨ C ≤ H := height_cases rq rr a0 d2 np nr er
  have high : 2*(r:ℤ) ≤ H := by rcases casesH with h|h <;> nlinarith [sq_nonneg (e:ℤ)]
  have fk : f k=H := by simp [f,ramp,show 0 ≤ H by omega]
  have endCost := mul_nonneg (Int.natCast_nonneg x)
    (show 0 ≤ f k-((x:ℤ)-1+2*((N:ℤ)-r)) by rw [fk]; omega)
  have bounds : (k:ℤ)*((r:ℤ)-1+2*e) ≤ (b:ℤ)*((R:ℤ)-1+2*e) :=
    mul_le_mul (by exact_mod_cast kb) (by omega) (by omega) (Int.natCast_nonneg b)
  have strict : (k:ℤ)*((r:ℤ)-1+2*e) < S := by
    by_contra! fail
    have fB := fail.trans bounds
    rcases casesH with low|big
    · have layers := last_layers H r k t tk
      change (t:ℤ)*(2*H-r*((t:ℤ)-1)) ≤ 2*S at layers
      have debt := mul_le_mul_of_nonneg_left fB (show 0 ≤ 2*(t:ℤ) by omega)
      have area := mul_le_mul_of_nonneg_left layers (Int.natCast_nonneg t)
      have up := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*(t:ℤ)^2 by positivity)
      have down := mul_nonneg (show 0 ≤ (R:ℤ)-r by omega)
        (show 0 ≤ (t:ℤ)^2*((t:ℤ)-1) from mul_nonneg (sq_nonneg _) (by omega))
      linarith only [debt,area,up,down,first,sq_nonneg ((t:ℤ)*e-b)]
    · have layers := last_layers H r k z zk
      change (z:ℤ)*(2*H-r*((z:ℤ)-1)) ≤ 2*S at layers
      have up := mul_le_mul_of_nonneg_left big (show 0 ≤ 2*(z:ℤ) by omega)
      have down := mul_nonneg (show 0 ≤ (R:ℤ)-r by omega)
        (show 0 ≤ (z:ℤ)*((z:ℤ)-1) from mul_nonneg (Int.natCast_nonneg z) (by omega))
      have ecap := mul_le_mul_of_nonneg_left (show (R:ℤ)-1+2*e ≤ 3*(R:ℤ)-3 by omega)
        (Int.natCast_nonneg b)
      linarith only [fB,layers,up,down,ecap,second]
  have sr := mul_lt_mul_of_pos_left strict (show 0 < (r:ℤ) by omega)
  change _ < (r:ℤ)*S+(x:ℤ)*f k
  linarith only [sr,endCost]

#print axioms last_layers
#print axioms height_cases
#print axioms level_margin
end LeanCH.BR.ExtPairMoments

import checkpoints.laws_external_20261130.results.ext_pair_sharp

namespace LeanCH.BR.ExtPairClosed
open Finset ExtDeepFloor ExtPairSharp

/-- The cubic inequality certifies the finite optimized predicate itself.
This is an assertion about all arithmetic endpoints, including ones that
may never be realized by an actual digraph. -/
theorem region_of_cubic {q r : ℕ} (rq : r ≤ q) (cube : 1024 * r ^ 2 < q ^ 3) : PairRegion q r := by
  intro kf deep half ef xf _
  let k := kf.val
  let e := ef.val
  let x := xf.val
  have er : e<r := ef.isLt
  have xr : x<r+e := xf.isLt
  change K q r < k+2 at deep
  change k+2 ≤ q-q/2 at half
  by_cases strip : q ≤ 2*r
  · let d := q/4
    obtain ⟨d64,dr,dk,room,thick,power⟩ := ExtPairTheorem.cubic_parameters rq strip cube deep half
    change 64 ≤ d at d64
    change d ≤ r at dr
    change d ≤ k at dk
    change 2*d ≤ q-k at room
    change d+2*r ≤ d^2 at thick
    change 6*r^2*k<d^4 at power
    refine ⟨⟨d,by omega⟩,d64.trans' (by decide),by change d ≤ k+2; omega,
      by change 2*d-5 ≤ q; omega,?_⟩
    let N := r+e-x
    let n : ℤ := (N:ℤ)-r
    have eq : (x:ℤ)+n=e := by dsimp only [n,N]; omega
    let h := max 1 (N+d-r)
    let H := height q r k e N d
    let L : ℤ := (d:ℤ)^2
    let f := ramp H r k
    let g := ramp L r k
    have hh : (h:ℤ)=max 1 ((d:ℤ)+n) := by dsimp only [h,n]; omega
    have dd : ((d-(e+1):ℕ):ℤ)=max 0 ((d:ℤ)-(e+1)) := by omega
    have paid : ((N-q:ℕ):ℤ) ≤ max 0 n := by dsimp only [n]; omega
    have cost := ExtPairUniform.signed_bill (r := (r:ℤ)) (d := (d:ℤ))
      (n := n) (E := (e:ℤ)) (loss := ((N-q:ℕ):ℤ)) (by omega) (by dsimp only [n]; omega)
      (by omega) (by positivity) (by omega) (by exact_mod_cast (show d+r ≤ d^2 by omega)) paid
    rw [← hh,← dd] at cost
    have product : 2*d^2 ≤ d*(q-k) := by nlinarith only [Nat.mul_le_mul_left d room]
    have clip : L ≤ H := by
      have prod : 2*(d:ℤ)^2 ≤ ((d*(q-k):ℕ):ℤ) := by exact_mod_cast product
      change (d:ℤ)^2 ≤ ((d*(q-k):ℕ):ℤ)-((h+h*(d-(e+1))+(N-q):ℕ):ℤ)+n
      push_cast only [Nat.cast_add,Nat.cast_mul] at prod ⊢
      linarith only [prod,cost]
    have Lnon : 0 ≤ L := sq_nonneg _
    have Llarge : 2*(r:ℤ) ≤ L := by
      dsimp only [L]; exact_mod_cast (show 2*r ≤ d^2 by omega)
    have g0 : g 0=0 := by
      have enough : d^2 ≤ r*k := by nlinarith only [Nat.mul_le_mul dr dk]
      dsimp only [g,ramp,L]
      rw [Nat.cast_zero,sub_zero,max_eq_left (sub_nonpos.mpr (by exact_mod_cast enough))]
    have gk : g k=L := by simp [g,ramp,Lnon]
    have fk : f k=H := by simp [f,ramp,Lnon.trans clip]
    have slope (i : ℕ) (_ : i<k) : g i ≤ g (i+1) ∧ g (i+1) ≤ g i+r ∧ 0 ≤ g i := by
      dsimp only [g,ramp]
      rw [Nat.cast_succ,show L-(r:ℤ)*((k:ℤ)-(i+1))=L-(r:ℤ)*((k:ℤ)-i)+r by ring]
      omega
    have area := ExtPairUniform.mass_telescoping (r:ℤ) (fun _ => (r:ℤ)) (fun _ => (0:ℤ)) g k
      g0 rfl (fun _ _ => le_rfl) (fun _ _ => by ring) slope
    simp only [gk,mul_zero,zero_mul,add_zero,sum_const_zero,← mul_sum] at area
    have mono : (∑ i ∈ range k, g (i+1)) ≤ ∑ i ∈ range k, f (i+1) :=
      sum_le_sum (fun i _ => max_le_max le_rfl (sub_le_sub_right clip _))
    have mass := mul_le_mul_of_nonneg_left mono (Int.natCast_nonneg r)
    have xrpay := mul_nonneg (Int.natCast_nonneg x) (show 0 ≤ f k-((x:ℤ)-1+2*n) by rw [fk]; omega)
    have base := mul_nonneg (mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg k))
      (show 0 ≤ (r:ℤ)-e by omega)
    have rk := mul_nonneg (Int.natCast_nonneg r) (Int.natCast_nonneg k)
    have strict : (6:ℤ)*r^2*k < L^2 := by dsimp only [L]; rw [← pow_mul]; exact_mod_cast power
    change (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+(x:ℤ)^2-x+2*n*x <
      (r:ℤ)*(∑ i ∈ range k, f (i+1))+(x:ℤ)*f k
    linarith only [area,mass,xrpay,base,rk,strict]
  · have high : r ≤ 3 ∨ q ≤ 6 ∨ 2*r-2 ≤ q := Or.inr (Or.inr (by omega))
    unfold K at deep
    rw [ite_eq_left high] at deep
    omega

/-- Exact obstruction at the last measured diagonal row. Every admissible
completion degree fails the strict test on this one pair of endpoints. -/
theorem diagonal_231_fails : ¬ PairRegion 231 231 := by
  intro ok
  have witness := ok ⟨114,by decide⟩ (by decide) (by decide) ⟨7,by decide⟩
    ⟨0,by decide⟩ (fun _ => rfl)
  revert witness
  decide +kernel

#print axioms region_of_cubic
#print axioms diagonal_231_fails
end LeanCH.BR.ExtPairClosed

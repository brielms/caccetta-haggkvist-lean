import checkpoints.laws_external_20261130.results.ext_pair_sharp
import checkpoints.shen_extension.TightPair

namespace LeanCH.BR.ExtOddAllowance
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ExtDeepFloor ExtResidualFloor ExtPairSharp

def allowance (q j : ℕ) : ℕ := if q%2=1 ∧ j=q-q/2 then 1 else 0

/-- The last ball at an odd cutoff may lose one unit. Only the completion
bill uses this allowance. The actual prefix excess in the pair budget stays e. -/
def Region (q r : ℕ) : Prop :=
  ∀ k : Fin (q+1), K q r < k.val+2 → k.val+2 ≤ q-q/2 →
    ∀ e : Fin r, e.val+allowance q (k.val+2)<r →
      ∀ x : Fin (r+e.val), (k.val ≤ 1 → x.val=0) →
        ∃ d : Fin (r+1), 2 ≤ d.val ∧ d.val ≤ k.val+2 ∧ 2*d.val-5 ≤ q ∧
          let N := r+e.val-x.val
          let f := ramp (height q r k.val (e.val+allowance q (k.val+2)) N d.val) r k.val
          (r:ℤ)*k.val*((r:ℤ)-1)+2*r*k.val*e.val+(x.val:ℤ)^2-x.val+2*((N:ℤ)-r)*x.val <
          (r:ℤ)*(∑ i ∈ range k.val, f (i+1))+(x.val:ℤ)*f k.val

instance (q r : ℕ) : Decidable (Region q r) := by unfold Region; infer_instance

theorem width_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (cert : Region q r) (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r-6)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) (hu : u ∈ V)
    (deep : K q r < k + 2) (half : k + 2 ≤ q - q/2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e) :
    r ≤ (bfs D V u (k+2)).card+(e+allowance q (k+2)) := by
  classical
  by_contra! short
  have small : e+allowance q (k+2)<r := by omega
  have er : e<r := by omega
  have deg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  let N := (bfs D V u (k+1)).card
  have np : 0<N := by
    by_contra! no
    exact ExtPairTheorem.empty_top free hu deg r2 rq strip half prev er (by change N=0; omega)
  let w (i : ℕ) : ℤ := (bfs D V u (i+1)).card
  let P (i : ℕ) : ℤ := (puncture D V u i).card
  let X (i : ℕ) : ℤ := P i-(r:ℤ)*i
  let n : ℤ := (N:ℤ)-r
  have plus (i : ℕ) : P (i+1)=P i+w i := by
    dsimp only [P,w]; rw [ExtFloorDepth.next_card,Nat.cast_add]
  have bal (i : ℕ) : w i=(r:ℤ)+X (i+1)-X i := by
    dsimp only [X]; rw [plus,Nat.cast_succ]; ring
  have x0 : X 0=0 := by simp [X,P,puncture]
  have prior (i : ℕ) (ik : i ≤ k) : 0 ≤ X i := by
    have floor := low u hu i (by omega)
    dsimp only [X,P]
    exact sub_nonneg.mpr (by exact_mod_cast floor)
  have ends : (e:ℤ)=X k+n := by
    have eq := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
    have h : P k+(N:ℤ)=(r:ℤ)*((k:ℤ)+1)+e := by
      dsimp only [P,N]; exact_mod_cast (eq.symm.trans prev)
    dsimp only [X,n]; linarith
  have narrow (hk : k ≤ 1) : X k=0 := by
    rcases (show k=0 ∨ k=1 by omega) with zero | one
    · rwa [zero]
    have first : (bfs D V u 1).card=r := by
      rw [ExtTightDipAndWindow.bfs_pos one_ne_zero]
      exact ShapeClimbRoot.layer_one_card free (by omega) hu (reg u hu)
    have w0 : w 0=(r:ℤ) := by dsimp only [w]; exact_mod_cast first
    have eq := bal 0
    rw [one]
    linarith only [x0,w0,eq]
  have xn : (X k).toNat<r+e := by
    have nn := prior k le_rfl
    dsimp only [n] at ends
    omega
  have xcast : (((X k).toNat : ℕ):ℤ)=X k := by have := prior k le_rfl; omega
  have topEq : r+e-(X k).toNat=N := by dsimp only [n] at ends; omega
  obtain ⟨df,d2,dK,win,good⟩ := cert ⟨k,by omega⟩ deep half ⟨e,er⟩ small ⟨(X k).toNat,xn⟩
    (fun hk => by change (X k).toNat=0; rw [narrow hk]; rfl)
  let d := df.val
  have dr : d ≤ r := by have := df.isLt; dsimp [d]; omega
  change (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+(((X k).toNat:ℕ):ℤ)^2-(((X k).toNat:ℕ):ℤ)+
    2*((((r+e-(X k).toNat:ℕ):ℤ))-r)*(((X k).toNat:ℕ):ℤ) <
    (r:ℤ)*(∑ i ∈ range k,ramp (height q r k (e+allowance q (k+2)) (r+e-(X k).toNat) d) r k (i+1))+
    (((X k).toNat:ℕ):ℤ)*ramp (height q r k (e+allowance q (k+2)) (r+e-(X k).toNat) d) r k k at good
  rw [topEq,xcast] at good
  let h := max 1 (N+d-r)
  let H := height q r k (e+allowance q (k+2)) N d
  let f := ramp H r k
  have ne : n ≤ (e:ℤ) := by have := prior k le_rfl; omega
  have nsmall : N ≤ r+e := by dsimp only [n] at ne; omega
  have raw := ExtPairTheorem.graph_budget free hu deg (by omega : 2*k ≤ q) (by omega)
    (nsmall.trans (by omega)) (le_max_left 1 (N+d-r)) (by change h ≤ N; dsimp only [h]; omega)
    (by change N+d ≤ r+h; dsimp only [h]; omega) (by change 1 ≤ e+allowance q (k+2) ∨ N ≤ q; omega)
    d2 (dr.trans rq) win dK short low H (by
      change H ≤ ((d*(q-k):ℕ):ℤ)-((h+h*(d-(e+allowance q (k+2)+1))+(N-q):ℕ):ℤ)+(N:ℤ)-r
      rw [add_sub_assoc]; exact le_rfl)
  have weights (i : ℕ) : f (i+1)=max 0 (H-(r:ℤ)*((k:ℤ)-1-i)) := by
    dsimp only [f,ramp]; rw [Nat.cast_succ]; congr 2; ring
  change (∑ i ∈ range k, w i*max 0 (H-(r:ℤ)*((k:ℤ)-1-i))) ≤
    (r:ℤ)*k*((r:ℤ)-1)+2*r*k*(X k+n)-2*r*(∑ i ∈ range k, X i)+(X k)^2-X k+2*n*X k at raw
  simp_rw [← weights] at raw
  rw [← ends] at raw
  change (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+(X k)^2-X k+2*n*X k <
    (r:ℤ)*(∑ i ∈ range k, f (i+1))+X k*f k at good
  have ident := weighted_identity (r:ℤ) w X f k x0 bal
  have charged : (∑ i ∈ range k, X i*(f (i+1)-f i)) ≤ (2*(r:ℤ))*(∑ i ∈ range k, X i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm (2*(r:ℤ))]
    apply mul_le_mul_of_nonneg_left _ (prior i (mem_range.mp hi).le)
    have inc := excess_coefficient H r k i
    change (r:ℤ) ≤ 2*r-(f (i+1)-f i) at inc
    omega
  linarith only [good,raw,ident,charged]

theorem ball_floors {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (cert : Region q r) (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r-6)
    (free : QFree D V q) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    ∀ j, j ≤ q-q/2 → ∀ u ∈ V, r*j ≤ (puncture D V u j).card+allowance q j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro half u hu
    by_cases shallow : j ≤ K q r
    · have known := floor_through_K (by omega) (by omega) rq free reg hu shallow
      rw [← puncture_card] at known
      omega
    by_cases small : j ≤ 1
    · have known := first_floor (by omega) free reg hu small
      rw [← puncture_card] at known
      omega
    let k := j-2
    have eq : j=k+2 := by dsimp [k]; omega
    have low : ∀ v ∈ V, ∀ t, t<k+2 → r*t ≤ (puncture D V v t).card := by
      intro v hv t lt
      have known := ih t (by omega) (by omega) v hv
      have a : allowance q t=0 := ite_eq_right (by omega)
      simpa only [a,Nat.add_zero] using known
    obtain ⟨e,prev⟩ := Nat.exists_eq_add_of_le (low u hu (k+1) (by omega))
    have width := width_floor cert r2 rq strip free reg hu (by omega) (by omega) low prev
    have step := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k+1)
    change (puncture D V u (k+2)).card=(puncture D V u (k+1)).card+(bfs D V u (k+2)).card at step
    rw [eq,Nat.mul_succ,step,prev]
    omega

/-- At odd q the two middle balls have different radii. Their full lower
floor and one-short upper floor contradict the tight-pair inequality. -/
theorem ch_of_odd_region {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (odd : q % 2 = 1)
    (cert : Region q r) : CHdegAt q r := by
  by_cases strip : q ≤ 2*r-6
  · intro D V ne deg free
    obtain ⟨F,_,fFree,reg⟩ := exists_out_regular free deg
    have floors := ball_floors cert r2 rq strip fFree reg
    let m := q/2
    have qm : q=2*m+1 := by dsimp [m]; omega
    have rightIndex : q-m=m+1 := by omega
    have left : ∀ v ∈ V, r*m+1 ≤ (ball F V v m).card := by
      intro v hv
      have f := floors m (by dsimp [m]; omega) v hv
      have al : allowance q m=0 := ite_eq_right (by dsimp [m]; omega)
      rw [al,Nat.add_zero] at f
      rw [ball_card_bfs hv,←puncture_card]
      omega
    have right : ∀ v ∈ V, r*(m+1) ≤ (ball F V v (q-m)).card := by
      intro v hv
      have f := floors (q-m) (by dsimp [m]; omega) v hv
      have ar : allowance q (q-m)=1 := ite_eq_left ⟨odd,rfl⟩
      rw [ar,rightIndex] at f
      rw [rightIndex,ball_card_bfs hv,←puncture_card]
      omega
    have small : ∀ v ∈ V, r+1 ≤ (ball F V v (q-2*m)).card := by
      intro v hv
      rw [show q-2*m=1 by omega,ReachLedger.ball_one fFree (by omega) hv,reg v hv]
    by_contra! fail
    apply TightPair.tight_pair_false fFree (by omega : 2*m ≤ q) ne left right small
    · rw [qm] at fail
      nlinarith
    · rw [qm] at fail
      nlinarith
  · exact ExtCapstoneDegree.capstone_degree r2 rq (by omega)

#print axioms width_floor
#print axioms ball_floors
#print axioms ch_of_odd_region
end LeanCH.BR.ExtOddAllowance

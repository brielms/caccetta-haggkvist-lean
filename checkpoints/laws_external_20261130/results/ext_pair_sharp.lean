import checkpoints.laws_external_20261130.results.ext_pair_theorem

namespace LeanCH.BR.ExtPairSharp
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtRowInduction ExtDeepFloor ExtResidualFloor

/-- Maximum certified height at a specified completion degree, retaining the
signed width of the top and its loss when it exceeds the cutoff. -/
def height (q r k e N d : ℕ) : ℤ :=
  let h := max 1 (N+d-r)
  ((d*(q-k):ℕ):ℤ)-((h+h*(d-(e+1))+(N-q):ℕ):ℤ)+((N:ℤ)-r)

def ramp (H : ℤ) (r k i : ℕ) : ℤ := max 0 (H-(r:ℤ)*((k:ℤ)-i))

/-- The optimized test has only arithmetic arguments. A different degree
may be chosen for every depth and both endpoint excesses. -/
def PairCut (q r : ℕ) : Prop :=
  ∀ k e N : ℕ, ∀ x : ℤ, K q r < k+2 → k+2 ≤ q-q/2 → e<r → 0<N →
    0 ≤ x → x+((N:ℤ)-r)=e → (k ≤ 1 → x=0) →
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ r ∧ 2*d-5 ≤ q ∧ d ≤ k+2 ∧
      let f := ramp (height q r k e N d) r k
      (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+x^2-x+2*((N:ℤ)-r)*x <
        (r:ℤ)*(∑ i ∈ range k, f (i+1))+x*f k

/-- Exact summation by parts. When the endpoint stays fixed, increasing
one internal excess changes the demand minus budget by 2r minus this
single ramp increment. -/
theorem weighted_identity (r : ℤ) (w X f : ℕ → ℤ) (k : ℕ) (zero : X 0 = 0)
    (bal : ∀ i, w i = r + X (i + 1) - X i) :
    ∑ i ∈ range k, w i*f (i+1) =
      r*(∑ i ∈ range k, f (i+1))+X k*f k-
      ∑ i ∈ range k, X i*(f (i+1)-f i) := by
  induction k with
  | zero => simp [zero]
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,sum_range_succ,ih,bal k]
    ring

theorem excess_coefficient (H : ℤ) (r k i : ℕ) :
    (r:ℤ) ≤ 2*r-(ramp H r k (i+1)-ramp H r k i) := by
  unfold ramp
  rw [Nat.cast_succ,show H-(r:ℤ)*((k:ℤ)-(i+1))=H-(r:ℤ)*((k:ℤ)-i)+r by ring]
  omega

theorem remaining_of_pair_cut {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q) (cut : PairCut q r) :
    RemainingAll q r := by
  classical
  intro D V u k e free reg hu strip deep half low prev er _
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
  obtain ⟨d,d2,dr,win,dk,good⟩ := cut k e N (X k) deep half er np (prior k le_rfl) ends.symm narrow
  let h := max 1 (N+d-r)
  let H := height q r k e N d
  let f := ramp H r k
  have ne : n ≤ (e:ℤ) := by have := prior k le_rfl; omega
  have nsmall : N ≤ r+e := by dsimp only [n] at ne; omega
  by_contra! short
  have raw := ExtPairTheorem.graph_budget free hu deg (by omega : 2*k ≤ q) (by omega)
    (nsmall.trans (by omega)) (le_max_left 1 (N+d-r)) (by change h ≤ N; dsimp only [h]; omega)
    (by change N+d ≤ r+h; dsimp only [h]; omega) (by change 1 ≤ e ∨ N ≤ q; omega)
    d2 (dr.trans rq) win dk short low H (by
      change H ≤ ((d*(q-k):ℕ):ℤ)-((h+h*(d-(e+1))+(N-q):ℕ):ℤ)+(N:ℤ)-r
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

/-- Free q,r region theorem for the levelwise optimal pair inequality. -/
theorem ch_of_pair_cut {q r : ℕ} (r3 : 3 ≤ r) (rq : r ≤ q) (cut : PairCut q r) :
    CHdegAt q r :=
  ch_of_deep (by omega) (by omega) rq
    (deep_from_remaining_all r3 rq (remaining_of_pair_cut (by omega) rq cut))

/-- A finite integer test. The endpoints are E<r and X<r+E, giving
positive N=r+E-X. The first shell of a regular graph has zero excess. -/
def PairRegion (q r : ℕ) : Prop :=
  ∀ k : Fin (q+1), K q r < k.val+2 → k.val+2 ≤ q-q/2 →
    ∀ e : Fin r, ∀ x : Fin (r+e.val), (k.val ≤ 1 → x.val=0) →
      ∃ d : Fin (r+1), 2 ≤ d.val ∧ d.val ≤ k.val+2 ∧ 2*d.val-5 ≤ q ∧
        let N := r+e.val-x.val
        let f := ramp (height q r k.val e.val N d.val) r k.val
        (r:ℤ)*k.val*((r:ℤ)-1)+2*r*k.val*e.val+(x.val:ℤ)^2-x.val+
          2*((N:ℤ)-r)*x.val <
          (r:ℤ)*(∑ i ∈ range k.val, f (i+1))+(x.val:ℤ)*f k.val

instance (q r : ℕ) : Decidable (PairRegion q r) := by
  unfold PairRegion
  infer_instance

theorem cut_of_region {q r : ℕ} (region : PairRegion q r) : PairCut q r := by
  intro k e N x deep half er np x0 endEq narrow
  have xx : (x.toNat:ℤ)=x := by omega
  have Nval : r+e-x.toNat=N := by omega
  obtain ⟨d,d2,dk,win,good⟩ := region ⟨k,by omega⟩ deep half ⟨e,er⟩
    ⟨x.toNat,by change x.toNat < r+e; omega⟩ (fun hk => by change x.toNat=0; have := narrow hk; omega)
  refine ⟨d.val,d2,by have := d.isLt; omega,win,dk,?_⟩
  dsimp only at good ⊢
  simpa only [Nval,xx] using good

/-- Every cell certified by the optimized finite test has the CH order bound. -/
theorem ch_pair_region {q r : ℕ} (rq : r ≤ q) (region : PairRegion q r) : CHdegAt q r := by
  by_cases large : 3 ≤ r
  · exact ch_of_pair_cut large rq (cut_of_region region)
  by_cases zero : r=0
  · subst r; intro D V ne _ _; simpa using card_pos.mpr ne
  by_cases one : r=1
  · subst r; exact base_one
  exact ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

#print axioms ch_pair_region
#print axioms weighted_identity
#print axioms excess_coefficient
#print axioms remaining_of_pair_cut
#print axioms ch_of_pair_cut
end LeanCH.BR.ExtPairSharp

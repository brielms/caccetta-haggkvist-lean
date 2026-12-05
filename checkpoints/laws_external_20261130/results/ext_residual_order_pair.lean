import checkpoints.laws_external_20261130.results.ext_pair_sharp

/-! The order-restricted certificate, split from the coordinator's scoped pair
refactor so the existing pair-count module remains source-compatible. -/
namespace LeanCH.BR.ExtResidualOrderPair
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtResidualFloor ExtDeepFloor ExtRowInduction ExtPairSharp

def PairCutAt (q r k e : ℕ) : Prop :=
  ∀ N : ℕ, ∀ x : ℤ, K q r < k+2 → k+2 ≤ q-q/2 → e<r → 0<N →
    0 ≤ x → x+((N:ℤ)-r)=e → (k ≤ 1 → x=0) →
    ∃ d : ℕ, 2 ≤ d ∧ d ≤ r ∧ 2*d-5 ≤ q ∧ d ≤ k+2 ∧
      let f := ramp (height q r k e N d) r k
      (r:ℤ)*k*((r:ℤ)-1)+2*r*k*e+x^2-x+2*((N:ℤ)-r)*x <
        (r:ℤ)*(∑ i ∈ range k, f (i+1))+x*f k

def FailureScope (q r : ℕ) (keep : ℕ → ℕ → Prop) : Prop :=
  ∀ (D : CH.Digraph) (V : Finset ℕ) (u k e : ℕ), QFree D V q →
    u ∈ V → (∀ v ∈ V, r ≤ (outN D V v).card) → q ≤ 2*r-6 → k+2 ≤ q-q/2 →
    (puncture D V u (k+1)).card=r*(k+1)+e → e<r →
    (bfs D V u (k+2)).card+e<r → keep k e

theorem remaining_of_scoped_pair_cut {q r : ℕ} (r2 : 2 ≤ r) (rq : r ≤ q)
    {keep : ℕ → ℕ → Prop} (scope : FailureScope q r keep)
    (cut : ∀ k e, keep k e → PairCutAt q r k e) :
    RemainingAll q r := by
  classical
  intro D V u k e free reg hu strip deep half low prev er _
  by_contra! short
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
  obtain ⟨d,d2,dr,win,dk,good⟩ := cut k e
    (scope D V u k e free hu deg strip half prev er short) N (X k) deep half er np (prior k le_rfl) ends.symm narrow
  let h := max 1 (N+d-r)
  let H := height q r k e N d
  let f := ramp H r k
  have ne : n ≤ (e:ℤ) := by have := prior k le_rfl; omega
  have nsmall : N ≤ r+e := by dsimp only [n] at ne; omega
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

def PairWitness (q r : ℕ) (k : Fin (q + 1)) (e : Fin r) (x : Fin (r + e.val)) : Prop :=
  ∃ d : Fin (r+1), 2 ≤ d.val ∧ d.val ≤ k.val+2 ∧ 2*d.val-5 ≤ q ∧
        let N := r+e.val-x.val
        let f := ramp (height q r k.val e.val N d.val) r k.val
        (r:ℤ)*k.val*((r:ℤ)-1)+2*r*k.val*e.val+(x.val:ℤ)^2-x.val+
          2*((N:ℤ)-r)*x.val <
          (r:ℤ)*(∑ i ∈ range k.val, f (i+1))+(x.val:ℤ)*f k.val

instance (q r : ℕ) (k : Fin (q + 1)) (e : Fin r) (x : Fin (r + e.val)) :
    Decidable (PairWitness q r k e x) := by unfold PairWitness; infer_instance

theorem cut_at_of_region_at {q r k e : ℕ}
    (region : ∀ (fk : Fin (q + 1)), fk.val = k → K q r < k + 2 → k + 2 ≤ q - q / 2 →
      ∀ (fe : Fin r), fe.val = e → ∀ x : Fin (r+fe.val), (k ≤ 1 → x.val=0) →
        PairWitness q r fk fe x) : PairCutAt q r k e := by
  intro N x deep half er np x0 endEq narrow
  have xx : (x.toNat:ℤ)=x := by omega
  have Nval : r+e-x.toNat=N := by omega
  obtain ⟨d,d2,dk,win,good⟩ := region ⟨k,by omega⟩ rfl deep half ⟨e,er⟩ rfl
    ⟨x.toNat,by change x.toNat < r+e; omega⟩ (fun hk => by change x.toNat=0; have := narrow hk; omega)
  refine ⟨d.val,d2,by have := d.isLt; omega,win,dk,?_⟩
  dsimp only at good ⊢
  simpa only [Nval,xx] using good

/-- Apply the existing order estimate to the prefix THROUGH the wide top.
This rules out large terminal excesses before charging a completion bill. -/
theorem first_failure_order {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6) (half : k + 2 ≤ q - q / 2)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e) (er : e < r)
    (short : (bfs D V u (k + 2)).card + e < r) : q*(e+1)<r*(k+1)+e := by
  let m := q-q/2
  let d := min (e+1) m
  have dpos : 1 ≤ d := by dsimp only [d,m]; omega
  have dm : d ≤ m := min_le_right _ _
  have mr : m ≤ r := by dsimp only [m]; omega
  have de : d ≤ e+1 := min_le_left _ _
  have ch : CHdegAt q d := by
    by_cases one : d=1
    · rw [one]; exact base_one
    exact ExtCapstoneDegree.capstone_degree (by omega) (dm.trans (mr.trans rq))
      (by dsimp only [m] at dm; omega)
  have ne : (puncture D V u (k+1)).Nonempty := card_pos.mp (by
    rw [prev]
    have pos := Nat.mul_pos (by omega : 0<r) (by omega : 0<k+1)
    omega)
  have small := ExtDepthRegion.prefix_order (k:=k+1) free hu deg (by omega)
    (show (bfs D V u (k+2)).card+d ≤ r by omega) ne ch
  rw [prev] at small
  by_cases useE : e+1 ≤ m
  · simpa only [d,min_eq_left useE] using small
  · rw [show d=m from min_eq_right (by omega)] at small
    have cap := Nat.mul_le_mul rq (show k+2 ≤ m from half)
    nlinarith only [small,cap,er]

/-- Finite pair test restricted to endpoint excesses possible at a failure. -/
def OrderPairRegion (q r : ℕ) : Prop :=
  ∀ k : Fin (q+1), K q r < k.val+2 → k.val+2 ≤ q-q/2 →
    ∀ e : Fin r, q*(e.val+1)<r*(k.val+1)+e.val →
      ∀ x : Fin (r+e.val), (k.val ≤ 1 → x.val=0) → PairWitness q r k e x

instance (q r : ℕ) : Decidable (OrderPairRegion q r) := by
  unfold OrderPairRegion
  infer_instance

theorem of_pair_region {q r : ℕ} (region : ExtPairSharp.PairRegion q r) : OrderPairRegion q r :=
  fun k deep half e _ => region k deep half e

theorem ch_of_order_pair_region {q r : ℕ} (rq : r ≤ q) (region : OrderPairRegion q r) :
    CHdegAt q r := by
  by_cases large : 3 ≤ r
  · apply ch_of_deep (by omega) (by omega) rq
    apply deep_from_remaining_all large rq
    apply remaining_of_scoped_pair_cut
      (keep := fun k e => q*(e+1)<r*(k+1)+e) (by omega) rq
    · intro D V u k e free hu deg strip half prev er short
      exact first_failure_order free hu deg (by omega) rq strip half prev er short
    · intro k e order
      apply cut_at_of_region_at
      rintro fk rfl deep half fe rfl
      exact region fk deep half fe order
  by_cases zero : r=0
  · subst r; intro D V ne _ _; simpa using card_pos.mpr ne
  by_cases one : r=1
  · subst r; exact base_one
  exact ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

#print axioms of_pair_region
#print axioms ch_of_order_pair_region

end LeanCH.BR.ExtResidualOrderPair

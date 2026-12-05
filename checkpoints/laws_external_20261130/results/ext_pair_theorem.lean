import checkpoints.laws_external_20261130.results.ext_pair_paths
import checkpoints.laws_external_20261130.results.ext_pair_uniform
import checkpoints.laws_external_20261130.results.ext_residual_floor
import checkpoints.r10_20261128.claude_Pair1

namespace LeanCH.BR.ExtPairTheorem
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtResidualFloor
open ExtDeepFloor ExtPairPaths ExtRowInduction

/-- Sum a function of the BFS shell over the punctured ball. The argument
of g counts from zero, so g i corresponds to the positive shell i+1. -/
private theorem sum_shell {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} {F g : ℕ → ℤ}
    (constant : ∀ i, i < k → ∀ v ∈ bfs D V u (i + 1), F v = g i) :
    ∑ v ∈ puncture D V u k, F v =
      ∑ i ∈ range k, ((bfs D V u (i+1)).card : ℤ)*g i := by
  classical
  induction k with
  | zero => simp [puncture]
  | succ k ih =>
    have dis : Disjoint (puncture D V u k) (bfs D V u (k+1)) := by
      apply disjoint_left.mpr
      intro x hx nx
      obtain ⟨j,hj,xj⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (bfs_disj j (k+1) (by have := (mem_Icc.mp hj).2; omega)) xj nx
    rw [puncture_succ,sum_union dis,ih (fun i hi => constant i (by omega)),sum_range_succ]
    congr 1
    calc
      _ = ∑ _v ∈ bfs D V u (k+1), g k := sum_congr rfl (constant k (by omega))
      _ = _ := by simp

/-- Exchange the order of the two sums in the pair budget. -/
private theorem weighted_prefix (w P : ℕ → ℤ) (h0 : P 0 = 0)
    (step : ∀ i, P (i + 1) = P i + w i) (k : ℕ) :
    ∑ i ∈ range k, w i*((k : ℤ)-1-i) = ∑ i ∈ range k, P i := by
  have mass (m : ℕ) : ∑ i ∈ range m, w i = P m := by
    induction m with
    | zero => simp [h0]
    | succ m im => rw [sum_range_succ,im,step]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ]
    have term (i : ℕ) : w i*((k:ℤ)+1-1-i)=w i*((k:ℤ)-1-i)+w i := by ring
    simp_rw [term]
    rw [sum_add_distrib,ih,mass]
    ring

private theorem twice_prefix (P X : ℕ → ℤ) (r : ℤ) (bal : ∀ i, P i = r * i+X i) (k : ℕ) :
    2*(∑ i ∈ range k, P i)=r*k*((k:ℤ)-1)+2*(∑ i ∈ range k, X i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,sum_range_succ,Nat.cast_succ,bal]
    linarith only [ih,show r*((k:ℤ)+1)*(k+1-1)=r*k*(k-1)+2*(r*k) by ring]

/-- Graph form of the sharpened §5 budget at an actual failure.
n and H are signed; the width, degree and completion charges are natural. -/
theorem graph_budget {D : CH.Digraph} {V : Finset ℕ} {q r u k e d h : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (half : 2 * k ≤ q) (kq : k + 2 ≤ q) (nq : (bfs D V u (k + 1)).card ≤ 2 * q)
    (hp : 1 ≤ h) (hn : h ≤ (bfs D V u (k + 1)).card) (width : (bfs D V u (k + 1)).card + d ≤ r + h)
    (safe : 1 ≤ e ∨ (bfs D V u (k + 1)).card ≤ q) (d2 : 2 ≤ d) (dq : d ≤ q) (win : 2 * d - 5 ≤ q) (dk : d ≤ k + 2)
    (short : (bfs D V u (k + 2)).card + e < r)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (L : ℤ)
    (height : L ≤ (d * (q - k) : ℕ) - ((h + h * (d - (e + 1)) + ((bfs D V u (k + 1)).card - q) : ℕ) : ℤ) +
      ((bfs D V u (k + 1)).card : ℤ) - r) :
    let w := fun i => ((bfs D V u (i+1)).card : ℤ)
    let P := fun i => ((puncture D V u i).card : ℤ)
    let X := fun i => P i-(r:ℤ)*i
    let n := ((bfs D V u (k+1)).card : ℤ)-r
    ∑ i ∈ range k, w i*max 0 (L-(r:ℤ)*((k:ℤ)-1-i)) ≤ 
      (r:ℤ)*k*(r-1:ℤ)+2*(r:ℤ)*k*(X k+n)-2*(r:ℤ)*(∑ i ∈ range k, X i)
        +(X k)^2-X k+2*n*X k := by
  classical
  let U := puncture D V u k
  let w := fun i => ((bfs D V u (i+1)).card : ℤ)
  let P := fun i => ((puncture D V u i).card : ℤ)
  let X := fun i => P i-(r:ℤ)*i
  let n := ((bfs D V u (k+1)).card : ℤ)-r
  let Δ : ℤ := (d*(q-k) : ℕ) - ((h+h*(d-(e+1))+((bfs D V u (k+1)).card-q) : ℕ) : ℤ)
  let dep (y : ℕ) := if hy : y ∈ U then Classical.choose (mem_biUnion.mp hy) else 0
  have uniq {y i : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (yi : y ∈ bfs D V u i) : dep y=i := by
    have yu : y ∈ U := mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨i1,ik⟩,yi⟩
    simp only [dep,dite_eq_left yu]
    by_contra ne
    exact disjoint_left.mp (bfs_disj _ i ne) (Classical.choose_spec (mem_biUnion.mp yu)).2 yi
  let R := Rel D V u k
  let ell := fun y => (r:ℤ)*((k:ℤ)-dep y)-n
  have lower (y : ℕ) (yu : y ∈ U) : ell y ≤ (ClaudePair.outR U R y).card := by
    obtain ⟨j,hj,yj⟩ := mem_biUnion.mp yu
    obtain ⟨j1,jk⟩ := mem_Icc.mp hj
    obtain ⟨S,su,rr,c⟩ := row_lower free hu (by omega) j1 jk yj
      (low y (bfs_sub hu j yj) (k+1-j) (by omega))
    have incl : S ⊆ ClaudePair.outR U R y := fun x hx => mem_filter.mpr ⟨su hx,rr x hx⟩
    have cnt := (Nat.add_le_add_right (card_le_card incl) (bfs D V u (k+1)).card)
    have cz : (r:ℤ)*((k:ℤ)+1-j) ≤ ((ClaudePair.outR U R y).card : ℤ)+(bfs D V u (k+1)).card := by
      have nz : j ≤ k+1 := by omega
      have original : (r:ℤ)*((k+1-j:ℕ):ℤ) ≤ ((ClaudePair.outR U R y).card : ℤ)+(bfs D V u (k+1)).card := by
        exact_mod_cast c.trans cnt
      simpa only [Nat.cast_sub nz,Nat.cast_succ] using original
    dsimp only [ell,n]
    rw [uniq j1 jk yj]
    linarith
  have upper (x : ℕ) (xu : x ∈ U) : ((ClaudePair.inR U R x).card:ℤ)+Δ ≤ (U.card:ℤ)-1 := by
    have cut := ExtPairCap.pair_column_cap (Pred := ClaudePair.inR U R x)
      free hu deg kq nq hp hn width safe d2 dq win dk short xu
      (fun y hy => column_walk (mem_filter.mp hy).2)
    change (ClaudePair.inR U R x).card+1+d*(q-k) ≤ U.card+h+h*(d-(e+1))+((bfs D V u (k+1)).card-q) at cut
    dsimp only [Δ]
    omega
  have cap := ClaudePair.cap_count (U := U) (R := R)
    (fun x _ h => h.1 rfl) (fun _ _ _ _ h => ExtPairPaths.asymm free hu half h)
    ell Δ lower upper
  have small := sum_shell (k := k) (D := D) (V := V) (u := u)
    (F := ell) (g := fun i => (r:ℤ)*((k:ℤ)-1-i)-n) (by
      intro i ik y yi
      dsimp only [ell]
      rw [uniq (i := i+1) (by omega) (by omega) yi,Nat.cast_succ]
      ring)
  have big := sum_shell (k := k) (D := D) (V := V) (u := u)
    (F := fun y => max 0 (Δ-ell y))
    (g := fun i => max 0 (Δ+n-(r:ℤ)*((k:ℤ)-1-i))) (by
      intro i ik y yi
      dsimp only [ell]
      rw [uniq (i := i+1) (by omega) (by omega) yi,Nat.cast_succ]
      congr 1; ring)
  change ∑ y ∈ puncture D V u k, max 0 (Δ-ell y) ≤ 
    (P k)*(P k-1)-2*(∑ y ∈ puncture D V u k, ell y) at cap
  rw [small,big] at cap
  have base : P 0=0 := by simp [P,puncture]
  have plus (i : ℕ) : P (i+1)=P i+w i := by
    dsimp only [P,w]; rw [ExtFloorDepth.next_card,Nat.cast_add]
  have mass (t : ℕ) : ∑ i ∈ range t, w i=P t := by
    induction t with
    | zero => simpa using base.symm
    | succ i ih => rw [sum_range_succ,ih,plus]
  have linear : (∑ i ∈ range k, w i*((r:ℤ)*((k:ℤ)-1-i)-n)) =
      (r:ℤ)*(∑ i ∈ range k, P i)-n*P k := by
    simp_rw [show ∀ i : ℕ, w i*((r:ℤ)*((k:ℤ)-1-i)-n) =
      (r:ℤ)*(w i*((k:ℤ)-1-i))-n*w i by intro i; ring]
    rw [sum_sub_distrib,← mul_sum,← mul_sum,weighted_prefix w P base plus,mass]
  change (∑ i ∈ range k, w i*max 0 (Δ+n-(r:ℤ)*((k:ℤ)-1-i))) ≤ 
    P k*(P k-1)-2*(∑ i ∈ range k, w i*((r:ℤ)*((k:ℤ)-1-i)-n)) at cap
  rw [linear] at cap
  have double := twice_prefix P X r (fun i => by dsimp [X]; ring) k
  have mult := congrArg (fun a : ℤ => (r:ℤ)*a) double
  have endval : P k=(r:ℤ)*k+X k := by dsimp [X]; ring
  change (∑ i ∈ range k, w i*max 0 (L-(r:ℤ)*((k:ℤ)-1-i))) ≤ _
  apply le_trans (b := ∑ i ∈ range k, w i*max 0 (Δ+n-(r:ℤ)*((k:ℤ)-1-i)))
  · apply sum_le_sum
    intro i _
    have clip : L ≤ Δ+n := by
      change L ≤ Δ+(↑(bfs D V u (k+1)).card : ℤ)-r at height
      dsimp only [n]; linarith only [height]
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right clip _)) (Int.natCast_nonneg _)
  · change _ ≤ (r:ℤ)*k*((r:ℤ)-1)+2*(r:ℤ)*k*(X k+n)-2*(r:ℤ)*(∑ i ∈ range k, X i)
        +(X k)^2-X k+2*n*X k
    rw [endval] at cap
    linarith only [cap,mult]

/-- Integer parameters of the cubic estimate. K excludes the shallow levels
where d=q/4 would exceed the allowed outgoing-ball degree. -/
theorem cubic_parameters {q r k : ℕ} (rq : r ≤ q) (two : q ≤ 2 * r)
    (cube : 1024 * r ^ 2 < q ^ 3) (deep : K q r < k + 2) (half : k + 2 ≤ q - q / 2) :
    let d := q/4
    64 ≤ d ∧ d ≤ r ∧ d ≤ k ∧ 2*d ≤ q-k ∧ d+2*r ≤ d^2 ∧ 6*r^2*k < d^4 := by
  let d := q/4
  let m := (q+1)/2
  have qp : 0<q := by
    by_contra! no
    have eq : q=0 := by omega
    simp [eq] at cube
  have large : 256<q := by
    by_contra! bound
    have h := Nat.mul_le_mul bound (Nat.pow_le_pow_left two 2)
    nlinarith only [cube,h]
  have d64 : 64 ≤ d := by dsimp [d]; omega
  have dr : d ≤ r := by dsimp [d]; omega
  have mr : m ≤ r := by dsimp [m]; omega
  have md : 2*d ≤ m := by dsimp [m,d]; omega
  have dcap : q ≤ 4*d+3 := by dsimp [d]; omega
  have thick : d+2*r ≤ d^2 := by nlinarith [Nat.mul_le_mul_left d d64]
  have product : d*q ≤ m*(q-m) := by
    have splitq : m+(q-m)=q := by dsimp [m]; omega
    have right : 2*d ≤ q-m := by dsimp [d,m]; omega
    have first := Nat.mul_le_mul_right (q-m) md
    have second := Nat.mul_le_mul_left m right
    calc
      d*q = d*(m+(q-m)) := congrArg (d*·) splitq.symm
      _ ≤ m*(q-m) := by nlinarith only [first,second]
  have used : d ≤ m*(q-m)/r := (Nat.le_div_iff_mul_le (by omega : 0<r)).mpr
    ((Nat.mul_le_mul_left d rq).trans product)
  have sq : 2*r-1 ≤ m*m := by
    apply (Nat.sub_le (2*r) 1).trans
    nlinarith only [Nat.mul_le_mul md md,thick,Nat.zero_le d]
  have kbase : d+2 ≤ K q r := by
    unfold K
    dsimp only
    rw [min_eq_right mr]
    have qo : 2*m-5 ≤ q := by dsimp [m]; omega
    split
    · dsimp [d]; omega
    · simp only [show 2 ≤ m ∧ m ≤ r ∧ 2*m-5 ≤ q ∧ 2*r-1 ≤ m*m from ⟨by omega,mr,qo,sq⟩]
      unfold ExtFloorDepth.depth
      exact le_min (by dsimp [d]; omega) (le_min (by omega) (by omega))
  have dk : d ≤ k := by omega
  have room : 2*d ≤ q-k := by dsimp [d]; omega
  have four : 4*q ≤ 17*d := by omega
  have power := Nat.pow_le_pow_left four 4
  have strong := Nat.mul_lt_mul_of_pos_right cube qp
  have kk := Nat.mul_le_mul_left (3*r^2) (show 2*k ≤ q by omega)
  refine ⟨d64,dr,dk,room,thick,?_⟩
  change 6*r^2*k < d^4
  nlinarith only [power,strong,kk,Nat.zero_le (r^2*q)]

theorem empty_top {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r2 : 2 ≤ r) (rq : r ≤ q) (strip : q ≤ 2 * r - 6) (half : k + 2 ≤ q - q / 2)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e) (er : e < r)
    (empty : (bfs D V u (k + 1)).card = 0) : False := by
  let U := puncture D V u k
  let m := q-q/2
  have last : puncture D V u (k+1)=U := by rw [puncture_succ,card_eq_zero.mp empty,union_empty]
  rw [last] at prev
  have nonempty : U.Nonempty := card_pos.mp (by nlinarith)
  have inside : U ⊆ V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i xi
  have mm : m ≤ r := by dsimp [m]; omega
  have base := ExtCapstoneDegree.capstone_degree (show 2 ≤ m by dsimp [m]; omega)
    (show m ≤ q by dsimp [m]; omega) (show 2*m-5 ≤ q by dsimp [m]; omega)
    D U nonempty (fun x hx => mm.trans ((deg x (inside hx)).trans (card_le_card (by
      intro y hy
      have loc := puncture_step free hu (by omega : k+1 ≤ q) hx hy
      exact mem_outN.mpr ⟨last ▸ loc,(mem_outN.mp hy).2⟩)))) (free.mono_set inside)
  have card := Nat.mul_le_mul rq (show k+2 ≤ m from half)
  nlinarith


/-- The remaining half-depth level in the cubic region. For example
r=q=1025 satisfies both strip inequalities and the strict cubic hypothesis. -/
theorem pair_remaining_all {q r : ℕ} (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (cube : 1024 * r ^ 2 < q ^ 3) : RemainingAll q r := by
  classical
  intro D V u k e free reg hu _ deep half low prev er _
  let d := q/4
  obtain ⟨d64,dr,dk,room,thick,power⟩ := cubic_parameters rq (by omega) cube deep half
  change 64 ≤ d at d64
  change d ≤ r at dr
  change d ≤ k at dk
  change 2*d ≤ q-k at room
  change d+2*r ≤ d^2 at thick
  change 6*r^2*k<d^4 at power
  have deg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  let N := (bfs D V u (k+1)).card
  have np : 0<N := by
    by_contra! no
    exact empty_top free hu deg (by omega) rq strip half prev er (by change N=0; omega)
  let w (i : ℕ) : ℤ := (bfs D V u (i+1)).card
  let P (i : ℕ) : ℤ := (puncture D V u i).card
  let X (i : ℕ) : ℤ := P i-(r:ℤ)*i
  let n : ℤ := (N:ℤ)-r
  have plus (i : ℕ) : P (i+1)=P i+w i := by
    dsimp only [P,w]; rw [ExtFloorDepth.next_card,Nat.cast_add]
  have prior (i : ℕ) (ik : i ≤ k) : 0 ≤ X i := by
    have floor := low u hu i (by omega)
    dsimp [X,P]
    exact sub_nonneg.mpr (by exact_mod_cast floor)
  have ends : (e:ℤ)=X k+n := by
    have eq := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
    have h : P k + (N:ℤ) = (r:ℤ)*((k:ℤ)+1)+e := by
      dsimp only [P,N]
      exact_mod_cast (eq.symm.trans prev)
    dsimp only [X,n]; linarith
  have ne : n ≤ (e:ℤ) := by have := prior k le_rfl; omega
  have nsmall : N ≤ r+e := by dsimp [n] at ne; omega
  let h := max 1 (N+d-r)
  let L : ℤ := (d:ℤ)^2
  have hpos : 1 ≤ h := le_max_left _ _
  have hsize : h ≤ N := by dsimp [h]; omega
  have width : N+d ≤ r+h := by dsimp [h]; omega
  have hh : (h:ℤ)=max 1 ((d:ℤ)+n) := by dsimp [h,n]; omega
  have dd : ((d-(e+1):ℕ):ℤ)=max 0 ((d:ℤ)-(e+1)) := by omega
  have paid : ((N-q:ℕ):ℤ) ≤ max 0 n := by dsimp [n]; omega
  have cost := ExtPairUniform.signed_bill (r := (r:ℤ)) (d := (d:ℤ))
    (n := n) (E := (e:ℤ)) (loss := ((N-q:ℕ):ℤ)) (by omega) (by dsimp [n]; omega)
    ne (by positivity) (by omega) (by exact_mod_cast (show d+r ≤ d^2 by omega)) paid
  rw [← hh,← dd] at cost
  have product : 2*d^2 ≤ d*(q-k) := by nlinarith only [Nat.mul_le_mul_left d room]
  have height : L ≤ (d*(q-k):ℕ) - ((h+h*(d-(e+1))+(N-q):ℕ):ℤ) + n := by
    have prod : 2*(d:ℤ)^2 ≤ ((d*(q-k):ℕ):ℤ) := by exact_mod_cast product
    push_cast only [Nat.cast_add,Nat.cast_mul] at prod ⊢
    dsimp only [L]; linarith only [prod,cost]
  by_contra! short
  have raw := graph_budget free hu deg (by omega : 2*k ≤ q) (by omega) (nsmall.trans (by omega))
    hpos hsize width (by change 1 ≤ e ∨ N ≤ q; omega) (by omega : 2 ≤ d) (by omega) (by omega)
    (by omega) short low L (by
      change L ≤ ((d*(q-k):ℕ):ℤ)-((h+h*(d-(e+1))+(N-q):ℕ):ℤ)+(N:ℤ)-r
      rw [add_sub_assoc]
      exact height)
  let f (i : ℕ) := max 0 (L-(r:ℤ)*((k:ℤ)-i))
  have Lnon : 0 ≤ L := sq_nonneg _
  have f0 : f 0=0 := by
    have enough : d^2 ≤ r*k := by nlinarith only [Nat.mul_le_mul dr dk]
    dsimp only [f,L]; rw [Nat.cast_zero,sub_zero,max_eq_left (by exact sub_nonpos.mpr (by exact_mod_cast enough))]
  have fk : f k=L := by simp [f,Lnon]
  have slope (i : ℕ) (_ : i<k) : f i ≤ f (i+1) ∧ f (i+1) ≤ f i+r ∧ 0 ≤ f i := by
    dsimp only [f]
    rw [Nat.cast_succ,show L-(r:ℤ)*((k:ℤ)-(i+1))=L-(r:ℤ)*((k:ℤ)-i)+r by ring]
    omega
  have weights : ∀ i : ℕ, f (i+1)=max 0 (L-(r:ℤ)*((k:ℤ)-1-i)) := by
    intro i
    dsimp only [f]; rw [Nat.cast_succ]; congr 2; ring
  have bound := ExtPairUniform.profile_budget (r:ℤ) n (e:ℤ) w X f k (by omega) f0
    (by simp [X,P,puncture]) (prior k le_rfl) (by omega) ends
    (fun i hi => prior i hi.le) (fun i _ => by dsimp only [X]; rw [plus,Nat.cast_succ]; ring)
    slope (by rw [fk]; dsimp only [L]; exact_mod_cast (show 2*r ≤ d^2 by omega)) (by
      simp_rw [weights]
      rw [ends]
      exact raw)
  rw [fk] at bound
  dsimp only [L] at bound
  have contradiction : (6:ℤ)*r^2*k < (d:ℤ)^4 := by exact_mod_cast power
  nlinarith only [bound,contradiction]

theorem deep_floor_cubic {q r : ℕ} (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (cube : 1024 * r ^ 2 < q ^ 3) : DeepFloor q r := by
  have r3 : 3 ≤ r := by
    by_contra! small
    have z : q=0 := by omega
    simp [z] at cube
  exact deep_from_remaining_all r3 rq (pair_remaining_all rq strip cube)

theorem ch_cubic {q r : ℕ} (rq : r ≤ q) (strip : q ≤ 2 * r - 6)
    (cube : 1024 * r ^ 2 < q ^ 3) : CHdegAt q r := by
  have r3 : 3 ≤ r := by
    by_contra! small
    have z : q=0 := by omega
    simp [z] at cube
  exact ch_of_deep (by omega) (by omega) rq (deep_floor_cubic rq strip cube)

theorem ch_cubic_without_upper {q r : ℕ} (rq : r ≤ q)
    (cube : 1024 * r ^ 2 < q ^ 3) : CHdegAt q r := by
  by_cases strip : q ≤ 2*r-6
  · exact ch_cubic rq strip cube
  by_cases zr : r=0
  · subst r; intro D V ne _ _; simpa using card_pos.mpr ne
  by_cases one : r=1
  · subst r; exact base_one
  exact ExtCapstoneDegree.capstone_degree (by omega) rq (by omega)

#print axioms graph_budget
#print axioms cubic_parameters
#print axioms empty_top
#print axioms pair_remaining_all
#print axioms deep_floor_cubic
#print axioms ch_cubic
#print axioms ch_cubic_without_upper

end LeanCH.BR.ExtPairTheorem




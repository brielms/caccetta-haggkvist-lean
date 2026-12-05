import checkpoints.laws_external_20261130.results.ext_shell_packing_bfs

namespace LeanCH.BR.ExtPairedDepth
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtTailVector ExtShellPacking

/-- A width below the proposed deletion size contributes a shortfall. If one
such width occurs, the residual shortfall already pays all positive excess. -/
theorem narrow_credit (s : Finset ℕ) (w : ℕ → ℕ) {d r e : ℕ}
    (order : (∑ i ∈ s, w i) ≤ s.card * r + e)
    (room : (∑ i ∈ s, (w i - r)) + d ≤ r) :
    (∑ i ∈ s, w i)+(∑ i ∈ s, (d-w i)) ≤ s.card*r+e := by
  by_cases low : ∃ i ∈ s, w i<d
  · obtain ⟨i,hi,narrow⟩ := low
    let extra := fun j => (r-w j)-(d-w j)
    have rd : d ≤ r := by omega
    have balance : (∑ j ∈ s, w j)+(∑ j ∈ s, (d-w j))+(∑ j ∈ s, extra j)
        = s.card*r+(∑ j ∈ s, (w j-r)) := by
      rw [← sum_add_distrib,← sum_add_distrib,← sum_const_nat (m := r) (s := s) (by intros; rfl),
        ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      dsimp [extra]
      omega
    have singled : extra i ≤ ∑ j ∈ s, extra j := single_le_sum (fun j _ => Nat.zero_le (extra j)) hi
    have enough : r-d ≤ extra i := by dsimp [extra]; omega
    omega
  · have zeros : (∑ i ∈ s, (d-w i))=0 := sum_eq_zero (fun i hi => by
        have : d ≤ w i := by by_contra! bad; exact low ⟨i,hi,bad⟩
        omega)
    simpa [zeros] using order

/-- For every donor from the second layer through depth n, the closure bound supplies half
the degree or the whole shell, whichever is smaller. -/
theorem half_capacity_excess {q r n i earlier prev width : ℕ} (n2 : 2 ≤ n)
    (lowR : 4 * n ≤ r) (highR : r ≤ 4 * n+3) (rq : r ≤ q)
    (lo : 2 ≤ i) (hi : i ≤ n) (sw : width ≤ r)
    (order : earlier + prev ≤ (i - 1) * r + (r - 2 * n)) :
    min (2*n) width ≤ capacity q r i earlier prev width := by
  classical
  by_cases empty : width=0
  · simp [empty]
  let d := 2*n
  let c := r-d+1
  let p := min d width
  let h := width+1-p
  have pw : p ≤ width := min_le_right _ _
  have pd : p ≤ d := min_le_left _ _
  have p1 : 1 ≤ p := by dsimp [p,d]; omega
  have h1 : 1 ≤ h := by dsimp [h]; omega
  have hw : h ≤ width := by dsimp [h]; omega
  have hd : h ≤ c := by dsimp [h,p,c,d]; omega
  have quota : c ≤ r+h-width := by dsimp [h,c,d] at *; omega
  have ad : c ∈ certifiedDegrees q r := by
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp [c,d]; omega,by dsimp [c,d]; omega⟩,
      Or.inr (by dsimp [c,d]; omega)⟩
  have bill : earlier+prev+h*c ≤ q*c := by
    have a := Nat.mul_le_mul_right r (show i-1 ≤ n-1 by omega)
    have red := congrArg (fun t : ℕ => t*r) (show n-1+1=n by omega)
    have b := Nat.mul_le_mul_right c hd
    have lim := Nat.mul_le_mul_right c rq
    have cc : c+d=r+1 := by dsimp [c,d]; omega
    have ga := congrArg (fun t : ℕ => t*c) cc
    have floor : n*r+(r-d) ≤ (d-1)*c +r := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le lowR
      have t : c=2*n+a+1 := by dsimp [c,d]; omega
      dsimp [d]; rw [ha,t]
      have sub := congrArg (fun z : ℕ => z*(2*n+a+1)) (show 2*n-1+1=2*n by omega)
      rw [show 4*n+a-2*n=2*n+a by omega]
      nlinarith only [sub,n2,Nat.mul_le_mul_right a (show 1 ≤ n by omega)]
    have sub := congrArg (fun z : ℕ => z*c) (show d-1+1=d by dsimp [d]; omega)
    nlinarith only [a,red,order,b,lim,ga,floor,sub]
  have pair : (h,c) ∈ (((Icc 1 width) ×ˢ (certifiedDegrees q r)).filter fun z =>
      1 ≤ r+z.1-width ∧ earlier+prev*(1+(z.2-(r+z.1-width)))+z.1*z.2 ≤ q*z.2) := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨h1,hw⟩,ad⟩,by dsimp [c,d] at quota; omega,?_⟩
    simpa [Nat.sub_eq_zero_of_le quota] using bill
  have cap : closureCap q r earlier prev width (certifiedDegrees q r) ≤ h-1 :=
    min'_le _ _ (mem_insert_of_mem (mem_image.mpr ⟨(h,c),pair,rfl⟩))
  simp only [capacity,ite_eq_right (show i ≠ 1 by omega)]
  change p ≤ width-_
  dsimp [h] at cap
  omega

/-- Two-unit specialization of the raw donor bound. -/
theorem half_capacity {q r n i earlier prev width : ℕ} (n2 : 2 ≤ n)
    (lowR : 4 * n ≤ r) (highR : r ≤ 4 * n+3) (rq : r ≤ q)
    (lo : 2 ≤ i) (hi : i ≤ n) (sw : width ≤ r)
    (order : earlier + prev ≤ (i - 1) * r + 2) :
    min (2*n) width ≤ capacity q r i earlier prev width := by
  exact half_capacity_excess n2 lowR highR rq lo hi sw (by omega)

/-- Each wide shell contributes at least one unit of positive excess. -/
private theorem wide_count (w : ℕ → ℕ) (s : Finset ℕ) (r : ℕ) :
    (s.filter (fun i => r<w i)).card ≤ ∑ i ∈ s, (w i-r) := by
  let wide := s.filter fun i => r<w i
  have units : (∑ i ∈ wide, 1) ≤∑ i ∈ wide, (w i-r) := sum_le_sum (fun i hi => by
    have := (mem_filter.mp hi).2
    omega)
  have rest : (∑ i ∈ wide, (w i-r)) ≤∑ i ∈ s, (w i-r) := sum_le_sum_of_subset (filter_subset _ _)
  simpa [wide] using units.trans rest

/-- A bad pair has its own wide vertex index. No two disjoint pairs can charge
the same index. -/
private theorem select_pairs (w : ℕ → ℕ) {n r x : ℕ}
    (few : ((Icc 1 (n + 1)).filter (fun i => r < w i)).card ≤ x) :
    ∃ s : Finset ℕ, (n+1)/2 ≤ s.card+x ∧
      ∀ i ∈ s, 1 ≤ i ∧ i ≤ n ∧ i%2=1 ∧ w i ≤ r ∧ w (i+1) ≤ r := by
  classical
  let cand := (Icc 1 ((n+1)/2)).image (fun j => 2*j-1)
  let s := cand.filter (fun i => w i ≤ r ∧ w (i+1) ≤ r)
  have pos {i} (hi : i ∈ cand) : 1 ≤ i ∧ i ≤ n ∧ i%2=1 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hj
    omega
  have count : cand.card=(n+1)/2 := by
    dsimp [cand]
    rw [card_image_of_injOn (by intro a ha b hb eq; dsimp at eq; have := (mem_Icc.mp ha).1; have := (mem_Icc.mp hb).1; omega),Nat.card_Icc]
    omega
  let wrong := (Icc 1 (n+1)).filter fun i => r<w i
  change wrong.card ≤ x at few
  let witness := fun i => if r<w i then i else i+1
  have failed : (cand \ s).card ≤ wrong.card := by
    apply card_le_card_of_injOn witness
    · intro i hi
      obtain ⟨inside,excluded⟩ := mem_sdiff.mp hi
      obtain ⟨lo,up,_⟩ := pos inside
      have miss : ¬(w i ≤ r ∧ w (i+1) ≤ r) := fun h => excluded (mem_filter.mpr ⟨inside,h⟩)
      by_cases wi : r<w i
      · exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp [witness]; split <;> omega),by simp [witness,wi]⟩
      · have later : r<w (i+1) := by omega
        exact mem_filter.mpr ⟨mem_Icc.mpr (by dsimp [witness]; split <;> omega),by simpa [witness,wi]⟩
    · intro i hi j hj same
      have ip := (pos (mem_sdiff.mp hi).1).2.2
      have jp := (pos (mem_sdiff.mp hj).1).2.2
      dsimp [witness] at same
      split at same <;> split at same <;> omega
  have add := card_sdiff_add_card_eq_card (filter_subset (fun i => w i ≤ r ∧ w (i+1) ≤ r) cand)
  change (cand \ s).card+s.card=cand.card at add
  refine ⟨s,by omega,?_⟩
  intro i hi
  obtain ⟨inside,allowed⟩ := mem_filter.mp hi
  obtain ⟨lo,up,parity⟩ := pos inside
  exact ⟨lo,up,parity,allowed⟩

/-- Vertices saved from the initial shells, together with all numeric
hypotheses needed by either small-top or wide-top packing. -/
structure Bank (D : CH.Digraph) (V : Finset ℕ) (u q r n k E : ℕ) (s : Finset ℕ) : Prop where
  early : ∀ i ∈ s, 1 ≤ i ∧ i < k
  small : ∀ i ∈ s, (bfs D V u i).card ≤ q
  sizes : ∀ i ∈ s, min (2*n) (bfs D V u i).card ≤ capacity q r i (puncture D V u (i-2)).card
    (bfs D V u (i-1)).card (bfs D V u i).card
  after : ∀ i ∈ s, (bfs D V u (i+1)).card ≤ r
  time : ∀ i ∈ s, min (2*n) (bfs D V u i).card+(k-i)+1 ≤ q
  loss : ∀ j, 1 ≤ j → j<k → 2*n+(if j ∈ s then min (2*n) (bfs D V u j).card else 0)
    +(if j+1 ∈ s then min (2*n) (bfs D V u (j+1)).card else 0) ≤ r
  retained : (puncture D V u k).card-(∑ i ∈ s, min (2*n) (bfs D V u i).card)+(2*n)*(2*n) ≤ r*(2*n)+E

/-- The paired deletion bank depends only on the measured BFS profile. -/
theorem paired_bank {D : CH.Digraph} {V : Finset ℕ} {u q r n k E x : ℕ}
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (wide : n < k → ((Icc 1 (n + 1)).filter (fun i => r < (bfs D V u i).card)).card ≤ x)
    (positive : n < k → (∑ i ∈ Icc 1 k, ((bfs D V u i).card - r)) ≤ r - 2*n)
    (order : (puncture D V u k).card ≤ k * r+E) : ∃ s, Bank D V u q r n k E s := by
  classical
  have lowR : 4*n ≤ r := by omega
  have highR : r ≤ 4*n+3 := by omega
  let w := fun i => (bfs D V u i).card
  let d := 2*n
  let p := fun i => min d (w i)
  let S := Icc 1 k
  change n<k → (∑ i ∈ S, (w i-r)) ≤ r-2*n at positive
  obtain ⟨s,reach,used,early,eligible⟩ : ∃ s : Finset ℕ, 2*k ≤ 2*n+s.card ∧
      (∀ i ∈ s, n<k) ∧ (∀ i ∈ s, i<k) ∧ (∀ i ∈ s, 1 ≤ i ∧ i ≤ n ∧ i%2=1 ∧ w i ≤ r ∧ w (i+1) ≤ r) := by
    by_cases short : k ≤ n
    · exact ⟨∅,by simp; omega,by simp,by simp,by simp⟩
    · obtain ⟨s,hc,hs⟩ := select_pairs w (wide (by omega))
      exact ⟨s,by omega,fun _ _ => by omega,fun i hi => (hs i hi).2.1.trans_lt (by omega),hs⟩
  have incl : s ⊆ S := fun i hi => mem_Icc.mpr ⟨by have := (eligible i hi).1; omega,
    (early i hi).le⟩
  have pk : (puncture D V u k).card=∑ i ∈ S, w i := puncture_card
  have sc : S.card=k := by simp [S,Nat.card_Icc]
  have credit : (puncture D V u k).card+(∑ i ∈ s, (d-w i)) ≤ k*r+E := by
    by_cases deep : n<k
    · have lim := positive deep
      have c := narrow_credit S w (d := d) (r := r) (e := E)
        (by rw [sc,←pk]; exact order) (by dsimp [d]; omega)
      rw [← pk,sc] at c
      have shorter : (∑ i ∈ s, (d-w i)) ≤∑ i ∈ S, (d-w i) := sum_le_sum_of_subset incl
      omega
    · have empty : s=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => deep (used i hi))
      simpa [empty] using order
  have saved : (∑ i ∈ s, p i)+(∑ i ∈ s, (d-w i))=s.card*d := by
    rw [← sum_add_distrib]
    exact sum_const_nat (by intro i hi; dsimp [p]; omega)
  have scaled := Nat.mul_le_mul_right d reach
  have retained : (puncture D V u k).card-(∑ i ∈ s, p i)+d*d ≤ r*d+E := by
    have bound : k*r+d*d ≤ r*d+s.card*d := by
      obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le lowR
      have limit := Nat.mul_le_mul_right a (show k ≤ 2*n by omega)
      rw [ha]; dsimp [d] at scaled ⊢
      nlinarith only [scaled,limit]
    have positiveRoom : d*d ≤ r*d := Nat.mul_le_mul_right d (by dsimp [d]; omega)
    omega
  have prefix_room (j : ℕ) (jk : j ≤ k) (deep : n<k) : (puncture D V u j).card ≤ j*r+(r-2*n) := by
    rw [puncture_card]
    change (∑ i ∈ Icc 1 j, w i) ≤ _
    have pos : (∑ i ∈ Icc 1 j, (w i-r)) ≤∑ i ∈ S, (w i-r) :=
      sum_le_sum_of_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans jk⟩)
    have individual : (∑ i ∈ Icc 1 j, w i) ≤∑ i ∈ Icc 1 j, (r+(w i-r)) :=
      sum_le_sum (fun i _ => by omega)
    simp [sum_add_distrib,Nat.card_Icc] at individual
    have := positive deep
    omega
  have cap {i} (inside : i ∈ s) : p i ≤ capacity q r i
      (puncture D V u (i-2)).card (w (i-1)) (w i) := by
    obtain ⟨lo,hi,_,sw,_⟩ := eligible i inside
    by_cases first : i=1
    · subst i
      simp [capacity,p]
    apply half_capacity_excess n2 lowR highR rq (by omega) hi sw
    have c := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := i-2)
    rw [show i-2+1=i-1 by omega] at c
    exact c.symm.le.trans (prefix_room _ (by have := early i inside; omega) (used i inside))
  refine ⟨s,⟨fun i hi => ⟨(eligible i hi).1,early i hi⟩,
    fun i hi => (eligible i hi).2.2.2.1.trans rq,fun _ hi => cap hi,
    fun i hi => (eligible i hi).2.2.2.2,?_,?_,retained⟩⟩
  · intro i hi
    have := (eligible i hi).1
    change p i+(k-i)+1 ≤ q
    dsimp [p,d]
    omega
  · intro j _ _
    change d+(if j ∈ s then p j else 0)+(if j+1 ∈ s then p (j+1) else 0) ≤ r
    have apart : j ∈ s → j+1 ∉ s := by
      intro hj hn
      have := (eligible j hj).2.2.1
      have := (eligible (j+1) hn).2.2.1
      omega
    by_cases a : j ∈ s
    · simp [a,apart a,p,d]; omega
    · by_cases c : j+1 ∈ s <;> simp [a,c,p,d] <;> omega

/-- Packing half-degree slices from disjoint consecutive pairs extends the cumulative
window beyond the quarter-depth completion budget. Excess counts positive
parts, so wide shells may be interspersed with arbitrarily narrow ones. -/
theorem paired_window_counted {D : CH.Digraph} {V : Finset ℕ} {u q r n k b e x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (wide : n < k → ((Icc 1 (n + 1)).filter (fun i => r < (bfs D V u i).card)).card ≤ x)
    (positive : n < k → (∑ i ∈ Icc 1 k, ((bfs D V u i).card - r)) ≤ r - 2*n)
    (order : (puncture D V u k).card ≤ k * r+(b + e))
    (top : (bfs D V u (k + 1)).card + b = r) (bd : b < 2 * n) (ed : e < 2 * n) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let d := 2*n
  obtain ⟨s,bank⟩ := paired_bank n2 period rq depth wide positive order
  have h1 : 1 ≤ d-b := by dsimp [d]; omega
  have weight : (d-b)+(d-b)*(d-(e+1))+(b+e) ≤ d*d := by
    have d4 : 4 ≤ d := by dsimp [d]; omega
    have u1 := congrArg (fun x : ℕ => x*d) (show d-b+b=d by omega)
    have u2 := congrArg (fun x : ℕ => (d-b)*x) (show d-(e+1)+1+e=d by omega)
    by_cases bz : b=0
    · subst b; simp only [Nat.sub_zero,Nat.zero_add] at *
      nlinarith only [u2,Nat.mul_le_mul_right e (show 1 ≤ d by omega)]
    · have left := Nat.mul_le_mul_right b (show 2 ≤ d by omega)
      have right := Nat.mul_le_mul_right e h1
      nlinarith only [u1,u2,left,right]
  refine bfs_packed_floor (chosen := s) (p := fun i => min d (bfs D V u i).card) (d := d) (h := d-b)
    free hu degree rq (by omega) bank.early bank.small bank.sizes bank.after bank.time bank.loss
    (by dsimp [d]; omega) h1 (by omega) (by dsimp [d]; omega) (by dsimp [d]; omega)
    (ExtCapstoneDegree.capstone_degree (by dsimp [d]; omega) (by dsimp [d]; omega) (by dsimp [d]; omega)) ?_
  have scaledQ := Nat.mul_le_mul_right d rq
  have retained := bank.retained
  dsimp [d] at *
  omega

/-- An unrestricted positive-excess budget. Above the quarter radius the
depth condition itself ensures that the positive excess fits the raw donors. -/
theorem paired_window_all {D : CH.Digraph} {V : Finset ℕ} {u q r n k b e x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (positive : (∑ i ∈ Icc 1 k, ((bfs D V u i).card - r)) ≤ x)
    (order : (puncture D V u k).card ≤ k * r+(b + e))
    (top : (bfs D V u (k + 1)).card + b = r) (bd : b < 2 * n) (ed : e < 2 * n) :
    r ≤ (bfs D V u (k+2)).card+e := by
  apply paired_window_counted free hu degree n2 period rq depth _ _ order top bd ed
  · intro deep
    have small := wide_count (fun i => (bfs D V u i).card) (Icc 1 (n+1)) r
    have more : (∑ i ∈ Icc 1 (n+1), ((bfs D V u i).card-r)) ≤
        ∑ i ∈ Icc 1 k, ((bfs D V u i).card-r) :=
      sum_le_sum_of_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)
    exact small.trans (more.trans positive)
  · intro deep
    have limit : x<(n+1)/2 := by omega
    omega

/-- The first two positive-excess rows as a specialization. -/
theorem paired_window {D : CH.Digraph} {V : Finset ℕ} {u q r n k b e x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2) (x2 : x ≤ 2)
    (positive : (∑ i ∈ Icc 1 k, ((bfs D V u i).card - r)) ≤ x)
    (order : (puncture D V u k).card ≤ k * r+(b + e))
    (top : (bfs D V u (k + 1)).card + b = r) (total : b + e ≤ 2) :
    r ≤ (bfs D V u (k+2)).card+e := by
  exact paired_window_all (x := min x 2) free hu degree n2 period rq
    (by simpa [Nat.min_eq_left x2] using depth) (le_min positive (positive.trans x2))
    order top (by omega) (by omega)

/-- At one unit above the positive-excess cap, two widths have zero net
excess but their shortfall to the deletion size is one. -/
theorem narrow_credit_boundary {r d : ℕ} (d1 : 1 ≤ d) (dr : d ≤ r) :
    let a := d-1
    let b := r+(r-d+1)
    a+b=2*r ∧ (a-r)+(b-r)=r-d+1 ∧ a+b+(d-a)+(d-b)=2*r+1 := by
  dsimp
  omega

#print axioms paired_bank
#print axioms narrow_credit_boundary
#print axioms paired_window_all
#print axioms paired_window_counted
#print axioms half_capacity_excess
#print axioms paired_window
#print axioms narrow_credit
#print axioms half_capacity
end LeanCH.BR.ExtPairedDepth

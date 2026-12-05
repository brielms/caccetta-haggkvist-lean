import checkpoints.laws_external_20261130.results.ext_paired_depth

namespace LeanCH.BR.ExtPairedCumulative
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtPairedDepth ExtShellPacking

/-- The narrow- and wide-top charges share the same polynomial identity.
The nonnegative square of the latest excess covers the cost of exceeding q. -/
theorem cumulative_price {r q d w E e : ℕ} (rq : r ≤ q) (wEq : w + E = r+e)
    (fit : E < d + e) (ed : e < d) :
    let h := d+e-E
    E+h+h*(d-(e+1))+(w-q) ≤ d*d := by
  let c := d-(e+1)
  let h := d+e-E
  have he : h+E=d+e := by dsimp [h]; omega
  have dc : d=c+(e+1) := by dsimp [c]; omega
  have ident : E+h+h*c+e*e+E*c=d*d := by
    calc
      _ = (h+E)*(c+1)+e*e := by ring
      _ = (d+e)*(c+1)+e*e := by rw [he]
      _ = d*d := by
        conv_lhs => rw [dc]
        conv_rhs => rw [dc]
        ring
  have square : e ≤ e*e := by
    by_cases zero : e=0
    · simp [zero]
    · simpa using Nat.mul_le_mul_right e (show 1 ≤ e by omega)
  change E+h+h*c+(w-q) ≤ d*d
  omega

/-- Given the two prior floors and their actual excesses, every top width
is covered by the same paired completion. The depth depends on the number
of wide shells in the donor prefix. -/
theorem counted_step {D : CH.Digraph} {V : Finset ℕ} {u q r n k x E e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (wide : n < k → ((Icc 1 (n + 1)).filter (fun i => r < (bfs D V u i).card)).card ≤ x)
    (positive : n < k → (∑ i ∈ Icc 1 k, ((bfs D V u i).card - r)) ≤ r - 2*n)
    (old : (puncture D V u k).card = k * r+E)
    (last : (puncture D V u (k + 1)).card = (k + 1) * r + e)
    (fit : E < 2 * n+e) (ed : e < 2 * n) : (k+2)*r ≤ (puncture D V u (k+2)).card := by
  classical
  let d := 2*n
  let w := (bfs D V u (k+1)).card
  let h := d+e-E
  have adj := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  have step : w+E=r+e := by
    change (puncture D V u (k+1)).card=(puncture D V u k).card+w at adj
    rw [Nat.add_mul,one_mul] at last
    omega
  have hh : h+E=d+e := by dsimp [h,d]; omega
  have f : E<d+e := fit
  have ed' : e<d := ed
  have charge := cumulative_price rq step f ed'
  change E+h+h*(d-(e+1))+(w-q) ≤ d*d at charge
  obtain ⟨s,bank⟩ := paired_bank n2 period rq depth wide positive old.le
  have retained := bank.retained
  have price := Nat.mul_le_mul_right d rq
  have result : r ≤ (bfs D V u (k+2)).card+e := by
    apply bfs_packed_wide_floor (chosen := s) (p := fun i => min d (bfs D V u i).card)
      (d := d) (h := h) free hu degree rq (by omega) bank.early bank.small bank.sizes bank.after
      bank.time bank.loss (by dsimp [d]; omega) (by omega)
    · change w ≤ 2*q; dsimp [d] at *; omega
    · change w ≤ q ∨ 1 ≤ e; omega
    · change h ≤ w; dsimp [d] at *; omega
    · change w+d ≤ r+h; omega
    · exact ExtCapstoneDegree.capstone_degree (by dsimp [d]; omega)
        (by dsimp [d]; omega) (by dsimp [d]; omega)
    · change (puncture D V u k).card-(∑ i ∈ s, min d (bfs D V u i).card)
          +h+h*(d-(e+1))+(w-q) ≤ q*d
      dsimp [d] at *
      omega
  have next := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k+1)
  change (puncture D V u (k+2)).card=(puncture D V u (k+1)).card+(bfs D V u (k+2)).card at next
  rw [Nat.add_mul,one_mul] at last
  rw [Nat.add_mul,two_mul]
  omega

/-- Any positive mass can be ignored below the quarter radius. -/
theorem quarter_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r8 : 8 ≤ r) (rq : r ≤ q) (quarter : k ≤ r / 4) : (k+2)*r ≤ (puncture D V u (k+2)).card := by
  let s := (r+1)/2
  have range : k*r ≤ s*(r-s) ∧ 2*r ≤ s*s := by
    let t := r/4
    have mult := Nat.mul_le_mul_right r quarter
    have residues : r=4*t ∨ r=4*t+1 ∨ r=4*t+2 ∨ r=4*t+3 := by dsimp [t]; omega
    change k*r ≤ t*r at mult
    rcases residues with a | a | a | a
    all_goals
      have t2 : 2 ≤ t := by dsimp [t]; omega
    · have p : s=2*t := by dsimp [s]; omega
      rw [p,show r-2*t=2*t by omega,a]; rw [a] at mult
      constructor <;> nlinarith [Nat.mul_le_mul_right t t2]
    · have p : s=2*t+1 := by dsimp [s]; omega
      rw [p,show r-(2*t+1)=2*t by omega,a]; rw [a] at mult
      constructor <;> nlinarith [Nat.mul_le_mul_right t t2]
    · have p : s=2*t+1 := by dsimp [s]; omega
      rw [p,show r-(2*t+1)=2*t+1 by omega,a]; rw [a] at mult
      constructor <;> nlinarith [Nat.mul_le_mul_right t t2]
    · have p : s=2*t+2 := by dsimp [s]; omega
      rw [p,show r-(2*t+2)=2*t+1 by omega,a]; rw [a] at mult
      constructor <;> nlinarith [Nat.mul_le_mul_right t t2]
  have gr := Nat.mul_le_mul_left s (show r-s ≤ q-s by omega)
  have endpt : k+2 ≤ ExtFloorDepth.depth q r s := by
    apply le_min (by omega)
    have := (Nat.le_div_iff_mul_le (by omega : 0<r)).mpr (range.1.trans gr)
    omega
  have floor := ExtFloorDepth.floor_to_depth free hu degree (by dsimp [s]; omega : 2 ≤ s)
    (by dsimp [s]; omega) rq (by dsimp [s]; omega) (by have := range.2; omega) endpt
  rw [puncture_card,Nat.mul_comm]
  exact floor

/-- The sum of positive width excesses bounds every earlier prefix order. -/
private theorem prefix_ceiling {D : CH.Digraph} {V : Finset ℕ} {u r k x : ℕ}
    (positive : (∑ i ∈ Icc 1 k, ((bfs D V u i).card - r)) ≤ x)
    {j : ℕ} (hj : j ≤ k) : (puncture D V u j).card ≤ j*r+x := by
  let w := fun i => (bfs D V u i).card
  have pos : (∑ i ∈ Icc 1 j, (w i-r)) ≤∑ i ∈ Icc 1 k, (w i-r) :=
    sum_le_sum_of_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hj⟩)
  have bound : (∑ i ∈ Icc 1 j, w i) ≤∑ i ∈ Icc 1 j, (r+(w i-r)) :=
    sum_le_sum (fun i _ => by omega)
  simp [sum_add_distrib,Nat.card_Icc] at bound
  rw [puncture_card]
  change (∑ i ∈ Icc 1 j, w i) ≤ _
  change (∑ i ∈ Icc 1 k, (w i-r)) ≤ x at positive
  omega

/-- The two-floor cumulative step for every top width and arbitrary positive
excess budget. When the range extends beyond the quarter depth, its excess
bound forces the actual terminal surplus below the retained degree. -/
theorem cumulative_step {D : CH.Digraph} {V : Finset ℕ} {u q r n k x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (positive : (∑ i ∈ Icc 1 (k + 1), ((bfs D V u i).card - r)) ≤ x)
    (old : k * r ≤ (puncture D V u k).card) (last : (k + 1) * r ≤ (puncture D V u (k + 1)).card) :
    (k+2)*r ≤ (puncture D V u (k+2)).card := by
  by_cases small : k ≤ n
  · exact quarter_floor free hu degree (by omega) rq (by omega)
  have lim : x<(n+1)/2 := by omega
  let w := fun i => (bfs D V u i).card
  have pos (j : ℕ) (hj : j ≤ k+1) : (∑ i ∈ Icc 1 j, (w i-r)) ≤ x :=
    (sum_le_sum_of_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hj⟩)).trans positive
  obtain ⟨E,op⟩ := Nat.exists_eq_add_of_le old
  obtain ⟨e,lp⟩ := Nat.exists_eq_add_of_le last
  have a := prefix_ceiling positive (by omega : k ≤ k+1)
  have b := prefix_ceiling positive (le_rfl : k+1 ≤ k+1)
  apply counted_step free hu degree n2 period rq depth _ _ op lp (by omega) (by omega)
  · intro _
    have ones : (∑ i ∈ (Icc 1 (n+1)).filter (fun j => r<w j), 1) ≤
        ∑ i ∈ (Icc 1 (n+1)).filter (fun j => r<w j), (w i-r) := sum_le_sum (fun i hi => by
          have := (mem_filter.mp hi).2; omega)
    have rest : (∑ i ∈ (Icc 1 (n+1)).filter (fun j => r<w j), (w i-r)) ≤
        ∑ i ∈ Icc 1 (n+1), (w i-r) := sum_le_sum_of_subset (filter_subset _ _)
    simpa [w] using ones.trans (rest.trans (pos _ (by omega)))
  · intro _
    exact (pos k (by omega)).trans (by omega)

/-- Turn a local two-floor implication into a floor at every earlier radius. -/
private theorem iterate_floors {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card) (q1 : 1 ≤ q)
    (step : ∀ a ≤ k, a * r ≤ (puncture D V u a).card → (a + 1) * r ≤ (puncture D V u (a + 1)).card →
      (a + 2) * r ≤ (puncture D V u (a + 2)).card) :
    ∀ j, j ≤ k+2 → j*r ≤ (puncture D V u j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro jk
    by_cases zero : j=0
    · simp [zero]
    by_cases one : j=1
    · subst j
      have first : (bfs D V u 1).card=(outN D V u).card := by
        rw [ExtTightDipAndWindow.bfs_pos one_ne_zero]
        exact ShapeClimbRoot.layer_one_card free q1 hu rfl
      rw [puncture_card]
      simpa [first] using degree u hu
    obtain ⟨a,rfl⟩ : ∃ a, j=a+2 := ⟨j-2,by omega⟩
    exact step a (by omega) (ih a (by omega) (by omega)) (ih (a+1) (by omega) (by omega))

/-- Iterating from the root removes both prior-floor assumptions. -/
theorem cumulative_floor {D : CH.Digraph} {V : Finset ℕ} {u q r n k x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (positive : (∑ i ∈ Icc 1 (k + 1), ((bfs D V u i).card - r)) ≤ x) :
    ∀ j, j ≤ k+2 → j*r ≤ (puncture D V u j).card := by
  apply iterate_floors free hu degree (by omega)
  intro a ak
  have pos : (∑ i ∈ Icc 1 (a+1), ((bfs D V u i).card-r)) ≤
      ∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r) :=
    sum_le_sum_of_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)
  exact cumulative_step free hu degree n2 period rq (by omega) (pos.trans positive)

/-- Concentrated excess can be counted once per wide donor-prefix shell.
The mass through the penultimate layer need only fit the retained degree. -/
theorem counted_floor {D : CH.Digraph} {V : Finset ℕ} {u q r n k x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q) (depth : k ≤ n + ((n + 1) / 2 - x) / 2)
    (wide : n < k → ((Icc 1 (n + 1)).filter (fun i => r < (bfs D V u i).card)).card ≤ x)
    (positive : n < k → (∑ i ∈ Icc 1 (k + 1), ((bfs D V u i).card - r)) < 2 * n) :
    ∀ j, j ≤ k+2 → j*r ≤ (puncture D V u j).card := by
  apply iterate_floors free hu degree (by omega)
  intro a ak old last
  by_cases short : a ≤ n
  · exact quarter_floor free hu degree (by omega) rq (by omega)
  let mass := ∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r)
  have lim : mass<2*n := positive (by omega)
  have prev := prefix_ceiling (le_rfl : (∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r)) ≤ mass)
    (by omega : a ≤ k+1)
  have near := prefix_ceiling (le_rfl : (∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r)) ≤ mass)
    (by omega : a+1 ≤ k+1)
  obtain ⟨E,oldEq⟩ := Nat.exists_eq_add_of_le old
  obtain ⟨e,lastEq⟩ := Nat.exists_eq_add_of_le last
  apply counted_step free hu degree n2 period rq (by omega) (fun _ => wide (by omega)) _
    oldEq lastEq (by omega) (by omega)
  intro _
  have pref : (∑ i ∈ Icc 1 a, ((bfs D V u i).card-r)) ≤ mass :=
    sum_le_sum_of_subset (fun i hi => mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans (by omega)⟩)
  omega

/-- A deficient ball past the quarter radius either has at least the retained
degree in positive width excess, or has enough distinct early wide shells. -/
theorem deficient_early_wide_or_mass {D : CH.Digraph} {V : Finset ℕ} {u q r n k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (n2 : 2 ≤ n) (period : n = r / 4) (rq : r ≤ q)
    (miss : (puncture D V u (k + 2)).card < (k + 2) * r) : n<k ∧
    (2*n ≤∑ i ∈ Icc 1 (k+1), ((bfs D V u i).card-r) ∨
      (n+1)/2<2*(k-n)+((Icc 1 (n+1)).filter (fun i => r<(bfs D V u i).card)).card) := by
  have deep : n<k := by
    by_contra! short
    exact (Nat.not_le_of_lt miss) (quarter_floor free hu degree (by omega) rq (by omega))
  refine ⟨deep,?_⟩
  by_contra! both
  let x := ((Icc 1 (n+1)).filter (fun i => r<(bfs D V u i).card)).card
  have range : k ≤ n+((n+1)/2-x)/2 := by dsimp [x]; omega
  exact (Nat.not_le_of_lt miss) (counted_floor free hu degree n2 period rq range
    (fun _ => le_rfl) (fun _ => both.1) _ le_rfl)

#print axioms deficient_early_wide_or_mass
#print axioms counted_floor
#print axioms cumulative_price
#print axioms counted_step
#print axioms quarter_floor
#print axioms cumulative_step
#print axioms cumulative_floor
end LeanCH.BR.ExtPairedCumulative

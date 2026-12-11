import checkpoints.direct_capstone.DirectCH.BoundaryCertificate

/-! # Covering singleton costs by edges between excess degrees

At the critical parameter, a unit moved along an arc incurs a definite
loss in the two pointwise price ceilings. The available units at either
endpoint are the positive parts of the corresponding degrees minus two.
This gives an all-cutoff improvement to the degree bound when enough
such units can be paired. No sign or size normalization is imposed on
the two critical weights beyond their defining equations.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section

variable {q m : ℕ}

/-- Each selected unit keeps its own slack in the pointwise ceiling.
A singleton has no selectable units and contributes its full weight. -/
private lemma charged_excess (d z : Fin m → ℕ) (hd : ∀ i, 0 < d i)
    (hz : ∀ i, z i ≤ d i - 2) (p : Fin m → ℝ) (s a : ℝ) (hp : ∀ i, s * p i ≤ a) :
    s * (∑ i, (d i : ℝ) * p i) + s * (∑ i ∈ univ.filter (fun i => d i ≤ 1), p i) +
      (∑ i, (z i : ℝ) * (a - s * p i)) ≤
      2 * s * (∑ i, p i) + ((∑ i, (d i - 2) : ℕ) : ℝ) * a := by
  rw [sum_filter, Nat.cast_sum, mul_sum, mul_sum, mul_sum, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := hd i
  have u := hz i
  split
  · rw [show z i = 0 by omega, show d i = 1 by omega]
    norm_num
    linarith
  · have hi : 2 ≤ d i := by omega
    have sub : (z i : ℝ) ≤ ((d i - 2 : ℕ) : ℝ) := by exact_mod_cast u
    have hmul := mul_le_mul_of_nonneg_right sub (sub_nonneg.mpr (hp i))
    rw [Nat.cast_sub hi] at hmul ⊢
    push_cast at hmul ⊢
    linarith only [hmul]

/-- At any arc the two losses together cover a fixed fraction of t + 1. -/
theorem PurePSDCriticalObstruction.arc_price_loss (P : PurePSDCriticalObstruction q m)
    {i j : Fin m} (h : P.adj i j) :
    P.t + 1 ≤ (P.q₀ + 1) * ((1 - P.q₀ * P.r i) + (P.t - P.q₀ * P.w j)) := by
  let _ := P.decAdj
  have h0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have ho := P.toPurePSDCriticalCore.out_balance i
  have hi := P.toPurePSDCriticalCore.in_balance j
  dsimp only at ho hi
  rw [P.hr_sum] at ho
  rw [P.hw_sum] at hi
  have wo : P.w j ≤ ∑ k ∈ outN P.adj i, P.w k :=
    single_le_sum (fun k _ => (P.hw_pos k).le) (mem_outN.mpr h)
  have ri : P.r i ≤ ∑ k ∈ inN P.adj j, P.r k :=
    single_le_sum (fun k _ => (P.hr_pos k).le) (mem_inN.mpr h)
  have hsum : (P.q₀ + 1) * (P.r i + P.w j) ≤ P.t + 1 := by
    linarith only [ho, hi, mul_le_mul_of_nonneg_left wo h0.le, mul_le_mul_of_nonneg_left ri h0.le]
  linarith only [mul_le_mul_of_nonneg_left hsum h0.le]

private lemma matched_loss (P : PurePSDCriticalObstruction q m)
    (F : Fin m → Fin m → ℕ) (support : ∀ i j, 0 < F i j → P.adj i j) :
    ((∑ i, ∑ j, F i j : ℕ) : ℝ) * (P.t + 1) ≤ (P.q₀ + 1) *
      ((∑ i, ((∑ j, F i j : ℕ) : ℝ) * (1 - P.q₀ * P.r i)) +
        (∑ j, ((∑ i, F i j : ℕ) : ℝ) * (P.t - P.q₀ * P.w j))) := by
  let x := fun i => 1 - P.q₀ * P.r i
  let y := fun j => P.t - P.q₀ * P.w j
  have right : (∑ j, ((∑ i, F i j : ℕ) : ℝ) * y j) =
      ∑ i, ∑ j, (F i j : ℝ) * y j := by
    simp only [Nat.cast_sum, sum_mul]
    rw [sum_comm]
  change _ ≤ (P.q₀ + 1) * ((∑ i, ((∑ j, F i j : ℕ) : ℝ) * x i) +
      ∑ j, ((∑ i, F i j : ℕ) : ℝ) * y j)
  rw [right]
  simp only [Nat.cast_sum, sum_mul, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases Nat.eq_zero_or_pos (F i j) with h | h
  · simp [h]
  have hp : P.t + 1 ≤ (P.q₀ + 1) * (x i + y j) := P.arc_price_loss (support i j h)
  linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) (F i j))]

private lemma available_slack (P : PurePSDCriticalObstruction q m)
    (u v : Fin m → ℕ)
    (rows : let _ := P.decAdj; ∀ i, u i ≤ (outN P.adj i).card - 2)
    (cols : let _ := P.decAdj; ∀ j, v j ≤ (inN P.adj j).card - 2) :
    let _ := P.decAdj
    let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
    let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
    let E := ∑ i, ((outN P.adj i).card - 2)
    ((m : ℝ) - 1 + L.card) * (P.t + 1) +
        ((∑ i, (u i : ℝ) * (1 - P.q₀ * P.r i)) + ∑ j, (v j : ℝ) * (P.t - P.q₀ * P.w j)) ≤
      (2 * P.q₀ + E) * (P.t + 1) + ((∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j) := by
  let _ := P.decAdj
  dsimp only at rows cols ⊢
  let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
  let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
  let E := ∑ i, ((outN P.adj i).card - 2)
  let price := (∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j
  let left := ∑ i, (u i : ℝ) * (1 - P.q₀ * P.r i)
  let right := ∑ j, (v j : ℝ) * (P.t - P.q₀ * P.w j)
  have hq0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have total : (P.q₀ + 1) * price = (L.card : ℝ) * (P.t + 1) := (paired_singletons P).2
  obtain ⟨cap_w, cap_r, _⟩ := P.pointwise_ceilings_and_t_pinch
  have cost_r (i : Fin m) : P.q₀ * P.r i ≤ 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ hq0).mp (cap_r i)).le
  have cost_w (j : Fin m) : P.q₀ * P.w j ≤ P.t := by
    rw [mul_comm]; exact ((lt_div_iff₀ hq0).mp (cap_w j)).le
  have h1 := charged_excess (fun i => (outN P.adj i).card) u
    (fun i => card_pos.mpr (P.outN_nonempty i)) rows P.r P.q₀ 1 cost_r
  have h2 := charged_excess (fun j => (inN P.adj j).card) v
    (fun j => card_pos.mpr (P.inN_nonempty j)) cols P.w P.q₀ P.t cost_w
  obtain ⟨hr, hw⟩ := weighted_degrees P
  have eq := paired_excess P
  dsimp only at h1 h2 eq
  rw [hr, P.hr_sum, mul_one] at h1
  rw [hw, P.hw_sum, mul_one, eq] at h2
  have hsum : ((m : ℝ) - 1) * (P.t + 1) + P.q₀ * price + (left + right) ≤
      (2 * P.q₀ + E) * (P.t + 1) := by
    unfold price L J E left right
    linarith only [h1, h2]
  change ((m : ℝ) - 1 + L.card) * (P.t + 1) + (left + right) ≤
    (2 * P.q₀ + E) * (P.t + 1) + price
  linarith only [hsum, total]

/-- Transport as many units as there are singleton rows, paying one unit
of degree excess at either endpoint. This improves the ordinary edge
bound by one, independently of the order or the cutoff. -/
theorem PurePSDCriticalObstruction.edge_excess_of_transport
    (P : PurePSDCriticalObstruction q m)
    (F : Fin m → Fin m → ℕ) (support : ∀ i j, 0 < F i j → P.adj i j)
    (rows : let _ := P.decAdj; ∀ i, (∑ j, F i j) ≤ (outN P.adj i).card - 2)
    (cols : let _ := P.decAdj; ∀ j, (∑ i, F i j) ≤ (inN P.adj j).card - 2)
    (size : let _ := P.decAdj; (univ.filter fun i => (outN P.adj i).card ≤ 1).card ≤
      ∑ i, ∑ j, F i j) :
    let _ := P.decAdj
    let b := (univ.filter fun i => (outN P.adj i).card ≤ 1).card
    let E := ∑ i, ((outN P.adj i).card - 2)
    m + b ≤ 2 * q + E := by
  let _ := P.decAdj
  dsimp only at rows cols size ⊢
  let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
  let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
  let E := ∑ i, ((outN P.adj i).card - 2)
  let price := (∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j
  let left := ∑ i, ((∑ j, F i j : ℕ) : ℝ) * (1 - P.q₀ * P.r i)
  let right := ∑ j, ((∑ i, F i j : ℕ) : ℝ) * (P.t - P.q₀ * P.w j)
  have hq0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have ht : 0 < P.t + 1 := by linarith [P.ht_pos]
  have total : (P.q₀ + 1) * price = (L.card : ℝ) * (P.t + 1) := (paired_singletons P).2
  have loss : price ≤ left + right := by
    apply le_of_mul_le_mul_left _ (add_pos hq0 zero_lt_one)
    rw [total]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) ht.le).trans (matched_loss P F support)
  have hsum : ((m : ℝ) - 1 + L.card) * (P.t + 1) + (left + right) ≤
      (2 * P.q₀ + E) * (P.t + 1) + price :=
    available_slack P (fun i => ∑ j, F i j) (fun j => ∑ i, F i j) rows cols
  have hreal : (m : ℝ) - 1 + L.card ≤ 2 * P.q₀ + E := by
    apply le_of_mul_le_mul_right _ ht
    linarith only [hsum, loss]
  have le : m + L.card < 2 * q + E + 1 := by
    exact_mod_cast (show (m : ℝ) + L.card < 2 * (q : ℝ) + E + 1 by linarith [P.hq₀_lt])
  exact Nat.le_of_lt_succ le

/-- A direct corollary for a graph covered by two cycles of length q + 1.
The column and row capacities count only neighbors beyond the first two. -/
theorem PurePSDCriticalObstruction.transport_boundary
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * (q + 1))
    (F : Fin m → Fin m → ℕ) (support : ∀ i j, 0 < F i j → P.adj i j)
    (rows : let _ := P.decAdj; ∀ i, (∑ j, F i j) ≤ (outN P.adj i).card - 2)
    (cols : let _ := P.decAdj; ∀ j, (∑ i, F i j) ≤ (inN P.adj j).card - 2)
    (size : let _ := P.decAdj; (univ.filter fun i => (outN P.adj i).card ≤ 1).card ≤
      ∑ i, ∑ j, F i j) :
    let _ := P.decAdj
    (univ.filter fun i => (outN P.adj i).card ≤ 1).card + 2 ≤
      ∑ i, ((outN P.adj i).card - 2) := by
  let _ := P.decAdj
  have h := P.edge_excess_of_transport F support rows cols size
  dsimp only at h ⊢
  omega

/-- Uses of a vertex as an endpoint in a family of pairs. Repeated
uses are allowed up to the degree excess at that vertex. -/
def pairUses {I : Type*} [Fintype I] (a b : I → Fin m) (i : Fin m) : ℕ :=
  (univ.filter fun k => a k = i).card + (univ.filter fun k => b k = i).card

private lemma sum_pairUses {I : Type*} [Fintype I] (a b : I → Fin m) (x : Fin m → ℝ) :
    (∑ i, (pairUses a b i : ℝ) * x i) = ∑ k, (x (a k) + x (b k)) := by
  have side (f : I → Fin m) :
      (∑ i, ((univ.filter fun k => f k = i).card : ℝ) * x i) = ∑ k, x (f k) := by
    have co (i : Fin m) :
        ((univ.filter fun k => f k = i).card : ℝ) * x i = ∑ k, if f k = i then x i else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp_rw [co]
    rw [sum_comm]
    simp
  simp only [pairUses, Nat.cast_add, add_mul, sum_add_distrib, side]

/-- A pair sharing a successor costs at least one unit. A pair sharing a
predecessor costs at least t. Each matched pair of these two events
improves the edge bound by one. -/
theorem PurePSDCriticalObstruction.edge_excess_of_overlaps
    (P : PurePSDCriticalObstruction q m) {I : Type*} [Fintype I]
    (a b c d : I → Fin m)
    (ho : ∀ k, a k ≠ b k ∧ ∃ u, P.adj (a k) u ∧ P.adj (b k) u)
    (hi : ∀ k, c k ≠ d k ∧ ∃ v, P.adj v (c k) ∧ P.adj v (d k))
    (rows : let _ := P.decAdj; ∀ i, pairUses a b i ≤ (outN P.adj i).card - 2)
    (cols : let _ := P.decAdj; ∀ j, pairUses c d j ≤ (inN P.adj j).card - 2) :
    let _ := P.decAdj
    let n := (univ.filter fun i => (outN P.adj i).card ≤ 1).card
    let E := ∑ i, ((outN P.adj i).card - 2)
    m + n + Fintype.card I ≤ 2 * q + E + 1 := by
  let _ := P.decAdj
  dsimp only at rows cols ⊢
  let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
  let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
  let E := ∑ i, ((outN P.adj i).card - 2)
  let x := fun i => 1 - P.q₀ * P.r i
  let y := fun j => P.t - P.q₀ * P.w j
  have hq0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  have h1 (k : I) : 1 ≤ x (a k) + x (b k) := by
    obtain ⟨hne, u, hau, hbu⟩ := ho k
    have hsum : P.r (a k) + P.r (b k) ≤ ∑ i ∈ inN P.adj u, P.r i := by
      rw [← sum_pair hne]
      exact sum_le_sum_of_subset_of_nonneg
        (by simp [insert_subset_iff, mem_inN, hau, hbu]) (fun i _ _ => (P.hr_pos i).le)
    have bal := P.toPurePSDCriticalCore.in_balance u
    dsimp only at bal
    rw [P.hw_sum] at bal
    unfold x
    linarith only [bal, P.hw_pos u, mul_le_mul_of_nonneg_left hsum hq0.le]
  have h2 (k : I) : P.t ≤ y (c k) + y (d k) := by
    obtain ⟨hne, v, hvc, hvd⟩ := hi k
    have hsum : P.w (c k) + P.w (d k) ≤ ∑ j ∈ outN P.adj v, P.w j := by
      rw [← sum_pair hne]
      exact sum_le_sum_of_subset_of_nonneg
        (by simp [insert_subset_iff, mem_outN, hvc, hvd]) (fun j _ _ => (P.hw_pos j).le)
    have bal := P.toPurePSDCriticalCore.out_balance v
    dsimp only at bal
    rw [P.hr_sum] at bal
    unfold y
    linarith only [bal, P.hr_pos v, mul_le_mul_of_nonneg_left hsum hq0.le]
  have hsum := available_slack P (pairUses a b) (pairUses c d) rows cols
  change ((m : ℝ) - 1 + L.card) * (P.t + 1) +
      ((∑ i, (pairUses a b i : ℝ) * x i) + ∑ j, (pairUses c d j : ℝ) * y j) ≤
    (2 * P.q₀ + E) * (P.t + 1) + ((∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j) at hsum
  rw [sum_pairUses, sum_pairUses] at hsum
  have hrow := sum_le_sum (s := univ) fun k _ => h1 k
  have hcol := sum_le_sum (s := univ) fun k _ => h2 k
  rw [sum_const, card_univ, nsmul_eq_mul] at hrow hcol
  have price_le : (∑ i ∈ L, P.r i) + (∑ j ∈ J, P.w j) ≤ P.t + 1 := by
    have pl := sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => (P.hr_pos i).le)
    have pj := sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun j _ _ => (P.hw_pos j).le)
    rw [P.hr_sum] at pl
    rw [P.hw_sum] at pj
    exact add_le_add pl pj
  have hreal : (m : ℝ) - 1 + L.card + Fintype.card I ≤ 2 * P.q₀ + E + 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < P.t + 1 by linarith [P.ht_pos])
    linarith only [hsum, hrow, hcol, price_le]
  have le : m + L.card + Fintype.card I < 2 * q + E + 1 + 1 := by
    exact_mod_cast (show (m : ℝ) + L.card + Fintype.card I < 2 * (q : ℝ) + E + 1 + 1 by
      linarith [P.hq₀_lt])
  exact Nat.le_of_lt_succ le

/-- At order 2q + 2, two vertices of outdegree at least three with
a common successor and two vertices of indegree at least three with a
common predecessor force at least b + 2 units of degree excess. -/
theorem PurePSDCriticalObstruction.two_overlap_boundary
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * (q + 1))
    {a b c d u v : Fin m} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : P.adj a u) (hb : P.adj b u) (hc : P.adj v c) (hd : P.adj v d)
    (da : let _ := P.decAdj; 3 ≤ (outN P.adj a).card)
    (db : let _ := P.decAdj; 3 ≤ (outN P.adj b).card)
    (dc : let _ := P.decAdj; 3 ≤ (inN P.adj c).card)
    (dd : let _ := P.decAdj; 3 ≤ (inN P.adj d).card) :
    let _ := P.decAdj
    (univ.filter fun i => (outN P.adj i).card ≤ 1).card + 2 ≤
      ∑ i, ((outN P.adj i).card - 2) := by
  let _ := P.decAdj
  dsimp only at da db dc dd ⊢
  have cap (x y : Fin m) (deg : Fin m → ℕ) (hne : x ≠ y) (hx : 3 ≤ deg x)
      (hy : 3 ≤ deg y) (i : Fin m) :
      pairUses (fun _ : Unit => x) (fun _ => y) i ≤ deg i - 2 := by
    by_cases h : x = i
    · subst i
      simp [pairUses, hne.symm]
      omega
    by_cases h' : y = i
    · subst i
      simp [pairUses, hne]
      omega
    simp [pairUses, h, h']
  have h := P.edge_excess_of_overlaps (fun _ : Unit => a) (fun _ => b)
    (fun _ => c) (fun _ => d)
    (fun _ => ⟨hab, u, ha, hb⟩) (fun _ => ⟨hcd, v, hc, hd⟩)
    (cap a b (fun i => (outN P.adj i).card) hab da db)
    (cap c d (fun j => (inN P.adj j).card) hcd dc dd)
  dsimp only at h
  rw [Fintype.card_unit] at h
  omega

end

end LeanCH.DirectCapstone

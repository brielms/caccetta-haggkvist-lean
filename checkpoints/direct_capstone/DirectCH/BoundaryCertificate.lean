import checkpoints.direct_capstone.DirectCH.PairedCuts
import checkpoints.direct_capstone.DirectCH.EllipsoidObstruction

/-! # Edge excess from the two critical balances

Singleton rows and singleton columns are matched exactly. Their combined
price is fixed, while every unit of degree above two has a pointwise
price ceiling. Summing the two balance equations yields an edge bound
at all cutoffs and forces positive degree excess at order 2q + 1.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section

variable {q m : ℕ}

private lemma excess_count (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) :
    (∑ i, d i) + (univ.filter fun i => d i ≤ 1).card = 2 * m + ∑ i, (d i - 2) := by
  have h (i : Fin m) : d i + (if d i ≤ 1 then 1 else 0) = 2 + (d i - 2) := by
    have := hd i
    split <;> omega
  have total := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  simpa only [sum_add_distrib, ← card_filter, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_comm m 2] using total

private lemma weighted_excess (d : Fin m → ℕ) (hd : ∀ i, 0 < d i) (p : Fin m → ℝ)
    (s a : ℝ) (hp : ∀ i, s * p i ≤ a) :
    s * (∑ i, (d i : ℝ) * p i) + s * (∑ i ∈ univ.filter (fun i => d i ≤ 1), p i) ≤
      2 * s * (∑ i, p i) + ((∑ i, (d i - 2) : ℕ) : ℝ) * a := by
  rw [sum_filter, Nat.cast_sum, mul_sum, mul_sum, mul_sum, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := hd i
  split
  · rw [show d i = 1 by omega]
    norm_num
    linarith
  · have hi : 2 ≤ d i := by omega
    have hmul := mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg (α := ℝ) (d i - 2))
    rw [Nat.cast_sub hi] at hmul ⊢
    push_cast at hmul ⊢
    linarith only [hmul]

/-- Singleton rows and columns have equal counts and an exact combined price. -/
lemma paired_singletons (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
    let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
    L.card = J.card ∧ (P.q₀ + 1) * ((∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j) =
      (L.card : ℝ) * (P.t + 1) := by
  let _ := P.decAdj
  dsimp only
  let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
  let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
  have fo (i : Fin m) : ∃ j, P.adj i j := by
    obtain ⟨j, hj⟩ := P.outN_nonempty i
    exact ⟨j, mem_outN.mp hj⟩
  choose f edge using fo
  have row (i : Fin m) (hi : i ∈ L) : outN P.adj i = {f i} := by
    ext j
    rw [mem_singleton]
    exact ⟨fun h => card_le_one.mp (mem_filter.mp hi).2 _ h _ (mem_outN.mpr (edge i)),
      by rintro rfl; exact mem_outN.mpr (edge i)⟩
  have col (i : Fin m) (hi : i ∈ L) : inN P.adj (f i) = {i} := by
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      by_contra h
      apply P.not_outN_subset (Ne.symm h)
      rw [row i hi]
      exact singleton_subset_iff.mpr (mem_outN.mpr (mem_inN.mp hj))
    · intro e; rw [e]; exact mem_inN.mpr (edge i)
  have inj : Set.InjOn f L := by
    intro i hi j hj he
    have e : inN P.adj (f i) = inN P.adj (f j) := congrArg _ he
    rw [col i hi, col j hj] at e
    exact singleton_inj.mp e
  have image_eq : L.image f = J := by
    ext j
    constructor
    · intro h
      obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _, by rw [col i hi]; simp⟩
    · intro hj
      obtain ⟨i, hi⟩ := P.inN_nonempty j
      have hL : i ∈ L := by
        refine mem_filter.mpr ⟨mem_univ _, card_le_one.mpr ?_⟩
        have only (k : Fin m) (hk : k ∈ outN P.adj i) : j = k := by
          by_contra h
          apply P.not_inN_subset h
          intro u hu
          have h' := card_le_one.mp (mem_filter.mp hj).2 _ hu _ hi
          rw [h']
          exact mem_inN.mpr (mem_outN.mp hk)
        exact fun x hx y hy => (only x hx).symm.trans (only y hy)
      have e : j ∈ outN P.adj i := mem_outN.mpr (mem_inN.mp hi)
      rw [row i hL] at e
      exact mem_image.mpr ⟨i, hL, (mem_singleton.mp e).symm⟩
  have mass (i : Fin m) (hi : i ∈ L) :
      (P.q₀ + 1) * (P.r i + P.w (f i)) = P.t + 1 := by
    have h1 := P.toPurePSDCriticalCore.out_balance i
    have h2 := P.toPurePSDCriticalCore.in_balance (f i)
    dsimp only at h1 h2
    rw [row i hi, sum_singleton, P.hr_sum] at h1
    rw [col i hi, sum_singleton, P.hw_sum] at h2
    linarith
  change L.card = J.card ∧ (P.q₀ + 1) * ((∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j) =
    (L.card : ℝ) * (P.t + 1)
  rw [← image_eq, card_image_of_injOn inj, sum_image inj, ← sum_add_distrib, mul_sum]
  exact ⟨rfl, (sum_congr rfl mass).trans (by rw [sum_const, nsmul_eq_mul])⟩

/-- The incoming and outgoing degree excesses above two are equal. -/
lemma paired_excess (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    (∑ j, ((inN P.adj j).card - 2)) = ∑ i, ((outN P.adj i).card - 2) := by
  let _ := P.decAdj
  dsimp only
  have h1 := excess_count (fun i => (outN P.adj i).card)
    (fun i => card_pos.mpr (P.outN_nonempty i))
  have h2 := excess_count (fun j => (inN P.adj j).card)
    (fun j => card_pos.mpr (P.inN_nonempty j))
  have he : ∑ j, (inN P.adj j).card = ∑ i, (outN P.adj i).card := by
    simp only [inN, outN, card_filter]
    exact sum_comm
  have hb := (paired_singletons P).1
  rw [hb, ← he] at h1
  exact Nat.add_left_cancel (h2.symm.trans h1)

/-- Weighted degree sums obtained by summing the critical balances. -/
lemma weighted_degrees (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    P.q₀ * (∑ i, ((outN P.adj i).card : ℝ) * P.r i) = (m : ℝ) - 1 ∧
    P.q₀ * (∑ j, ((inN P.adj j).card : ℝ) * P.w j) = ((m : ℝ) - 1) * P.t := by
  let _ := P.decAdj
  dsimp only
  constructor
  · have hin (j : Fin m) : P.q₀ * ∑ i ∈ outN (revAdj P.adj) j, P.r i = 1 - P.w j := by
      have h := P.toPurePSDCriticalCore.in_balance j
      dsimp only at h
      rw [P.hw_sum] at h
      exact h
    have h := sum_congr (s₁ := univ) rfl (fun j _ => hin j)
    rw [← mul_sum, sum_outN_eq_sum_inDeg_mul, sum_sub_distrib, P.hw_sum] at h
    have flip (v : Fin m) : inN (revAdj P.adj) v = outN P.adj v := by
      apply Finset.ext
      intro u
      rw [mem_inN, mem_outN]
      rfl
    simpa only [flip, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using h
  · have hout (i : Fin m) : P.q₀ * ∑ j ∈ outN P.adj i, P.w j = P.t - P.r i := by
      have h := P.toPurePSDCriticalCore.out_balance i
      dsimp only at h
      rw [P.hr_sum] at h
      exact h
    have h := sum_congr (s₁ := univ) rfl (fun i _ => hout i)
    rw [← mul_sum, sum_outN_eq_sum_inDeg_mul, sum_sub_distrib, P.hr_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    rw [h]
    ring

private lemma weighted_edge_bound (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    let b := (univ.filter (fun i => (outN P.adj i).card ≤ 1)).card
    let E := ∑ i, ((outN P.adj i).card - 2)
    ((m : ℝ) - 1 + b ≤ 2 * P.q₀ + E + 1) ∧ (m : ℝ) - 1 ≤ 2 * P.q₀ + E := by
  let _ := P.decAdj
  dsimp only
  let L := univ.filter (fun i => (outN P.adj i).card ≤ 1)
  let J := univ.filter (fun j => (inN P.adj j).card ≤ 1)
  let E := ∑ i, ((outN P.adj i).card - 2)
  let price := (∑ i ∈ L, P.r i) + ∑ j ∈ J, P.w j
  have total : (P.q₀ + 1) * price = (L.card : ℝ) * (P.t + 1) := (paired_singletons P).2
  have price_le : price ≤ P.t + 1 := by
    have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun i _ _ => (P.hr_pos i).le)
    have h2 := sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun j _ _ => (P.hw_pos j).le)
    rw [P.hr_sum] at h1
    rw [P.hw_sum] at h2
    exact add_le_add h1 h2
  have price_nn : 0 ≤ price :=
    add_nonneg (sum_nonneg fun i _ => (P.hr_pos i).le) (sum_nonneg fun j _ => (P.hw_pos j).le)
  have hq0 : 0 < P.q₀ := by linarith [P.hq₀_ge]
  obtain ⟨cap_w, cap_r, _⟩ := P.pointwise_ceilings_and_t_pinch
  have cost_r (i : Fin m) : P.q₀ * P.r i ≤ 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ hq0).mp (cap_r i)).le
  have cost_w (j : Fin m) : P.q₀ * P.w j ≤ P.t := by
    rw [mul_comm]; exact ((lt_div_iff₀ hq0).mp (cap_w j)).le
  have h1 := weighted_excess (fun i => (outN P.adj i).card)
    (fun i => card_pos.mpr (P.outN_nonempty i)) P.r P.q₀ 1 cost_r
  have h2 := weighted_excess (fun j => (inN P.adj j).card)
    (fun j => card_pos.mpr (P.inN_nonempty j)) P.w P.q₀ P.t cost_w
  obtain ⟨hr, hw⟩ := weighted_degrees P
  have eq := paired_excess P
  dsimp only at h1 h2 eq
  rw [hr, P.hr_sum, mul_one] at h1
  rw [hw, P.hw_sum, mul_one, eq] at h2
  have hsum : ((m : ℝ) - 1) * (P.t + 1) + P.q₀ * price ≤ (2 * P.q₀ + E) * (P.t + 1) := by
    unfold price L J E
    linarith only [h1, h2]
  have ht : 0 < P.t + 1 := by linarith [P.ht_pos]
  constructor
  · change (m : ℝ) - 1 + L.card ≤ 2 * P.q₀ + E + 1
    apply le_of_mul_le_mul_right _ ht
    linarith only [hsum, total, price_le]
  · change (m : ℝ) - 1 ≤ 2 * P.q₀ + E
    apply le_of_mul_le_mul_right _ ht
    linarith only [hsum, mul_nonneg hq0.le price_nn]

/-- Let b count the singleton rows and E be the total outdegree excess
above two. Every critical obstruction satisfies m + b ≤ 2q + 1 + E and
m ≤ 2q + E. -/
theorem PurePSDCriticalObstruction.edge_excess_bound (P : PurePSDCriticalObstruction q m) :
    let _ := P.decAdj
    let b := (univ.filter fun i => (outN P.adj i).card ≤ 1).card
    let E := ∑ i, ((outN P.adj i).card - 2)
    m + b ≤ 2 * q + 1 + E ∧ m ≤ 2 * q + E := by
  let _ := P.decAdj
  dsimp only
  let b := (univ.filter fun i => (outN P.adj i).card ≤ 1).card
  let E := ∑ i, ((outN P.adj i).card - 2)
  obtain ⟨h1, h2⟩ := weighted_edge_bound P
  change (m : ℝ) - 1 + b ≤ 2 * P.q₀ + E + 1 at h1
  change (m : ℝ) - 1 ≤ 2 * P.q₀ + E at h2
  have le1 : m + b < 2 * q + 1 + E + 1 := by
    exact_mod_cast (show (m : ℝ) + b < 2 * (q : ℝ) + 1 + E + 1 by linarith [P.hq₀_lt])
  have le2 : m < 2 * q + E + 1 := by
    exact_mod_cast (show (m : ℝ) < 2 * (q : ℝ) + E + 1 by linarith [P.hq₀_lt])
  exact ⟨Nat.le_of_lt_succ le1, Nat.le_of_lt_succ le2⟩

/-- The first order beyond twice the cutoff requires positive excess
and the excess is at least the number of singleton rows. -/
theorem PurePSDCriticalObstruction.boundary_excess (P : PurePSDCriticalObstruction q m)
    (hm : m = 2 * q + 1) :
    let _ := P.decAdj
    0 < (∑ i, ((outN P.adj i).card - 2)) ∧
      (univ.filter fun i => (outN P.adj i).card ≤ 1).card ≤ ∑ i, ((outN P.adj i).card - 2) := by
  let _ := P.decAdj
  dsimp only
  obtain ⟨h1, h2⟩ := P.edge_excess_bound
  constructor <;> omega

theorem PurePSDCriticalObstruction.eliminate_sparse_boundary (P : PurePSDCriticalObstruction q m)
    (hm : m = 2 * q + 1)
    (_hsize : let _ := P.decAdj; (univ.filter fun i => (outN P.adj i).card ≤ 1).card < q)
    (hbound : let _ := P.decAdj; (∑ i, ((outN P.adj i).card - 2)) <
      (univ.filter fun i => (outN P.adj i).card ≤ 1).card) : False :=
  hbound.not_ge (P.boundary_excess hm).2

private def highPrice (q : ℕ) (S : Finset (Fin m)) (i : Fin m) : ℕ :=
  1 + if i ∈ S then q else 0

private lemma highPrice_sum (S T : Finset (Fin m)) :
    (∑ i ∈ T, highPrice q S i) = T.card + (T ∩ S).card * q := by
  unfold highPrice
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const]
  simp

private lemma highPrice_total (S : Finset (Fin m)) (hs : S.card = q) (hm : m = 2 * q + 1) :
    (∑ i, highPrice q S i) = (q + 1) ^ 2 := by
  rw [highPrice_sum, univ_inter, hs, card_univ, Fintype.card_fin, hm]
  ring

private lemma highPrice_side (D : Fin m → Fin m → Prop) [DecidableRel D]
    (L M : Finset (Fin m)) (x z : Fin m)
    (hL : ∀ i, i ∈ L ↔ (outN D i).card ≤ 1)
    (hsep : ∀ i j, D i j → (i ∈ L ↔ j ∈ M))
    (he : (∑ i, ((outN D i).card - 2)) = q - 1)
    (hx : (outN D x).card = q + 1) (hxL : x ∉ L) (hxz : ¬ D x z) (i : Fin m) :
    highPrice q (insert x L) i + q * (∑ j ∈ outN D i, highPrice q (insert z M) j) ≤
      (q + 1) ^ 2 := by
  rw [highPrice_sum]
  have unit (d c : ℕ) (hd : d + c * q ≤ q + 1) :
      highPrice q (insert x L) i + q * (d + c * q) ≤ (q + 1) ^ 2 := by
    have hp : highPrice q (insert x L) i ≤ 1 + q := by unfold highPrice; split <;> omega
    calc
      _ ≤ 1 + q + q * (q + 1) := Nat.add_le_add hp (Nat.mul_le_mul_left q hd)
      _ = _ := by ring
  by_cases h : i ∈ L
  · have one := (hL i).mp h
    have two : (outN D i ∩ insert z M).card ≤ 1 := (card_le_card inter_subset_left).trans one
    apply unit
    have := Nat.mul_le_mul_right q two
    omega
  by_cases hi : i = x
  · subst i
    have no : outN D x ∩ insert z M = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨h1, h2⟩ := mem_inter.mp hj
      have edge := mem_outN.mp h1
      rcases mem_insert.mp h2 with h2 | h2
      · exact hxz (h2 ▸ edge)
      exact hxL ((hsep x j edge).mpr h2)
    apply unit
    rw [no, card_empty, zero_mul, add_zero, hx]
  have le : (outN D i).card ≤ 2 := by
    have bound : (∑ k ∈ ({i, x} : Finset (Fin m)), ((outN D k).card - 2)) ≤
        ∑ k, ((outN D k).card - 2) := sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair hi, hx, he] at bound
    omega
  have cap : (outN D i ∩ insert z M).card ≤ 1 := by
    suffices sub : outN D i ∩ insert z M ⊆ {z} from
      (card_le_card sub).trans (by simp)
    intro j hj
    obtain ⟨h1, h2⟩ := mem_inter.mp hj
    exact mem_singleton.mpr ((mem_insert.mp h2).resolve_right (fun h' =>
      h ((hsep i j (mem_outN.mp h1)).mpr h')))
  have hp : highPrice q (insert x L) i = 1 := by simp [highPrice, h, hi]
  have hc : (outN D i).card + (outN D i ∩ insert z M).card * q ≤ 2 + q := by
    have := Nat.mul_le_mul_right q cap
    omega
  rw [hp]
  calc
    _ ≤ 1 + q * (2 + q) := Nat.add_le_add_left (Nat.mul_le_mul_left q hc) 1
    _ = _ := by ring

/-- At order 2q + 1, q − 1 singleton rows and q − 1 units of excess
cannot coexist with one row of degree q + 1. The unique ordinary column
missed by the large row must meet every other nonsingleton row. -/
theorem PurePSDCriticalObstruction.no_extreme_row (P : PurePSDCriticalObstruction q m)
    (hm : m = 2 * q + 1)
    (hb : let _ := P.decAdj; (univ.filter fun i => (outN P.adj i).card ≤ 1).card = q - 1)
    (he : let _ := P.decAdj; (∑ i, ((outN P.adj i).card - 2)) = q - 1)
    (x : Fin m) (hx : let _ := P.decAdj; (outN P.adj x).card = q + 1) : False := by
  let _ := P.decAdj
  dsimp only at hb he hx
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  let M := univ.filter fun j => (inN P.adj j).card ≤ 1
  have hL (i : Fin m) : i ∈ L ↔ (outN P.adj i).card ≤ 1 := by simp [L]
  have hM (j : Fin m) : j ∈ M ↔ (inN P.adj j).card ≤ 1 := by simp [M]
  have hq := P.hq
  have len : L.card = q - 1 := hb
  have ncol : M.card = q - 1 := (paired_singletons P).1.symm.trans len
  have hxL : x ∉ L := fun h => by have := (hL x).mp h; omega
  have sep (i j : Fin m) (edge : P.adj i j) : i ∈ L ↔ j ∈ M := by
    rw [hL, hM]
    constructor
    · intro h
      have only (k : Fin m) (hk : k ∈ inN P.adj j) : i = k := by
        by_contra hn
        apply P.not_outN_subset hn
        intro t ht
        have eq := card_le_one.mp h _ ht _ (mem_outN.mpr edge)
        rw [eq]
        exact mem_outN.mpr (mem_inN.mp hk)
      exact card_le_one.mpr fun a ha b hb' => (only a ha).symm.trans (only b hb')
    · intro h
      have only (k : Fin m) (hk : k ∈ outN P.adj i) : j = k := by
        by_contra hn
        apply P.not_inN_subset hn
        intro t ht
        have eq := card_le_one.mp h _ ht _ (mem_inN.mpr edge)
        rw [eq]
        exact mem_inN.mpr (mem_outN.mp hk)
      exact card_le_one.mpr fun a ha b hb' => (only a ha).symm.trans (only b hb')
  have disj : Disjoint (outN P.adj x) M :=
    disjoint_left.mpr fun j hj hj' => hxL ((sep x j (mem_outN.mp hj)).mpr hj')
  have size : ((outN P.adj x ∪ M)ᶜ).card = 1 := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint disj, hx, ncol]
    omega
  obtain ⟨z, hz⟩ := card_eq_one.mp size
  have avoid := mem_compl.mp (show z ∈ (outN P.adj x ∪ M)ᶜ by rw [hz]; simp)
  have hxz : ¬P.adj x z := fun edge => avoid (mem_union.mpr (Or.inl (mem_outN.mpr edge)))
  have hzM : z ∉ M := fun h => avoid (mem_union.mpr (Or.inr h))
  have col : inN P.adj z = (insert x L)ᶜ := by
    apply Finset.ext
    intro i
    rw [mem_inN, mem_compl, mem_insert, not_or]
    constructor
    · intro edge
      exact ⟨fun h => hxz (h ▸ edge), fun h => hzM ((sep i z edge).mp h)⟩
    · rintro ⟨hne, hnot⟩
      obtain ⟨j, hij, hxj⟩ := not_subset.mp (P.not_outN_subset hne)
      have miss : j ∉ outN P.adj x ∪ M := by
        intro h
        rcases mem_union.mp h with h | h
        · exact hxj h
        exact hnot ((sep i j (mem_outN.mp hij)).mpr h)
      have hj := mem_compl.mpr miss
      rw [hz, mem_singleton] at hj
      rw [← hj]
      exact mem_outN.mp hij
  have hcol : (inN P.adj z).card = q + 1 := by
    rw [col, card_compl, Fintype.card_fin, card_insert_of_notMem hxL, len]
    omega
  have revE := paired_excess P
  dsimp only at revE
  have totalP := highPrice_total (q := q) (insert x L) (by
    rw [card_insert_of_notMem hxL, len]; omega) hm
  have totalV := highPrice_total (q := q) (insert z M) (by
    rw [card_insert_of_notMem hzM, ncol]; omega) hm
  apply P.toPurePSDCriticalCore.not_degreeProduct
  apply DegreeProduct.of_integer_certificate (by simp; omega)
    (highPrice q (insert x L)) (highPrice q (insert z M))
  · rw [totalP, totalV]; positivity
  · intro i
    rw [totalP]
    exact highPrice_side P.adj L M x z hL sep he hx hxL hxz i
  · intro j
    rw [totalV]
    exact highPrice_side (revAdj P.adj) M L z x hM (fun i k h => (sep k i h).symm)
      (revE.trans he) hcol hzM hxz j

end

end LeanCH.DirectCapstone

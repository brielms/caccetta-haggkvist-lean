import checkpoints.pair_count_20261130.claude_Pair1
import checkpoints.pair_count_20261130.ext_pair_paths
import checkpoints.pair_count_20261130.ext_pair_uniform
import checkpoints.pair_count_20261130.ext_residual_floor

/-!
# Pair-count level step, assembled (claude, 30 Nov)

Assembles the outside agent's pieces (`ext_pair_cap.pair_column_cap` = §4,
`ext_pair_paths.row_lower` / `asymm` / `column_walk` = §1–2,
`ext_pair_uniform.profile_budget` / `signed_bill` = the profile-free arithmetic)
with `ClaudePair.cap_count` into the residual statement `RemainingAll q r` of
`ext_residual_floor`, for the regime `r ≤ q`, `1024 r² < q³`.

Uniform completion degree `d = ⌊q/4⌋`, retained segment `h = max 1 (d + |N| - r)`,
ramp height `L = d²`.

Nonvacuity of the regime: `r = q = 2000` satisfies `r ≤ q ≤ 2r - 6` and
`1024 * 2000^2 = 4.096e9 < 8e9 = 2000^3`.  The whole diagonal `r = q ≥ 1025` is in it.

Compile from the repository root after its imports:
`lake env lean checkpoints/pair_count_20261130/claude_Pair2.lean`.
-/

namespace LeanCH.BR.ClaudePair2
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow

/-! ## Pure arithmetic -/

theorem sum_Icc_range {M : Type*} [AddCommMonoid M] (g : ℕ → M) (k : ℕ) :
    ∑ i ∈ Icc 1 k, g i = ∑ i ∈ range k, g (i+1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem X_eq (w : ℕ → ℤ) (r : ℤ) (k : ℕ) :
    ∑ t ∈ range k, (w t - r) = ∑ t ∈ range k, w t - r * k := by
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem weighted_tail (w : ℕ → ℤ) (r : ℤ) (k : ℕ) :
    2 * ∑ i ∈ range k, w i * ((k:ℤ) - i) =
      2 * ∑ i ∈ range k, (∑ t ∈ range i, (w t - r)) + r * k * (k - 1)
        + 2 * ∑ i ∈ range k, w i := by
  induction k with
  | zero => simp
  | succ k ih =>
    have split : ∑ i ∈ range k, w i * (((k+1:ℕ):ℤ) - i)
        = ∑ i ∈ range k, w i * ((k:ℤ) - i) + ∑ i ∈ range k, w i := by
      rw [← sum_add_distrib]; apply sum_congr rfl; intro i _; push_cast; ring
    rw [sum_range_succ, split, sum_range_succ (fun i => ∑ t ∈ range i, (w t - r)),
      sum_range_succ w, X_eq w r k]
    push_cast
    linear_combination ih

/-- The ordered pair budget `|U|(|U|-1) - 2Σℓ` in the closed form of `profile_budget`. -/
theorem budget_closed (w : ℕ → ℤ) (r N : ℤ) (k : ℕ) :
    (∑ i ∈ range k, w i) * ((∑ i ∈ range k, w i) - 1)
      - 2 * ∑ i ∈ range k, w i * (r * ((k:ℤ) - i) - N)
    = r*k*(r-1) + 2*r*k*(∑ t ∈ range k, (w t - r) + (N - r))
      - 2*r*(∑ i ∈ range k, ∑ t ∈ range i, (w t - r))
      + (∑ t ∈ range k, (w t - r))^2 - ∑ t ∈ range k, (w t - r)
      + 2*(N - r)*(∑ t ∈ range k, (w t - r)) := by
  have hT := weighted_tail w r k
  have e1 : ∑ i ∈ range k, w i * (r * ((k:ℤ) - i) - N)
      = r * ∑ i ∈ range k, w i * ((k:ℤ) - i) - N * ∑ i ∈ range k, w i := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  rw [e1, X_eq w r k]
  linear_combination (-r) * hT

theorem slope_aux (a r : ℤ) (hr : 0 ≤ r) :
    max 0 a ≤ max 0 (a + r) ∧ max 0 (a + r) ≤ max 0 a + r ∧ 0 ≤ max 0 a := by
  refine ⟨max_le_max le_rfl (by linarith), max_le (by linarith [le_max_left 0 a]) ?_,
    le_max_left _ _⟩
  linarith [le_max_right 0 a]

/-- Arithmetic core of the level step: the cap-count inequality, written layer by layer,
forces the terminal ramp `L` to satisfy `L² ≤ 6 r² k`.  No shape hypothesis on the widths. -/
theorem pair_arith (w : ℕ → ℤ) (r N e L Δ : ℤ) (k : ℕ)
    (wpos : ∀ i, 0 ≤ w i) (rpos : 0 < r)
    (excess : ∀ i, i ≤ k → 0 ≤ ∑ t ∈ range i, (w t - r))
    (e_eq : e = ∑ t ∈ range k, (w t - r) + (N - r)) (er : e < r)
    (Lrk : L ≤ r*k) (L2r : 2*r ≤ L) (key : L ≤ Δ + (N - r))
    (cap : ∑ i ∈ range k, w i * max 0 (Δ - (r*((k:ℤ)-i) - N)) ≤
      (∑ i ∈ range k, w i) * ((∑ i ∈ range k, w i) - 1)
        - 2 * ∑ i ∈ range k, w i * (r*((k:ℤ)-i) - N)) :
    L^2 ≤ 6*r^2*k := by
  have fk : max 0 (L - r*((k:ℤ)-((k:ℕ):ℤ))) = L := by
    rw [sub_self, mul_zero, sub_zero]; exact max_eq_right (by linarith)
  have f0 : max 0 (L - r*((k:ℤ)-((0:ℕ):ℤ))) = 0 := by
    rw [Nat.cast_zero, sub_zero]; exact max_eq_left (by linarith)
  have bal : ∀ i, i < k → w i = r + ∑ t ∈ range (i+1), (w t - r) - ∑ t ∈ range i, (w t - r) := by
    intro i _; rw [sum_range_succ]; ring
  have slope : ∀ i, i < k →
      max 0 (L - r*((k:ℤ)-((i:ℕ):ℤ))) ≤ max 0 (L - r*((k:ℤ)-((i+1:ℕ):ℤ))) ∧
      max 0 (L - r*((k:ℤ)-((i+1:ℕ):ℤ))) ≤ max 0 (L - r*((k:ℤ)-((i:ℕ):ℤ))) + r ∧
      0 ≤ max 0 (L - r*((k:ℤ)-((i:ℕ):ℤ))) := by
    intro i _
    have h := slope_aux (L - r*((k:ℤ)-(i:ℤ))) r rpos.le
    have e : L - r*((k:ℤ)-((i+1:ℕ):ℤ)) = L - r*((k:ℤ)-(i:ℤ)) + r := by push_cast; ring
    rw [e]; exact h
  have term : ∑ i ∈ range k, w i * max 0 (L - r*((k:ℤ)-((i+1:ℕ):ℤ))) ≤
      ∑ i ∈ range k, w i * max 0 (Δ - (r*((k:ℤ)-i) - N)) := by
    apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (wpos i)
    apply max_le_max le_rfl
    push_cast; linarith
  have closed := budget_closed w r N k
  have pair : ∑ i ∈ range k, w i * max 0 (L - r*((k:ℤ)-((i+1:ℕ):ℤ))) ≤
      r*k*(r-1) + 2*r*k*e - 2*r*(∑ i ∈ range k, ∑ t ∈ range i, (w t - r))
        + (∑ t ∈ range k, (w t - r))^2 - ∑ t ∈ range k, (w t - r)
        + 2*(N-r)*(∑ t ∈ range k, (w t - r)) := by
    rw [e_eq]; linarith [closed, cap, term]
  have pb := ExtPairUniform.profile_budget r (N-r) e w (fun i => ∑ t ∈ range i, (w t - r))
    (fun i => max 0 (L - r*((k:ℤ)-((i:ℕ):ℤ)))) k rpos f0 (by simp) (excess k le_rfl) er e_eq
    (fun i hi => excess i hi.le) bal slope (by rw [fk]; exact L2r) pair
  have : (max 0 (L - r*((k:ℤ)-((k:ℕ):ℤ))))^2 ≤ 6*r^2*k := pb
  rwa [fk] at this

theorem quarter_le (q : ℕ) : q/4*q ≤ (q+1)/2*(q-(q+1)/2) := by
  obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 4 ∧ q = 4*a+b :=
    ⟨q/4, q%4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 4).symm⟩
  interval_cases b
  · rw [show (4*a+0)/4 = a by omega, show (4*a+0+1)/2 = 2*a by omega,
      show 4*a+0-2*a = 2*a by omega]; nlinarith
  · rw [show (4*a+1)/4 = a by omega, show (4*a+1+1)/2 = 2*a+1 by omega,
      show 4*a+1-(2*a+1) = 2*a by omega]; nlinarith
  · rw [show (4*a+2)/4 = a by omega, show (4*a+2+1)/2 = 2*a+1 by omega,
      show 4*a+2-(2*a+1) = 2*a+1 by omega]; nlinarith
  · rw [show (4*a+3)/4 = a by omega, show (4*a+3+1)/2 = 2*a+2 by omega,
      show 4*a+3-(2*a+2) = 2*a+1 by omega]; nlinarith

/-- Final numeric contradiction: `d = ⌊q/4⌋`, `2k ≤ q`, `1024 r² < q³` exclude `d⁴ ≤ 6 r² k`. -/
theorem final_numbers {q r k d : ℕ} (hd : d = q/4) (kq : 2*k ≤ q) (big : 1024*r^2 < q^3)
    (q257 : 257 ≤ q) (fin : (d^2)^2 ≤ 6*r^2*k) : False := by
  have qd : 4*q ≤ 17*d := by omega
  have p4 : (4*q)^4 ≤ (17*d)^4 := Nat.pow_le_pow_left qd 4
  have m1 : q*(1024*r^2) < q*q^3 := Nat.mul_lt_mul_of_pos_left big (by omega)
  have m2 : 3*r^2*(2*k) ≤ 3*r^2*q := Nat.mul_le_mul_left _ kq
  nlinarith [Nat.zero_le (r^2*q)]

theorem q_large {q r : ℕ} (r6 : q + 6 ≤ 2*r) (big : 1024*r^2 < q^3) : 257 ≤ q := by
  by_contra! hq
  have h1 : (q+6)^2 ≤ (2*r)^2 := Nat.pow_le_pow_left r6 2
  have h2 : q^2*q ≤ q^2*256 := Nat.mul_le_mul_left _ (by omega)
  have h3 : q^3 = q^2*q := by ring
  nlinarith

/-! ## Graph part -/

/-- Layer-constant function on the puncture. -/
noncomputable def layerFun (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) (c : ℕ → ℤ) (x : ℕ) : ℤ :=
  ∑ j ∈ Icc 1 k, if x ∈ bfs D V u j then c j else 0

theorem layerFun_eq {D : CH.Digraph} {V : Finset ℕ} {u k j x : ℕ} {c : ℕ → ℤ}
    (j1 : 1 ≤ j) (jk : j ≤ k) (xj : x ∈ bfs D V u j) : layerFun D V u k c x = c j := by
  unfold layerFun
  rw [sum_eq_single j]
  · simp [xj]
  · intro b _ bj
    have := disjoint_left.mp (bfs_disj (D := D) (V := V) (u := u) j b (Ne.symm bj)) xj
    simp [this]
  · intro h; exact absurd (mem_Icc.mpr ⟨j1, jk⟩) h

theorem sum_layer {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} (c : ℕ → ℤ) (φ : ℤ → ℤ) :
    ∑ x ∈ puncture D V u k, φ (layerFun D V u k c x) =
      ∑ j ∈ Icc 1 k, ((bfs D V u j).card : ℤ) * φ (c j) := by
  unfold puncture
  rw [sum_biUnion (fun a _ b _ ab => bfs_disj a b ab)]
  apply sum_congr rfl
  intro j hj
  obtain ⟨j1, jk⟩ := mem_Icc.mp hj
  rw [sum_congr rfl (g := fun _ => φ (c j)) (fun x hx => by rw [layerFun_eq j1 jk hx]),
    sum_const, nsmul_eq_mul]

set_option maxHeartbeats 1000000 in
open ExtResidualFloor in
/-- **Pair-count level step**, discharging the residual hypothesis of
`deep_from_remaining_all` on the regime `r ≤ q`, `1024 r² < q³`. -/
theorem pair_remaining_all {q r : ℕ} (rq : r ≤ q) (big : 1024*r^2 < q^3) :
    RemainingAll q r := by
  classical
  intro D V u k e free reg hu row lower half prior eq small _miss
  by_contra! short
  have q1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at big
    · exact h
  have r6 : q + 6 ≤ 2*r := by omega
  have q257 : 257 ≤ q := q_large r6 big
  obtain ⟨d, hd⟩ : ∃ d, d = q/4 := ⟨_, rfl⟩
  have d64 : 64 ≤ d := by omega
  have q4 : q ≤ 4*d+3 := by omega
  have dr : d ≤ r := by omega
  have dd : d + 2*r ≤ d*d := by
    have : 64*d ≤ d*d := Nat.mul_le_mul_right d d64
    omega
  have kq2 : 2*k ≤ q := by omega
  -- levels beyond K have k ≥ d + 1
  have kd : d + 1 ≤ k := by
    have mr : (q+1)/2 ≤ r := by omega
    have mm : min r ((q+1)/2) = (q+1)/2 := min_eq_right mr
    have prod : d*r ≤ (q+1)/2*(q-(q+1)/2) :=
      (Nat.mul_le_mul_left d rq).trans (by rw [hd]; exact quarter_le q)
    have dz : d ≤ (q+1)/2*(q-(q+1)/2)/r := (Nat.le_div_iff_mul_le (by omega)).mpr prod
    have m129 : 129 ≤ (q+1)/2 := by omega
    have qm : q ≤ 2*((q+1)/2) := by omega
    have cert0 : 2*r ≤ (q+1)/2*((q+1)/2) := by
      have : 129*((q+1)/2) ≤ (q+1)/2*((q+1)/2) := Nat.mul_le_mul_right _ m129
      omega
    unfold ExtDeepFloor.K at lower
    dsimp only at lower
    rw [mm] at lower
    split_ifs at lower with h1 h2
    · omega
    · unfold ExtFloorDepth.depth at lower
      generalize (q+1)/2*(q-(q+1)/2)/r = Z at lower dz
      simp only [min_lt_iff] at lower
      omega
    · exact absurd ⟨by omega, by omega, by omega, by omega⟩ h2
  -- bookkeeping
  have core := prior u hu k (by omega)
  have next := ExtFloorDepth.next_card (D := D) (V := V) (u := u) (k := k)
  have ms : r*(k+1) = r*k + r := Nat.mul_succ _ _
  rw [eq] at next
  set N := (bfs D V u (k+1)).card with hN
  -- next : r*(k+1)+e = |U| + N
  by_cases N0 : N = 0
  · have ch := ExtCapstoneDegree.capstone_degree (q := q) (d := (q+1)/2) (by omega) (by omega) (by omega)
    have kp := Nat.mul_pos (by omega : 0 < r) (by omega : 0 < k)
    have ne : (puncture D V u k).Nonempty := card_pos.mp (show 0 < (puncture D V u k).card by omega)
    have po := ExtDepthRegion.prefix_order free hu (fun v hv => (reg v hv).ge) (k := k)
      (d := (q+1)/2) (by omega) (by omega) ne ch
    have a1 : r*(k+2) ≤ r*((q+1)/2) := Nat.mul_le_mul_left _ (by omega)
    have a2 : r*((q+1)/2) ≤ q*((q+1)/2) := Nat.mul_le_mul_right _ rq
    have a3 : r*(k+2) = r*(k+1)+r := Nat.mul_succ _ _
    omega
  -- N ≥ 1: retained segment of size h
  obtain ⟨h, hh⟩ : ∃ h, h = max 1 (d + N - r) := ⟨_, rfl⟩
  have h1 : 1 ≤ h := hh ▸ le_max_left _ _
  have h2 : d + N - r ≤ h := hh ▸ le_max_right _ _
  have h3 : h = 1 ∨ h = d + N - r := hh ▸ max_choice _ _
  have nq : N ≤ 2*q := by omega
  have safe : 1 ≤ e ∨ N ≤ q := by omega
  let Rl : ℕ → ℕ → Prop := fun a b => ExtPairPaths.Rel D V u k a b
  have capx : ∀ x ∈ puncture D V u k,
      (ClaudePair.inR (puncture D V u k) Rl x).card + 1 + d*(q-k) ≤
        (puncture D V u k).card + h + h*(d-(e+1)) + (N-q) := fun x hx =>
    ExtPairCap.pair_column_cap (Pred := ClaudePair.inR (puncture D V u k) Rl x) free hu
      (fun v hv => (reg v hv).ge) (by omega) nq h1 (by omega) (by omega) safe (by omega)
      (by omega) (by omega) (by omega) short hx
      (fun y hy => ExtPairPaths.column_walk (mem_filter.mp hy).2)
  let c : ℕ → ℤ := fun j => ((r*(k+1-j) : ℕ) : ℤ) - N
  let ℓ := layerFun D V u k c
  have low : ∀ y ∈ puncture D V u k,
      ℓ y ≤ ((ClaudePair.outR (puncture D V u k) Rl y).card : ℤ) := by
    intro y hy
    obtain ⟨j, hj, yj⟩ := mem_biUnion.mp hy
    obtain ⟨j1, jk⟩ := mem_Icc.mp hj
    have lj : ℓ y = c j := layerFun_eq j1 jk yj
    rw [lj]
    obtain ⟨P, PU, PR, Pc⟩ := ExtPairPaths.row_lower (r := r) free hu (by omega) j1 jk yj
      (prior y (bfs_sub hu j yj) (k+1-j) (by omega))
    have sub : P ⊆ ClaudePair.outR (puncture D V u k) Rl y :=
      fun x hx => mem_filter.mpr ⟨PU hx, PR x hx⟩
    have s1 := card_le_card sub
    have s2 : ((r*(k+1-j) : ℕ) : ℤ) ≤ (P.card : ℤ) + (N : ℤ) := by exact_mod_cast Pc
    have s3 : (P.card : ℤ) ≤ (ClaudePair.outR (puncture D V u k) Rl y).card := by
      exact_mod_cast s1
    show ((r*(k+1-j) : ℕ) : ℤ) - N ≤ _
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q - k := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = h*(d-(e+1)) := ⟨_, rfl⟩
  obtain ⟨Lo, hLo⟩ : ∃ Lo, Lo = N - q := ⟨_, rfl⟩
  let Δ : ℤ := (d:ℤ)*Q - h - A - Lo
  have capZ : ∀ x ∈ puncture D V u k,
      ((ClaudePair.inR (puncture D V u k) Rl x).card : ℤ) + Δ ≤
        ((puncture D V u k).card : ℤ) - 1 := by
    intro x hx
    have := capx x hx
    rw [← hQ, ← hA, ← hLo] at this
    have z : (((ClaudePair.inR (puncture D V u k) Rl x).card + 1 + d*Q : ℕ) : ℤ) ≤
        (((puncture D V u k).card + h + A + Lo : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at z
    show _ + ((d:ℤ)*Q - h - A - Lo) ≤ _
    linarith
  have cc := ClaudePair.cap_count (U := puncture D V u k) (R := Rl) (fun x _ hx => hx.1 rfl)
    (fun x _ y _ hxy => ExtPairPaths.asymm free hu kq2 hxy) ℓ Δ low capZ
  -- layer sums
  let w : ℕ → ℤ := fun i => ((bfs D V u (i+1)).card : ℤ)
  have cform : ∀ i ∈ range k, c (i+1) = (r:ℤ)*((k:ℤ)-i) - N := by
    intro i hi
    have := mem_range.mp hi
    show ((r*(k+1-(i+1)) : ℕ) : ℤ) - N = _
    rw [show k+1-(i+1) = k-i by omega, Nat.cast_mul, Nat.cast_sub (by omega)]
  have sMax : ∑ x ∈ puncture D V u k, max 0 (Δ - ℓ x) =
      ∑ i ∈ range k, w i * max 0 (Δ - ((r:ℤ)*((k:ℤ)-i) - N)) := by
    have hs := sum_layer (D := D) (V := V) (u := u) (k := k) c (fun t => max 0 (Δ - t))
    rw [sum_Icc_range] at hs
    refine hs.trans (sum_congr rfl ?_)
    intro i hi
    rw [cform i hi]
  have sEll : ∑ x ∈ puncture D V u k, ℓ x = ∑ i ∈ range k, w i * ((r:ℤ)*((k:ℤ)-i) - N) := by
    have hs := sum_layer (D := D) (V := V) (u := u) (k := k) c (fun t => t)
    rw [sum_Icc_range] at hs
    refine hs.trans (sum_congr rfl ?_)
    intro i hi
    rw [cform i hi]
  have pcard : ∀ i, ((puncture D V u i).card : ℤ) = ∑ t ∈ range i, w t := by
    intro i; rw [puncture_card, sum_Icc_range, Nat.cast_sum]
  have Xform : ∀ i, ∑ t ∈ range i, (w t - r) = ((puncture D V u i).card : ℤ) - r*i := by
    intro i; rw [X_eq, pcard]
  rw [sMax, sEll, pcard k] at cc
  -- key inequality d² ≤ Δ + n from the signed bill
  have hZ : (h:ℤ) = max 1 ((d:ℤ) + ((N:ℤ) - r)) := by
    rcases h3 with a | a
    · rw [max_eq_left (by omega)]; omega
    · rw [max_eq_right (by omega)]; omega
  have mZ : ((d-(e+1) : ℕ) : ℤ) = max 0 ((d:ℤ) - ((e:ℤ)+1)) := by
    rcases le_total d (e+1) with a | a
    · rw [max_eq_left (by omega)]; omega
    · rw [max_eq_right (by omega)]; omega
  have AZ : (A:ℤ) = h * max 0 ((d:ℤ) - ((e:ℤ)+1)) := by rw [hA, Nat.cast_mul, mZ]
  have lost : (Lo:ℤ) ≤ max 0 ((N:ℤ) - r) := by
    rcases le_total N q with a | a
    · exact le_max_of_le_left (by omega)
    · exact le_max_of_le_right (by omega)
  have dz2 : (d:ℤ) + r ≤ (d:ℤ)^2 := by
    have : ((d + r : ℕ) : ℤ) ≤ ((d*d : ℕ) : ℤ) := by exact_mod_cast (by omega : d + r ≤ d*d)
    push_cast at this; rw [sq]; exact this
  have bill := ExtPairUniform.signed_bill (r := r) (d := d) (n := (N:ℤ) - r) (E := e)
    (loss := Lo) (by omega) (by omega) (by omega) (by omega) (by exact_mod_cast small) dz2 lost
  rw [← hZ] at bill
  have Q2 : 2*d ≤ Q := by omega
  have dQ : (d:ℤ)*(2*d) ≤ (d:ℤ)*Q := mul_le_mul_of_nonneg_left (by exact_mod_cast Q2) (by omega)
  have key : ((d:ℤ)^2) ≤ Δ + ((N:ℤ) - r) := by
    show _ ≤ ((d:ℤ)*Q - h - A - Lo) + _
    have e1 : (h:ℤ)*(1 + max 0 ((d:ℤ) - ((e:ℤ)+1))) = h + h*max 0 ((d:ℤ) - ((e:ℤ)+1)) := by ring
    have e2 : (d:ℤ)*(2*d) = 2*(d:ℤ)^2 := by ring
    linarith
  -- the arithmetic core
  have NUe : ((puncture D V u k).card : ℤ) + N = r*(k+1) + e := by
    have : ((r*(k+1)+e : ℕ) : ℤ) = (((puncture D V u k).card + N : ℕ) : ℤ) := by
      exact_mod_cast next
    push_cast at this; linarith
  have exc : ∀ i, i ≤ k → 0 ≤ ∑ t ∈ range i, (w t - (r:ℤ)) := by
    intro i hi
    rw [Xform]
    have p := prior u hu i (by omega)
    have : ((r*i : ℕ) : ℤ) ≤ (puncture D V u i).card := by exact_mod_cast p
    push_cast at this; linarith
  have eeq : (e:ℤ) = ∑ t ∈ range k, (w t - (r:ℤ)) + ((N:ℤ) - r) := by
    rw [Xform]; linarith
  have Lrk : (d:ℤ)^2 ≤ (r:ℤ)*k := by
    have : d*d ≤ r*k := Nat.mul_le_mul dr (by omega)
    have : ((d*d : ℕ) : ℤ) ≤ ((r*k : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this; rw [sq]; exact this
  have L2r : 2*(r:ℤ) ≤ (d:ℤ)^2 := by
    have : ((2*r : ℕ) : ℤ) ≤ ((d*d : ℕ) : ℤ) := by exact_mod_cast (by omega : 2*r ≤ d*d)
    push_cast at this; rw [sq]; exact this
  have fin := pair_arith w r N e ((d:ℤ)^2) Δ k (fun i => by positivity) (by omega)
    exc eeq (by exact_mod_cast small) Lrk L2r key cc
  have finN : (d^2)^2 ≤ 6*r^2*k := by exact_mod_cast fin
  exact final_numbers hd kq2 big q257 finN

/-- `DeepFloor` on the regime, by the all-root level induction of `ext_residual_floor`.
Outside `q ≤ 2r - 6` the predicate is vacuous. -/
theorem pair_deep {q r : ℕ} (rq : r ≤ q) (big : 1024*r^2 < q^3) : ExtDeepFloor.DeepFloor q r := by
  by_cases row : q ≤ 2*r-6
  · have q1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · subst h; simp at big
      · exact h
    exact ExtResidualFloor.deep_from_remaining_all (by omega) rq (pair_remaining_all rq big)
  · intro D V u j _ _ _ row' _ _
    exact absurd row' row

/-- **CH at degree r for `r ≤ q`, `1024 r² < q³`** (in particular the diagonal `r = q ≥ 1025`). -/
theorem pair_ch {q r : ℕ} (r1 : 1 ≤ r) (rq : r ≤ q) (big : 1024*r^2 < q^3) :
    ExtRowInduction.CHdegAt q r := by
  have q2 : 2 ≤ q := by
    by_contra! h
    have qq : q^3 ≤ 1 := by interval_cases q <;> simp
    have rr : 1 ≤ r^2 := Nat.one_le_pow _ _ r1
    linarith
  exact ExtDeepFloor.ch_of_deep q2 r1 rq (pair_deep rq big)

/-- Nonvacuity: the regime contains `r = q = 2000`. -/
example : (2000:ℕ) ≤ 2000 ∧ 1024*2000^2 < (2000:ℕ)^3 := by norm_num

end LeanCH.BR.ClaudePair2

#print axioms LeanCH.BR.ClaudePair2.pair_arith
#print axioms LeanCH.BR.ClaudePair2.pair_remaining_all
#print axioms LeanCH.BR.ClaudePair2.pair_deep
#print axioms LeanCH.BR.ClaudePair2.pair_ch

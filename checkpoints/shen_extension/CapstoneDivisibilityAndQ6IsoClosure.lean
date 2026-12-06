import checkpoints.shen_extension.CapstoneEvenQAndQ4IsoClosure

/-!
# Universal `IsoOrbit` Divisibility Laws (`δ ∣ m` at `d ≥ 3` & `k ∣ m` at `d = 2`) and 100% Unconditional `q = 6` All-`Iso` Closure

Proves:
1. **Universal Minimal-Return `d ≥ 3` No-Two-Component-Overlap (`minimal_d3_no_two_component_overlap`)**:
   For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, and global minimal overlap distance `d ≥ 3`,
   `B 0 ∩ B d` cannot simultaneously contain both endpoint components (`0`-prefix and `(m - 1)`-suffix).
2. **Universal Minimal-Return `d ≥ 3` Divisibility Law (`minimal_d3_shift_divides_m`)**:
   For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, and global minimal overlap distance `d ≥ 3`,
   any proper overlap `(B 0 ∩ B d).Nonempty`, `B d ≠ B 0` forces the shift `δ` (`r (d - 1) + k` in
   Case `+`, or `m - r (d - 1)` in Case `-`, always satisfying `k ≤ δ < m`) to **divide `m`** (`δ ∣ m`)!
   Consequently (`even_q_false_of_disjoint_step_two_no_divisor`), whenever `Even q`, step-2 blocks are
   disjoint, and `m` has no divisor in `[k, m)` (in particular EVERY prime `m` with `2 ≤ k < m`),
   no `IsoOrbit` exists!
3. **Universal Step-2 (`d = 2`) Divisibility Laws (`d2_uniform_zero_dvd`, `d2_uniform_max_dvd`,
   `d2_r0_zero_disjoint_B1_B3_dvd`, `d2_r0_max_disjoint_B1_B3_dvd`)**:
   For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, both uniform endpoint step-2 overlap AND
   isolated `r 0 = r 1 = r 2 ∈ {0, m - k}` with `Disjoint (B 1) (B 3)` force `k ∣ m`!
4. **100% Unconditional `q = 6` All-`Iso` Capstone Closure (`q6_smallRow`, `capstone_q6_all_iso_smallRow`)**:
   Eliminates `(m, k) = (5, 2)` at `q = 6` unconditionally (both `d = 2` and `d ≥ 3`, all `P ≥ 3`,
   zero extra assumptions), combining with Module #19's `q6_smallRow_or_k_eq_two` to close EVERY
   `q = 6` all-`Iso` Capstone orbit!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation

section DivisibilityAndQ6

variable {q P m k : ℕ} {E : CH.Digraph} {V : Finset ℕ}
variable {C B I : ℕ → Finset ℕ} {f : ℕ → ℕ → ℕ} {r : ℕ → ℕ}

/-- Shift an `IsoOrbit` forward by `t₀` steps. -/
private theorem shiftBy2 (O : IsoOrbit q P m k E V C B I f r) (t₀ : ℕ) :
    IsoOrbit q P m k E V (fun t => C (t + t₀)) (fun t => B (t + t₀))
      (fun t => I (t + t₀)) (fun t => f (t + t₀)) (fun t => r (t + t₀)) where
  hq := O.hq
  hP_pos := O.hP_pos
  hk := O.hk
  hkm := O.hkm
  hsum := O.hsum
  free := O.free
  C_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.C_per]
  B_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.B_per]
  I_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.I_per]
  f_per := fun t i => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.f_per]
  r_per := fun t => by rw [show t + P + t₀ = (t + t₀) + P by omega, O.r_per]
  cycle := fun t => O.cycle (t + t₀)
  B_eq := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.B_eq (t + t₀)
  I_eq := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_eq (t + t₀)
  B_card := fun t => O.B_card (t + t₀)
  I_card := fun t => O.I_card (t + t₀)
  disj_I := fun t => by rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.disj_I (t + t₀)
  chain := fun t => O.chain (t + t₀)
  r_bound := fun t => O.r_bound (t + t₀)
  I_subinterval := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_subinterval (t + t₀)
  I_mem_subinterval := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.I_mem_subinterval (t + t₀)
  bridge_out := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.bridge_out (t + t₀)
  bridge_in := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.bridge_in (t + t₀)
  twin := fun t => by
    rw [show t + 1 + t₀ = (t + t₀) + 1 by omega]; exact O.twin (t + t₀)

/-- If two blocks of an `IsoOrbit` are equal, their initial chain vertices coincide. -/
private theorem f0_eq_of_B_eq (O : IsoOrbit q P m k E V C B I f r) {s t : ℕ} (heq : B t = B s) :
    f s 0 = f t 0 := by
  have hm := O.hm_pos
  have hmem : f s 0 ∈ B t := heq ▸ O.f_mem s (by omega)
  obtain ⟨j, hj, hfj⟩ := (O.chain t).index hmem
  rw [O.B_card t] at hj
  by_cases hj0 : j = 0
  · rw [hj0] at hfj; exact hfj.symm
  · exfalso
    have hprev_mem : f t (j - 1) ∈ B s := heq ▸ O.f_mem t (by omega)
    obtain ⟨i, hi, hfi⟩ := (O.chain s).index hprev_mem
    rw [O.B_card s] at hi
    have harc : E (f s i) (f s 0) = true := by
      rw [hfi, ← hfj]
      exact ((O.chain t).edge (j - 1) (by rw [O.B_card t]; omega)
        j (by rw [O.B_card t]; exact hj)).mpr (by omega)
    have hstep := ((O.chain s).edge i (by rw [O.B_card s]; exact hi)
      0 (by rw [O.B_card s]; omega)).mp harc
    omega

/-- Twin transfer across a range `[a, b]` of consecutive blocks avoiding `w`. -/
private theorem twin_range2 (O : IsoOrbit q P m k E V C B I f r)
    {w : ℕ} (hw : w ∈ V) {a b : ℕ} (hab : a ≤ b)
    (hout : ∀ s, a ≤ s → s ≤ b → w ∉ B s)
    (i : ℕ) (hi : i < m) :
    E (f a i) w = E (f b i) w ∧ E w (f a i) = E w (f b i) := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha0
    exact ⟨rfl, rfl⟩
  | succ b ih =>
    by_cases heq : a = b + 1
    · subst heq; exact ⟨rfl, rfl⟩
    · have hab' : a ≤ b := by omega
      have h1 := ih hab' (fun s hs1 hs2 => hout s hs1 (by omega))
      have h2 := O.twin b w hw (hout b hab' (by omega)) (hout (b + 1) (by omega) le_rfl) i hi
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-! ### 1. Universal Minimal-Return `d ≥ 3` Divisibility Law (`δ ∣ m`) -/

/-- Helper for `d ≥ 3`: if `f d j ∈ B 0` with `j < r (d - 1)` and `B d ≠ B 0`, then the entire
left component aligns: `1 ≤ r (d - 1)` and `∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u`. -/
private theorem minimal_d3_lt_r_implies_minus (O : IsoOrbit q P m k E V C B I f r)
    {d j : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0) (hj : j < r (d - 1)) (hmem : f d j ∈ B 0) :
    1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrb := O.r_bound (d - 1)
  have hd_succ : d - 1 + 1 = d := by omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hdisj_I : Disjoint (I (d - 1)) (B 0) := by
    apply disjoint_left.mpr
    intro x hxI hx0
    exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨x, mem_inter.mpr ⟨hxI, hx0⟩⟩)
  have hw_ex_I : f d (r (d - 1)) ∈ I (d - 1) := by
    simpa only [hd_succ, Nat.add_zero] using O.I_subinterval (d - 1) 0 (by omega)
  have hw_out : ∀ w ∈ I (d - 1), ∀ s ≤ d - 1, w ∉ B s := by
    intro w hw s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact disjoint_left.mp hdisj_I hw
    · have hwBd : w ∈ B d := hd_succ ▸ O.I_subset_next_B (d - 1) hw
      exact disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) hwBd
  have hex_0 : E (f 0 (m - 1)) (f d (r (d - 1))) = true := by
    have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
      simpa only [hd_succ] using O.bridge_out (d - 1)
    exact (twin_range2 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1))
      (fun s _ hs => hw_out _ hw_ex_I s hs) (m - 1) (by omega)).1.trans hbr
  have hex_1 : E (f 1 (m - 1)) (f d (r (d - 1))) = true := by
    have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
      simpa only [hd_succ] using O.bridge_out (d - 1)
    exact (twin_range2 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
      (fun s _ hs => hw_out _ hw_ex_I s hs) (m - 1) (by omega)).1.trans hbr
  have hfd0_B0 : f d 0 ∈ B 0 :=
    O.minimal_d3_prefix_of_le_rk hd3 hmin (by omega) hmem 0 (Nat.zero_le _)
  obtain ⟨i₁, hi₁, hfi₁⟩ := (O.chain 0).index hfd0_B0
  rw [O.B_card 0] at hi₁
  have halign : ∀ u, i₁ + u < m → u < r (d - 1) →
      (∀ t ≤ u, f 0 (i₁ + t) ∈ B d) → ∀ t ≤ u, f 0 (i₁ + t) = f d t := by
    intro u
    induction u with
    | zero =>
      intro _ _ _ t ht
      have ht0 : t = 0 := by omega
      subst ht0; simpa only [Nat.add_zero] using hfi₁
    | succ u ih =>
      intro h1 h2 hall t ht
      by_cases htu : t ≤ u
      · exact ih (by omega) (by omega) (fun s hs => hall s (by omega)) t htu
      · have hteq : t = u + 1 := by omega
        subst hteq
        have hprev := ih (by omega) (by omega) (fun s hs => hall s (by omega)) u le_rfl
        obtain ⟨j', hj', hfj'⟩ := (O.chain d).index (hall (u + 1) le_rfl)
        rw [O.B_card d] at hj'
        have harc : E (f d u) (f d j') = true := by
          rw [hfj', ← hprev]
          exact ((O.chain 0).edge (i₁ + u) (by rw [O.B_card 0]; omega)
            (i₁ + (u + 1)) (by rw [O.B_card 0]; omega)).mpr (by omega)
        have hstep := ((O.chain d).edge u (by rw [O.B_card d]; omega) j'
          (by rw [O.B_card d]; exact hj')).mp harc
        exact hfj'.symm.trans (congrArg (f d) hstep)
  -- Walk right from i₁ until leaving B d or hitting m - 1.
  have exR : ∀ rem d', rem = m - 1 - (i₁ + d') → i₁ + d' < m →
      (∀ t ≤ d', f 0 (i₁ + t) ∈ B d) →
      ∃ d₂, d' ≤ d₂ ∧ i₁ + d₂ < m ∧ (i₁ + d₂ + 1 = m ∨ f 0 (i₁ + d₂ + 1) ∉ B d) ∧
        ∀ t ≤ d₂, f 0 (i₁ + t) ∈ B d := by
    intro rem
    induction rem with
    | zero =>
      intro d' hrem hlt hall
      exact ⟨d', le_rfl, hlt, Or.inl (by omega), hall⟩
    | succ rem ih =>
      intro d' hrem hlt hall
      by_cases hnxt : f 0 (i₁ + (d' + 1)) ∈ B d
      · obtain ⟨d₂, hd2_ge, hd2_lt, hd2_end, hd2_in⟩ :=
          ih (d' + 1) (by omega) (by omega) (fun t ht => by
            by_cases hte : t = d' + 1
            · rw [hte]; exact hnxt
            · exact hall t (by omega))
        exact ⟨d₂, by omega, hd2_lt, hd2_end, hd2_in⟩
      · exact ⟨d', le_rfl, hlt, Or.inr (by simpa only [Nat.add_assoc] using hnxt), hall⟩
  obtain ⟨d₂, _, hd2_lt, hd2_end, hd2_in⟩ :=
    exR (m - 1 - i₁) 0 (by omega) hi₁ (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; rw [Nat.add_zero, hfi₁]; exact O.f_mem d (by omega))
  -- Cannot reach r (d - 1) inside B 0 (disjoint from I (d - 1)).
  have hd2_lt_r : d₂ < r (d - 1) := by
    by_contra hge
    have hprev := halign (r (d - 1) - 1) (by omega) (by omega) (fun t ht => hd2_in t (by omega))
      (r (d - 1) - 1) le_rfl
    obtain ⟨j', hj', hfj'⟩ := (O.chain d).index (hd2_in (r (d - 1)) (by omega))
    rw [O.B_card d] at hj'
    have harc : E (f d (r (d - 1) - 1)) (f d j') = true := by
      rw [hfj', ← hprev]
      exact ((O.chain 0).edge (i₁ + (r (d - 1) - 1)) (by rw [O.B_card 0]; omega)
        (i₁ + r (d - 1)) (by rw [O.B_card 0]; omega)).mpr (by omega)
    have hstep := ((O.chain d).edge (r (d - 1) - 1) (by rw [O.B_card d]; omega)
      j' (by rw [O.B_card d]; exact hj')).mp harc
    have hmem0 : f d (r (d - 1)) ∈ B 0 := by
      have hj'_eq : j' = r (d - 1) := by omega
      rw [← hj'_eq, hfj']; exact O.f_mem 0 (by omega)
    exact disjoint_left.mp hdisj_I hw_ex_I hmem0
  have hd2_align := halign d₂ hd2_lt hd2_lt_r hd2_in
  -- Show i₁ + d₂ + 1 = m AND d₂ + 1 = r (d - 1)!
  have hi1_d2_m : i₁ + d₂ + 1 = m := by
    by_cases hm_end : i₁ + d₂ + 1 = m
    · exact hm_end
    · exfalso
      have hnot_d : f 0 (i₁ + d₂ + 1) ∉ B d := hd2_end.resolve_left hm_end
      have hlt_m : i₁ + d₂ + 1 < m := by omega
      have hnot_s : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₁ + d₂ + 1) ∉ B s := by
        intro s hs1 hsd
        by_cases hsd_eq : s = d
        · rw [hsd_eq]; exact hnot_d
        · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 hlt_m)
      have harc_d : E (f d d₂) (f 0 (i₁ + d₂ + 1)) = true := by
        rw [← hd2_align d₂ le_rfl]
        exact ((O.chain 0).edge (i₁ + d₂) (by rw [O.B_card 0]; omega)
          (i₁ + d₂ + 1) (by rw [O.B_card 0]; exact hlt_m)).mpr rfl
      have harc_1 : E (f 1 d₂) (f 0 (i₁ + d₂ + 1)) = true :=
        (twin_range2 O (O.f_mem_V 0 hlt_m) (by omega : 1 ≤ d) hnot_s d₂ (by omega)).1.trans harc_d
      by_cases hlast_r : d₂ + 1 = r (d - 1)
      · have harc_ex : E (f 0 (i₁ + d₂)) (f d (r (d - 1))) = true := by
          rw [hd2_align d₂ le_rfl]
          exact ((O.chain d).edge d₂ (by rw [O.B_card d]; omega)
            (r (d - 1)) (by rw [O.B_card d]; omega)).mpr hlast_r.symm
        have h1_ex : E (f 1 (i₁ + d₂)) (f d (r (d - 1))) = true :=
          ((O.twin 0 _ (O.f_mem_V d (by omega)) (hw_out _ hw_ex_I 0 (by omega))
            (hw_out _ hw_ex_I 1 (by omega)) (i₁ + d₂) (by omega)).1).symm.trans harc_ex
        have hd1_ex : E (f (d - 1) (i₁ + d₂)) (f d (r (d - 1))) = true :=
          ((twin_range2 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
            (fun s _ hs => hw_out _ hw_ex_I s hs) (i₁ + d₂) (by omega)).1).symm.trans h1_ex
        have hsame := card_le_one.mp ((O.cycle (d - 1)).incoming _ (O.I_sub_C (d - 1) hw_ex_I)).le
          (f (d - 1) (i₁ + d₂)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), hd1_ex⟩)
          (f (d - 1) (m - 1)) (mem_inN.mpr ⟨O.f_mem_C (d - 1) (by omega), by
            simpa only [hd_succ] using O.bridge_out (d - 1)⟩)
        have := O.f_inj (d - 1) (by omega) (by omega) hsame
        omega
      · by_cases hi1_0 : i₁ = 0
        · have hw_ret_I : f d (r (d - 1) + k - 1) ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) (k - 1) (by omega)
            simpa only [hd_succ, show r (d - 1) + (k - 1) = r (d - 1) + k - 1 by omega] using h
          have hbr : E (f d (r (d - 1) + k - 1)) (f (d - 1) 0) = true := by
            simpa only [hd_succ] using O.bridge_in (d - 1)
          have hret_0 : E (f d (r (d - 1) + k - 1)) (f 0 0) = true :=
            (twin_range2 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1))
              (fun s _ hs => hw_out _ hw_ret_I s hs) 0 (by omega)).2.trans hbr
          have hf00 : f 0 0 = f d 0 := by simpa only [hi1_0] using hfi₁
          rw [hf00] at hret_0
          have := ((O.chain d).edge (r (d - 1) + k - 1) (by rw [O.B_card d]; omega)
            0 (by rw [O.B_card d]; omega)).mp hret_0
          omega
        · have hret_1 : E (f d (r (d - 1) + k - 1)) (f 1 0) = true := by
            have hw_ret_I : f d (r (d - 1) + k - 1) ∈ I (d - 1) := by
              have h := O.I_subinterval (d - 1) (k - 1) (by omega)
              simpa only [hd_succ, show r (d - 1) + (k - 1) = r (d - 1) + k - 1 by omega] using h
            have hbr : E (f d (r (d - 1) + k - 1)) (f (d - 1) 0) = true := by
              simpa only [hd_succ] using O.bridge_in (d - 1)
            exact (twin_range2 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
              (fun s _ hs => hw_out _ hw_ret_I s hs) 0 (by omega)).2.trans hbr
          have w1 : Walk E V (f 0 (i₁ + d₂ + 1)) (f 0 (m - 1)) (m - 1 - (i₁ + d₂ + 1)) :=
            O.block_walk 0 (a := i₁ + d₂ + 1) (b := m - 1) (by omega) (by omega)
          have w2 : Walk E V (f d (r (d - 1))) (f d (r (d - 1) + k - 1)) (k - 1) := by
            simpa only [show r (d - 1) + k - 1 - r (d - 1) = k - 1 by omega] using
              O.block_walk d (a := r (d - 1)) (b := r (d - 1) + k - 1) (by omega) (by omega)
          have w3 : Walk E V (f 1 0) (f 1 d₂) d₂ := by
            simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le d₂) (by omega)
          have cyc := ((w1.snoc (O.f_mem_V d (by omega)) hex_0).append
            (w2.snoc (O.f_mem_V 1 (by omega)) hret_1)).append
            (w3.snoc (O.f_mem_V 0 hlt_m) harc_1)
          exact O.free (f 0 (i₁ + d₂ + 1)) _ (by omega) (by omega) cyc
  -- Now i₁ + d₂ = m - 1, so f 0 (m - 1) = f d d₂! Show d₂ + 1 = r (d - 1).
  have hd2_eq : d₂ + 1 = r (d - 1) := by
    have harc_ex : E (f d d₂) (f d (r (d - 1))) = true := by
      have h0eq : f 0 (m - 1) = f d d₂ := by
        simpa only [show i₁ + d₂ = m - 1 by omega] using hd2_align d₂ le_rfl
      rw [← h0eq]; exact hex_0
    exact (((O.chain d).edge d₂ (by rw [O.B_card d]; omega)
      (r (d - 1)) (by rw [O.B_card d]; omega)).mp harc_ex).symm
  refine ⟨by omega, fun u hu => ?_⟩
  have h := hd2_align u (by omega)
  simpa only [show i₁ = m - r (d - 1) by omega] using h

/-- Dual helper for `d ≥ 3`: if `f d j ∈ B 0` with `r (d - 1) + k ≤ j < m` and `B d ≠ B 0`,
then the entire right component aligns:
`r (d - 1) + k < m` and `∀ u < m - (r (d - 1) + k), f 0 u = f d (r (d - 1) + k + u)`. -/
private theorem minimal_d3_ge_rk_implies_plus (O : IsoOrbit q P m k E V C B I f r)
    {d j : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hneq : B d ≠ B 0) (hj1 : r (d - 1) + k ≤ j) (hj2 : j < m) (hmem : f d j ∈ B 0) :
    r (d - 1) + k < m ∧ ∀ u < m - (r (d - 1) + k), f 0 u = f d (r (d - 1) + k + u) := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hrb := O.r_bound (d - 1)
  have hd_succ : d - 1 + 1 = d := by omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hdisj_I : Disjoint (I (d - 1)) (B 0) := by
    apply disjoint_left.mpr
    intro x hxI hx0
    exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨x, mem_inter.mpr ⟨hxI, hx0⟩⟩)
  have hw_ret_I : f d (r (d - 1) + k - 1) ∈ I (d - 1) := by
    have h := O.I_subinterval (d - 1) (k - 1) (by omega)
    simpa only [hd_succ, show r (d - 1) + (k - 1) = r (d - 1) + k - 1 by omega] using h
  have hw_ex_I : f d (r (d - 1)) ∈ I (d - 1) := by
    simpa only [hd_succ, Nat.add_zero] using O.I_subinterval (d - 1) 0 (by omega)
  have hw_out : ∀ w ∈ I (d - 1), ∀ s ≤ d - 1, w ∉ B s := by
    intro w hw s hs
    by_cases hs0 : s = 0
    · rw [hs0]; exact disjoint_left.mp hdisj_I hw
    · have hwBd : w ∈ B d := hd_succ ▸ O.I_subset_next_B (d - 1) hw
      exact disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) hwBd
  have hret_0 : E (f d (r (d - 1) + k - 1)) (f 0 0) = true := by
    have hbr : E (f d (r (d - 1) + k - 1)) (f (d - 1) 0) = true := by
      simpa only [hd_succ] using O.bridge_in (d - 1)
    exact (twin_range2 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1))
      (fun s _ hs => hw_out _ hw_ret_I s hs) 0 (by omega)).2.trans hbr
  have hex_1 : E (f 1 (m - 1)) (f d (r (d - 1))) = true := by
    have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
      simpa only [hd_succ] using O.bridge_out (d - 1)
    exact (twin_range2 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1)
      (fun s _ hs => hw_out _ hw_ex_I s hs) (m - 1) (by omega)).1.trans hbr
  have hfdm_B0 : f d (m - 1) ∈ B 0 :=
    O.minimal_d3_suffix_of_ge_r hd3 hmin (by omega) hj2 hmem (m - 1) (by omega) (by omega)
  obtain ⟨i₂, hi₂, hfi₂⟩ := (O.chain 0).index hfdm_B0
  rw [O.B_card 0] at hi₂
  have halign : ∀ u, u ≤ i₂ → u < m - (r (d - 1) + k) →
      (∀ t ≤ u, f 0 (i₂ - t) ∈ B d) → ∀ t ≤ u, f 0 (i₂ - t) = f d (m - 1 - t) := by
    intro u
    induction u with
    | zero =>
      intro _ _ _ t ht
      have ht0 : t = 0 := by omega
      subst ht0; simpa only [Nat.sub_zero] using hfi₂
    | succ u ih =>
      intro h1 h2 hall t ht
      by_cases htu : t ≤ u
      · exact ih (by omega) (by omega) (fun s hs => hall s (by omega)) t htu
      · have hteq : t = u + 1 := by omega
        subst hteq
        have hprev := ih (by omega) (by omega) (fun s hs => hall s (by omega)) u le_rfl
        obtain ⟨j', hj', hfj'⟩ := (O.chain d).index (hall (u + 1) le_rfl)
        rw [O.B_card d] at hj'
        have harc : E (f d j') (f d (m - 1 - u)) = true := by
          rw [hfj', ← hprev]
          exact ((O.chain 0).edge (i₂ - (u + 1)) (by rw [O.B_card 0]; omega)
            (i₂ - u) (by rw [O.B_card 0]; omega)).mpr (by omega)
        have hstep := ((O.chain d).edge j' (by rw [O.B_card d]; exact hj')
          (m - 1 - u) (by rw [O.B_card d]; omega)).mp harc
        exact hfj'.symm.trans (congrArg (f d) (by omega : j' = m - 1 - (u + 1)))
  -- Walk left from i₂ until leaving B d or hitting 0.
  have exL : ∀ rem d', rem = i₂ - d' → d' ≤ i₂ →
      (∀ t ≤ d', f 0 (i₂ - t) ∈ B d) →
      ∃ d₁, d' ≤ d₁ ∧ d₁ ≤ i₂ ∧ (d₁ = i₂ ∨ f 0 (i₂ - d₁ - 1) ∉ B d) ∧
        ∀ t ≤ d₁, f 0 (i₂ - t) ∈ B d := by
    intro rem
    induction rem with
    | zero =>
      intro d' hrem hle hall
      exact ⟨d', le_rfl, hle, Or.inl (by omega), hall⟩
    | succ rem ih =>
      intro d' hrem hle hall
      by_cases hnxt : f 0 (i₂ - (d' + 1)) ∈ B d
      · obtain ⟨d₁, hd1_ge, hd1_le, hd1_end, hd1_in⟩ :=
          ih (d' + 1) (by omega) (by omega) (fun t ht => by
            by_cases hte : t = d' + 1
            · rw [hte]; exact hnxt
            · exact hall t (by omega))
        exact ⟨d₁, by omega, hd1_le, hd1_end, hd1_in⟩
      · exact ⟨d', le_rfl, hle, Or.inr (by simpa only [show i₂ - d' - 1 = i₂ - (d' + 1) by omega] using hnxt), hall⟩
  obtain ⟨d₁, _, hd1_le, hd1_end, hd1_in⟩ :=
    exL i₂ 0 (by omega) (Nat.zero_le _) (fun t ht => by
      have ht0 : t = 0 := by omega
      subst ht0; rw [Nat.sub_zero, hfi₂]; exact O.f_mem d (by omega))
  have hd1_lt : d₁ < m - (r (d - 1) + k) := by
    by_contra hge
    have hprev := halign (m - (r (d - 1) + k) - 1) (by omega) (by omega)
      (fun t ht => hd1_in t (by omega)) (m - (r (d - 1) + k) - 1) le_rfl
    obtain ⟨j', hj', hfj'⟩ := (O.chain d).index (hd1_in (m - (r (d - 1) + k)) (by omega))
    rw [O.B_card d] at hj'
    have harc : E (f d j') (f d (r (d - 1) + k)) = true := by
      have hsub : m - 1 - (m - (r (d - 1) + k) - 1) = r (d - 1) + k := by omega
      rw [← hsub, ← hprev, hfj']
      exact ((O.chain 0).edge (i₂ - (m - (r (d - 1) + k))) (by rw [O.B_card 0]; omega)
        (i₂ - (m - (r (d - 1) + k) - 1)) (by rw [O.B_card 0]; omega)).mpr (by omega)
    have hstep := ((O.chain d).edge j' (by rw [O.B_card d]; exact hj')
      (r (d - 1) + k) (by rw [O.B_card d]; omega)).mp harc
    have hmem0 : f d (r (d - 1) + k - 1) ∈ B 0 := by
      have hjeq : j' = r (d - 1) + k - 1 := by omega
      rw [← hjeq, hfj']; exact O.f_mem 0 (by omega)
    exact disjoint_left.mp hdisj_I hw_ret_I hmem0
  have hd1_align := halign d₁ hd1_le hd1_lt hd1_in
  have hd1_eq_i2 : d₁ = i₂ := by
    by_cases hzero : d₁ = i₂
    · exact hzero
    · exfalso
      have hnot_d : f 0 (i₂ - d₁ - 1) ∉ B d := hd1_end.resolve_left hzero
      have hd1_lt_i2 : d₁ < i₂ := by omega
      have hnot_s : ∀ s, 1 ≤ s → s ≤ d → f 0 (i₂ - d₁ - 1) ∉ B s := by
        intro s hs1 hsd
        by_cases hsd_eq : s = d
        · rw [hsd_eq]; exact hnot_d
        · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 (by omega))
      have harc_d : E (f 0 (i₂ - d₁ - 1)) (f d (m - 1 - d₁)) = true := by
        rw [← hd1_align d₁ le_rfl]
        exact ((O.chain 0).edge (i₂ - d₁ - 1) (by rw [O.B_card 0]; omega)
          (i₂ - d₁) (by rw [O.B_card 0]; omega)).mpr (by omega)
      have harc_1 : E (f 0 (i₂ - d₁ - 1)) (f 1 (m - 1 - d₁)) = true :=
        (twin_range2 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d) hnot_s (m - 1 - d₁) (by omega)).2.trans harc_d
      by_cases hi2_lt : i₂ < m - 1
      · have w1 : Walk E V (f 0 0) (f 0 (i₂ - d₁ - 1)) (i₂ - d₁ - 1) := by
          simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (i₂ - d₁ - 1)) (by omega)
        have w2 : Walk E V (f 1 (m - 1 - d₁)) (f 1 (m - 1)) d₁ := by
          simpa only [show m - 1 - (m - 1 - d₁) = d₁ by omega] using
            O.block_walk 1 (a := m - 1 - d₁) (b := m - 1) (by omega) (by omega)
        have w3 : Walk E V (f d (r (d - 1))) (f d (r (d - 1) + k - 1)) (k - 1) := by
          simpa only [show r (d - 1) + k - 1 - r (d - 1) = k - 1 by omega] using
            O.block_walk d (a := r (d - 1)) (b := r (d - 1) + k - 1) (by omega) (by omega)
        have cyc := ((w1.snoc (O.f_mem_V 1 (by omega)) harc_1).append
          (w2.snoc (O.f_mem_V d (by omega)) hex_1)).append
          (w3.snoc (O.f_mem_V 0 (by omega)) hret_0)
        exact O.free (f 0 0) _ (by omega) (by omega) cyc
      · -- i₂ = m - 1: then f 0 (m - 1) = f d (m - 1), and d₁ < m - 1 (since d₁ < m - (r' + k) ≤ m - 1)!
        -- Look at i₂ - d₁ = m - 1 - d₁, so f 0 (m - 1 - d₁) = f d (m - 1 - d₁) and f 0 (m - 1 - d₁ - 1) ∉ B d!
        -- Wait: f 0 (m - 1) = f d (m - 1) forces f 0 (m - 1 - d₁ - 1) → f 1 (m - 1 - d₁) AND
        -- since m - 1 - d₁ ≥ r (d - 1) + k, if m - 1 - d₁ = r (d - 1) + k:
        --   f d (r (d - 1) + k - 1) → f d (r (d - 1) + k) = f 0 (i₂ - d₁), while f d (r (d - 1) + k - 1) → f 0 0!
        --   By (O.cycle (d - 1)).heads at f d (r (d - 1) + k - 1) ∈ I (d - 1), i₂ - d₁ = 0, contradicting d₁ < i₂!
        -- And if m - 1 - d₁ > r (d - 1) + k:
        --   f d (m - 1 - d₁ - 1) ∉ B 0 .. B (d - 1), and f d (m - 1 - d₁ - 1) → f 0 (m - 1 - d₁),
        --   so twin_range2 (0 → d - 1) gives f d (m - 1 - d₁ - 1) → f (d - 1) (m - 1 - d₁), wait:
        --   use f 0 (i₂ - d₁ - 1) → f 1 (m - 1 - d₁) AND f 0 (m - 1) = f d (m - 1) → f d? No:
        --   even shorter! f d (r' + k - 1) → f 0 0 AND f 0 (m - 1) = f d (m - 1) → f 1 (r 0) ...
        --   WAIT: i₂ = m - 1 means f 0 (m - 1) = f d (m - 1)!!
        --   Then E (f d (m - 1)) (f d (r (d - 1))) = E (f 0 (m - 1)) (f d (r (d - 1))) = true (hex_0)!!
        --   CONTRADICTS Chain d (`r (d - 1) = m`, IMPOSSIBLE)!!
        have hex_0 : E (f 0 (m - 1)) (f d (r (d - 1))) = true := by
          have hbr : E (f (d - 1) (m - 1)) (f d (r (d - 1))) = true := by
            simpa only [hd_succ] using O.bridge_out (d - 1)
          exact (twin_range2 O (O.f_mem_V d (by omega)) (Nat.zero_le (d - 1))
            (fun s _ hs => hw_out _ hw_ex_I s hs) (m - 1) (by omega)).1.trans hbr
        have hm1_eq : f 0 (m - 1) = f d (m - 1) := by
          have hi2m : i₂ = m - 1 := by omega
          simpa only [hi2m] using hfi₂
        rw [hm1_eq] at hex_0
        have := ((O.chain d).edge (m - 1) (by rw [O.B_card d]; omega)
          (r (d - 1)) (by rw [O.B_card d]; omega)).mp hex_0
        omega
  -- Now d₁ = i₂, so f 0 0 = f d (m - 1 - i₂). By hret_0 + Chain d, m - 1 - i₂ = r (d - 1) + k!
  have hi2_eq : m - 1 - i₂ = r (d - 1) + k := by
    have h0eq : f 0 0 = f d (m - 1 - i₂) := by
      simpa only [hd1_eq_i2, Nat.sub_self] using hd1_align d₁ le_rfl
    rw [h0eq] at hret_0
    have hstep := ((O.chain d).edge (r (d - 1) + k - 1) (by rw [O.B_card d]; omega)
      (m - 1 - i₂) (by rw [O.B_card d]; omega)).mp hret_0
    omega
  refine ⟨by omega, fun u hu => ?_⟩
  have h := hd1_align (i₂ - u) (by omega)
  simpa only [show i₂ - (i₂ - u) = u by omega,
    show m - 1 - (i₂ - u) = r (d - 1) + k + u by omega] using h

/-- **UNIVERSAL ALL-`q`, ALL-`d ≥ 3`, ALL-`1 ≤ k < m` NO-TWO-COMPONENT-OVERLAP THEOREM:**
At minimal return distance `d ≥ 3`, `B 0 ∩ B d` cannot simultaneously contain both the `0`-component
and the `(m - 1)`-component! -/
theorem minimal_d3_no_two_component_overlap (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hplus : r (d - 1) + k < m ∧ ∀ u < m - (r (d - 1) + k), f 0 u = f d (r (d - 1) + k + u))
    (hminus : 1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u) :
    False := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hr0b := O.r_bound 0
  let r' := r (d - 1)
  have hr'_pos : 1 ≤ r' := hminus.1
  have hr'k_lt : r' + k < m := hplus.1
  have hd_succ : d - 1 + 1 = d := by omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hneq : B d ≠ B 0 := by
    intro heq
    have hf0 : f 0 0 = f d 0 := O.f0_eq_of_B_eq heq
    have hf0' : f 0 0 = f d (r' + k) := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
    have := O.f_inj d (by omega) (by omega) (hf0.symm.trans hf0')
    omega
  have hdisj_I : Disjoint (I (d - 1)) (B 0) := by
    apply disjoint_left.mpr
    intro x hxI hx0
    exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨x, mem_inter.mpr ⟨hxI, hx0⟩⟩)
  -- Any vertex f 0 u with m - r' - k ≤ u < m - r' lies outside B 1 .. B d.
  have hmid_out : ∀ u, m - r' - k ≤ u → u < m - r' → ∀ s, 1 ≤ s → s ≤ d → f 0 u ∉ B s := by
    intro u hu1 hu2 s hs1 hsd
    by_cases hsd_eq : s = d
    · rw [hsd_eq]
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
      rw [O.B_card d] at hj
      by_cases hj_lo : j < r'
      · have heq := hminus.2 j hj_lo
        have := O.f_inj 0 (by omega) (by omega) (hfj.symm.trans heq.symm)
        omega
      · by_cases hj_mid : j < r' + k
        · have hmemI : f d j ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) (j - r') (by omega)
            simpa only [hd_succ, show r (d - 1) + (j - r') = j by omega] using h
          exact disjoint_left.mp hdisj_I hmemI (hfj ▸ O.f_mem 0 (by omega))
        · have heq := hplus.2 (j - (r' + k)) (by omega)
          have hjeq : r' + k + (j - (r' + k)) = j := by omega
          rw [hjeq] at heq
          have := O.f_inj 0 (by omega) (by omega) (hfj.symm.trans heq.symm)
          omega
    · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 (by omega))
  -- Transfer E (f d (m - 1)) y₁ and E y₂ (f d 0) to B 1 via twin_range2 (1 → d).
  have harc_1y1 : E (f 1 (m - 1)) (f 0 (m - r' - k)) = true := by
    have hfdm : f 0 (m - r' - k - 1) = f d (m - 1) := by
      have h := hplus.2 (m - r' - k - 1) (by omega)
      simpa only [show r (d - 1) + k + (m - r' - k - 1) = m - 1 by omega] using h
    have hd_arc : E (f d (m - 1)) (f 0 (m - r' - k)) = true := by
      rw [← hfdm]
      exact ((O.chain 0).edge (m - r' - k - 1) (by rw [O.B_card 0]; omega)
        (m - r' - k) (by rw [O.B_card 0]; omega)).mpr (by omega)
    exact (twin_range2 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d)
      (hmid_out (m - r' - k) le_rfl (by omega)) (m - 1) (by omega)).1.trans hd_arc
  have harc_y21 : E (f 0 (m - r' - 1)) (f 1 0) = true := by
    have hfd0 : f 0 (m - r') = f d 0 := by
      simpa only [Nat.add_zero] using hminus.2 0 (by omega)
    have hd_arc : E (f 0 (m - r' - 1)) (f d 0) = true := by
      rw [← hfd0]
      exact ((O.chain 0).edge (m - r' - 1) (by rw [O.B_card 0]; omega)
        (m - r') (by rw [O.B_card 0]; omega)).mpr (by omega)
    exact (twin_range2 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d)
      (hmid_out (m - r' - 1) (by omega) (by omega)) 0 (by omega)).2.trans hd_arc
  -- Split on comparing r 0 vs r'.
  by_cases hlt : r 0 < r'
  · -- Cycle f 0 0 →* f 0 (m - r' - 1) → f 1 0 →* f 1 (r 0 + k - 1) → f 0 0, length = q + 1 + r 0 - r' ≤ q!
    have w1 : Walk E V (f 0 0) (f 0 (m - r' - 1)) (m - r' - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (m - r' - 1)) (by omega)
    have w2 : Walk E V (f 1 0) (f 1 (r 0 + k - 1)) (r 0 + k - 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r 0 + k - 1)) (by omega)
    have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) harc_y21).append
      (w2.snoc (O.f_mem_V 0 (by omega)) (O.bridge_in 0))
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  · by_cases hgt : r' < r 0
    · -- Cycle f 0 (m - r' - k) →* f 0 (m - 1) → f 1 (r 0) →* f 1 (m - 1) → f 0 (m - r' - k), length ≤ q!
      have w1 : Walk E V (f 0 (m - r' - k)) (f 0 (m - 1)) (r' + k - 1) := by
        simpa only [show m - 1 - (m - r' - k) = r' + k - 1 by omega] using
          O.block_walk 0 (a := m - r' - k) (b := m - 1) (by omega) (by omega)
      have w2 : Walk E V (f 1 (r 0)) (f 1 (m - 1)) (m - 1 - r 0) :=
        O.block_walk 1 (a := r 0) (b := m - 1) (by omega) (by omega)
      have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
        (w2.snoc (O.f_mem_V 0 (by omega)) harc_1y1)
      exact O.free (f 0 (m - r' - k)) _ (by omega) (by omega) cyc
    · -- r 0 = r': 3-step ping-pong gives E (f 1 (r' - 1)) (f 0 r') and E (f 0 (r' + k - 1)) (f 1 (r' + k))!
      have hr0_eq : r 0 = r' := by omega
      have hB1_out : ∀ j < m, ∀ s, 2 ≤ s → s ≤ d → f 1 j ∉ B s := by
        intro j hj s hs2 hsd
        exact disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 hj)
      have hB2_out01 : ∀ j < m, f 2 j ∉ B 0 ∧ f 2 j ∉ B 1 := fun j hj =>
        ⟨disjoint_right.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 2 hj),
         disjoint_right.mp (O.disjoint_adj 1) (O.f_mem 2 hj)⟩
      have hB0_out12 : ∀ j < m, f 0 j ∉ B 1 ∧ f 0 j ∉ B 2 := fun j hj =>
        ⟨disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 hj),
         disjoint_left.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 0 hj)⟩
      have harc_L : E (f 1 (r' - 1)) (f 0 r') = true := by
        have hfm1 : f 0 (m - 1) = f d (r' - 1) := by
          have h := hminus.2 (r' - 1) (by omega)
          simpa only [show m - r (d - 1) + (r' - 1) = m - 1 by omega] using h
        have h0 : E (f d (r' - 1)) (f 1 r') = true := by
          rw [← hfm1, ← hr0_eq]; exact O.bridge_out 0
        have h1 : E (f 2 (r' - 1)) (f 1 r') = true :=
          (twin_range2 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d)
            (hB1_out r' (by omega)) (r' - 1) (by omega)).1.trans h0
        have h2 : E (f 2 (r' - 1)) (f 0 r') = true :=
          (O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 (r' - 1) (by omega)).1
            (hB2_out01 (r' - 1) (by omega)).2 r' (by omega)).2.trans h1
        exact (O.twin 1 _ (O.f_mem_V 0 (by omega)) (hB0_out12 r' (by omega)).1
          (hB0_out12 r' (by omega)).2 (r' - 1) (by omega)).1.trans h2
      have harc_R : E (f 0 (r' + k - 1)) (f 1 (r' + k)) = true := by
        have hf0 : f 0 0 = f d (r' + k) := by
          simpa only [Nat.add_zero] using hplus.2 0 (by omega)
        have h0 : E (f 1 (r' + k - 1)) (f d (r' + k)) = true := by
          rw [← hf0, ← hr0_eq]; exact O.bridge_in 0
        have h1 : E (f 1 (r' + k - 1)) (f 2 (r' + k)) = true :=
          (twin_range2 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d)
            (hB1_out (r' + k - 1) (by omega)) (r' + k) (by omega)).2.trans h0
        have h2 : E (f 0 (r' + k - 1)) (f 2 (r' + k)) = true :=
          (O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 (r' + k) (by omega)).1
            (hB2_out01 (r' + k) (by omega)).2 (r' + k - 1) (by omega)).1.trans h1
        exact (O.twin 1 _ (O.f_mem_V 0 (by omega)) (hB0_out12 (r' + k - 1) (by omega)).1
          (hB0_out12 (r' + k - 1) (by omega)).2 (r' + k) (by omega)).2.trans h2
      by_cases hc1 : r' ≤ m - r' - 1
      · have w1 : Walk E V (f 0 r') (f 0 (m - r' - 1)) (m - r' - 1 - r') :=
          O.block_walk 0 (a := r') (b := m - r' - 1) hc1 (by omega)
        have w2 : Walk E V (f 1 0) (f 1 (r' - 1)) (r' - 1) := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (r' - 1)) (by omega)
        have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) harc_y21).append
          (w2.snoc (O.f_mem_V 0 (by omega)) harc_L)
        exact O.free (f 0 r') _ (by omega) (by omega) cyc
      · by_cases hc2 : m - r' - k ≤ r' + k - 1
        · have w1 : Walk E V (f 0 (m - r' - k)) (f 0 (r' + k - 1)) (r' + k - 1 - (m - r' - k)) :=
            O.block_walk 0 (a := m - r' - k) (b := r' + k - 1) hc2 (by omega)
          have w2 : Walk E V (f 1 (r' + k)) (f 1 (m - 1)) (m - 1 - (r' + k)) :=
            O.block_walk 1 (a := r' + k) (b := m - 1) (by omega) (by omega)
          have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) harc_R).append
            (w2.snoc (O.f_mem_V 0 (by omega)) harc_1y1)
          exact O.free (f 0 (m - r' - k)) _ (by omega) (by omega) cyc
        · omega

/-- **UNIVERSAL `d ≥ 3` DIVISIBILITY LAW (Case `+`):**
Pure `Chain + Twin` ping-pong proves `(r (d - 1) + k) ∣ m`! -/
theorem minimal_d3_case_plus_dvd (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hplus : r (d - 1) + k < m ∧ ∀ u < m - (r (d - 1) + k), f 0 u = f d (r (d - 1) + k + u)) :
    (r (d - 1) + k) ∣ m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  let δ := r (d - 1) + k
  have hδ_pos : 1 ≤ δ := by omega
  have hδ_lt : δ < m := hplus.1
  have hd_succ : d - 1 + 1 = d := by omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hneq : B d ≠ B 0 := by
    intro heq
    have hf0 : f 0 0 = f d 0 := O.f0_eq_of_B_eq heq
    have hf0' : f 0 0 = f d δ := by simpa only [Nat.add_zero] using hplus.2 0 (by omega)
    have := O.f_inj d (by omega) (by omega) (hf0.symm.trans hf0')
    omega
  have hdisj_I : Disjoint (I (d - 1)) (B 0) := by
    apply disjoint_left.mpr
    intro x hxI hx0
    exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨x, mem_inter.mpr ⟨hxI, hx0⟩⟩)
  -- Every f 0 a with m - δ ≤ a < m lies outside B 1 .. B d (by no-two-component-overlap!).
  have htail_out : ∀ a, m - δ ≤ a → a < m → ∀ s, 1 ≤ s → s ≤ d → f 0 a ∉ B s := by
    intro a ha1 ha2 s hs1 hsd
    by_cases hsd_eq : s = d
    · rw [hsd_eq]
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
      rw [O.B_card d] at hj
      by_cases hj_lo : j < r (d - 1)
      · exact O.minimal_d3_no_two_component_overlap hd3 hmin hplus
          (O.minimal_d3_lt_r_implies_minus hd3 hmin hneq hj_lo (hfj ▸ O.f_mem 0 ha2))
      · by_cases hj_mid : j < δ
        · have hmemI : f d j ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) (j - r (d - 1)) (by omega)
            simpa only [hd_succ, show r (d - 1) + (j - r (d - 1)) = j by omega] using h
          exact disjoint_left.mp hdisj_I hmemI (hfj ▸ O.f_mem 0 ha2)
        · have heq := hplus.2 (j - δ) (by omega)
          have hjeq : δ + (j - δ) = j := by omega
          change f 0 (j - δ) = f d (δ + (j - δ)) at heq
          rw [hjeq] at heq
          have := O.f_inj 0 ha2 (by omega) (hfj.symm.trans heq.symm)
          omega
    · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 ha2)
  have hB1_out : ∀ j < m, ∀ s, 2 ≤ s → s ≤ d → f 1 j ∉ B s := fun j hj s hs2 hsd =>
    disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 hj)
  have hB2_out01 : ∀ j < m, f 2 j ∉ B 0 ∧ f 2 j ∉ B 1 := fun j hj =>
    ⟨disjoint_right.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 2 hj),
     disjoint_right.mp (O.disjoint_adj 1) (O.f_mem 2 hj)⟩
  have hB0_out12 : ∀ j < m, f 0 j ∉ B 1 ∧ f 0 j ∉ B 2 := fun j hj =>
    ⟨disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 hj),
     disjoint_left.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 0 hj)⟩
  -- Ping-pong identities:
  have hswap_in : ∀ j < m, ∀ u < m - δ, E (f 1 j) (f 0 u) = E (f 0 j) (f 1 (δ + u)) := by
    intro j hj u hu
    have h1 : E (f 1 j) (f 0 u) = E (f 1 j) (f d (δ + u)) := by rw [hplus.2 u hu]
    have h2 : E (f 1 j) (f d (δ + u)) = E (f 1 j) (f 2 (δ + u)) :=
      ((twin_range2 O (O.f_mem_V 1 hj) (by omega : 2 ≤ d) (hB1_out j hj) (δ + u) (by omega)).2).symm
    have h3 : E (f 1 j) (f 2 (δ + u)) = E (f 0 j) (f 2 (δ + u)) :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 (δ + u) (by omega)).1
        (hB2_out01 (δ + u) (by omega)).2 j hj).1).symm
    have h4 : E (f 0 j) (f 2 (δ + u)) = E (f 0 j) (f 1 (δ + u)) :=
      ((O.twin 1 _ (O.f_mem_V 0 hj) (hB0_out12 j hj).1 (hB0_out12 j hj).2 (δ + u) (by omega)).2).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hswap_out : ∀ u < m - δ, ∀ j < m, E (f 0 u) (f 1 j) = E (f 1 (δ + u)) (f 0 j) := by
    intro u hu j hj
    have h1 : E (f 0 u) (f 1 j) = E (f d (δ + u)) (f 1 j) := by rw [hplus.2 u hu]
    have h2 : E (f d (δ + u)) (f 1 j) = E (f 2 (δ + u)) (f 1 j) :=
      ((twin_range2 O (O.f_mem_V 1 hj) (by omega : 2 ≤ d) (hB1_out j hj) (δ + u) (by omega)).1).symm
    have h3 : E (f 2 (δ + u)) (f 1 j) = E (f 2 (δ + u)) (f 0 j) :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 (δ + u) (by omega)).1
        (hB2_out01 (δ + u) (by omega)).2 j hj).2).symm
    have h4 : E (f 2 (δ + u)) (f 0 j) = E (f 1 (δ + u)) (f 0 j) :=
      ((O.twin 1 _ (O.f_mem_V 0 hj) (hB0_out12 j hj).1 (hB0_out12 j hj).2 (δ + u) (by omega)).1).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hshift : ∀ a < m - δ, ∀ b < m - δ, E (f 0 a) (f 1 b) = E (f 0 (δ + a)) (f 1 (δ + b)) :=
    fun a ha b hb => (hswap_out a ha b (by omega)).trans (hswap_in (δ + a) (by omega) b hb)
  -- Base: E (f 0 (δ - 1)) (f 1 δ) = true.
  have hbase : E (f 0 (δ - 1)) (f 1 δ) = true := by
    have hw_ret_I : f d (δ - 1) ∈ I (d - 1) := by
      have h := O.I_subinterval (d - 1) (k - 1) (by omega)
      simpa only [hd_succ, show r (d - 1) + (k - 1) = δ - 1 by omega] using h
    have hw_out : ∀ s, 1 ≤ s → s ≤ d - 1 → f d (δ - 1) ∉ B s := fun s hs1 hsd =>
      disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) (O.f_mem d (by omega))
    have hbr : E (f d (δ - 1)) (f (d - 1) 0) = true := by
      simpa only [hd_succ] using O.bridge_in (d - 1)
    have hret1 : E (f d (δ - 1)) (f 1 0) = true :=
      (twin_range2 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1) hw_out 0 (by omega)).2.trans hbr
    have h2 : E (f 2 (δ - 1)) (f 1 0) = true :=
      (twin_range2 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d)
        (hB1_out 0 (by omega)) (δ - 1) (by omega)).1.trans hret1
    have h3 : E (f 2 (δ - 1)) (f 0 0) = true :=
      (O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 (δ - 1) (by omega)).1
        (hB2_out01 (δ - 1) (by omega)).2 0 (by omega)).2.trans h2
    have h4 : E (f 1 (δ - 1)) (f 0 0) = true :=
      (O.twin 1 _ (O.f_mem_V 0 (by omega)) (hB0_out12 0 (by omega)).1
        (hB0_out12 0 (by omega)).2 (δ - 1) (by omega)).1.trans h3
    have hs := hswap_in (δ - 1) (by omega) 0 (by omega)
    rw [Nat.add_zero] at hs
    exact hs.symm.trans h4
  -- Induction on t ≥ 1 with t * δ < m: E (f 0 (t * δ - 1)) (f 1 (t * δ)) = true!
  have hind : ∀ t, 1 ≤ t → t * δ < m → E (f 0 (t * δ - 1)) (f 1 (t * δ)) = true := by
    intro t
    induction t with
    | zero => intro h _; omega
    | succ t ih =>
      intro _ hlt
      by_cases ht0 : t = 0
      · subst ht0; simpa only [Nat.zero_add, Nat.one_mul] using hbase
      · have hmul : (t + 1) * δ = t * δ + δ := by ring
        have htδ_pos : 1 ≤ t * δ := Nat.mul_pos (by omega) (by omega)
        have hprev := ih (by omega) (by omega)
        have hsh := hshift (t * δ - 1) (by omega) (t * δ) (by omega)
        rw [show δ + (t * δ - 1) = (t + 1) * δ - 1 by omega,
          show δ + t * δ = (t + 1) * δ by omega] at hsh
        exact hsh.symm.trans hprev
  -- Now if ¬ (δ ∣ m), write m = t * δ + rem (t ≥ 1, 1 ≤ rem < δ) and hit Chain 0!
  by_contra hndvd
  have hrem_pos : 0 < m % δ := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hrem_lt : m % δ < δ := Nat.mod_lt m (by omega)
  let t := m / δ
  have hdiv_eq : t * δ + m % δ = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m δ
  have ht_pos : 1 ≤ t := by nlinarith
  have htδ_lt : t * δ < m := by omega
  have ha_ge : m - δ ≤ t * δ - 1 := by omega
  have harc1 := hind t ht_pos htδ_lt
  have harcd : E (f 0 (t * δ - 1)) (f d (t * δ)) = true :=
    ((twin_range2 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d)
      (htail_out (t * δ - 1) ha_ge (by omega)) (t * δ) htδ_lt).2).symm.trans harc1
  have hfd_eq : f 0 (t * δ - δ) = f d (t * δ) := by
    have h := hplus.2 (t * δ - δ) (by omega)
    change f 0 (t * δ - δ) = f d (δ + (t * δ - δ)) at h
    have htδ_ge : δ ≤ t * δ := by nlinarith
    have heq_idx : δ + (t * δ - δ) = t * δ := by omega
    rwa [heq_idx] at h
  rw [← hfd_eq] at harcd
  have hstep := ((O.chain 0).edge (t * δ - 1) (by rw [O.B_card 0]; omega)
    (t * δ - δ) (by rw [O.B_card 0]; omega)).mp harcd
  omega

/-- **UNIVERSAL `d ≥ 3` DIVISIBILITY LAW (Case `-`):**
Pure `Chain + Twin` ping-pong proves `(m - r (d - 1)) ∣ m`! -/
theorem minimal_d3_case_minus_dvd (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hminus : 1 ≤ r (d - 1) ∧ ∀ u < r (d - 1), f 0 (m - r (d - 1) + u) = f d u) :
    (m - r (d - 1)) ∣ m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hrb := O.r_bound (d - 1)
  let δ := m - r (d - 1)
  have hδ_pos : 1 ≤ δ := by omega
  have hδ_lt : δ < m := by omega
  have hrm_eq : r (d - 1) = m - δ := by omega
  have hd_succ : d - 1 + 1 = d := by omega
  have hdisj_lt : ∀ s t, s < t → t - s < d → Disjoint (B s) (B t) := by
    intro s t hst hdiff
    have h := hmin s (t - s) (by omega) hdiff
    rwa [Nat.add_sub_cancel' hst.le] at h
  have hneq : B d ≠ B 0 := by
    intro heq
    have hf0 : f 0 0 = f d 0 := O.f0_eq_of_B_eq heq
    have hfd0 : f 0 δ = f d 0 := by simpa only [Nat.add_zero] using hminus.2 0 (by omega)
    have := O.f_inj 0 (by omega) (by omega) (hf0.trans hfd0.symm)
    omega
  have hdisj_I : Disjoint (I (d - 1)) (B 0) := by
    apply disjoint_left.mpr
    intro x hxI hx0
    exact hneq (O.minimal_d3_I_inter_eq_block hd3 hmin ⟨x, mem_inter.mpr ⟨hxI, hx0⟩⟩)
  -- Every f 0 a with a < δ lies outside B 1 .. B d (by no-two-component-overlap!).
  have hhead_out : ∀ a < δ, ∀ s, 1 ≤ s → s ≤ d → f 0 a ∉ B s := by
    intro a ha s hs1 hsd
    by_cases hsd_eq : s = d
    · rw [hsd_eq]
      intro hmem
      obtain ⟨j, hj, hfj⟩ := (O.chain d).index hmem
      rw [O.B_card d] at hj
      by_cases hj_lo : j < r (d - 1)
      · have heq := hminus.2 j hj_lo
        have := O.f_inj 0 (by omega) (by omega) (hfj.symm.trans heq.symm)
        omega
      · by_cases hj_mid : j < r (d - 1) + k
        · have hmemI : f d j ∈ I (d - 1) := by
            have h := O.I_subinterval (d - 1) (j - r (d - 1)) (by omega)
            simpa only [hd_succ, show r (d - 1) + (j - r (d - 1)) = j by omega] using h
          exact disjoint_left.mp hdisj_I hmemI (hfj ▸ O.f_mem 0 (by omega))
        · exact O.minimal_d3_no_two_component_overlap hd3 hmin
            (O.minimal_d3_ge_rk_implies_plus hd3 hmin hneq (by omega) hj (hfj ▸ O.f_mem 0 (by omega)))
            hminus
    · exact disjoint_left.mp (hdisj_lt 0 s (by omega) (by omega)) (O.f_mem 0 (by omega))
  have hB1_out : ∀ j < m, ∀ s, 2 ≤ s → s ≤ d → f 1 j ∉ B s := fun j hj s hs2 hsd =>
    disjoint_left.mp (hdisj_lt 1 s (by omega) (by omega)) (O.f_mem 1 hj)
  have hB2_out01 : ∀ j < m, f 2 j ∉ B 0 ∧ f 2 j ∉ B 1 := fun j hj =>
    ⟨disjoint_right.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 2 hj),
     disjoint_right.mp (O.disjoint_adj 1) (O.f_mem 2 hj)⟩
  have hB0_out12 : ∀ j < m, f 0 j ∉ B 1 ∧ f 0 j ∉ B 2 := fun j hj =>
    ⟨disjoint_left.mp (O.disjoint_adj 0) (O.f_mem 0 hj),
     disjoint_left.mp (hdisj_lt 0 2 (by omega) (by omega)) (O.f_mem 0 hj)⟩
  -- Ping-pong identities:
  have hswap_in : ∀ j < m, ∀ u < m - δ, E (f 1 j) (f 0 (δ + u)) = E (f 0 j) (f 1 u) := by
    intro j hj u hu
    have h1 : E (f 1 j) (f 0 (δ + u)) = E (f 1 j) (f d u) := by
      rw [hminus.2 u (by omega)]
    have h2 : E (f 1 j) (f d u) = E (f 1 j) (f 2 u) :=
      ((twin_range2 O (O.f_mem_V 1 hj) (by omega : 2 ≤ d) (hB1_out j hj) u (by omega)).2).symm
    have h3 : E (f 1 j) (f 2 u) = E (f 0 j) (f 2 u) :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 u (by omega)).1
        (hB2_out01 u (by omega)).2 j hj).1).symm
    have h4 : E (f 0 j) (f 2 u) = E (f 0 j) (f 1 u) :=
      ((O.twin 1 _ (O.f_mem_V 0 hj) (hB0_out12 j hj).1 (hB0_out12 j hj).2 u (by omega)).2).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hswap_out : ∀ u < m - δ, ∀ j < m, E (f 0 (δ + u)) (f 1 j) = E (f 1 u) (f 0 j) := by
    intro u hu j hj
    have h1 : E (f 0 (δ + u)) (f 1 j) = E (f d u) (f 1 j) := by
      rw [hminus.2 u (by omega)]
    have h2 : E (f d u) (f 1 j) = E (f 2 u) (f 1 j) :=
      ((twin_range2 O (O.f_mem_V 1 hj) (by omega : 2 ≤ d) (hB1_out j hj) u (by omega)).1).symm
    have h3 : E (f 2 u) (f 1 j) = E (f 2 u) (f 0 j) :=
      ((O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 u (by omega)).1
        (hB2_out01 u (by omega)).2 j hj).2).symm
    have h4 : E (f 2 u) (f 0 j) = E (f 1 u) (f 0 j) :=
      ((O.twin 1 _ (O.f_mem_V 0 hj) (hB0_out12 j hj).1 (hB0_out12 j hj).2 u (by omega)).1).symm
    exact h1.trans (h2.trans (h3.trans h4))
  have hshift : ∀ a < m - δ, ∀ b < m - δ, E (f 0 (δ + a)) (f 1 (δ + b)) = E (f 0 a) (f 1 b) :=
    fun a ha b hb => (hswap_out a ha (δ + b) (by omega)).trans (hswap_in a (by omega) b hb)
  -- Base: E (f 0 (m - 1)) (f 1 (m - δ)) = true.
  have hbase : E (f 0 (m - 1)) (f 1 (m - δ)) = true := by
    have hw_ex_I : f d (m - δ) ∈ I (d - 1) := by
      have h := O.I_subinterval (d - 1) 0 (by omega)
      simpa only [hd_succ, Nat.add_zero, hrm_eq] using h
    have hw_out : ∀ s, 1 ≤ s → s ≤ d - 1 → f d (m - δ) ∉ B s := fun s hs1 hsd =>
      disjoint_right.mp (hdisj_lt s d (by omega) (by omega)) (O.f_mem d (by omega))
    have hbr : E (f (d - 1) (m - 1)) (f d (m - δ)) = true := by
      simpa only [hd_succ, hrm_eq] using O.bridge_out (d - 1)
    have hex1 : E (f 1 (m - 1)) (f d (m - δ)) = true :=
      (twin_range2 O (O.f_mem_V d (by omega)) (by omega : 1 ≤ d - 1) hw_out (m - 1) (by omega)).1.trans hbr
    have h2 : E (f 1 (m - 1)) (f 2 (m - δ)) = true :=
      (twin_range2 O (O.f_mem_V 1 (by omega)) (by omega : 2 ≤ d)
        (hB1_out (m - 1) (by omega)) (m - δ) (by omega)).2.trans hex1
    have h3 : E (f 0 (m - 1)) (f 2 (m - δ)) = true :=
      (O.twin 0 _ (O.f_mem_V 2 (by omega)) (hB2_out01 (m - δ) (by omega)).1
        (hB2_out01 (m - δ) (by omega)).2 (m - 1) (by omega)).1.trans h2
    exact (O.twin 1 _ (O.f_mem_V 0 (by omega)) (hB0_out12 (m - 1) (by omega)).1
      (hB0_out12 (m - 1) (by omega)).2 (m - δ) (by omega)).2.trans h3
  -- Now if ¬ (δ ∣ m), write m = t * δ + rem (t ≥ 1, 1 ≤ rem < δ) and step down (t - 1) times!
  by_contra hndvd
  have hrem_pos : 0 < m % δ := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hrem_lt : m % δ < δ := Nat.mod_lt m (by omega)
  let t := m / δ
  have hdiv_eq : t * δ + m % δ = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m δ
  have ht_pos : 1 ≤ t := by nlinarith
  have hind : ∀ s < t, E (f 0 (m - 1 - s * δ)) (f 1 (m - δ - s * δ)) = true := by
    intro s
    induction s with
    | zero => intro _; simpa only [Nat.zero_mul, Nat.sub_zero] using hbase
    | succ s ih =>
      intro hs
      have hprev := ih (by omega)
      have hmul : (s + 1) * δ = s * δ + δ := by ring
      have hle_t : (s + 1) * δ + δ ≤ t * δ := by
        calc (s + 1) * δ + δ = (s + 2) * δ := by ring
        _ ≤ t * δ := Nat.mul_le_mul_right δ hs
      have hsh := hshift (m - 1 - (s + 1) * δ) (by omega) (m - δ - (s + 1) * δ) (by omega)
      rw [show δ + (m - 1 - (s + 1) * δ) = m - 1 - s * δ by omega,
        show δ + (m - δ - (s + 1) * δ) = m - δ - s * δ by omega] at hsh
      exact hsh.symm.trans hprev
  have hlast := hind (t - 1) (by omega)
  have ha_eq : m - 1 - (t - 1) * δ = δ + (m % δ - 1) := by
    have : (t - 1) * δ + δ = t * δ := by
      calc (t - 1) * δ + δ = (t - 1 + 1) * δ := by ring
      _ = t * δ := by rw [Nat.sub_add_cancel ht_pos]
    omega
  have hb_eq : m - δ - (t - 1) * δ = m % δ := by
    have : (t - 1) * δ + δ = t * δ := by
      calc (t - 1) * δ + δ = (t - 1 + 1) * δ := by ring
      _ = t * δ := by rw [Nat.sub_add_cancel ht_pos]
    omega
  rw [ha_eq, hb_eq] at hlast
  have harc1 : E (f 1 (m % δ - 1)) (f 0 (m % δ)) = true :=
    (hswap_out (m % δ - 1) (by omega) (m % δ) (by omega)).symm.trans hlast
  have harcd : E (f d (m % δ - 1)) (f 0 (m % δ)) = true :=
    ((twin_range2 O (O.f_mem_V 0 (by omega)) (by omega : 1 ≤ d)
      (hhead_out (m % δ) hrem_lt) (m % δ - 1) (by omega)).1).symm.trans harc1
  have hfd_eq : f 0 (δ + (m % δ - 1)) = f d (m % δ - 1) := hminus.2 (m % δ - 1) (by omega)
  rw [← hfd_eq] at harcd
  have hstep := ((O.chain 0).edge (δ + (m % δ - 1)) (by rw [O.B_card 0]; omega)
    (m % δ) (by rw [O.B_card 0]; omega)).mp harcd
  omega

/-- **HEADLINE THEOREM 1 (Universal `d ≥ 3` Divisibility Law):**
For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, at minimal return distance `d ≥ 3`, any proper
overlap `(B 0 ∩ B d).Nonempty`, `B d ≠ B 0` yields a divisor `δ ∣ m` with `k ≤ δ < m`! -/
theorem minimal_d3_shift_divides_m (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) (hneq : B d ≠ B 0) :
    ∃ δ, k ≤ δ ∧ δ < m ∧ δ ∣ m := by
  have hrb := O.r_bound (d - 1)
  rcases (O.minimal_d3_proper_overlap_endpoints hd3 hmin hne hneq).2 with hplus | hminus
  · exact ⟨r (d - 1) + k, by omega, hplus.1, O.minimal_d3_case_plus_dvd hd3 hmin hplus⟩
  · exact ⟨m - r (d - 1), by omega, by omega, O.minimal_d3_case_minus_dvd hd3 hmin hminus⟩

/-- Whenever `m` has no divisor in `[k, m)`, minimal return `d ≥ 3` forces full block equality `B d = B 0`! -/
theorem minimal_d3_eq_block_of_no_divisor (O : IsoOrbit q P m k E V C B I f r)
    {d : ℕ} (hd3 : 3 ≤ d)
    (hnodvd : ∀ δ, k ≤ δ → δ < m → ¬ δ ∣ m)
    (hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)))
    (hne : (B 0 ∩ B d).Nonempty) : B d = B 0 := by
  by_contra hneq
  obtain ⟨δ, h1, h2, hdvd⟩ := O.minimal_d3_shift_divides_m hd3 hmin hne hneq
  exact hnodvd δ h1 h2 hdvd

/-- **HEADLINE THEOREM 2 (Universal Even-`q` No-Divisor Kill with Step-2 Disjointness):**
Whenever `m` has no divisor in `[k, m)` (strictly generalizing `m < 2 * k`, and covering EVERY prime `m`
with `2 ≤ k < m`!) and `∀ t, Disjoint (B t) (B (t + 2))`, no `IsoOrbit` can exist at ANY even `q`! -/
theorem even_q_false_of_disjoint_step_two_no_divisor (O : IsoOrbit q P m k E V C B I f r)
    (hnodvd : ∀ δ, k ≤ δ → δ < m → ¬ δ ∣ m)
    (hstep2 : ∀ t, Disjoint (B t) (B (t + 2))) : ¬ Even q := by
  classical
  have hP3 := O.period_ge_three
  have hm := O.hm_pos
  have hex : ∃ d, 1 ≤ d ∧ ∃ t, (B t ∩ B (t + d)).Nonempty :=
    ⟨P, by omega, 0, ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), by
      rw [O.B_per 0]; exact O.f_mem 0 (by omega)⟩⟩⟩
  let d := Nat.find hex
  obtain ⟨hd1, t₀, ht₀⟩ := Nat.find_spec hex
  change (B t₀ ∩ B (t₀ + d)).Nonempty at ht₀
  have hmin : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B s) (B (s + Δ)) := by
    intro s Δ hΔ1 hΔd
    apply disjoint_left.mpr
    intro x hxs hxsΔ
    exact Nat.find_min hex hΔd ⟨hΔ1, s, ⟨x, mem_inter.mpr ⟨hxs, hxsΔ⟩⟩⟩
  have hd3 : 3 ≤ d := by
    by_contra hlt
    have h12 : d = 1 ∨ d = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1] at ht₀
      obtain ⟨x, hx⟩ := ht₀
      exact disjoint_left.mp (O.disjoint_adj t₀) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · rw [h2] at ht₀
      obtain ⟨x, hx⟩ := ht₀
      exact disjoint_left.mp (hstep2 t₀) (mem_inter.mp hx).1 (mem_inter.mp hx).2
  let O' := shiftBy2 O t₀
  have hmin' : ∀ s Δ, 1 ≤ Δ → Δ < d → Disjoint (B (s + t₀)) (B (s + Δ + t₀)) := by
    intro s Δ hΔ1 hΔd
    simpa only [show s + Δ + t₀ = (s + t₀) + Δ by omega] using hmin (s + t₀) Δ hΔ1 hΔd
  have hne' : (B (0 + t₀) ∩ B (d + t₀)).Nonempty := by
    simpa only [Nat.zero_add, Nat.add_comm d t₀] using ht₀
  have hBd_eq : B (d + t₀) = B (0 + t₀) := O'.minimal_d3_eq_block_of_no_divisor hd3 hnodvd hmin' hne'
  have hdisj_d : ∀ s < d, ∀ t < d, s ≠ t → Disjoint (B (s + t₀)) (B (t + t₀)) := by
    intro s hs t ht hne
    by_cases hlt : s < t
    · simpa only [show s + (t - s) + t₀ = t + t₀ by omega] using hmin' s (t - s) (by omega) (by omega)
    · have h := hmin' t (s - t) (by omega) (by omega)
      rw [show t + (s - t) + t₀ = s + t₀ by omega] at h
      exact h.symm
  exact (O'.minimal_return_eq_even_q_false hd3 hBd_eq hdisj_d).2

/-! ### 2. Universal All-`q`, All-`1 ≤ k < m` Step-2 (`d = 2`) Divisibility Laws (`k ∣ m`) -/

/-- **UNIVERSAL `d = 2` UNIFORM-ZERO DIVISIBILITY LAW:**
For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, if every block shifts by `+k` at step 2 with `r t = 0`,
then **`k ∣ m`**! -/
theorem d2_uniform_zero_dvd (O : IsoOrbit q P m k E V C B I f r)
    (hkm_lt : k < m)
    (hglob : ∀ t, r t = 0 ∧ ∀ u < m - k, f t u = f (t + 2) (k + u)) :
    k ∣ m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  -- Iterated shift by (+2, +k): for all t₀, s, u with s * k + u < m, f t₀ u = f (t₀ + 2 * s) (s * k + u).
  have hiter : ∀ s t₀ u, s * k + u < m → f t₀ u = f (t₀ + 2 * s) (s * k + u) := by
    intro s
    induction s with
    | zero => intro t₀ u _; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    | succ s ih =>
      intro t₀ u hlt
      have hmul : (s + 1) * k = s * k + k := by ring
      have h1 := ih t₀ u (by omega)
      have h2 := (hglob (t₀ + 2 * s)).2 (s * k + u) (by omega)
      simpa only [show t₀ + 2 * s + 2 = t₀ + 2 * (s + 1) by omega,
        show k + (s * k + u) = (s + 1) * k + u by omega] using h1.trans h2
  by_contra hndvd
  have hrem_pos : 0 < m % k := by
    have h := Nat.dvd_iff_mod_eq_zero.not.mp hndvd
    omega
  have hrem_lt : m % k < k := Nat.mod_lt m (by omega)
  let t := m / k
  have hdiv_eq : t * k + m % k = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m k
  have ht_pos : 1 ≤ t := by nlinarith
  have hf0_eq : f 0 0 = f (2 * t) (t * k) := by
    simpa only [Nat.zero_add, Nat.add_zero] using hiter t 0 0 (by omega)
  have hf1_eq : ∀ u < m % k, f 1 u = f (2 * t + 1) (t * k + u) := fun u hu => by
    simpa only [show 1 + 2 * t = 2 * t + 1 by omega] using hiter t 1 u (by omega)
  let x := f 1 (k - 1)
  have harc : E x (f (2 * t) (t * k)) = true := by
    have hbr := O.bridge_in 0
    rw [(hglob 0).1, hf0_eq] at hbr
    simpa only [x, Nat.zero_add] using hbr
  by_cases hx_a : x ∈ B (2 * t)
  · obtain ⟨j, hj, hfj⟩ := (O.chain (2 * t)).index hx_a
    rw [O.B_card (2 * t)] at hj
    have harc' : E (f (2 * t) j) (f (2 * t) (t * k)) = true := by rw [hfj]; exact harc
    have hstep := ((O.chain (2 * t)).edge j (by rw [O.B_card (2 * t)]; exact hj)
      (t * k) (by rw [O.B_card (2 * t)]; omega)).mp harc'
    have hj_eq : j = (t - 1) * k + (k - 1) := by
      have : (t - 1) * k + k = t * k := by
        calc (t - 1) * k + k = (t - 1 + 1) * k := by ring
        _ = t * k := by rw [Nat.sub_add_cancel ht_pos]
      omega
    have hf2_eq : f 2 (k - 1) = f (2 * t) j := by
      have h := hiter (t - 1) 2 (k - 1) (by omega)
      simpa only [show 2 + 2 * (t - 1) = 2 * t by omega, ← hj_eq] using h
    have hmem2 : x ∈ B 2 := by rw [← hfj, ← hf2_eq]; exact O.f_mem 2 (by omega)
    exact disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega)) hmem2
  · by_cases hx_b : x ∈ B (2 * t + 1)
    · obtain ⟨j, hj, hfj⟩ := (O.chain (2 * t + 1)).index hx_b
      rw [O.B_card (2 * t + 1)] at hj
      by_cases hj_ge : t * k ≤ j
      · have h1 := hf1_eq (j - t * k) (by omega)
        rw [show t * k + (j - t * k) = j by omega] at h1
        have := O.f_inj 1 (by omega) (by omega) (h1.trans hfj)
        omega
      · -- Cycle: f 1 0 →* f 1 (k - 1) (= f (2 * t + 1) j) →* f (2 * t + 1) (t * k) (= f 1 0),
        -- length = (k - 1) + (t * k - j) = m + k - 1 - m % k - j = q - m % k - j ≤ q - 1!
        have w1 : Walk E V (f 1 0) (f 1 (k - 1)) (k - 1) := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le (k - 1)) (by omega)
        have w2 : Walk E V (f (2 * t + 1) j) (f (2 * t + 1) (t * k)) (t * k - j) :=
          O.block_walk (2 * t + 1) (a := j) (b := t * k) (by omega) (by omega)
        have hf10 : f 1 0 = f (2 * t + 1) (t * k) := by
          simpa only [Nat.add_zero] using hf1_eq 0 hrem_pos
        have w2' : Walk E V (f 1 (k - 1)) (f 1 0) (t * k - j) := by
          simpa only [hfj, ← hf10] using w2
        exact O.free (f 1 0) _ (by omega) (by omega) (w1.append w2')
    · -- x ∉ B (2 * t) and x ∉ B (2 * t + 1): twin (2 * t) transfers harc to f (2 * t + 1) (t * k) = f 1 0!
      have harc1 : E x (f (2 * t + 1) (t * k)) = true :=
        ((O.twin (2 * t) x (O.f_mem_V 1 (by omega)) hx_a hx_b (t * k) (by omega)).2).symm.trans harc
      have hf10 : f 1 0 = f (2 * t + 1) (t * k) := by
        simpa only [Nat.add_zero] using hf1_eq 0 hrem_pos
      rw [← hf10] at harc1
      have hstep := ((O.chain 1).edge (k - 1) (by rw [O.B_card 1]; omega)
        0 (by rw [O.B_card 1]; omega)).mp harc1
      omega

/-- **UNIVERSAL `d = 2` UNIFORM-MAX DIVISIBILITY LAW (Dual of `d2_uniform_zero_dvd`):**
For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, if every block shifts by `-k` at step 2 with `r t = m - k`,
then **`k ∣ m`**! -/
theorem d2_uniform_max_dvd (O : IsoOrbit q P m k E V C B I f r)
    (hkm_lt : k < m)
    (hglob : ∀ t, r t = m - k ∧ ∀ u < m - k, f t (k + u) = f (t + 2) u) :
    k ∣ m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  have hiter : ∀ s t₀ u, s * k + u < m → f t₀ (s * k + u) = f (t₀ + 2 * s) u := by
    intro s
    induction s with
    | zero => intro t₀ u _; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.zero_add]
    | succ s ih =>
      intro t₀ u hlt
      have hmul : (s + 1) * k = s * k + k := by ring
      have h1 := ih t₀ (k + u) (by omega)
      have h2 := (hglob (t₀ + 2 * s)).2 u (by omega)
      simpa only [show t₀ + 2 * s + 2 = t₀ + 2 * (s + 1) by omega,
        show s * k + (k + u) = (s + 1) * k + u by omega] using h1.trans h2
  by_contra hndvd
  have hrem_pos : 0 < m % k := by
    have h := Nat.dvd_iff_mod_eq_zero.not.mp hndvd
    omega
  have hrem_lt : m % k < k := Nat.mod_lt m (by omega)
  let t := m / k
  have hdiv_eq : t * k + m % k = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m k
  have ht_pos : 1 ≤ t := by nlinarith
  have hfm1_eq : f 0 (m - 1) = f (2 * t) (m % k - 1) := by
    have h := hiter t 0 (m % k - 1) (by omega)
    simpa only [Nat.zero_add, show t * k + (m % k - 1) = m - 1 by omega] using h
  have hf1_eq : ∀ u < m % k, f 1 (t * k + u) = f (2 * t + 1) u := fun u hu => by
    simpa only [show 1 + 2 * t = 2 * t + 1 by omega] using hiter t 1 u (by omega)
  let x := f 1 (m - k)
  have harc : E (f (2 * t) (m % k - 1)) x = true := by
    have hbr := O.bridge_out 0
    rw [(hglob 0).1, hfm1_eq] at hbr
    exact hbr
  by_cases hx_a : x ∈ B (2 * t)
  · obtain ⟨j, hj, hfj⟩ := (O.chain (2 * t)).index hx_a
    rw [O.B_card (2 * t)] at hj
    have harc' : E (f (2 * t) (m % k - 1)) (f (2 * t) j) = true := by rw [hfj]; exact harc
    have hstep := ((O.chain (2 * t)).edge (m % k - 1) (by rw [O.B_card (2 * t)]; omega)
      j (by rw [O.B_card (2 * t)]; exact hj)).mp harc'
    have hf2_eq : f 2 (m - k) = f (2 * t) j := by
      have h := hiter (t - 1) 2 (m % k) (by
        have : (t - 1) * k + k = t * k := by
          calc (t - 1) * k + k = (t - 1 + 1) * k := by ring
          _ = t * k := by rw [Nat.sub_add_cancel ht_pos]
        omega)
      have hidx : (t - 1) * k + m % k = m - k := by
        have : (t - 1) * k + k = t * k := by
          calc (t - 1) * k + k = (t - 1 + 1) * k := by ring
          _ = t * k := by rw [Nat.sub_add_cancel ht_pos]
        omega
      simpa only [show 2 + 2 * (t - 1) = 2 * t by omega, hidx, show j = m % k by omega] using h
    have hmem2 : x ∈ B 2 := by rw [← hfj, ← hf2_eq]; exact O.f_mem 2 (by omega)
    exact disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega)) hmem2
  · by_cases hx_b : x ∈ B (2 * t + 1)
    · obtain ⟨j, hj, hfj⟩ := (O.chain (2 * t + 1)).index hx_b
      rw [O.B_card (2 * t + 1)] at hj
      by_cases hj_lt : j < m % k
      · have h1 := hf1_eq j hj_lt
        have := O.f_inj 1 (by omega) (by omega) (h1.trans hfj)
        omega
      · -- Cycle: f 1 (m - k) (= f (2 * t + 1) j) →* f 1 (m - 1) (= f (2 * t + 1) (m % k - 1))?
        -- Wait: f 1 (m - k) →* f 1 (m - 1) (length k - 1) AND f (2 * t + 1) (m % k - 1) →* f (2 * t + 1) j (length j - (m % k - 1))!
        -- Total length = (k - 1) + (j - (m % k - 1)) = j + k - m % k ≤ m - 1 + k - m % k = q - m % k ≤ q - 1!
        have w1 : Walk E V (f 1 (m - k)) (f 1 (m - 1)) (k - 1) := by
          simpa only [show m - 1 - (m - k) = k - 1 by omega] using
            O.block_walk 1 (a := m - k) (b := m - 1) (by omega) (by omega)
        have w2 : Walk E V (f (2 * t + 1) (m % k - 1)) (f (2 * t + 1) j) (j - (m % k - 1)) :=
          O.block_walk (2 * t + 1) (a := m % k - 1) (b := j) (by omega) hj
        have hf1m : f 1 (m - 1) = f (2 * t + 1) (m % k - 1) := by
          have h := hf1_eq (m % k - 1) (by omega)
          simpa only [show t * k + (m % k - 1) = m - 1 by omega] using h
        have w2' : Walk E V (f 1 (m - 1)) (f 1 (m - k)) (j - (m % k - 1)) := by
          simpa only [hfj, ← hf1m] using w2
        exact O.free (f 1 (m - k)) _ (by omega) (by omega) (w1.append w2')
    · have harc1 : E (f (2 * t + 1) (m % k - 1)) x = true :=
        ((O.twin (2 * t) x (O.f_mem_V 1 (by omega)) hx_a hx_b (m % k - 1) (by omega)).1).symm.trans harc
      have hf1m : f 1 (m - 1) = f (2 * t + 1) (m % k - 1) := by
        have h := hf1_eq (m % k - 1) (by omega)
        simpa only [show t * k + (m % k - 1) = m - 1 by omega] using h
      rw [← hf1m] at harc1
      have hstep := ((O.chain 1).edge (m - 1) (by rw [O.B_card 1]; omega)
        (m - k) (by rw [O.B_card 1]; omega)).mp harc1
      omega

/-- **UNIVERSAL `d = 2` LADDER DIVISIBILITY LAW (Case `+`, CP-SAT 4-step Twin core):**
For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, if `r 0 = 0`, `r 1 = 0`, `r 2 = 0`,
`f 0 0 ∈ B 2`, and `Disjoint (B 1) (B 3)`, then **`k ∣ m`**! -/
theorem d2_r0_zero_disjoint_B1_B3_dvd (O : IsoOrbit q P m k E V C B I f r)
    (hr0 : r 0 = 0) (hr1 : r 1 = 0) (hr2 : r 2 = 0)
    (h0 : f 0 0 ∈ B 2) (hdisj13 : Disjoint (B 1) (B 3)) :
    k ∣ m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  obtain ⟨hr1k_lt, _, _, _, _⟩ := O.step_two_case_plus_pin 0 h0
  change r 1 + k < m at hr1k_lt
  rw [hr1, Nat.zero_add] at hr1k_lt
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), h0⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  have hI2_eq : ∀ j < k, f 0 (m - k + j) = f 3 j := fun j hj => by
    have h := hI2 j hj
    change f 0 (m - k - r 1 + j) = f 3 (r 2 + j) at h
    simpa only [hr1, hr2, Nat.sub_zero, Nat.zero_add] using h
  -- Step-2 component formula: ∀ u < m - k, f 0 u = f 2 (k + u).
  have h02 : ∀ u < m - k, f 0 u = f 2 (k + u) := by
    intro u
    induction u with
    | zero =>
      intro _
      have h := (O.step_two_case_plus_pin 0 h0).2.1
      change f 0 0 = f 2 (r 1 + k) at h
      simpa only [hr1, Nat.zero_add, Nat.add_zero] using h
    | succ u ih =>
      intro hu
      have hprev := ih (by omega)
      -- Show f 2 (k + u + 1) ∈ B 0? Use f 0 (u + 1) ∈ B 2!
      -- Wait: if f 0 (u + 1) ∉ B 2, then since f 0 (u + 1) ∉ B 1 (disjoint_adj 0),
      -- twin 1 transfers f 2 (k + u) → f 0 (u + 1) to f 1 (k + u) → f 0 (u + 1) — wait,
      -- even simpler: f 0 u = f 2 (k + u) and we can prove ∀ u < m - k, f 0 u ∈ B 2 directly?
      -- Wait: check if f 2 (k + (u + 1)) ∉ B 0 ∪ B 1!
      by_cases hmem : f 2 (k + (u + 1)) ∈ B 0
      · obtain ⟨idx, hidx, hfi⟩ := (O.chain 0).index hmem
        rw [O.B_card 0] at hidx
        have harc : E (f 0 u) (f 0 idx) = true := by
          rw [hprev, hfi]
          exact ((O.chain 2).edge (k + u) (by rw [O.B_card 2]; omega)
            (k + (u + 1)) (by rw [O.B_card 2]; omega)).mpr (by omega)
        have hstep := ((O.chain 0).edge u (by rw [O.B_card 0]; omega)
          idx (by rw [O.B_card 0]; exact hidx)).mp harc
        exact (congrArg (f 0) hstep.symm).trans hfi
      · exfalso
        have hnot1 : f 2 (k + (u + 1)) ∉ B 1 :=
          disjoint_right.mp (O.disjoint_adj 1) (O.f_mem 2 (by omega))
        have harc0 : E (f 0 u) (f 2 (k + (u + 1))) = true := by
          rw [hprev]
          exact ((O.chain 2).edge (k + u) (by rw [O.B_card 2]; omega)
            (k + (u + 1)) (by rw [O.B_card 2]; omega)).mpr (by omega)
        have harc1 : E (f 1 u) (f 2 (k + (u + 1))) = true :=
          ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem hnot1 u (by omega)).1).symm.trans harc0
        -- Cycle: f 2 (k + (u + 1)) →* f 2 (m - 1) → f 3 0 (= f 0 (m - k)) →* f 0 (m - 1) → f 1 0 →* f 1 u → f 2 (k + (u + 1))
        -- Length = (m - 1 - (k + u + 1)) + 1 + (k - 1) + 1 + u + 1 = m ≤ q!
        have w1 : Walk E V (f 2 (k + (u + 1))) (f 2 (m - 1)) (m - 1 - (k + (u + 1))) :=
          O.block_walk 2 (a := k + (u + 1)) (b := m - 1) (by omega) (by omega)
        have hbr2 : E (f 2 (m - 1)) (f 0 (m - k)) = true := by
          have h := O.bridge_out 2
          rw [hr2, ← hI2_eq 0 (by omega), Nat.add_zero] at h
          exact h
        have w2 : Walk E V (f 0 (m - k)) (f 0 (m - 1)) (k - 1) := by
          simpa only [show m - 1 - (m - k) = k - 1 by omega] using
            O.block_walk 0 (a := m - k) (b := m - 1) (by omega) (by omega)
        have hbr0 : E (f 0 (m - 1)) (f 1 0) = true := by
          simpa only [hr0] using O.bridge_out 0
        have w3 : Walk E V (f 1 0) (f 1 u) u := by
          simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le u) (by omega)
        have cyc := ((w1.snoc (O.f_mem_V 0 (by omega)) hbr2).append
          (w2.snoc (O.f_mem_V 1 (by omega)) hbr0)).append
          (w3.snoc (O.f_mem_V 2 (by omega)) harc1)
        exact O.free (f 2 (k + (u + 1))) _ (by omega) (by omega) cyc
  -- Now run the 4-step Twin ladder on w := f 3 k!
  let w := f 3 k
  have hw_V : w ∈ V := O.f_mem_V 3 hr1k_lt
  have hw_not2 : w ∉ B 2 := disjoint_right.mp (O.disjoint_adj 2) (O.f_mem 3 hr1k_lt)
  have hw_not1 : w ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 hr1k_lt)
  have hw_not0 : w ∉ B 0 := by
    intro hmem
    obtain ⟨idx, hidx, hfi⟩ := (O.chain 0).index hmem
    rw [O.B_card 0] at hidx
    have hlast0 : f 0 (m - 1) = f 3 (k - 1) := by
      have h := hI2_eq (k - 1) (by omega)
      simpa only [show m - k + (k - 1) = m - 1 by omega] using h
    have harc : E (f 0 (m - 1)) (f 0 idx) = true := by
      rw [hlast0, hfi]
      exact ((O.chain 3).edge (k - 1) (by rw [O.B_card 3]; omega)
        k (by rw [O.B_card 3]; exact hr1k_lt)).mpr (by omega)
    have hstep := ((O.chain 0).edge (m - 1) (by rw [O.B_card 0]; omega)
      idx (by rw [O.B_card 0]; exact hidx)).mp harc
    omega
  -- Base: E (f 1 (k - 1)) w = true via TwinIn(2 -> 3) on f 1 (k - 1) ∉ B 2 ∪ B 3!
  have hbase : E (f 1 (k - 1)) w = true := by
    have hz_not2 : f 1 (k - 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hz_not3 : f 1 (k - 1) ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have hbr : E (f 1 (k - 1)) (f 2 k) = true := by
      have h := O.bridge_in 0
      rw [hr0, Nat.zero_add, show f 0 0 = f 2 k by simpa only [Nat.add_zero] using h02 0 (by omega)] at h
      simpa only [show 0 + k - 1 = k - 1 by omega] using h
    exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 k hr1k_lt).2).symm.trans hbr
  -- Ladder induction: for all s ≥ 1 with s * k ≤ m, E (f 1 (s * k - 1)) w = true!
  have hlad : ∀ s, 1 ≤ s → s * k ≤ m → E (f 1 (s * k - 1)) w = true := by
    intro s
    induction s with
    | zero => intro h _; omega
    | succ s ih =>
      intro _ hle
      by_cases hs0 : s = 0
      · subst hs0; simpa only [Nat.zero_add, Nat.one_mul] using hbase
      · have hmul : (s + 1) * k = s * k + k := by ring
        have hsk_pos : 1 ≤ s * k := Nat.mul_pos (by omega) (by omega)
        have hprev := ih (by omega) (by omega)
        have h0arc : E (f 0 (s * k - 1)) w = true :=
          (O.twin 0 w hw_V hw_not0 hw_not1 (s * k - 1) (by omega)).1.trans hprev
        have h2arc : E (f 2 ((s + 1) * k - 1)) w = true := by
          have heq := h02 (s * k - 1) (by omega)
          rw [show k + (s * k - 1) = (s + 1) * k - 1 by omega] at heq
          rwa [← heq]
        exact (O.twin 1 w hw_V hw_not1 hw_not2 ((s + 1) * k - 1) (by omega)).1.trans h2arc
  -- If ¬ (k ∣ m), write m = t * k + rem (1 ≤ rem < k) and hit Chain 3!
  by_contra hndvd
  have hrem_pos : 0 < m % k := by
    have h := Nat.dvd_iff_mod_eq_zero.not.mp hndvd
    omega
  have hrem_lt : m % k < k := Nat.mod_lt m (by omega)
  let t := m / k
  have hdiv_eq : t * k + m % k = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m k
  have ht_pos : 1 ≤ t := by nlinarith
  have harc1 := hlad t ht_pos (by omega)
  have harc0 : E (f 0 (t * k - 1)) w = true :=
    (O.twin 0 w hw_V hw_not0 hw_not1 (t * k - 1) (by omega)).1.trans harc1
  have hidx_eq : f 0 (t * k - 1) = f 3 (k - 1 - m % k) := by
    have h := hI2_eq (k - 1 - m % k) (by omega)
    simpa only [show m - k + (k - 1 - m % k) = t * k - 1 by omega] using h
  rw [hidx_eq] at harc0
  have hstep := ((O.chain 3).edge (k - 1 - m % k) (by rw [O.B_card 3]; omega)
    k (by rw [O.B_card 3]; exact hr1k_lt)).mp harc0
  omega

/-- **UNIVERSAL `d = 2` LADDER DIVISIBILITY LAW (Case `-`, Dual of `d2_r0_zero_disjoint_B1_B3_dvd`):**
For ALL `q ≥ 2`, ALL `P ≥ 3`, ALL `1 ≤ k < m`, if `r 0 = m - k`, `r 1 = m - k`, `r 2 = m - k`,
`f 0 (m - 1) ∈ B 2`, and `Disjoint (B 1) (B 3)`, then **`k ∣ m`**! -/
theorem d2_r0_max_disjoint_B1_B3_dvd (O : IsoOrbit q P m k E V C B I f r)
    (hr0 : r 0 = m - k) (hr1 : r 1 = m - k) (hr2 : r 2 = m - k)
    (hm1 : f 0 (m - 1) ∈ B 2) (hdisj13 : Disjoint (B 1) (B 3)) :
    k ∣ m := by
  classical
  have hm := O.hm_pos
  have hk := O.hk
  have hsum := O.hsum
  obtain ⟨hr1_pos, _, _, _, _⟩ := O.step_two_case_minus_pin 0 hm1
  change 1 ≤ r 1 at hr1_pos
  rw [hr1] at hr1_pos
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 (m - 1), mem_inter.mpr ⟨O.f_mem 0 (by omega), hm1⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  have hI2_eq : ∀ j < k, f 0 j = f 3 (m - k + j) := fun j hj => by
    have h := hI2 j hj
    change f 0 (m - k - r 1 + j) = f 3 (r 2 + j) at h
    simpa only [hr1, hr2, Nat.sub_self, Nat.zero_add] using h
  -- Step-2 component formula: ∀ u < m - k, f 0 (k + u) = f 2 u.
  have h02 : ∀ u < m - k, f 0 (m - 1 - u) = f 2 (m - k - 1 - u) := by
    intro u
    induction u with
    | zero =>
      intro _
      have h := (O.step_two_case_minus_pin 0 hm1).2.1
      change f 0 (m - 1) = f 2 (r 1 - 1) at h
      simpa only [hr1, Nat.sub_zero] using h
    | succ u ih =>
      intro hu
      have hprev := ih (by omega)
      by_cases hmem : f 2 (m - k - 1 - (u + 1)) ∈ B 0
      · obtain ⟨idx, hidx, hfi⟩ := (O.chain 0).index hmem
        rw [O.B_card 0] at hidx
        have harc : E (f 0 idx) (f 0 (m - 1 - u)) = true := by
          rw [hprev, hfi]
          exact ((O.chain 2).edge (m - k - 1 - (u + 1)) (by rw [O.B_card 2]; omega)
            (m - k - 1 - u) (by rw [O.B_card 2]; omega)).mpr (by omega)
        have hstep := ((O.chain 0).edge idx (by rw [O.B_card 0]; exact hidx)
          (m - 1 - u) (by rw [O.B_card 0]; omega)).mp harc
        exact (congrArg (f 0) (by omega : m - 1 - (u + 1) = idx)).trans hfi
      · exfalso
        have hnot1 : f 2 (m - k - 1 - (u + 1)) ∉ B 1 :=
          disjoint_right.mp (O.disjoint_adj 1) (O.f_mem 2 (by omega))
        have harc0 : E (f 2 (m - k - 1 - (u + 1))) (f 0 (m - 1 - u)) = true := by
          rw [hprev]
          exact ((O.chain 2).edge (m - k - 1 - (u + 1)) (by rw [O.B_card 2]; omega)
            (m - k - 1 - u) (by rw [O.B_card 2]; omega)).mpr (by omega)
        have harc1 : E (f 2 (m - k - 1 - (u + 1))) (f 1 (m - 1 - u)) = true :=
          ((O.twin 0 _ (O.f_mem_V 2 (by omega)) hmem hnot1 (m - 1 - u) (by omega)).2).symm.trans harc0
        -- Cycle: f 1 (m - 1 - u) →* f 1 (m - 1) → f 0 0 →* f 0 (k - 1) (= f 3 (m - 1)) → f 2 0 →* f 2 (m - k - 1 - (u + 1)) → f 1 (m - 1 - u)
        -- Length = u + 1 + (k - 1) + 1 + (m - k - 1 - (u + 1)) + 1 = m ≤ q!
        have w1 : Walk E V (f 1 (m - 1 - u)) (f 1 (m - 1)) u := by
          simpa only [show m - 1 - (m - 1 - u) = u by omega] using
            O.block_walk 1 (a := m - 1 - u) (b := m - 1) (by omega) (by omega)
        have hbr0 : E (f 1 (m - 1)) (f 0 0) = true := by
          have h := O.bridge_in 0
          simpa only [hr0, show m - k + k - 1 = m - 1 by omega] using h
        have w2 : Walk E V (f 0 0) (f 0 (k - 1)) (k - 1) := by
          simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le (k - 1)) (by omega)
        have hbr2 : E (f 0 (k - 1)) (f 2 0) = true := by
          have h := O.bridge_in 2
          rw [hr2, show m - k + k - 1 = m - 1 by omega,
            show f 3 (m - 1) = f 0 (k - 1) by
              have h' := hI2_eq (k - 1) (by omega)
              simpa only [show m - k + (k - 1) = m - 1 by omega] using h'.symm] at h
          exact h
        have w3 : Walk E V (f 2 0) (f 2 (m - k - 1 - (u + 1))) (m - k - 1 - (u + 1)) := by
          simpa only [Nat.sub_zero] using O.block_walk 2 (Nat.zero_le _) (by omega)
        have cyc := ((w1.snoc (O.f_mem_V 0 (by omega)) hbr0).append
          (w2.snoc (O.f_mem_V 2 (by omega)) hbr2)).append
          (w3.snoc (O.f_mem_V 1 (by omega)) harc1)
        exact O.free (f 1 (m - 1 - u)) _ (by omega) (by omega) cyc
  have h02' : ∀ j < m - k, f 0 (k + j) = f 2 j := fun j hj => by
    have h := h02 (m - k - 1 - j) (by omega)
    simpa only [show m - 1 - (m - k - 1 - j) = k + j by omega,
      show m - k - 1 - (m - k - 1 - j) = j by omega] using h
  -- Dual 4-step Twin ladder on w := f 3 (m - k - 1)!
  let w := f 3 (m - k - 1)
  have hw_V : w ∈ V := O.f_mem_V 3 (by omega)
  have hw_not2 : w ∉ B 2 := disjoint_right.mp (O.disjoint_adj 2) (O.f_mem 3 (by omega))
  have hw_not1 : w ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 (by omega))
  have hw_not0 : w ∉ B 0 := by
    intro hmem
    obtain ⟨idx, hidx, hfi⟩ := (O.chain 0).index hmem
    rw [O.B_card 0] at hidx
    have h0eq : f 0 0 = f 3 (m - k) := by simpa only [Nat.add_zero] using hI2_eq 0 (by omega)
    have harc : E (f 0 idx) (f 0 0) = true := by
      rw [h0eq, hfi]
      exact ((O.chain 3).edge (m - k - 1) (by rw [O.B_card 3]; omega)
        (m - k) (by rw [O.B_card 3]; omega)).mpr (by omega)
    have hstep := ((O.chain 0).edge idx (by rw [O.B_card 0]; exact hidx)
      0 (by rw [O.B_card 0]; omega)).mp harc
    omega
  -- Base: E w (f 1 (m - k)) = true via TwinOut(2 -> 3) on f 1 (m - k) ∉ B 2 ∪ B 3!
  have hbase : E w (f 1 (m - k)) = true := by
    have hz_not2 : f 1 (m - k) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hz_not3 : f 1 (m - k) ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have hbr : E (f 2 (m - k - 1)) (f 1 (m - k)) = true := by
      have h := O.bridge_out 0
      rw [hr0, show f 0 (m - 1) = f 2 (m - k - 1) by
        simpa only [Nat.sub_zero] using h02 0 (by omega)] at h
      exact h
    exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 (m - k - 1) (by omega)).1).symm.trans hbr
  -- Ladder stepping down: for all s ≥ 1 with s * k ≤ m, E w (f 1 (m - s * k)) = true!
  have hlad : ∀ s, 1 ≤ s → s * k ≤ m → E w (f 1 (m - s * k)) = true := by
    intro s
    induction s with
    | zero => intro h _; omega
    | succ s ih =>
      intro _ hle
      by_cases hs0 : s = 0
      · subst hs0; simpa only [Nat.zero_add, Nat.one_mul] using hbase
      · have hmul : (s + 1) * k = s * k + k := by ring
        have hsk_pos : 1 ≤ s * k := Nat.mul_pos (by omega) (by omega)
        have hprev := ih (by omega) (by omega)
        have h0arc : E w (f 0 (m - s * k)) = true :=
          (O.twin 0 w hw_V hw_not0 hw_not1 (m - s * k) (by omega)).2.trans hprev
        have h2arc : E w (f 2 (m - (s + 1) * k)) = true := by
          have heq := h02' (m - (s + 1) * k) (by omega)
          rw [show k + (m - (s + 1) * k) = m - s * k by omega] at heq
          rwa [← heq]
        exact (O.twin 1 w hw_V hw_not1 hw_not2 (m - (s + 1) * k) (by omega)).2.trans h2arc
  by_contra hndvd
  have hrem_pos : 0 < m % k := Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hndvd)
  have hrem_lt : m % k < k := Nat.mod_lt m (by omega)
  let t := m / k
  have hdiv_eq : t * k + m % k = m := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod m k
  have hk_lt_m : k < m := by omega
  have ht_pos : 1 ≤ t := by nlinarith
  have harc1 := hlad t ht_pos (by omega)
  have harc0 : E w (f 0 (m % k)) = true := by
    have h := (O.twin 0 w hw_V hw_not0 hw_not1 (m - t * k) (by omega)).2.trans harc1
    simpa only [show m - t * k = m % k by omega] using h
  rw [hI2_eq (m % k) hrem_lt] at harc0
  have hstep := ((O.chain 3).edge (m - k - 1) (by rw [O.B_card 3]; omega)
    (m - k + m % k) (by rw [O.B_card 3]; omega)).mp harc0
  omega

/-! ### 3. 100% Unconditional `q = 6` All-`Iso` Closure -/

/-- Helper for `q = 6, m = 5, k = 2`: when `f 0 0 ∈ B 2`, `r 0 = 1` and `r 0 = 2` are impossible! -/
private theorem q6_k2_case_plus_r0_eq_zero (O : IsoOrbit 6 P 5 2 E V C B I f r)
    (h0 : f 0 0 ∈ B 2) : r 0 = 0 := by
  classical
  have hr2b := O.r_bound 2
  obtain ⟨hr1k_lt, hf0_eq, hr01, h0_u2, h0_w2⟩ := O.step_two_case_plus_pin 0 h0
  change r 1 + 2 < 5 at hr1k_lt
  change f 0 0 = f 2 (r 1 + 2) at hf0_eq
  change r 0 = r 1 at hr01
  change f 0 (5 - 2 - r 1) = f 3 (r 2) at h0_u2
  change f 0 (5 - 1 - r 1) = f 3 (r 2 + 2 - 1) at h0_w2
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  rw [hr1] at hr1k_lt hf0_eq h0_u2 h0_w2
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 0, mem_inter.mpr ⟨O.f_mem 0 (by omega), h0⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  -- General |r 2 - r₀| ≠ 1 helper (from step_two_I_eq_block, same 15 lines as Module #19!).
  have hne_succ : r 2 ≠ r₀ + 1 := by
    intro hr2_eq
    have hf10_not3 : f 1 0 ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 0, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hidx_eq : f 0 (5 - 1 - r 2) = f 3 (r₀ + 1) := by
      have h := hI2 0 (by omega)
      change f 0 (5 - 2 - r 1 + 0) = f 3 (r 2 + 0) at h
      simpa only [hr1, hr2_eq, Nat.add_zero, show 5 - 1 - (r₀ + 1) = 5 - 2 - r₀ by omega] using h
    have hbr1 : E (f 2 (r₀ + 1)) (f 1 0) = true := by
      have h := O.bridge_in 1
      simpa only [hr1, show r₀ + 2 - 1 = r₀ + 1 by omega] using h
    have harc3 : E (f 3 (r₀ + 1)) (f 1 0) = true :=
      ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 (r₀ + 1) (by omega)).1).symm.trans hbr1
    rw [← hidx_eq] at harc3
    have w1 : Walk E V (f 0 0) (f 0 (5 - 1 - r 2)) (5 - 1 - r 2) := by
      simpa only [Nat.sub_zero] using O.block_walk 0 (Nat.zero_le _) (by omega)
    have w2 : Walk E V (f 1 0) (f 1 (r₀ + 1)) (r₀ + 1) := by
      simpa only [Nat.sub_zero] using O.block_walk 1 (Nat.zero_le _) (by omega)
    have hbr0 : E (f 1 (r₀ + 1)) (f 0 0) = true := by
      simpa only [show r 0 + 2 - 1 = r₀ + 1 by omega] using O.bridge_in 0
    have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) harc3).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
    exact O.free (f 0 0) _ (by omega) (by omega) cyc
  have hne_pred : r₀ ≠ r 2 + 1 := by
    intro hr0_eq
    have hf10_not3 : f 1 0 ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 0, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hw2_I : f 3 (r 2 + 1) ∈ I 2 := by
      simpa only [show r 2 + 1 = r 2 + 1 by rfl] using O.I_subinterval 2 1 (by omega)
    have hw2_not1 : f 3 (r 2 + 1) ∉ B 1 := disjoint_left.mp (O.I_disjoint_prev_B 1) hw2_I
    have hw2_not2 : f 3 (r 2 + 1) ∉ B 2 :=
      disjoint_left.mp (O.disjoint_adj 2).symm (O.I_subset_next_B 2 hw2_I)
    have hbr2 : E (f 3 (r 2 + 1)) (f 2 0) = true := by
      simpa only [show r 2 + 2 - 1 = r 2 + 1 by omega] using O.bridge_in 2
    have harc3 : E (f 3 (r 2 + 1)) (f 1 0) = true :=
      (O.twin 1 _ (O.f_mem_V 3 (by omega)) hw2_not1 hw2_not2 0 (by omega)).2.trans hbr2
    have harc2 : E (f 2 (r 2 + 1)) (f 1 0) = true :=
      (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 (r 2 + 1) (by omega)).1.trans harc3
    have hmem_I1 : f 2 (r 2 + 1) ∈ I 1 := by
      have h := O.I_subinterval 1 0 (by omega)
      simpa only [hr1, hr0_eq, Nat.add_zero] using h
    have hnxt_I1 : f 2 (r 2 + 2) ∈ I 1 := by
      have h := O.I_subinterval 1 1 (by omega)
      simpa only [hr1, hr0_eq, show r 2 + 1 + 1 = r 2 + 2 by omega] using h
    have harc_chain : E (f 2 (r 2 + 1)) (f 2 (r 2 + 2)) = true :=
      ((O.chain 2).edge (r 2 + 1) (by rw [O.B_card 2]; omega)
        (r 2 + 2) (by rw [O.B_card 2]; omega)).mpr (by omega)
    have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hmem_I1)).le
      (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), harc2⟩)
      (f 2 (r 2 + 2)) (mem_outN.mpr ⟨O.I_sub_C 1 hnxt_I1, harc_chain⟩)
    have hnot1 : f 2 (r 2 + 2) ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hnxt_I1)
    exact hnot1 (by rw [← hsame]; exact O.f_mem 1 (by omega))
  -- Also r 2 ≠ r₀ + 2 (3-line Twin(2 -> 3) kill on f 1 (r₀ + 1) ∈ I 0!).
  have hne_add2 : r 2 ≠ r₀ + 2 := by
    intro hr2_eq
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩).2.1
      change r 1 = r 2 at heq12
      omega
    have hz_not2 : f 1 (r₀ + 1) ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hz_not3 : f 1 (r₀ + 1) ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have hbr0 : E (f 1 (r₀ + 1)) (f 2 (r₀ + 2)) = true := by
      have h := O.bridge_in 0
      simpa only [show r 0 + 2 - 1 = r₀ + 1 by omega, hf0_eq] using h
    have harc3 : E (f 1 (r₀ + 1)) (f 3 (r₀ + 2)) = true :=
      ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 (r₀ + 2) (by omega)).2).symm.trans hbr0
    rw [← hr2_eq, ← h0_u2] at harc3
    have hz_I0 : f 1 (r₀ + 1) ∈ I 0 := by
      simpa only [show r 0 + 1 = r₀ + 1 by rfl] using O.I_subinterval 0 1 (by omega)
    have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hz_I0)).le
      (f 0 (5 - 2 - r₀)) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
      (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), by
        simpa only [show r 0 + 2 - 1 = r₀ + 1 by omega] using O.bridge_in 0⟩)
    have := O.f_inj 0 (by omega) (by omega) hsame
    omega
  -- Now r₀ ∈ {0, 1, 2}. Kill r₀ = 1 and r₀ = 2!
  have hr0_cases : r₀ = 0 ∨ r₀ = 1 ∨ r₀ = 2 := by omega
  rcases hr0_cases with h0v | h1v | h2v
  · exact h0v
  · -- Subcase r₀ = 1: r 2 ∈ {0, 1, 2, 3}, and r 2 ≠ 0, 2, 3 => r 2 = 1!
    exfalso
    have hr2_eq : r 2 = 1 := by omega
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      have h := O.no_both_step_two_middle_offset hne02 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
      omega
    have hz_not2 : f 1 2 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hz_not3 : f 1 2 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have harc_zx : E (f 1 2) (f 3 3) = true := by
      have hbr0 : E (f 1 2) (f 2 3) = true := by
        have h := O.bridge_in 0
        rw [show r 0 + 2 - 1 = 2 by omega, hf0_eq, h1v] at h
        exact h
      exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 3 (by omega)).2).symm.trans hbr0
    have hx_not0 : f 3 3 ∉ B 0 := by
      intro hx0
      have hz_I0 : f 1 2 ∈ I 0 := by
        have h := O.I_subinterval 0 1 (by omega)
        simpa only [show r 0 + 1 = 2 by omega] using h
      have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hz_I0)).le
        (f 3 3) (mem_outN.mpr ⟨O.B_sub_C 0 hx0, harc_zx⟩)
        (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), by
          simpa only [show r 0 + 2 - 1 = 2 by omega] using O.bridge_in 0⟩)
      have hf23 : f 2 3 = f 0 0 := by
        have h := hf0_eq; rw [h1v] at h; exact h.symm
      exact disjoint_left.mp (O.disjoint_adj 2) (O.f_mem 2 (i := 3) (by omega))
        (by rw [hf23, ← hsame]; exact O.f_mem 3 (by omega))
    have hx_not1 : f 3 3 ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 (by omega))
    have harc_0x : E (f 0 2) (f 3 3) = true :=
      (O.twin 0 _ (O.f_mem_V 3 (by omega)) hx_not0 hx_not1 2 (by omega)).1.trans harc_zx
    have hf02 : f 0 2 = f 3 1 := by
      simpa only [h1v, hr2_eq] using h0_u2
    rw [hf02] at harc_0x
    have := ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 3 (by rw [O.B_card 3]; omega)).mp harc_0x
    omega
  · -- Subcase r₀ = 2: r 2 ∈ {0, 1, 2, 3}, and r 2 ≠ 1, 3 => r 2 = 0 or r 2 = 2!
    exfalso
    have hr2_02 : r 2 = 0 ∨ r 2 = 2 := by omega
    rcases hr2_02 with hr2_0 | hr2_2
    · -- Kill r₀ = 2, r 1 = 2, r 2 = 0 via f 3 2 + Twin(0 -> 1) + Twin(2 -> 3) + (cycle 1).incoming!
      have hdisj13 : Disjoint (B 1) (B 3) := by
        apply disjoint_left.mpr
        intro x hx1 hx3
        have heq12 := (O.step_two_r_eq_and_step_three_pin 1 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩).2.1
        change r 1 = r 2 at heq12
        omega
      have hf14_not2 : f 1 4 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hf14_not3 : f 1 4 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have harc_14_32 : E (f 1 4) (f 3 2) = true := by
        have hbr1 : E (f 1 4) (f 2 2) = true := by simpa only [hr1, h2v] using O.bridge_out 1
        exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf14_not2 hf14_not3 2 (by omega)).2).symm.trans hbr1
      have hf02_eq : f 0 2 = f 3 1 := by simpa only [h2v, hr2_0] using h0_w2
      by_cases hx0 : f 3 2 ∈ B 0
      · obtain ⟨idx, hidx, hfi⟩ := (O.chain 0).index hx0
        rw [O.B_card 0] at hidx
        have harc0 : E (f 0 2) (f 0 idx) = true := by
          rw [hf02_eq, hfi]
          exact ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 2 (by rw [O.B_card 3]; omega)).mpr rfl
        have hidx3 : idx = 3 :=
          ((O.chain 0).edge 2 (by rw [O.B_card 0]; omega) idx (by rw [O.B_card 0]; exact hidx)).mp harc0
        rw [hidx3] at hfi
        have hf32_eq : f 3 2 = f 0 3 := hfi.symm
        rw [hf32_eq] at harc_14_32
        -- 5-cycle: f 0 3 → f 0 4 → f 1 2 → f 1 3 → f 1 4 → f 0 3 (length 5 ≤ 6)!
        have w1 : Walk E V (f 0 3) (f 0 4) 1 := O.block_walk 0 (a := 3) (b := 4) (by omega) (by omega)
        have w2 : Walk E V (f 1 2) (f 1 4) 2 := O.block_walk 1 (a := 2) (b := 4) (by omega) (by omega)
        have hbr0 : E (f 0 4) (f 1 2) = true := by simpa only [show r 0 = 2 from h2v] using O.bridge_out 0
        have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) hbr0).append
          (w2.snoc (O.f_mem_V 0 (by omega)) harc_14_32)
        exact O.free (f 0 3) _ (by omega) (by omega) cyc
      · have hx1 : f 3 2 ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 (by omega))
        have harc_02 : E (f 0 2) (f 3 2) = true := by
          rw [hf02_eq]
          exact ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 2 (by rw [O.B_card 3]; omega)).mpr rfl
        have harc_12 : E (f 1 2) (f 3 2) = true :=
          ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hx0 hx1 2 (by omega)).1).symm.trans harc_02
        have hf12_not2 : f 1 2 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
        have hf12_not3 : f 1 2 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
        have harc_12_22 : E (f 1 2) (f 2 2) = true :=
          (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf12_not2 hf12_not3 2 (by omega)).2.trans harc_12
        have hmem_I1 : f 2 2 ∈ I 1 := by
          have h := O.I_subinterval 1 0 (by omega)
          simpa only [hr1, h2v, Nat.add_zero] using h
        have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hmem_I1)).le
          (f 1 2) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc_12_22⟩)
          (f 1 4) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), by simpa only [hr1, h2v] using O.bridge_out 1⟩)
        have := O.f_inj 1 (by omega) (by omega) hsame
        omega
    · -- Kill r₀ = 2, r 1 = 2, r 2 = 2!
      have hdisj13 : Disjoint (B 1) (B 3) := by
        apply disjoint_left.mpr
        intro x hx1 hx3
        have h := O.no_both_step_two_middle_offset hne02 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
        omega
      -- First: f 0 4 ∉ B 2 (if f 0 4 ∈ B 2 then f 0 4 = f 2 1, twin 2 gives f 3 1 → f 1 2, twin 0 gives f 3 1 → f 0 2 = f 3 3, Chain 3 fails!).
      have hfm1_not2 : f 0 4 ∉ B 2 := by
        intro hm1
        have hfm1_eq : f 0 4 = f 2 1 := by
          have h := (O.step_two_case_minus_pin 0 hm1).2.1
          change f 0 (5 - 1) = f 2 (r 1 - 1) at h
          simpa only [hr1, h2v] using h
        have hz_not2 : f 1 2 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
        have hz_not3 : f 1 2 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
        have harc_xz : E (f 3 1) (f 1 2) = true := by
          have hbr0 : E (f 2 1) (f 1 2) = true := by
            have h := O.bridge_out 0
            rw [show r 0 = 2 from h2v, hfm1_eq] at h
            exact h
          exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 1 (by omega)).1).symm.trans hbr0
        have hx_not0 : f 3 1 ∉ B 0 := by
          intro hx0
          have hz_I0 : f 1 2 ∈ I 0 := by
            have h := O.I_subinterval 0 0 (by omega)
            simpa only [show r 0 = 2 from h2v, Nat.add_zero] using h
          have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hz_I0)).le
            (f 3 1) (mem_inN.mpr ⟨O.B_sub_C 0 hx0, harc_xz⟩)
            (f 0 4) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), by
              simpa only [show r 0 = 2 from h2v] using O.bridge_out 0⟩)
          exact disjoint_left.mp (O.disjoint_adj 2) (O.f_mem 2 (i := 1) (by omega))
            (by rw [← hfm1_eq, ← hsame]; exact O.f_mem 3 (by omega))
        have hx_not1 : f 3 1 ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 (by omega))
        have harc_x0 : E (f 3 1) (f 0 2) = true :=
          (O.twin 0 _ (O.f_mem_V 3 (by omega)) hx_not0 hx_not1 2 (by omega)).2.trans harc_xz
        have hf02 : f 0 2 = f 3 3 := by simpa only [h2v, hr2_2] using h0_w2
        rw [hf02] at harc_x0
        have := ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 3 (by rw [O.B_card 3]; omega)).mp harc_x0
        omega
      -- Also f 0 3 ∉ B 2 (since r 1 = 2: component + only covers i = 0, component - requires f 0 4 ∈ B 2).
      have hf03_not2 : f 0 3 ∉ B 2 := by
        intro hmem
        rcases O.step_two_mem_component 0 (by omega : 3 < 5) hmem with ⟨_, hbad, _⟩ | ⟨hm1, _, _⟩
        · change 3 + r 1 + 2 < 5 at hbad; rw [hr1, h2v] at hbad; omega
        · exact hfm1_not2 hm1
      -- Show f 0 4 ∈ B 3 (else twin 2 gives f 0 4 → f 3 2 = f 0 1, contradicting Chain 0!).
      have hf01 : f 0 1 = f 3 2 := by simpa only [h2v, hr2_2] using h0_u2
      have hf02 : f 0 2 = f 3 3 := by simpa only [h2v, hr2_2] using h0_w2
      have hfm1_B3 : f 0 4 ∈ B 3 := by
        by_contra hnot3
        have hwex_I : f 2 2 ∈ I 1 := by
          have h := O.I_subinterval 1 0 (by omega)
          simpa only [hr1, h2v, Nat.add_zero] using h
        have hwex_not0 : f 2 2 ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hwex_I
        have hwex_not1 : f 2 2 ∉ B 1 :=
          disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hwex_I)
        have hbr1 : E (f 1 4) (f 2 2) = true := by simpa only [hr1, h2v] using O.bridge_out 1
        have harc2 : E (f 0 4) (f 2 2) = true :=
          (O.twin 0 _ (O.f_mem_V 2 (by omega)) hwex_not0 hwex_not1 4 (by omega)).1.trans hbr1
        have harc3 : E (f 0 4) (f 3 2) = true :=
          ((O.twin 2 _ (O.f_mem_V 0 (by omega)) hfm1_not2 hnot3 2 (by omega)).2).symm.trans harc2
        rw [← hf01] at harc3
        have := ((O.chain 0).edge 4 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mp harc3
        omega
      -- Show f 0 3 ∉ B 3 (if f 0 3 ∈ B 3 then f 0 3 = f 3 4, forcing f 0 4 = f 3 5, impossible!).
      have hf03_not3 : f 0 3 ∉ B 3 := by
        intro hmem
        obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hmem
        rw [O.B_card 3] at hj
        have harc : E (f 3 3) (f 3 j) = true := by
          rw [← hf02, hfj]
          exact ((O.chain 0).edge 2 (by rw [O.B_card 0]; omega) 3 (by rw [O.B_card 0]; omega)).mpr rfl
        have hj4 : j = 4 :=
          ((O.chain 3).edge 3 (by rw [O.B_card 3]; omega) j (by rw [O.B_card 3]; exact hj)).mp harc
        obtain ⟨j2, hj2, hfj2⟩ := (O.chain 3).index hfm1_B3
        rw [O.B_card 3] at hj2
        have harc2 : E (f 3 4) (f 3 j2) = true := by
          rw [← hj4, hfj, hfj2]
          exact ((O.chain 0).edge 3 (by rw [O.B_card 0]; omega) 4 (by rw [O.B_card 0]; omega)).mpr rfl
        have := ((O.chain 3).edge 4 (by rw [O.B_card 3]; omega) j2 (by rw [O.B_card 3]; exact hj2)).mp harc2
        omega
      -- Locate f 0 4 = f 3 s: s < 2 gives short cycle, s ∈ {2,3} contradicts f_inj 0, s = 4 gives twin 2 cycle!
      obtain ⟨s, hs, hfs⟩ := (O.chain 3).index hfm1_B3
      rw [O.B_card 3] at hs
      by_cases hs_lo : s < 2
      · have w1 : Walk E V (f 0 1) (f 0 4) 3 := O.block_walk 0 (a := 1) (b := 4) (by omega) (by omega)
        have w2 : Walk E V (f 3 s) (f 3 2) (2 - s) := O.block_walk 3 (a := s) (b := 2) hs_lo.le (by omega)
        have w2' : Walk E V (f 0 4) (f 0 1) (2 - s) := by simpa only [hfs, ← hf01] using w2
        exact O.free (f 0 1) _ (by omega) (by omega) (w1.append w2')
      · by_cases hs_mid : s < 4
        · have h := hI2 (s - 2) (by omega)
          change f 0 (5 - 2 - r 1 + (s - 2)) = f 3 (r 2 + (s - 2)) at h
          rw [hr1, h2v, hr2_2, show 2 + (s - 2) = s by omega] at h
          have := O.f_inj 0 (by omega) (by omega) (h.trans hfs)
          omega
        · have hs4 : s = 4 := by omega
          have harc3 : E (f 0 3) (f 3 4) = true := by
            rw [← hs4, hfs]
            exact ((O.chain 0).edge 3 (by rw [O.B_card 0]; omega) 4 (by rw [O.B_card 0]; omega)).mpr rfl
          have harc2 : E (f 0 3) (f 2 4) = true :=
            (O.twin 2 _ (O.f_mem_V 0 (by omega)) hf03_not2 hf03_not3 4 (by omega)).2.trans harc3
          have hbr2 : E (f 2 4) (f 0 1) = true := by
            have h := O.bridge_out 2
            rw [hr2_2, ← hf01] at h
            exact h
          -- 4-cycle: f 0 1 → f 0 2 → f 0 3 → f 2 4 → f 0 1!
          have w1 : Walk E V (f 0 1) (f 0 3) 2 := O.block_walk 0 (a := 1) (b := 3) (by omega) (by omega)
          have cyc := (w1.snoc (O.f_mem_V 2 (by omega)) harc2).snoc (O.f_mem_V 0 (by omega)) hbr2
          exact O.free (f 0 1) _ (by omega) (by omega) cyc

/-- Dual helper for `q = 6, m = 5, k = 2`: when `f 0 4 ∈ B 2`, `r 0 = 3`! -/
private theorem q6_k2_case_minus_r0_eq_three (O : IsoOrbit 6 P 5 2 E V C B I f r)
    (hm1 : f 0 4 ∈ B 2) : r 0 = 3 := by
  classical
  have hr0b := O.r_bound 0
  have hr2b := O.r_bound 2
  obtain ⟨hr1_pos, hfm1_eq, hr01, h0_u2, h0_w2⟩ := O.step_two_case_minus_pin 0 hm1
  change 1 ≤ r 1 at hr1_pos
  change f 0 4 = f 2 (r 1 - 1) at hfm1_eq
  change r 0 = r 1 at hr01
  change f 0 (5 - 2 - r 1) = f 3 (r 2) at h0_u2
  change f 0 (5 - 1 - r 1) = f 3 (r 2 + 2 - 1) at h0_w2
  let r₀ := r 0
  have hr1 : r 1 = r₀ := hr01.symm
  rw [hr1] at hr1_pos hfm1_eq h0_u2 h0_w2
  have hne02 : (B 0 ∩ B 2).Nonempty := ⟨f 0 4, mem_inter.mpr ⟨O.f_mem 0 (by omega), hm1⟩⟩
  have hI2 := O.step_two_I_eq_block 0 hne02
  -- |r 2 - r₀| ≠ 1 helpers (exact duals!).
  have hne_pred : r₀ ≠ r 2 + 1 := by
    intro hr0_eq
    have hf14_not3 : f 1 4 ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 4, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf14_not2 : f 1 4 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hidx_eq : f 0 (5 - 2 - r 2) = f 3 r₀ := by
      have h := hI2 1 (by omega)
      change f 0 (5 - 2 - r 1 + 1) = f 3 (r 2 + 1) at h
      simpa only [hr1, hr0_eq, show 5 - 2 - (r 2 + 1) + 1 = 5 - 2 - r 2 by omega] using h
    have hbr1 : E (f 1 4) (f 2 r₀) = true := by simpa only [hr1] using O.bridge_out 1
    have harc3 : E (f 1 4) (f 3 r₀) = true :=
      ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf14_not2 hf14_not3 r₀ (by omega)).2).symm.trans hbr1
    rw [← hidx_eq] at harc3
    have w1 : Walk E V (f 0 (5 - 2 - r 2)) (f 0 4) (4 - (5 - 2 - r 2)) :=
      O.block_walk 0 (by omega) (by omega)
    have w2 : Walk E V (f 1 r₀) (f 1 4) (4 - r₀) := O.block_walk 1 (by omega) (by omega)
    have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) (O.bridge_out 0)).append
      (w2.snoc (O.f_mem_V 0 (by omega)) harc3)
    exact O.free (f 0 (5 - 2 - r 2)) _ (by omega) (by omega) cyc
  have hne_succ : r 2 ≠ r₀ + 1 := by
    intro hr2_eq
    have hf14_not3 : f 1 4 ∉ B 3 := by
      intro hmem
      have hne13 : (B 1 ∩ B 3).Nonempty := ⟨f 1 4, mem_inter.mpr ⟨O.f_mem 1 (by omega), hmem⟩⟩
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 hne13).2.1
      change r 1 = r 2 at heq12
      omega
    have hf14_not2 : f 1 4 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hu2_I : f 3 (r 2) ∈ I 2 := by simpa only [Nat.add_zero] using O.I_subinterval 2 0 (by omega)
    have hu2_not1 : f 3 (r 2) ∉ B 1 := disjoint_left.mp (O.I_disjoint_prev_B 1) hu2_I
    have hu2_not2 : f 3 (r 2) ∉ B 2 :=
      disjoint_left.mp (O.disjoint_adj 2).symm (O.I_subset_next_B 2 hu2_I)
    have harc3 : E (f 1 4) (f 3 (r 2)) = true :=
      (O.twin 1 _ (O.f_mem_V 3 (by omega)) hu2_not1 hu2_not2 4 (by omega)).1.trans (O.bridge_out 2)
    have harc2 : E (f 1 4) (f 2 (r 2)) = true :=
      (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf14_not2 hf14_not3 (r 2) (by omega)).2.trans harc3
    have hmem_I1 : f 2 (r 2) ∈ I 1 := by
      have h := O.I_subinterval 1 1 (by omega)
      simpa only [hr1, hr2_eq] using h
    have hprev_I1 : f 2 r₀ ∈ I 1 := by
      have h := O.I_subinterval 1 0 (by omega)
      simpa only [hr1, Nat.add_zero] using h
    have harc_chain : E (f 2 r₀) (f 2 (r 2)) = true :=
      ((O.chain 2).edge r₀ (by rw [O.B_card 2]; omega)
        (r 2) (by rw [O.B_card 2]; omega)).mpr (by omega)
    have hsame := card_le_one.mp ((O.cycle 1).incoming _ (O.I_sub_C 1 hmem_I1)).le
      (f 1 4) (mem_inN.mpr ⟨O.f_mem_C 1 (by omega), harc2⟩)
      (f 2 r₀) (mem_inN.mpr ⟨O.I_sub_C 1 hprev_I1, harc_chain⟩)
    have hnot1 : f 2 r₀ ∉ B 1 :=
      disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hprev_I1)
    exact hnot1 (by rw [← hsame]; exact O.f_mem 1 (by omega))
  -- Also r₀ ≠ r 2 + 2 (dual 3-line Twin(2 -> 3) kill on f 1 r₀ ∈ I 0!).
  have hne_sub2 : r₀ ≠ r 2 + 2 := by
    intro hr0_eq
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      have heq12 := (O.step_two_r_eq_and_step_three_pin 1 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩).2.1
      change r 1 = r 2 at heq12
      omega
    have hz_not2 : f 1 r₀ ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hz_not3 : f 1 r₀ ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have hbr0 : E (f 2 (r₀ - 1)) (f 1 r₀) = true := by
      have h := O.bridge_out 0
      rw [hfm1_eq] at h
      exact h
    have harc3 : E (f 3 (r₀ - 1)) (f 1 r₀) = true :=
      ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 (r₀ - 1) (by omega)).1).symm.trans hbr0
    have hidx : r₀ - 1 = r 2 + 2 - 1 := by omega
    rw [hidx, ← h0_w2] at harc3
    have hz_I0 : f 1 r₀ ∈ I 0 := by simpa only [Nat.add_zero] using O.I_subinterval 0 0 (by omega)
    have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hz_I0)).le
      (f 0 (5 - 1 - r₀)) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
      (f 0 4) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), O.bridge_out 0⟩)
    have := O.f_inj 0 (by omega) (by omega) hsame
    omega
  -- Now r₀ ∈ {1, 2, 3}. Kill r₀ = 2 and r₀ = 1!
  have hr0_cases : r₀ = 3 ∨ r₀ = 2 ∨ r₀ = 1 := by omega
  rcases hr0_cases with h3v | h2v | h1v
  · exact h3v
  · -- Subcase r₀ = 2: r 2 ∈ {0, 1, 2, 3}, and r 2 ≠ 0, 1, 3 => r 2 = 2!
    exfalso
    have hr2_eq : r 2 = 2 := by omega
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      have h := O.no_both_step_two_middle_offset hne02 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
      omega
    have hz_not2 : f 1 2 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
    have hz_not3 : f 1 2 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
    have harc_xz : E (f 3 1) (f 1 2) = true := by
      have hbr0 : E (f 2 1) (f 1 2) = true := by
        have h := O.bridge_out 0
        rw [show r 0 = 2 from h2v, hfm1_eq, h2v] at h
        exact h
      exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 1 (by omega)).1).symm.trans hbr0
    have hx_not0 : f 3 1 ∉ B 0 := by
      intro hx0
      have hz_I0 : f 1 2 ∈ I 0 := by
        have h := O.I_subinterval 0 0 (by omega)
        simpa only [show r 0 = 2 from h2v, Nat.add_zero] using h
      have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hz_I0)).le
        (f 3 1) (mem_inN.mpr ⟨O.B_sub_C 0 hx0, harc_xz⟩)
        (f 0 4) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), by
          simpa only [show r 0 = 2 from h2v] using O.bridge_out 0⟩)
      have hf21 : f 2 1 = f 0 4 := by
        have h := hfm1_eq; rw [h2v] at h; exact h.symm
      exact disjoint_left.mp (O.disjoint_adj 2) (O.f_mem 2 (i := 1) (by omega))
        (by rw [hf21, ← hsame]; exact O.f_mem 3 (by omega))
    have hx_not1 : f 3 1 ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 (by omega))
    have harc_x0 : E (f 3 1) (f 0 2) = true :=
      (O.twin 0 _ (O.f_mem_V 3 (by omega)) hx_not0 hx_not1 2 (by omega)).2.trans harc_xz
    have hf02 : f 0 2 = f 3 3 := by simpa only [h2v, hr2_eq] using h0_w2
    rw [hf02] at harc_x0
    have := ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 3 (by rw [O.B_card 3]; omega)).mp harc_x0
    omega
  · -- Subcase r₀ = 1: r 2 ∈ {0, 1, 2, 3}, and r 2 ≠ 0, 2 => r 2 = 3 or r 2 = 1!
    exfalso
    have hr2_13 : r 2 = 3 ∨ r 2 = 1 := by omega
    rcases hr2_13 with hr2_3 | hr2_1
    · -- Dual kill for r₀ = 1, r 1 = 1, r 2 = 3 via f 3 2!
      have hdisj13 : Disjoint (B 1) (B 3) := by
        apply disjoint_left.mpr
        intro x hx1 hx3
        have heq12 := (O.step_two_r_eq_and_step_three_pin 1 ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩).2.1
        change r 1 = r 2 at heq12
        omega
      have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hf10_not3 : f 1 0 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have harc_32_10 : E (f 3 2) (f 1 0) = true := by
        have hbr1 : E (f 2 2) (f 1 0) = true := by
          simpa only [hr1, h1v] using O.bridge_in 1
        exact ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 2 (by omega)).1).symm.trans hbr1
      have hf02_eq : f 0 2 = f 3 3 := by simpa only [h1v, hr2_3] using h0_u2
      by_cases hx0 : f 3 2 ∈ B 0
      · obtain ⟨idx, hidx, hfi⟩ := (O.chain 0).index hx0
        rw [O.B_card 0] at hidx
        have harc0 : E (f 0 idx) (f 0 2) = true := by
          rw [hf02_eq, hfi]
          exact ((O.chain 3).edge 2 (by rw [O.B_card 3]; omega) 3 (by rw [O.B_card 3]; omega)).mpr rfl
        have hidx1 : idx = 1 := by
          have := ((O.chain 0).edge idx (by rw [O.B_card 0]; exact hidx) 2 (by rw [O.B_card 0]; omega)).mp harc0
          omega
        have hf32_eq : f 3 2 = f 0 1 := by rw [← hidx1]; exact hfi.symm
        rw [hf32_eq] at harc_32_10
        -- 5-cycle: f 0 0 → f 0 1 → f 1 0 → f 1 1 → f 1 2 → f 0 0!
        have w1 : Walk E V (f 0 0) (f 0 1) 1 := O.block_walk 0 (a := 0) (b := 1) (by omega) (by omega)
        have w2 : Walk E V (f 1 0) (f 1 2) 2 := O.block_walk 1 (a := 0) (b := 2) (by omega) (by omega)
        have hbr0 : E (f 1 2) (f 0 0) = true := by
          simpa only [show r 0 + 2 - 1 = 2 by omega] using O.bridge_in 0
        have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) harc_32_10).append
          (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
        exact O.free (f 0 0) _ (by omega) (by omega) cyc
      · have hx1 : f 3 2 ∉ B 1 := disjoint_right.mp hdisj13 (O.f_mem 3 (by omega))
        have harc_02 : E (f 3 2) (f 0 2) = true := by
          rw [hf02_eq]
          exact ((O.chain 3).edge 2 (by rw [O.B_card 3]; omega) 3 (by rw [O.B_card 3]; omega)).mpr rfl
        have harc_12 : E (f 3 2) (f 1 2) = true :=
          ((O.twin 0 _ (O.f_mem_V 3 (by omega)) hx0 hx1 2 (by omega)).2).symm.trans harc_02
        have hf12_not2 : f 1 2 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
        have hf12_not3 : f 1 2 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
        have harc_22_12 : E (f 2 2) (f 1 2) = true :=
          (O.twin 2 _ (O.f_mem_V 1 (by omega)) hf12_not2 hf12_not3 2 (by omega)).1.trans harc_12
        have hmem_I1 : f 2 2 ∈ I 1 := by
          have h := O.I_subinterval 1 1 (by omega)
          simpa only [hr1, h1v] using h
        have hsame := card_le_one.mp ((O.cycle 1).heads _ (O.I_sub_C 1 hmem_I1)).le
          (f 1 2) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), harc_22_12⟩)
          (f 1 0) (mem_outN.mpr ⟨O.f_mem_C 1 (by omega), by simpa only [hr1, h1v] using O.bridge_in 1⟩)
        have := O.f_inj 1 (by omega) (by omega) hsame
        omega
    · -- Kill r₀ = 1, r 1 = 1, r 2 = 1 (exact dual of r₀ = 2, r 1 = 2, r 2 = 2)!
      have hf0_not2 : f 0 0 ∉ B 2 := fun h0 => by
        have := O.q6_k2_case_plus_r0_eq_zero h0
        omega
      have hf01_not2 : f 0 1 ∉ B 2 := by
        intro hmem
        rcases O.step_two_mem_component 0 (by omega : 1 < 5) hmem with ⟨h0, _, _⟩ | ⟨_, hbad, _⟩
        · exact hf0_not2 h0
        · change 5 ≤ 1 + r 1 at hbad; rw [hr1, h1v] at hbad; omega
      have hf02 : f 0 2 = f 3 1 := by simpa only [h1v, hr2_1] using h0_u2
      have hf03 : f 0 3 = f 3 2 := by simpa only [h1v, hr2_1] using h0_w2
      have hf0_B3 : f 0 0 ∈ B 3 := by
        by_contra hnot3
        have hwret_I : f 2 2 ∈ I 1 := by
          have h := O.I_subinterval 1 1 (by omega)
          simpa only [hr1, h1v] using h
        have hwret_not0 : f 2 2 ∉ B 0 := disjoint_left.mp (O.I_disjoint_prev_B 0) hwret_I
        have hwret_not1 : f 2 2 ∉ B 1 :=
          disjoint_left.mp (O.disjoint_adj 1).symm (O.I_subset_next_B 1 hwret_I)
        have hbr1 : E (f 2 2) (f 1 0) = true := by simpa only [hr1, h1v] using O.bridge_in 1
        have harc2 : E (f 2 2) (f 0 0) = true :=
          (O.twin 0 _ (O.f_mem_V 2 (by omega)) hwret_not0 hwret_not1 0 (by omega)).2.trans hbr1
        have harc3 : E (f 3 2) (f 0 0) = true :=
          ((O.twin 2 _ (O.f_mem_V 0 (by omega)) hf0_not2 hnot3 2 (by omega)).1).symm.trans harc2
        rw [← hf03] at harc3
        have := ((O.chain 0).edge 3 (by rw [O.B_card 0]; omega) 0 (by rw [O.B_card 0]; omega)).mp harc3
        omega
      have hf01_not3 : f 0 1 ∉ B 3 := by
        intro hmem
        obtain ⟨j, hj, hfj⟩ := (O.chain 3).index hmem
        rw [O.B_card 3] at hj
        have harc : E (f 3 j) (f 3 1) = true := by
          rw [← hf02, hfj]
          exact ((O.chain 0).edge 1 (by rw [O.B_card 0]; omega) 2 (by rw [O.B_card 0]; omega)).mpr rfl
        have hj0 : j = 0 := by
          have := ((O.chain 3).edge j (by rw [O.B_card 3]; exact hj) 1 (by rw [O.B_card 3]; omega)).mp harc
          omega
        obtain ⟨j2, hj2, hfj2⟩ := (O.chain 3).index hf0_B3
        rw [O.B_card 3] at hj2
        have harc2 : E (f 3 j2) (f 3 0) = true := by
          rw [← hj0, hfj, hfj2]
          exact ((O.chain 0).edge 0 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mpr rfl
        have := ((O.chain 3).edge j2 (by rw [O.B_card 3]; exact hj2) 0 (by rw [O.B_card 3]; omega)).mp harc2
        omega
      obtain ⟨s, hs, hfs⟩ := (O.chain 3).index hf0_B3
      rw [O.B_card 3] at hs
      by_cases hs_hi : 2 < s
      · have w1 : Walk E V (f 0 0) (f 0 3) 3 := O.block_walk 0 (a := 0) (b := 3) (by omega) (by omega)
        have w2 : Walk E V (f 3 2) (f 3 s) (s - 2) := O.block_walk 3 (a := 2) (b := s) (by omega) hs
        have w2' : Walk E V (f 0 3) (f 0 0) (s - 2) := by simpa only [hfs, ← hf03] using w2
        exact O.free (f 0 0) _ (by omega) (by omega) (w1.append w2')
      · by_cases hs_mid : 1 ≤ s
        · have h := hI2 (s - 1) (by omega)
          change f 0 (5 - 2 - r 1 + (s - 1)) = f 3 (r 2 + (s - 1)) at h
          rw [hr1, h1v, hr2_1, show 1 + (s - 1) = s by omega] at h
          have := O.f_inj 0 (by omega) (by omega) (h.trans hfs)
          omega
        · have hs0 : s = 0 := by omega
          rw [hs0] at hfs
          have harc3 : E (f 3 0) (f 0 1) = true := by
            rw [hfs]
            exact ((O.chain 0).edge 0 (by rw [O.B_card 0]; omega) 1 (by rw [O.B_card 0]; omega)).mpr rfl
          have harc2 : E (f 2 0) (f 0 1) = true :=
            (O.twin 2 _ (O.f_mem_V 0 (by omega)) hf01_not2 hf01_not3 0 (by omega)).1.trans harc3
          have hbr2 : E (f 0 3) (f 2 0) = true := by
            have h := O.bridge_in 2
            rw [hr2_1, ← hf03] at h
            exact h
          -- 4-cycle: f 0 1 → f 0 2 → f 0 3 → f 2 0 → f 0 1!
          have w1 : Walk E V (f 0 1) (f 0 3) 2 := O.block_walk 0 (a := 1) (b := 3) (by omega) (by omega)
          have cyc := (w1.snoc (O.f_mem_V 2 (by omega)) hbr2).snoc (O.f_mem_V 0 (by omega)) harc2
          exact O.free (f 0 1) _ (by omega) (by omega) cyc

/-- Helper for `q = 6, m = 5, k = 2`: `f 0 0 ∈ B 2` forces `r 0 = 0 ∧ f 1 0 ∈ B 3`! -/
private theorem q6_k2_case_plus_step (O : IsoOrbit 6 P 5 2 E V C B I f r)
    (h0 : f 0 0 ∈ B 2) : r 0 = 0 ∧ f 1 0 ∈ B 3 := by
  classical
  have hr0 : r 0 = 0 := O.q6_k2_case_plus_r0_eq_zero h0
  obtain ⟨_, hf0_eq, hr01, h0_u2, _⟩ := O.step_two_case_plus_pin 0 h0
  change f 0 0 = f 2 (r 1 + 2) at hf0_eq
  change r 0 = r 1 at hr01
  change f 0 (5 - 2 - r 1) = f 3 (r 2) at h0_u2
  have hr1 : r 1 = 0 := hr01.symm.trans hr0
  have hr2b := O.r_bound 2
  have hne13 : (B 1 ∩ B 3).Nonempty := by
    by_contra hnot
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      exact hnot ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
    have hr2_cases : r 2 = 0 ∨ r 2 = 1 ∨ r 2 = 2 ∨ r 2 = 3 := by omega
    rcases hr2_cases with hr2_0 | hr2_1 | hr2_2 | hr2_3
    · -- r 0 = r 1 = r 2 = 0 + Disjoint B 1 B 3 => 2 ∣ 5, contradiction!
      have hdvd : (2 : ℕ) ∣ 5 := O.d2_r0_zero_disjoint_B1_B3_dvd hr0 hr1 hr2_0 h0 hdisj13
      omega
    · -- r 2 = 1: same cycle as hne_succ!
      have hf10_not2 : f 1 0 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hf10_not3 : f 1 0 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr1 : E (f 2 1) (f 1 0) = true := by simpa only [hr1] using O.bridge_in 1
      have harc3 : E (f 3 1) (f 1 0) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf10_not2 hf10_not3 1 (by omega)).1).symm.trans hbr1
      have hf03 : f 0 3 = f 3 1 := by simpa only [hr1, hr2_1] using h0_u2
      rw [← hf03] at harc3
      have w1 : Walk E V (f 0 0) (f 0 3) 3 := O.block_walk 0 (a := 0) (b := 3) (by omega) (by omega)
      have w2 : Walk E V (f 1 0) (f 1 1) 1 := O.block_walk 1 (a := 0) (b := 1) (by omega) (by omega)
      have hbr0 : E (f 1 1) (f 0 0) = true := by simpa only [hr0] using O.bridge_in 0
      have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) harc3).append (w2.snoc (O.f_mem_V 0 (by omega)) hbr0)
      exact O.free (f 0 0) _ (by omega) (by omega) cyc
    · -- r 2 = 2: Twin(2 -> 3) on f 1 1 ∈ I 0!
      have hz_not2 : f 1 1 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hz_not3 : f 1 1 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr0 : E (f 1 1) (f 2 2) = true := by
        have h := O.bridge_in 0
        rw [hr0, hf0_eq, hr1] at h
        exact h
      have harc3 : E (f 1 1) (f 3 2) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 2 (by omega)).2).symm.trans hbr0
      have hf03 : f 0 3 = f 3 2 := by simpa only [hr1, hr2_2] using h0_u2
      rw [← hf03] at harc3
      have hz_I0 : f 1 1 ∈ I 0 := by simpa only [hr0, Nat.zero_add] using O.I_subinterval 0 1 (by omega)
      have hsame := card_le_one.mp ((O.cycle 0).heads _ (O.I_sub_C 0 hz_I0)).le
        (f 0 3) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
        (f 0 0) (mem_outN.mpr ⟨O.f_mem_C 0 (by omega), by simpa only [hr0] using O.bridge_in 0⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    · -- r 2 = 3: 5-cycle f 3 2 → f 3 3 (= f 0 3) → f 0 4 → f 1 0 → f 1 1 → f 3 2!
      have hz_not2 : f 1 1 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hz_not3 : f 1 1 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr0 : E (f 1 1) (f 2 2) = true := by
        have h := O.bridge_in 0
        rw [hr0, hf0_eq, hr1] at h
        exact h
      have harc3 : E (f 1 1) (f 3 2) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 2 (by omega)).2).symm.trans hbr0
      have hf03 : f 0 3 = f 3 3 := by simpa only [hr1, hr2_3] using h0_u2
      have h32_03 : E (f 3 2) (f 0 3) = true := by
        rw [hf03]
        exact ((O.chain 3).edge 2 (by rw [O.B_card 3]; omega) 3 (by rw [O.B_card 3]; omega)).mpr rfl
      have w0 : Walk E V (f 3 2) (f 0 3) 1 :=
        (Walk.refl (f 3 2)).snoc (O.f_mem_V 0 (by omega)) h32_03
      have w1 : Walk E V (f 0 3) (f 0 4) 1 := O.block_walk 0 (a := 3) (b := 4) (by omega) (by omega)
      have w2 : Walk E V (f 1 0) (f 1 1) 1 := O.block_walk 1 (a := 0) (b := 1) (by omega) (by omega)
      have hbr_out0 : E (f 0 4) (f 1 0) = true := by simpa only [hr0] using O.bridge_out 0
      have cyc : Walk E V (f 3 2) (f 3 2) 5 :=
        ((w0.append w1).snoc (O.f_mem_V 1 (by omega)) hbr_out0).append
          (w2.snoc (O.f_mem_V 3 (by omega)) harc3)
      exact O.free (f 3 2) 5 (by omega) (by omega) cyc
  refine ⟨hr0, ?_⟩
  obtain ⟨x, hx⟩ := hne13
  obtain ⟨hx1, hx3⟩ := mem_inter.mp hx
  obtain ⟨i, hi, hfi⟩ := (O.chain 1).index hx1
  rw [O.B_card 1] at hi
  rcases O.step_two_mem_component 1 hi (hfi.symm ▸ hx3) with ⟨h10, _, _⟩ | ⟨h14, _, _⟩
  · exact h10
  · obtain ⟨hr2_pos, _, hr12, _, _⟩ := O.step_two_case_minus_pin 1 h14
    change 1 ≤ r 2 at hr2_pos
    change r 1 = r 2 at hr12
    omega

/-- Dual helper for `q = 6, m = 5, k = 2`: `f 0 4 ∈ B 2` forces `r 0 = 3 ∧ f 1 4 ∈ B 3`! -/
private theorem q6_k2_case_minus_step (O : IsoOrbit 6 P 5 2 E V C B I f r)
    (hm1 : f 0 4 ∈ B 2) : r 0 = 3 ∧ f 1 4 ∈ B 3 := by
  classical
  have hr0 : r 0 = 3 := O.q6_k2_case_minus_r0_eq_three hm1
  obtain ⟨_, hfm1_eq, hr01, _, h0_w2⟩ := O.step_two_case_minus_pin 0 hm1
  change f 0 4 = f 2 (r 1 - 1) at hfm1_eq
  change r 0 = r 1 at hr01
  change f 0 (5 - 1 - r 1) = f 3 (r 2 + 2 - 1) at h0_w2
  have hr1 : r 1 = 3 := hr01.symm.trans hr0
  have hr2b := O.r_bound 2
  have hne13 : (B 1 ∩ B 3).Nonempty := by
    by_contra hnot
    have hdisj13 : Disjoint (B 1) (B 3) := by
      apply disjoint_left.mpr
      intro x hx1 hx3
      exact hnot ⟨x, mem_inter.mpr ⟨hx1, hx3⟩⟩
    have hr2_cases : r 2 = 3 ∨ r 2 = 2 ∨ r 2 = 1 ∨ r 2 = 0 := by omega
    rcases hr2_cases with hr2_3 | hr2_2 | hr2_1 | hr2_0
    · have hdvd : (2 : ℕ) ∣ 5 := O.d2_r0_max_disjoint_B1_B3_dvd hr0 hr1 hr2_3 hm1 hdisj13
      omega
    · -- r 2 = 2: dual of r 2 = 1!
      have hf14_not2 : f 1 4 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hf14_not3 : f 1 4 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr1 : E (f 1 4) (f 2 3) = true := by simpa only [hr1] using O.bridge_out 1
      have harc3 : E (f 1 4) (f 3 3) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hf14_not2 hf14_not3 3 (by omega)).2).symm.trans hbr1
      have hf01 : f 0 1 = f 3 3 := by simpa only [hr1, hr2_2] using h0_w2
      rw [← hf01] at harc3
      have w1 : Walk E V (f 0 1) (f 0 4) 3 := O.block_walk 0 (a := 1) (b := 4) (by omega) (by omega)
      have w2 : Walk E V (f 1 3) (f 1 4) 1 := O.block_walk 1 (a := 3) (b := 4) (by omega) (by omega)
      have hbr0 : E (f 0 4) (f 1 3) = true := by simpa only [hr0] using O.bridge_out 0
      have cyc := (w1.snoc (O.f_mem_V 1 (by omega)) hbr0).append (w2.snoc (O.f_mem_V 0 (by omega)) harc3)
      exact O.free (f 0 1) _ (by omega) (by omega) cyc
    · -- r 2 = 1: Twin(2 -> 3) on f 1 3 ∈ I 0!
      have hz_not2 : f 1 3 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hz_not3 : f 1 3 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr0 : E (f 2 2) (f 1 3) = true := by
        have h := O.bridge_out 0
        rw [hr0, hfm1_eq, hr1] at h
        exact h
      have harc3 : E (f 3 2) (f 1 3) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 2 (by omega)).1).symm.trans hbr0
      have hf01 : f 0 1 = f 3 2 := by simpa only [hr1, hr2_1] using h0_w2
      rw [← hf01] at harc3
      have hz_I0 : f 1 3 ∈ I 0 := by simpa only [hr0, Nat.add_zero] using O.I_subinterval 0 0 (by omega)
      have hsame := card_le_one.mp ((O.cycle 0).incoming _ (O.I_sub_C 0 hz_I0)).le
        (f 0 1) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), harc3⟩)
        (f 0 4) (mem_inN.mpr ⟨O.f_mem_C 0 (by omega), by simpa only [hr0] using O.bridge_out 0⟩)
      have := O.f_inj 0 (by omega) (by omega) hsame
      omega
    · -- r 2 = 0: 5-cycle f 0 0 → f 0 1 (= f 3 1) → f 3 2 → f 1 3 → f 1 4 → f 0 0!
      have hz_not2 : f 1 3 ∉ B 2 := disjoint_left.mp (O.disjoint_adj 1) (O.f_mem 1 (by omega))
      have hz_not3 : f 1 3 ∉ B 3 := disjoint_left.mp hdisj13 (O.f_mem 1 (by omega))
      have hbr0 : E (f 2 2) (f 1 3) = true := by
        have h := O.bridge_out 0
        rw [hr0, hfm1_eq, hr1] at h
        exact h
      have harc3 : E (f 3 2) (f 1 3) = true :=
        ((O.twin 2 _ (O.f_mem_V 1 (by omega)) hz_not2 hz_not3 2 (by omega)).1).symm.trans hbr0
      have hf01 : f 0 1 = f 3 1 := by simpa only [hr1, hr2_0] using h0_w2
      have h01_32 : E (f 0 1) (f 3 2) = true := by
        rw [hf01]
        exact ((O.chain 3).edge 1 (by rw [O.B_card 3]; omega) 2 (by rw [O.B_card 3]; omega)).mpr rfl
      have w1 : Walk E V (f 0 0) (f 0 1) 1 := O.block_walk 0 (a := 0) (b := 1) (by omega) (by omega)
      have w2 : Walk E V (f 1 3) (f 1 4) 1 := O.block_walk 1 (a := 3) (b := 4) (by omega) (by omega)
      have hbr_in0 : E (f 1 4) (f 0 0) = true := by simpa only [hr0] using O.bridge_in 0
      have cyc : Walk E V (f 0 0) (f 0 0) 5 :=
        ((w1.snoc (O.f_mem_V 3 (by omega)) h01_32).snoc (O.f_mem_V 1 (by omega)) harc3).append
          (w2.snoc (O.f_mem_V 0 (by omega)) hbr_in0)
      exact O.free (f 0 0) 5 (by omega) (by omega) cyc
  refine ⟨hr0, ?_⟩
  obtain ⟨x, hx⟩ := hne13
  obtain ⟨hx1, hx3⟩ := mem_inter.mp hx
  obtain ⟨i, hi, hfi⟩ := (O.chain 1).index hx1
  rw [O.B_card 1] at hi
  rcases O.step_two_mem_component 1 hi (hfi.symm ▸ hx3) with ⟨h10, _, _⟩ | ⟨h14, _, _⟩
  · obtain ⟨hr2k_lt, _, hr12, _, _⟩ := O.step_two_case_plus_pin 1 h10
    change r 2 + 2 < 5 at hr2k_lt
    change r 1 = r 2 at hr12
    omega
  · exact h14

/-- **STEP-2 DISJOINTNESS FOR `q = 6, m = 5, k = 2`:**
Every `IsoOrbit 6 P 5 2` has `∀ t, Disjoint (B t) (B (t + 2))`! -/
theorem q6_k2_step_two_disjoint (O : IsoOrbit 6 P 5 2 E V C B I f r) :
    ∀ t, Disjoint (B t) (B (t + 2)) := by
  classical
  intro t₀
  apply disjoint_left.mpr
  intro x hxt0 hxt2
  let O0 := shiftBy2 O t₀
  have hne0 : (B (0 + t₀) ∩ B (2 + t₀)).Nonempty :=
    ⟨x, mem_inter.mpr ⟨by simpa only [Nat.zero_add] using hxt0,
      by simpa only [Nat.add_comm 2 t₀] using hxt2⟩⟩
  obtain ⟨y, hy⟩ := hne0
  obtain ⟨hy0, hy2⟩ := mem_inter.mp hy
  obtain ⟨i, hi, hfi⟩ := (O0.chain 0).index hy0
  rw [O0.B_card 0] at hi
  rcases O0.step_two_mem_component 0 hi (hfi.symm ▸ hy2) with ⟨h0_mem, _, _⟩ | ⟨hm1_mem, _, _⟩
  · -- Propagate r t = 0 ∧ f t 0 ∈ B (t + 2) for all t via q6_k2_case_plus_step!
    have hprop : ∀ t, r (t + t₀) = 0 ∧ f (t + t₀) 0 ∈ B (t + 2 + t₀) := by
      intro t
      induction t with
      | zero =>
        have hst := O0.q6_k2_case_plus_step h0_mem
        exact ⟨hst.1, by simpa only [Nat.zero_add] using h0_mem⟩
      | succ t ih =>
        let Ot := shiftBy2 O0 t
        have hmem_t : f (0 + t + t₀) 0 ∈ B (2 + t + t₀) := by
          simpa only [Nat.zero_add, show 2 + t + t₀ = t + 2 + t₀ by omega] using ih.2
        have hst := Ot.q6_k2_case_plus_step hmem_t
        have hmem_next : f (1 + t + t₀) 0 ∈ B (3 + t + t₀) := hst.2
        let Ot1 := shiftBy2 O0 (t + 1)
        have hmem_t1 : f (0 + (t + 1) + t₀) 0 ∈ B (2 + (t + 1) + t₀) := by
          simpa only [show 0 + (t + 1) + t₀ = 1 + t + t₀ by omega,
            show 2 + (t + 1) + t₀ = 3 + t + t₀ by omega] using hmem_next
        have hst1 := Ot1.q6_k2_case_plus_step hmem_t1
        exact ⟨by simpa only [Nat.zero_add] using hst1.1,
          by simpa only [show t + 1 + 2 + t₀ = 2 + (t + 1) + t₀ by omega,
            show 0 + (t + 1) + t₀ = t + 1 + t₀ by omega] using hmem_t1⟩
    -- Prove full shift ∀ t, r (t + t₀) = 0 ∧ ∀ u < 3, f (t + t₀) u = f (t + 2 + t₀) (2 + u)!
    have hglob : ∀ t, r (t + t₀) = 0 ∧ ∀ u < 5 - 2, f (t + t₀) u = f (t + 2 + t₀) (2 + u) := by
      intro t
      refine ⟨(hprop t).1, fun u hu => ?_⟩
      let Ot := shiftBy2 O0 t
      have hrt0 : r (0 + t + t₀) = 0 := by simpa only [Nat.zero_add] using (hprop t).1
      have hrt1 : r (1 + t + t₀) = 0 := by
        simpa only [show 1 + t + t₀ = t + 1 + t₀ by omega] using (hprop (t + 1)).1
      have hrt2 : r (2 + t + t₀) = 0 := by
        simpa only [show 2 + t + t₀ = t + 2 + t₀ by omega] using (hprop (t + 2)).1
      have hmem_t : f (0 + t + t₀) 0 ∈ B (2 + t + t₀) := by
        simpa only [Nat.zero_add, show 2 + t + t₀ = t + 2 + t₀ by omega] using (hprop t).2
      have hne_t : (B (0 + t + t₀) ∩ B (2 + t + t₀)).Nonempty :=
        ⟨f (0 + t + t₀) 0, mem_inter.mpr ⟨Ot.f_mem 0 (by omega), hmem_t⟩⟩
      have hI2 := Ot.step_two_I_eq_block 0 hne_t
      have hI2_0 : f (0 + t + t₀) 3 = f (3 + t + t₀) 0 := by
        have h := hI2 0 (by omega)
        change f (0 + t + t₀) (5 - 2 - r (1 + t + t₀) + 0) = f (3 + t + t₀) (r (2 + t + t₀) + 0) at h
        simpa only [hrt1, hrt2, Nat.sub_zero, Nat.add_zero] using h
      -- Prove u = 0, 1, 2 by induction using short-cycle kill (exact same 15 lines as in d2_r0_zero_disjoint)!
      have h02_u : ∀ v < 3, f (0 + t + t₀) v = f (2 + t + t₀) (2 + v) := by
        intro v
        induction v with
        | zero =>
          intro _
          have h := (Ot.step_two_case_plus_pin 0 hmem_t).2.1
          change f (0 + t + t₀) 0 = f (2 + t + t₀) (r (1 + t + t₀) + 2) at h
          simpa only [hrt1, Nat.zero_add, Nat.add_zero] using h
        | succ v ih =>
          intro hv
          have hprev := ih (by omega)
          by_cases hmem : f (2 + t + t₀) (2 + (v + 1)) ∈ B (0 + t + t₀)
          · obtain ⟨idx, hidx, hfi⟩ := (Ot.chain 0).index hmem
            rw [Ot.B_card 0] at hidx
            have harc : E (f (0 + t + t₀) v) (f (0 + t + t₀) idx) = true := by
              rw [hprev, hfi]
              exact ((Ot.chain 2).edge (2 + v) (by rw [Ot.B_card 2]; omega)
                (2 + (v + 1)) (by rw [Ot.B_card 2]; omega)).mpr (by omega)
            have hstep := ((Ot.chain 0).edge v (by rw [Ot.B_card 0]; omega)
              idx (by rw [Ot.B_card 0]; exact hidx)).mp harc
            exact (congrArg (f (0 + t + t₀)) hstep.symm).trans hfi
          · exfalso
            have hnot1 : f (2 + t + t₀) (2 + (v + 1)) ∉ B (1 + t + t₀) :=
              disjoint_right.mp (Ot.disjoint_adj 1) (Ot.f_mem 2 (by omega))
            have harc0 : E (f (0 + t + t₀) v) (f (2 + t + t₀) (2 + (v + 1))) = true := by
              rw [hprev]
              exact ((Ot.chain 2).edge (2 + v) (by rw [Ot.B_card 2]; omega)
                (2 + (v + 1)) (by rw [Ot.B_card 2]; omega)).mpr (by omega)
            have harc1 : E (f (1 + t + t₀) v) (f (2 + t + t₀) (2 + (v + 1))) = true :=
              ((Ot.twin 0 _ (Ot.f_mem_V 2 (by omega)) hmem hnot1 v (by omega)).1).symm.trans harc0
            have w1 : Walk E V (f (2 + t + t₀) (2 + (v + 1))) (f (2 + t + t₀) 4) (4 - (2 + (v + 1))) :=
              Ot.block_walk 2 (a := 2 + (v + 1)) (b := 4) (by omega) (by omega)
            have hbr2 : E (f (2 + t + t₀) 4) (f (0 + t + t₀) 3) = true := by
              have h := Ot.bridge_out 2
              change E (f (2 + t + t₀) 4) (f (3 + t + t₀) (r (2 + t + t₀))) = true at h
              rw [hrt2, ← hI2_0] at h
              exact h
            have w2 : Walk E V (f (0 + t + t₀) 3) (f (0 + t + t₀) 4) 1 :=
              Ot.block_walk 0 (a := 3) (b := 4) (by omega) (by omega)
            have hbr0 : E (f (0 + t + t₀) 4) (f (1 + t + t₀) 0) = true := by
              have h := Ot.bridge_out 0
              change E (f (0 + t + t₀) 4) (f (1 + t + t₀) (r (0 + t + t₀))) = true at h
              rwa [hrt0] at h
            have w3 : Walk E V (f (1 + t + t₀) 0) (f (1 + t + t₀) v) v := by
              simpa only [Nat.sub_zero] using Ot.block_walk 1 (Nat.zero_le v) (by omega)
            have cyc := ((w1.snoc (Ot.f_mem_V 0 (by omega)) hbr2).append
              (w2.snoc (Ot.f_mem_V 1 (by omega)) hbr0)).append
              (w3.snoc (Ot.f_mem_V 2 (by omega)) harc1)
            exact Ot.free (f (2 + t + t₀) (2 + (v + 1))) _ (by omega) (by omega) cyc
      simpa only [Nat.zero_add, show 2 + t + t₀ = t + 2 + t₀ by omega] using h02_u u hu
    have hdvd : (2 : ℕ) ∣ 5 := O0.d2_uniform_zero_dvd (by omega) hglob
    omega
  · -- Exact dual: propagate r t = 3 ∧ f t 4 ∈ B (t + 2) for all t via q6_k2_case_minus_step!
    have hprop : ∀ t, r (t + t₀) = 3 ∧ f (t + t₀) 4 ∈ B (t + 2 + t₀) := by
      intro t
      induction t with
      | zero =>
        have hst := O0.q6_k2_case_minus_step hm1_mem
        exact ⟨hst.1, by simpa only [Nat.zero_add] using hm1_mem⟩
      | succ t ih =>
        let Ot := shiftBy2 O0 t
        have hmem_t : f (0 + t + t₀) 4 ∈ B (2 + t + t₀) := by
          simpa only [Nat.zero_add, show 2 + t + t₀ = t + 2 + t₀ by omega] using ih.2
        have hst := Ot.q6_k2_case_minus_step hmem_t
        have hmem_next : f (1 + t + t₀) 4 ∈ B (3 + t + t₀) := hst.2
        let Ot1 := shiftBy2 O0 (t + 1)
        have hmem_t1 : f (0 + (t + 1) + t₀) 4 ∈ B (2 + (t + 1) + t₀) := by
          simpa only [show 0 + (t + 1) + t₀ = 1 + t + t₀ by omega,
            show 2 + (t + 1) + t₀ = 3 + t + t₀ by omega] using hmem_next
        have hst1 := Ot1.q6_k2_case_minus_step hmem_t1
        exact ⟨by simpa only [Nat.zero_add] using hst1.1,
          by simpa only [show t + 1 + 2 + t₀ = 2 + (t + 1) + t₀ by omega,
            show 0 + (t + 1) + t₀ = t + 1 + t₀ by omega] using hmem_t1⟩
    have hglob : ∀ t, r (t + t₀) = 5 - 2 ∧ ∀ u < 5 - 2, f (t + t₀) (2 + u) = f (t + 2 + t₀) u := by
      intro t
      refine ⟨(hprop t).1, fun u hu => ?_⟩
      let Ot := shiftBy2 O0 t
      have hrt0 : r (0 + t + t₀) = 3 := by simpa only [Nat.zero_add] using (hprop t).1
      have hrt1 : r (1 + t + t₀) = 3 := by
        simpa only [show 1 + t + t₀ = t + 1 + t₀ by omega] using (hprop (t + 1)).1
      have hrt2 : r (2 + t + t₀) = 3 := by
        simpa only [show 2 + t + t₀ = t + 2 + t₀ by omega] using (hprop (t + 2)).1
      have hmem_t : f (0 + t + t₀) 4 ∈ B (2 + t + t₀) := by
        simpa only [Nat.zero_add, show 2 + t + t₀ = t + 2 + t₀ by omega] using (hprop t).2
      have hne_t : (B (0 + t + t₀) ∩ B (2 + t + t₀)).Nonempty :=
        ⟨f (0 + t + t₀) 4, mem_inter.mpr ⟨Ot.f_mem 0 (by omega), hmem_t⟩⟩
      have hI2 := Ot.step_two_I_eq_block 0 hne_t
      have hI2_1 : f (0 + t + t₀) 1 = f (3 + t + t₀) 4 := by
        have h := hI2 1 (by omega)
        change f (0 + t + t₀) (5 - 2 - r (1 + t + t₀) + 1) = f (3 + t + t₀) (r (2 + t + t₀) + 1) at h
        simpa only [hrt1, hrt2] using h
      have h02_v : ∀ v < 3, f (0 + t + t₀) (4 - v) = f (2 + t + t₀) (2 - v) := by
        intro v
        induction v with
        | zero =>
          intro _
          have h := (Ot.step_two_case_minus_pin 0 hmem_t).2.1
          change f (0 + t + t₀) 4 = f (2 + t + t₀) (r (1 + t + t₀) - 1) at h
          simpa only [hrt1, Nat.sub_zero] using h
        | succ v ih =>
          intro hv
          have hprev := ih (by omega)
          by_cases hmem : f (2 + t + t₀) (2 - (v + 1)) ∈ B (0 + t + t₀)
          · obtain ⟨idx, hidx, hfi⟩ := (Ot.chain 0).index hmem
            rw [Ot.B_card 0] at hidx
            have harc : E (f (0 + t + t₀) idx) (f (0 + t + t₀) (4 - v)) = true := by
              rw [hprev, hfi]
              exact ((Ot.chain 2).edge (2 - (v + 1)) (by rw [Ot.B_card 2]; omega)
                (2 - v) (by rw [Ot.B_card 2]; omega)).mpr (by omega)
            have hstep := ((Ot.chain 0).edge idx (by rw [Ot.B_card 0]; exact hidx)
              (4 - v) (by rw [Ot.B_card 0]; omega)).mp harc
            exact (congrArg (f (0 + t + t₀)) (by omega : 4 - (v + 1) = idx)).trans hfi
          · exfalso
            have hnot1 : f (2 + t + t₀) (2 - (v + 1)) ∉ B (1 + t + t₀) :=
              disjoint_right.mp (Ot.disjoint_adj 1) (Ot.f_mem 2 (by omega))
            have harc0 : E (f (2 + t + t₀) (2 - (v + 1))) (f (0 + t + t₀) (4 - v)) = true := by
              rw [hprev]
              exact ((Ot.chain 2).edge (2 - (v + 1)) (by rw [Ot.B_card 2]; omega)
                (2 - v) (by rw [Ot.B_card 2]; omega)).mpr (by omega)
            have harc1 : E (f (2 + t + t₀) (2 - (v + 1))) (f (1 + t + t₀) (4 - v)) = true :=
              ((Ot.twin 0 _ (Ot.f_mem_V 2 (by omega)) hmem hnot1 (4 - v) (by omega)).2).symm.trans harc0
            have w1 : Walk E V (f (1 + t + t₀) (4 - v)) (f (1 + t + t₀) 4) v := by
              simpa only [show 4 - (4 - v) = v by omega] using
                Ot.block_walk 1 (a := 4 - v) (b := 4) (by omega) (by omega)
            have hbr0 : E (f (1 + t + t₀) 4) (f (0 + t + t₀) 0) = true := by
              have h := Ot.bridge_in 0
              change E (f (1 + t + t₀) (r (0 + t + t₀) + 2 - 1)) (f (0 + t + t₀) 0) = true at h
              simpa only [hrt0] using h
            have w2 : Walk E V (f (0 + t + t₀) 0) (f (0 + t + t₀) 1) 1 :=
              Ot.block_walk 0 (a := 0) (b := 1) (by omega) (by omega)
            have hbr2 : E (f (0 + t + t₀) 1) (f (2 + t + t₀) 0) = true := by
              have h := Ot.bridge_in 2
              change E (f (3 + t + t₀) (r (2 + t + t₀) + 2 - 1)) (f (2 + t + t₀) 0) = true at h
              rw [hrt2, show 3 + 2 - 1 = 4 by omega, ← hI2_1] at h
              exact h
            have w3 : Walk E V (f (2 + t + t₀) 0) (f (2 + t + t₀) (2 - (v + 1))) (2 - (v + 1)) := by
              simpa only [Nat.sub_zero] using Ot.block_walk 2 (Nat.zero_le _) (by omega)
            have cyc := ((w1.snoc (Ot.f_mem_V 0 (by omega)) hbr0).append
              (w2.snoc (Ot.f_mem_V 2 (by omega)) hbr2)).append
              (w3.snoc (Ot.f_mem_V 1 (by omega)) harc1)
            exact Ot.free (f (1 + t + t₀) (4 - v)) _ (by omega) (by omega) cyc
      have h := h02_v (2 - u) (by omega)
      simpa only [Nat.zero_add, show 2 + t + t₀ = t + 2 + t₀ by omega,
        show 4 - (2 - u) = 2 + u by omega, show 2 - (2 - u) = u by omega] using h
    have hdvd : (2 : ℕ) ∣ 5 := O0.d2_uniform_max_dvd (by omega) hglob
    omega

/-- **HEADLINE THEOREM 3 (100% Unconditional `q = 6` `IsoOrbit` Closure):**
Every `q = 6` `IsoOrbit` (ALL `P ≥ 3`, ALL `1 ≤ k ≤ m`, ZERO extra assumptions!) satisfies
`WeightedSD.SmallRow 6 E V` whenever `SmallerSmallRow 6 V.card` holds! -/
theorem q6_smallRow (O : IsoOrbit 6 P m k E V C B I f r)
    (small : WeightedSD.SmallerSmallRow 6 V.card) :
    WeightedSD.SmallRow 6 E V := by
  rcases O.q6_smallRow_or_k_eq_two small with hsr | ⟨rfl, rfl⟩
  · exact hsr
  · exfalso
    have hnodvd : ∀ δ, 2 ≤ δ → δ < 5 → ¬ δ ∣ 5 := by
      intro δ h1 h2 ⟨c, hc⟩
      have : δ = 2 ∨ δ = 3 ∨ δ = 4 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    exact O.even_q_false_of_disjoint_step_two_no_divisor hnodvd O.q6_k2_step_two_disjoint ⟨3, rfl⟩

end DivisibilityAndQ6

end LeanCH.BR.Closure.CapstoneIsoOrbitBridge.IsoOrbit

namespace LeanCH.BR.Closure.CapstoneDivisibilityAndQ6IsoClosure

open Finset BRq2 BRq3 BR45 WeightedSD ShenCycleSuccessor
open FlatExchangeChain FlatExchangeTriangle FlatOrbitSaturation CapstoneIsoOrbitBridge

/-- **HEADLINE THEOREM 4 (Direct Capstone Wiring — 100% Unconditional `q = 6` All-`Iso` Closure):**
On EVERY all-`Iso` periodic orbit of `repairGo` at `q = 6` (with `SmallerSmallRow 6 V.card`),
`WeightedSD.SmallRow 6 E V` holds unconditionally (zero disjointness, step-2, period, or `M ≠ V`
assumptions)! -/
theorem capstone_q6_all_iso_smallRow {F : MarkedCyclePeeling.Family} {m : ℕ}
    {E : CH.Digraph} {V : Finset ℕ}
    (free : QFree E V 6) (small : WeightedSD.SmallerSmallRow 6 V.card)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V 6 (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : 6 < 2 * m)
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) :
    WeightedSD.SmallRow 6 E V := by
  obtain ⟨f, r, O⟩ := isoOrbit_of_capstone (by omega : 2 ≤ 6) free go join a hCycle hConst hLarge hStep
  exact O.q6_smallRow small

/-- **HEADLINE THEOREM 5 (Direct Capstone Wiring — Prime-`m` / No-Divisor Even-`q` Kill):**
On ANY even-`q` all-`Iso` Capstone orbit whose step-2 blocks are disjoint and where `m` has no
divisor in `[q + 1 - m, m)` (for example, ANY prime `m` with `q + 1 - m ≥ 2`!), `False`! -/
theorem capstone_even_q_no_divisor_step_two_disjoint_false {F : MarkedCyclePeeling.Family} {q m : ℕ}
    {E : CH.Digraph} {V : Finset ℕ}
    (hq : 2 ≤ q) (heven : Even q) (free : QFree E V q)
    (go : PairedFamilyLoop.State F → PairedFamilyLoop.State F)
    (join : ∀ s, PairedFamilyLoop.previous (go s) = PairedFamilyLoop.current s)
    (a : Function.periodicPts go)
    (hCycle : ∀ t, Cycle E V q (PairedFamilyLoop.previous (go^[t] a.val)))
    (hConst : ∀ t, (RawRepairAlternative.gone (go^[t] a.val)).card = m)
    (hLarge : q < 2 * m)
    (hnodvd : ∀ δ, q + 1 - m ≤ δ → δ < m → ¬ δ ∣ m)
    (hstep2 : ∀ t, Disjoint (RawRepairAlternative.gone (go^[t] a.val))
      (RawRepairAlternative.gone (go^[t + 2] a.val)))
    (hStep : ∀ t,
      let A := PairedFamilyLoop.previous (go^[t] a.val)
      let B := PairedFamilyLoop.current (go^[t] a.val)
      let C := PairedFamilyLoop.current (go^[t + 1] a.val)
      Disjoint (A ∩ B) (B ∩ C) ∧
      (A ∩ B).Nonempty ∧
      (∃ fn, Chain E (A \ B) fn) ∧
      (∃ gn, Chain E (A ∩ B) gn) ∧
      Nonempty (Copy E V (B \ C) (A \ B))) :
    False := by
  obtain ⟨f, r, O⟩ := isoOrbit_of_capstone hq free go join a hCycle hConst hLarge hStep
  exact O.even_q_false_of_disjoint_step_two_no_divisor hnodvd hstep2 heven

#print axioms IsoOrbit.minimal_d3_no_two_component_overlap
#print axioms IsoOrbit.minimal_d3_case_plus_dvd
#print axioms IsoOrbit.minimal_d3_case_minus_dvd
#print axioms IsoOrbit.minimal_d3_shift_divides_m
#print axioms IsoOrbit.minimal_d3_eq_block_of_no_divisor
#print axioms IsoOrbit.even_q_false_of_disjoint_step_two_no_divisor
#print axioms IsoOrbit.d2_uniform_zero_dvd
#print axioms IsoOrbit.d2_uniform_max_dvd
#print axioms IsoOrbit.d2_r0_zero_disjoint_B1_B3_dvd
#print axioms IsoOrbit.d2_r0_max_disjoint_B1_B3_dvd
#print axioms IsoOrbit.q6_k2_step_two_disjoint
#print axioms IsoOrbit.q6_smallRow
#print axioms capstone_q6_all_iso_smallRow
#print axioms capstone_even_q_no_divisor_step_two_disjoint_false

end LeanCH.BR.Closure.CapstoneDivisibilityAndQ6IsoClosure

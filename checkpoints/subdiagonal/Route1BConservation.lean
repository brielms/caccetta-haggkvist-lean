import checkpoints.subdiagonal.UniformSubdiagDelta
import checkpoints.subdiagonal.BallWalkCH45

/-!
# Route 1B Arbitrary-Digraph Conservation Engine (`checkpoints/subdiagonal/Route1BConservation.lean`)

Provides the completely general (arbitrary non-layered digraph, general `Δ ≥ 1`, zero `dpIter`
loops, zero `q`-by-`q` tables!) Route 1B conservation machinery closing BOTH `Mini-Gap B-In`
and `Mini-Gap B-Out`, plus the sharpened exact triangular `(b - j' + 1)` double-Lagrange
`(k₀, m₀)` boundary-fan conservation bound:

1. **Section 1 — General-`Δ` Minimal-Fan Set, Zero-Loop Linear-`s2` Floor, & Fixed `h = d` Peeling:**
   - `fanNDelta`: all vertices in any minimal `Δ`-collar fan `IsMinFanDelta D V q Δ N' T`.
   - `dpIter_linear_step_general`: exact zero-loop linear lower bound on `dpIter` with arbitrary
     step `1 ≤ step ≤ d` under budget `M_curr + (s - 1) * d + (d - 1) * d ≤ q * d`.
   - `peel_h_eq_d_budget`: fixes the `hclosedU` gap in 1 line by peeling `S_peel ⊆ T ⊆ B_{j - 1}`
     of exact size `h = d`, giving `r - (r - d) = d` out-neighbors in `U ∪ S_peel` for EVERY
     `v ∈ U` (ZERO deficiency on `U`!) and unified total completion bill `≤ d ^ 2 + Δ * (Δ + 1) / 2`.
2. **Section 2 — Theorem 1 (`SuperRelV` Diagonal Monotonicity & Exact Triangular Telescoping):**
   - `super_relV_h_eq_d_sum`: symmetric `(b, b)` `RelV` double-count with our 1-cutoff
     `(m₀, m₁)` linear-`s2` floor and 1-line `δ_j ∈ {0, 1}` elimination.
   - `super_relV_h_eq_d_contra_q3`: pure-`ℤ` all-positive polynomial proof for ALL even `q ≥ 300`
     (`d = dSym q = ⌊√(5 * q / 4)⌋ + 3`, `m₀ = d / 2 - 1`, `m₁ = d - 5`, ZERO `dpIter` loops!).
   - `diag_mono_super_relV_h_eq_d`: exact step inequality `min (c j s) (r - d) ≤ c (j - 1) (s + 1)`
     on clean layer systems (ZERO `- 1` error, ZERO non-drop fan exception!).
   - `diag_mono_noncompounding`: exact non-compounding bound `c k b ≤ M_cap * ∑_{j'=1}^k d_{j'}`
     (ZERO `+ 1` error!) AND the **exact triangular weighted sum**
     `∑_{k=1}^b c k b ≤ M_cap * ∑_{j'=1}^b (b - j' + 1) * d_{j'}` (recovering the factor of `2`
     over the naive `b * ∑ d_{j'}` bound!).
3. **Section 3 — Theorem 2 (`Mini-Gap B-In`: 12-Line `q`-Freeness Double-Counting & Markov Bound):**
   - `err_k_max_at_zero`: exact monotonicity of the cut-deficit functional in `δ_j ∈ {0, 1}`.
   - `ball_double_count_short_long`: joint `|S_long| + ∑ E_u ≤ (b / 2) * r ^ 2 + (b ^ 2 / 2) * r`,
     cut-antisymmetry `|S_short ∩ (B_k × A_k)| ≤ (k / 2) * r ^ 2 + (k * b - k ^ 2 / 2) * r`, and
     exact total forward delay `∑ ℓ(u, x) ≤ b ^ 2 * r ^ 2 + (7 / 6) * b ^ 3 * r` (ZERO double-counting!).
   - `ball_same_layer_and_backward_markov`: universal `O(1 / √b)` Markov backward-pair bound for ANY subset
     `S ⊆ V` (directly powering linear-cone `S_tri` / `S_half`!).
   - `geom_potential_step_in_bound`: sharp `O(1 / b)` Piece B2 inequality when
     `S_back = ∅` outside `X_exc`.
4. **Section 4 — Lemma 3.1 & Theorem 3 (`Mini-Gap B-Out`: Double-Lagrange `(k₀, m₀)` Conservation):**
   - `geom_series_exact_id`: `(1 / b) * ∑_{s=1}^{t-1} w_s - w_t = -1`.
   - `geom_series_lagrange_upper`: exact 2-line rational telescoping identity
     `(1 / (b * w_{k₀})) * ∑_{s=k₀+1}^b (w_s - w_{k₀}) * (s / b) = (b - k₀) * (b - k₀ + 1) / (2 * b ^ 2)`.
   - `triangular_lagrange_upper`: 1-line `Finset.sum_le_sum` triangular upper bound at cutoff `m₀`.
   - `excess_aug_fan_conservation`: complete arbitrary-digraph double-Lagrange `(k₀, m₀)`
     boundary-fan conservation theorem absorbing `E₁_small` and `E₂` with explicit `C_E1, C_E2`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. General-`Δ` Minimal Fans, Zero-Loop Linear-`s2` Floor, & Fixed `h = d` Peeling -/

/-- All vertices belonging to some minimal `Δ`-collar fan inside `(D, V)`. -/
noncomputable def fanNDelta (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) : Finset ℕ := by
  classical exact V.filter (fun w => ∃ N' T, IsMinFanDelta D V q Δ N' T ∧ w ∈ N')

theorem mem_fanNDelta {D : CH.Digraph} {V N' T : Finset ℕ} {q Δ w : ℕ}
    (hfan : IsMinFanDelta D V q Δ N' T) (hw : w ∈ N') : w ∈ fanNDelta D V q Δ := by
  classical exact mem_filter.mpr ⟨hfan.1 hw, N', T, hfan, hw⟩

theorem fanNDelta_subset (D : CH.Digraph) (V : Finset ℕ) (q Δ : ℕ) :
    fanNDelta D V q Δ ⊆ V := by
  classical exact filter_subset _ V

/-- Closed-form symbolic degree threshold `dSym q := ⌊√(5 * q / 4)⌋ + 3` for Theorem 1. -/
def dSym (q : ℕ) : ℕ :=
  Nat.sqrt (5 * q / 4) + 3

/-- Generalized zero-loop linear lower bound on `dpIter` with arbitrary step `1 ≤ step ≤ d`:
if `step ≤ M_curr - M_prev ≤ d` and `s = 0 ∨ M_curr + (s - 1) * d + (d - 1) * d ≤ q * d`,
then every iteration adds at least `step`! -/
theorem dpIter_linear_step_general {q d step : ℕ}
    (hstep1 : 1 ≤ step) (hstepd : step ≤ d) :
    ∀ s M_prev M_curr,
      M_prev + step ≤ M_curr → M_curr ≤ M_prev + d →
      (s = 0 ∨ M_curr + (s - 1) * d + (d - 1) * d ≤ q * d) →
      M_curr + s * step ≤ dpIter q d s M_prev M_curr false
  | 0, _, _, _, _, _ => by simp [dpIter]
  | s + 1, M_prev, M_curr, hlo, hhi, hcap => by
    unfold dpIter
    have hMpos : M_curr ≠ 0 := by omega
    have hcap' : M_curr + s * d + (d - 1) * d ≤ q * d := by
      rcases hcap with h0 | h1
      · omega
      · simpa only [Nat.add_sub_cancel] using h1
    have hMle : M_curr ≤ q * d := by omega
    rw [ite_eq_right (by omega : ¬ (0 < q ∧ q * d < M_curr))]
    set dM := M_curr - M_prev
    have hdM_lo : step ≤ dM := by dsimp only [dM]; omega
    have hdM_hi : dM ≤ d := by dsimp only [dM]; omega
    have hdiv_ge : d - 1 ≤ (q * d - M_curr) / dM := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < dM)]
      have hmul : (d - 1) * dM ≤ (d - 1) * d := Nat.mul_le_mul_left (d - 1) hdM_hi
      omega
    have hs2_ge : step ≤ (if M_curr ≤ q * d ∧ 0 < dM then
        min d (min dM (1 + (q * d - M_curr) / dM)) else 0) := by
      rw [ite_eq_left ⟨hMle, by omega⟩]
      omega
    have hstep_ge : step ≤ dpStep q d M_prev M_curr false := by
      unfold dpStep
      rw [ite_eq_right hMpos]
      exact hs2_ge.trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hstep_le : dpStep q d M_prev M_curr false ≤ d := dpStep_le_d q d M_prev M_curr false
    set st := dpStep q d M_prev M_curr false
    have hcap_next : s = 0 ∨ M_curr + st + (s - 1) * d + (d - 1) * d ≤ q * d := by
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · exact Or.inl rfl
      · right
        have hmul : d + (s - 1) * d = s * d := by
          cases s with
          | zero => omega
          | succ s' => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
        dsimp only [st]
        omega
    have ih := dpIter_linear_step_general hstep1 hstepd s M_curr (M_curr + st)
      (by omega) (by omega) hcap_next
    have hmul_step : step + s * step = (s + 1) * step := by rw [Nat.add_mul, one_mul]; omega
    omega

/-- Triangular cross-arc budget `((m - q) * (m - q + 1)) / 2` for sink-SCC greedy peeling. -/
private def triBudgetRB (q m : ℕ) : ℕ :=
  (m - q) * (m - q + 1) / 2

private theorem triBudgetRB_mono {q m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    triBudgetRB q m₁ ≤ triBudgetRB q m₂ :=
  Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))

private theorem triBudgetRB_step {q m : ℕ} (hqm : q < m) :
    triBudgetRB q (m - 1) + (m - q) = triBudgetRB q m := by
  unfold triBudgetRB
  set j := m - q
  have hj1 : 1 ≤ j := by dsimp only [j]; omega
  have hm1 : m - 1 - q = j - 1 := by dsimp only [j]; omega
  have hm2 : j - 1 + 1 = j := by omega
  rw [hm1, hm2]
  have hid : (j - 1) * j + 2 * j = j * (j + 1) := by
    cases j with
    | zero => omega
    | succ j' => simp only [Nat.add_sub_cancel]; ring
  rw [← hid, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- **Fixed `h = d` Peeling Budget (Eliminates `hclosedU` Leakage in 1 Line!):**
Let `B_prev ⊆ V` (`|B_prev| ≤ q + Δ`) be a shell facing `U` (`∀ v ∈ U, outN D V v ⊆ U ∪ B_prev`)
and let `T ⊆ B_prev` (`d ≤ |T|`) face `T_target ⊆ V` (`Disjoint T T_target`,
`∀ z ∈ T, outN D V z ⊆ U ∪ T ∪ T_target`, `|T_target| + loss < q + Δ`).
Assuming `loss ≥ 1 ∨ |T| ≤ q ∨ (B_prev ∩ fanNDelta D V q Δ).card ≤ q`, there exists a peeled
subset `S_peel ⊆ T` of exact size `d` such that:
1. Every `v ∈ U` has `d ≤ (outN D (U ∪ S_peel) v).card` (**ZERO deficiency on `U`**!),
2. Every `v ∈ U ∪ S_peel` has `1 ≤ (outN D (U ∪ S_peel) v).card`, and
3. `(U ∪ S_peel).card + ∑ v ∈ U ∪ S_peel, (d - (outN D (U ∪ S_peel) v).card) ≤ U.card + d * d + Δ * (Δ + 1) / 2`! -/
theorem peel_h_eq_d_budget
    {D : CH.Digraph} {V U B_prev T T_target : Finset ℕ} {q Δ d loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hΔ1 : 1 ≤ Δ) (hΔq : Δ ≤ q)
    (hBsubV : B_prev ⊆ V) (hTB : T ⊆ B_prev) (hTtv : T_target ⊆ V)
    (hUB : Disjoint U B_prev) (hTTt : Disjoint T T_target)
    (hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ B_prev)
    (hclosedT : ∀ z ∈ T, outN D V z ⊆ U ∪ T ∪ T_target)
    (hdegU : ∀ v ∈ U, q + Δ ≤ (outN D V v).card)
    (hdegT : ∀ z ∈ T, q + Δ ≤ (outN D V z).card)
    (hBcard : B_prev.card ≤ q + Δ) (hd1 : 1 ≤ d) (hdT : d ≤ T.card)
    (hshort : T_target.card + loss < q + Δ)
    (hnoFan : loss = 0 → q < T.card → (B_prev ∩ fanNDelta D V q Δ).card ≤ q) :
    ∃ S_peel ⊆ T, S_peel.card = d ∧
      (∀ v ∈ U, d ≤ (outN D (U ∪ S_peel) v).card) ∧
      (∀ v ∈ U ∪ S_peel, 1 ≤ (outN D (U ∪ S_peel) v).card) ∧
      (U ∪ S_peel).card + ∑ v ∈ U ∪ S_peel, (d - (outN D (U ∪ S_peel) v).card) ≤
        U.card + d * d + Δ * (Δ + 1) / 2 := by
  classical
  have hTV : T ⊆ V := hTB.trans hBsubV
  have hTcard_le : T.card ≤ q + Δ := (card_le_card hTB).trans hBcard
  have hTq2 : T.card ≤ q * q := by nlinarith
  have hcore_of : ∀ S_peel ⊆ T, S_peel.card = d → ∀ v ∈ U, d ≤ (outN D (U ∪ S_peel) v).card := by
    intro S_peel hST hScard v hvU
    have hSB : S_peel ⊆ B_prev := hST.trans hTB
    have hsub : outN D V v \ (B_prev \ S_peel) ⊆ outN D (U ∪ S_peel) v := by
      intro x hx
      obtain ⟨hxout, hxnot⟩ := mem_sdiff.mp hx
      refine mem_outN.mpr ⟨?_, (mem_outN.mp hxout).2⟩
      rcases mem_union.mp (hclosedU v hvU hxout) with hxU | hxB
      · exact mem_union_left _ hxU
      · by_cases hxS : x ∈ S_peel
        · exact mem_union_right _ hxS
        · exact (hxnot (mem_sdiff.mpr ⟨hxB, hxS⟩)).elim
    have hcap := card_le_card hsub
    have hpart := card_le_card_sdiff_add_card (s := outN D V v) (t := B_prev \ S_peel)
    have hsz := card_sdiff_add_card_eq_card hSB
    have hdv := hdegU v hvU
    omega
  have hkeep_of : ∀ S_peel ⊆ T, ∀ z ∈ S_peel,
      loss + 1 ≤ (outN D (U ∪ S_peel) z).card + (outN D (T \ S_peel) z).card := by
    intro S_peel hST z hz
    have hsplit : outN D V z ⊆ (outN D (U ∪ S_peel) z ∪ outN D (T \ S_peel) z) ∪ T_target := by
      intro x hx
      rcases mem_union.mp (hclosedT z (hST hz) hx) with hun | hxTt
      · refine mem_union_left _ ?_
        rcases mem_union.mp hun with hxU | hxT
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hxU, (mem_outN.mp hx).2⟩)
        · by_cases hxS : x ∈ S_peel
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hxS, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hxT, hxS⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ hxTt
    have hc1 := (hdegT z (hST hz)).trans ((card_le_card hsplit).trans (card_union_le _ _))
    have hc2 := card_union_le (outN D (U ∪ S_peel) z) (outN D (T \ S_peel) z)
    omega
  by_cases hsafe : (T.card - 1) / q ≤ loss
  · obtain ⟨S_peel, hST, hScard, hSpt, hSsum⟩ :=
      peelSharp_segment hq2 d T (free.mono_set hTV) hTq2 hdT
    have hcore := hcore_of S_peel hST hScard
    have hUS : Disjoint U S_peel := hUB.mono_right (hST.trans hTB)
    have hpeel_le : peelSharp q T.card d ≤ Δ * (Δ + 1) / 2 := by
      have h1 := peelSharp_le_peelCap q T.card d
      have h2 : peelCap q T.card ≤ peelCap q (q + Δ) := peelCap_mono hTcard_le
      have h3 : peelCap q (q + Δ) = Δ := by
        rw [peelCap_le_of_le_two_q (by omega : q + Δ ≤ 2 * q)]; omega
      have h4 : Δ ≤ Δ * (Δ + 1) / 2 := by
        have : 2 * Δ ≤ Δ * (Δ + 1) := by nlinarith
        omega
      omega
    refine ⟨S_peel, hST, hScard, hcore, ?_, ?_⟩
    · intro v hv
      rcases mem_union.mp hv with hvU | hvS
      · exact hd1.trans (hcore v hvU)
      · have hk := hkeep_of S_peel hST v hvS
        have hp := (hSpt v hvS).trans hsafe
        omega
    · rw [card_union_of_disjoint hUS, hScard, sum_union hUS]
      have hzeroU : ∑ v ∈ U, (d - (outN D (U ∪ S_peel) v).card) = 0 :=
        sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (hcore v hv)
      have hsumS : ∑ z ∈ S_peel, (d - (outN D (U ∪ S_peel) z).card) ≤
          d * (d - 1) + peelSharp q T.card d := by
        calc ∑ z ∈ S_peel, (d - (outN D (U ∪ S_peel) z).card)
            ≤ ∑ z ∈ S_peel, ((d - 1) + (outN D (T \ S_peel) z).card) :=
              sum_le_sum fun z hz => by have := hkeep_of S_peel hST z hz; omega
          _ = (∑ _z ∈ S_peel, (d - 1)) + ∑ z ∈ S_peel, (outN D (T \ S_peel) z).card := sum_add_distrib
          _ = d * (d - 1) + ∑ z ∈ S_peel, (outN D (T \ S_peel) z).card := by
                rw [sum_const, smul_eq_mul, hScard]
          _ ≤ d * (d - 1) + peelSharp q T.card d := Nat.add_le_add_left hSsum _
      have hdd : d + d * (d - 1) = d * d := by
        cases d with
        | zero => omega
        | succ d' => simp only [Nat.add_sub_cancel]; ring
      rw [hzeroU, zero_add]; omega
  · have hloss0 : loss = 0 := by
      by_contra hne
      have hdiv : (T.card - 1) / q ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < q)]; omega
      omega
    subst hloss0
    have hqT : q < T.card := by
      by_contra hle
      have hdiv0 : (T.card - 1) / q = 0 := Nat.div_eq_of_lt (by omega)
      omega
    have hnoMinFan : ¬ HasMinFanDelta D V q Δ T T_target := by
      rintro ⟨N', hN'T, hN'fan⟩
      have hsub_inter : N' ⊆ B_prev ∩ fanNDelta D V q Δ := fun w hw =>
        mem_inter.mpr ⟨hTB (hN'T hw), mem_fanNDelta hN'fan hw⟩
      have hc := (hN'fan.2.2.2.1).trans (card_le_card hsub_inter)
      have := hnoFan rfl hqT; omega
    have hTtle : T_target.card ≤ q + Δ - 1 := by omega
    have hgreedy : ∀ i ≤ T.card,
        ∃ S ⊆ T, S.card = i ∧
          (∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card) ∧
          (∑ z ∈ S, (outN D (T \ S) z).card) ≤ triBudgetRB q T.card - triBudgetRB q (T.card - i) := by
      intro i
      induction i with
      | zero =>
        intro _
        refine ⟨∅, empty_subset T, card_empty, fun _ h => absurd h (notMem_empty _), ?_⟩
        simp
      | succ i ih =>
        intro hiT
        obtain ⟨S, hST, hScard, hSpos, hScross⟩ := ih (by omega)
        let M := T \ S
        have hMsub : M ⊆ T := sdiff_subset
        have hMV : M ⊆ V := hMsub.trans hTV
        have hMcard : M.card = T.card - i := by
          have := card_sdiff_add_card_eq_card hST; dsimp only [M]; omega
        have hMne : M.Nonempty := card_pos.mp (by omega)
        let fam := M.powerset.filter (fun A => A.Nonempty ∧ ∀ z ∈ A, outN D M z ⊆ A)
        have hMfam : M ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hMne, fun _ _ => outN_subset⟩
        obtain ⟨K, hKfam, hKmin⟩ := exists_min_image fam Finset.card ⟨M, hMfam⟩
        obtain ⟨hKpow, hKne, hKcl⟩ := mem_filter.mp hKfam
        have hKsub : K ⊆ M := mem_powerset.mp hKpow
        have hKV : K ⊆ V := hKsub.trans hMV
        have hKcard_le : K.card ≤ M.card := card_le_card hKsub
        have hstep : ∃ w ∈ M, 1 ≤ (outN D (U ∪ S) w).card ∧
            (outN D (M.erase w) w).card ≤ (if q < M.card then M.card - q else 0) := by
          by_cases hKq : K.card ≤ q
          · obtain ⟨w, hwK, hwsink⟩ := exists_sink (free.mono_set hKV) hKne hKq
            have hwM : w ∈ M := hKsub hwK
            have hwM0 : (outN D M w).card = 0 := by
              by_contra hpos
              obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (outN D M w).card)
              exact hwsink y (hKcl w hwK hy) (mem_outN.mp hy).2
            have hwUS : 1 ≤ (outN D (U ∪ S) w).card := by
              have hsplit : outN D V w ⊆ outN D (U ∪ S) w ∪ (outN D M w ∪ T_target) := by
                intro y hy
                rcases mem_union.mp (hclosedT w (hMsub hwM) hy) with hun | hyTt
                · rcases mem_union.mp hun with hyU | hyT
                  · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩)
                  · by_cases hyS : y ∈ S
                    · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩)
                    · exact mem_union_right _ (mem_union_left _
                        (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyT, hyS⟩, (mem_outN.mp hy).2⟩))
                · exact mem_union_right _ (mem_union_right _ hyTt)
              have hc1 := (hdegT w (hMsub hwM)).trans ((card_le_card hsplit).trans (card_union_le _ _))
              have hc2 := card_union_le (outN D M w) T_target
              omega
            have hrem0 : (outN D (M.erase w) w).card = 0 := by
              have hsub : outN D (M.erase w) w ⊆ outN D M w := fun y hy =>
                mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
              have := card_le_card hsub; omega
            exact ⟨w, hwM, hwUS, by omega⟩
          · have hKgtq : q < K.card := by omega
            have hMgtq : q < M.card := by omega
            have hKsc : ∀ x ∈ K, ∀ y ∈ K, ∃ m, Walk D K x y m := by
              intro x hx
              let R := K.filter (fun y => ∃ m, Walk D K x y m)
              have hRsub : R ⊆ K := filter_subset _ _
              have hRne : R.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, .refl x⟩⟩
              have hRcl : ∀ z ∈ R, outN D M z ⊆ R := by
                intro z hz y hy
                obtain ⟨hzK, m, wk⟩ := mem_filter.mp hz
                have hyK : y ∈ K := hKcl z hzK hy
                exact mem_filter.mpr ⟨hyK, m + 1, wk.snoc hyK (mem_outN.mp hy).2⟩
              have hRfam : R ∈ fam := mem_filter.mpr ⟨mem_powerset.mpr (hRsub.trans hKsub), hRne, hRcl⟩
              have hReq : R = K := eq_of_subset_of_card_le hRsub (hKmin R hRfam)
              intro y hy; rw [← hReq] at hy; exact (mem_filter.mp hy).2
            have htoUS : ∃ w ∈ K, 1 ≤ (outN D (U ∪ S) w).card := by
              by_contra! hall0
              have hclK : ∀ z ∈ K, outN D V z ⊆ K ∪ T_target := by
                intro z hz y hy
                rcases mem_union.mp (hclosedT z (hMsub (hKsub hz)) hy) with hun | hyTt
                · rcases mem_union.mp hun with hyU | hyT
                  · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_left _ hyU, (mem_outN.mp hy).2⟩
                    have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                  · by_cases hyS : y ∈ S
                    · have : y ∈ outN D (U ∪ S) z := mem_outN.mpr ⟨mem_union_right _ hyS, (mem_outN.mp hy).2⟩
                      have := card_pos.mpr ⟨y, this⟩; have := hall0 z hz; omega
                    · exact mem_union_left _
                        (hKcl z hz (mem_outN.mpr ⟨mem_sdiff.mpr ⟨hyT, hyS⟩, (mem_outN.mp hy).2⟩))
                · exact mem_union_right _ hyTt
              have hTtcard : T_target.card = q + Δ - 1 := by
                have hex1 : ∃ z0 ∈ K, (outN D K z0).card ≤ 1 := by
                  by_contra! hall
                  have hbig := above_diagonal_all (q := q) (r := 2) hq2 D K hKne
                    (fun v hv => Nat.succ_le_of_lt (hall v hv)) (free.mono_set hKV)
                  omega
                obtain ⟨z0, hz0, hz0_le1⟩ := hex1
                have hsplit : outN D V z0 ⊆ outN D K z0 ∪ T_target := by
                  intro y hy
                  rcases mem_union.mp (hclK z0 hz0 hy) with hyK | hyTt
                  · exact mem_union_left _ (mem_outN.mpr ⟨hyK, (mem_outN.mp hy).2⟩)
                  · exact mem_union_right _ hyTt
                have hc := (hdegT z0 (hMsub (hKsub hz0))).trans
                  ((card_le_card hsplit).trans (card_union_le _ _))
                have h1 : q + Δ ≤ 1 + T_target.card := hc.trans (Nat.add_le_add_right hz0_le1 _)
                have h2 : T_target.card < q + Δ := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hshort
                exact Nat.le_antisymm (Nat.le_pred_of_lt h2) (Nat.sub_le_iff_le_add'.mpr h1)
              exact hnoMinFan ⟨K, hKsub.trans hMsub, hKV, hTtv, hTTt.mono_left (hKsub.trans hMsub),
                by omega, by omega, hTtcard, hKsc, hclK⟩
            obtain ⟨w, hwK, hwUS⟩ := htoUS
            have hwM : w ∈ M := hKsub hwK
            have hdegK := sc_qfree_outdeg_le_delta (q := q) (Δ := K.card - q) (by omega)
              (free.mono_set hKV) (by omega) (by omega) hKsc hwK
            have hrem : (outN D (M.erase w) w).card ≤ K.card - q := by
              have hsub : outN D (M.erase w) w ⊆ outN D K w := fun y hy =>
                mem_outN.mpr ⟨hKcl w hwK (mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1,
                  (mem_outN.mp hy).2⟩), (mem_outN.mp hy).2⟩
              exact (card_le_card hsub).trans hdegK
            refine ⟨w, hwM, hwUS, ?_⟩
            rw [ite_eq_left hMgtq]; omega
        obtain ⟨w, hwM, hwUS, hwRem⟩ := hstep
        have hwT : w ∈ T := hMsub hwM
        have hwNotS : w ∉ S := (mem_sdiff.mp hwM).2
        let S' := insert w S
        have hS'T : S' ⊆ T := insert_subset hwT hST
        have hS'card : S'.card = i + 1 := by rw [card_insert_of_notMem hwNotS, hScard]
        have hS'pos : ∀ z ∈ S', 1 ≤ (outN D (U ∪ S') z).card := by
          intro z hz
          have hsub : outN D (U ∪ S) z ⊆ outN D (U ∪ S') z := fun y hy =>
            mem_outN.mpr ⟨by
              rcases mem_union.mp (mem_outN.mp hy).1 with hyU | hyS
              · exact mem_union_left _ hyU
              · exact mem_union_right _ (mem_insert_of_mem hyS), (mem_outN.mp hy).2⟩
          rcases mem_insert.mp hz with rfl | hzS
          · exact hwUS.trans (card_le_card hsub)
          · exact (hSpos z hzS).trans (card_le_card hsub)
        have hrem_eq : T \ S' = M.erase w := by
          ext y; simp only [S', M, mem_sdiff, mem_insert, mem_erase]; tauto
        have hS'cross : (∑ z ∈ S', (outN D (T \ S') z).card) ≤
            triBudgetRB q T.card - triBudgetRB q (T.card - (i + 1)) := by
          change (∑ z ∈ insert w S, (outN D (T \ S') z).card) ≤ _
          rw [sum_insert hwNotS, hrem_eq]
          have hmono_S : ∑ z ∈ S, (outN D (M.erase w) z).card ≤ ∑ z ∈ S, (outN D (T \ S) z).card :=
            sum_le_sum fun z _ => card_le_card fun y hy =>
              mem_outN.mpr ⟨mem_of_mem_erase (mem_outN.mp hy).1, (mem_outN.mp hy).2⟩
          have htri_le : triBudgetRB q (T.card - i) ≤ triBudgetRB q T.card :=
            triBudgetRB_mono (Nat.sub_le _ _)
          by_cases hMgtq : q < M.card
          · rw [ite_eq_left hMgtq] at hwRem
            have hstep_tri := triBudgetRB_step (q := q) (m := T.card - i) (by omega)
            have hsub_eq : T.card - i - 1 = T.card - (i + 1) := by omega
            rw [hsub_eq] at hstep_tri
            omega
          · rw [ite_eq_right hMgtq] at hwRem
            have htri_mono2 : triBudgetRB q (T.card - (i + 1)) ≤ triBudgetRB q (T.card - i) :=
              triBudgetRB_mono (by omega)
            omega
        exact ⟨S', hS'T, hS'card, hS'pos, hS'cross⟩
    obtain ⟨S_peel, hST, hScard, hSpos, hScross⟩ := hgreedy d hdT
    have htotal : (∑ z ∈ S_peel, (outN D (T \ S_peel) z).card) ≤ Δ * (Δ + 1) / 2 := by
      have h1 : triBudgetRB q T.card ≤ triBudgetRB q (q + Δ) := triBudgetRB_mono hTcard_le
      have h2 : triBudgetRB q (q + Δ) = Δ * (Δ + 1) / 2 := by
        unfold triBudgetRB; rw [Nat.add_sub_cancel_left]
      omega
    have hcore := hcore_of S_peel hST hScard
    have hUS : Disjoint U S_peel := hUB.mono_right (hST.trans hTB)
    refine ⟨S_peel, hST, hScard, hcore, ?_, ?_⟩
    · intro v hv
      rcases mem_union.mp hv with hvU | hvS
      · exact hd1.trans (hcore v hvU)
      · exact hSpos v hvS
    · rw [card_union_of_disjoint hUS, hScard, sum_union hUS]
      have hzeroU : ∑ v ∈ U, (d - (outN D (U ∪ S_peel) v).card) = 0 :=
        sum_eq_zero fun v hv => Nat.sub_eq_zero_of_le (hcore v hv)
      have hsumS : ∑ z ∈ S_peel, (d - (outN D (U ∪ S_peel) z).card) ≤
          d * (d - 1) + Δ * (Δ + 1) / 2 := by
        calc ∑ z ∈ S_peel, (d - (outN D (U ∪ S_peel) z).card)
            ≤ ∑ z ∈ S_peel, ((d - 1) + (outN D (T \ S_peel) z).card) :=
              sum_le_sum fun z hz => by have := hkeep_of S_peel hST z hz; omega
          _ = (∑ _z ∈ S_peel, (d - 1)) + ∑ z ∈ S_peel, (outN D (T \ S_peel) z).card := sum_add_distrib
          _ = d * (d - 1) + ∑ z ∈ S_peel, (outN D (T \ S_peel) z).card := by
                rw [sum_const, smul_eq_mul, hScard]
          _ ≤ d * (d - 1) + Δ * (Δ + 1) / 2 := Nat.add_le_add_left htotal _
      have hdd : d + d * (d - 1) = d * d := by
        cases d with
        | zero => omega
        | succ d' => simp only [Nat.add_sub_cancel]; ring
      rw [hzeroU, zero_add]; omega

/-! ### 2. Theorem 1 — `SuperRelV` Diagonal Monotonicity & Exact Triangular Telescoping -/

private theorem walk_in_layers_rb {D : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion B → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion B ∧
        (j + m ≤ k → Walk D ((Icc 1 (j + m)).biUnion B) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨by simpa using hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion B := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := walk_in_layers_rb stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion B) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion B := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_rb {D : CH.Digraph} {V S : Finset ℕ} {B : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion B → x ∈ (Icc 1 k).biUnion B ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion B ∪ S) y x m
  | 0, _, y, _, _, _, _, _, .refl _ => .refl y
  | 1, _, _, _, _, _, _, hx, .step _ hvy (.refl _) => .step hx hvy (.refl _)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion B := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion B ∪ S := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩)
      exact .step hvU hvy (walk_into_US_rb stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_rb {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_rb he harc w)

private theorem proj_walk_rb {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_rb hp harc w)

/-- Exact 1-cutoff zero-loop bonus function for symmetric `(b, b)` `SuperRelV` with `h = d`:
for `t ≤ m₀`, bonus is `(b - t) * (d - 1) - bill`; for `m₀ < t ≤ m₁`, bonus is
`(M₀ - bill) - t * (r - 1)` where `M₀ = m₀ * (r - 1) + (b - m₀) * (d - 1)`; else `0`. -/
def superBonus (r b d bill m₀ m₁ t : ℕ) : ℕ :=
  if t ≤ m₀ then (b - t) * (d - 1) - bill
  else if t ≤ m₁ then (m₀ * (r - 1) + (b - m₀) * (d - 1) - bill) - t * (r - 1)
  else 0

set_option maxHeartbeats 600000 in
/-- **Symmetric `(b, b)` `h = d` `SuperRelV` Sum Inequality (General `Δ ≥ 1`, ZERO `dpIter` Loops!):**
On any closed disjoint clean layer system `B 1 .. B k` (`1 ≤ k ≤ b - 2`, `q = 2 * b`, `r = q + Δ`,
`|B i| ∈ {r - 1, r}`) facing `B (k + 1)` with `T ⊆ B (k + 1)` (`d ≤ |T|`), `T_target`
(`|T_target| + loss < r`), and no non-drop fan when `loss = 0`:
`2 * (r - 1) * ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t ≤ k * r * (r + k - 2)`,
eliminating all layer-size deficits `δ_i ∈ {0, 1}` in 1 line! -/
theorem super_relV_h_eq_d_sum
    {D : CH.Digraph} {V T T_target : Finset ℕ} {B : ℕ → Finset ℕ}
    {q Δ b k d loss m₀ m₁ : ℕ}
    (free : QFree D V q) (hq4 : 4 ≤ q) (hb_eq : 2 * b = q)
    (hΔ1 : 1 ≤ Δ) (hΔq : Δ ≤ q)
    (hk1 : 1 ≤ k) (hkb : k ≤ b - 2)
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (hdb : d ≤ b)
    (hm0b : m₀ + 1 ≤ b)
    (hm0_feas : m₀ * (q + Δ - 1) + 1 + (d - 1) + (b - (m₀ + 1)) * d + (d - 1) * d ≤ q * d)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 1 → B i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ k + 1 → 1 ≤ i₂ → i₂ ≤ k + 1 → i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B)
    (hBlo : ∀ i, 1 ≤ i → i ≤ k → q + Δ - 1 ≤ (B i).card)
    (hBhi : ∀ i, 1 ≤ i → i ≤ k + 1 → (B i).card ≤ q + Δ)
    (hTB : T ⊆ B (k + 1)) (hTtv : T_target ⊆ V) (hTTt : Disjoint T T_target)
    (hclosedT : ∀ z ∈ T, outN D V z ⊆ (Icc 1 k).biUnion B ∪ T ∪ T_target)
    (hdeg : ∀ v ∈ V, q + Δ ≤ (outN D V v).card)
    (hdT : d ≤ T.card) (hshort : T_target.card + loss < q + Δ)
    (hnoFan : loss = 0 → q < T.card → (B (k + 1) ∩ fanNDelta D V q Δ).card ≤ q)
    (hlow : ∀ v ∈ V, ∀ s, s ≤ b → (if s = 0 then 0 else s * (q + Δ - 1) + 1) ≤ (puncture D V v s).card) :
    2 * (q + Δ - 1) * (∑ t ∈ range k, superBonus (q + Δ) b d (d * d + Δ * (Δ + 1) / 2) m₀ m₁ t) ≤
      k * (q + Δ) * (q + Δ + k - 2) := by
  classical
  set r := q + Δ
  set bill := d * d + Δ * (Δ + 1) / 2
  let U := (Icc 1 k).biUnion B
  let Bprev := B (k + 1)
  have hUV : U ⊆ V := biUnion_subset.mpr fun i hi =>
    sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
  have hBprevV : Bprev ⊆ V := sub (k + 1) (by omega) le_rfl
  have hUB : Disjoint U Bprev := disjoint_left.mpr fun v hvU hvB => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega)) hvi hvB
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ Bprev := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ B (k + 1) from haeq ▸ hya)
  -- Step 1: Fixed `h = d` peeling + projected deficiency completion `(F, Uc)`!
  obtain ⟨S_peel, hST, hScard, _, hUSpos, hcost⟩ :=
    peel_h_eq_d_budget free (by omega) hΔ1 hΔq hBprevV hTB hTtv hUB hTTt hclosedU hclosedT
      (fun v hv => hdeg v (hUV hv)) (fun z hz => hdeg z (hBprevV (hTB hz)))
      (hBhi (k + 1) (by omega) le_rfl) (by omega) hdT hshort hnoFan
  have hUSV : U ∪ S_peel ⊆ V := union_subset hUV ((hST.trans hTB).trans hBprevV)
  obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
    exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hUSpos
  have hUc_le : Uc.card ≤ U.card + bill := by dsimp only [bill]; omega
  have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
  have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
  -- Step 2: Pointwise `RelV D V b z x` lower bound `t * (r - 1) + superBonus ... t` for `z ∈ B j` (`t = k - j`)!
  have houtR_ge : ∀ j ∈ Icc 1 k, ∀ z ∈ B j,
      (k - j) * (r - 1) + superBonus r b d bill m₀ m₁ (k - j) ≤
        (U.filter (fun x => RelV D V b z x)).card := by
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hzV : z ∈ V := hUV hzU
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    have hz_in : z ∈ (Icc 1 j).biUnion B := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hpure : ∀ s ≤ t, (if s = 0 then 0 else s * (r - 1) + 1) ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwkD := bfs_depth m w hwm
        have ⟨hw_in, hwk_in⟩ := walk_in_layers_rb stepL m j z w hj1 (by omega) hz_in hwkD
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
        have hwkUS : Walk D (U ∪ S_peel) z w m :=
          (hwk_in (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hwkF := lift_walk_rb heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwkF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (hlow z hzV s (by omega)).trans hc
    have hpure_rel : t * (r - 1) ≤ (U.filter (fun x => RelV D V b z x)).card := by
      have hsub : puncture D V z t ⊆ U.filter (fun x => RelV D V b z x) := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwkD := bfs_depth m x hxm
        have hx_in := (walk_in_layers_rb stepL m j z x hj1 (by omega) hz_in hwkD).1
        have hxU : x ∈ U := by
          obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx_in
          exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hxc⟩
        have hne : z ≠ x := fun h => root_not_mem_puncture (h ▸ hx)
        exact mem_filter.mpr ⟨hxU, hne, m, by omega, hwkD⟩
      have h1 := hlow z hzV t (by omega)
      have h2 := card_le_card hsub
      by_cases ht0 : t = 0
      · rw [ht0, Nat.zero_mul]; exact Nat.zero_le _
      · rw [ite_eq_right ht0] at h1; omega
    have hproj : (puncture F Uc (eMap z) b).card - bill ≤ (U.filter (fun x => RelV D V b z x)).card := by
      let A := U.filter (fun x => RelV D V b z x)
      have hsub_Uc : puncture F Uc (eMap z) b ⊆ A.image eMap ∪ (Uc \ U.image eMap) := by
        intro w hw
        have hwUc : w ∈ Uc := puncture_sub hez hw
        by_cases hwU : w ∈ U.image eMap
        · obtain ⟨x, hxU, rfl⟩ := mem_image.mp hwU
          have hne : z ≠ x := fun h => root_not_mem_puncture (h ▸ hw)
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hwkF := bfs_depth m (eMap x) hwm
          have hwkD := proj_walk_rb hpV hFarc hwkF
          rw [hpe z, hpe x] at hwkD
          exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxU, hne, m, hmb, hwkD⟩, rfl⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨hwUc, hwU⟩)
      have heU_sub : U.image eMap ⊆ Uc := fun w hw => by
        obtain ⟨x, hxU, rfl⟩ := mem_image.mp hw; exact heMem x (mem_union_left _ hxU)
      have hc_part := card_sdiff_add_card_eq_card heU_sub
      rw [card_image_of_injective _ heInj] at hc_part
      have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
      rw [card_image_of_injective _ heInj] at hc_sub
      dsimp only [A] at hc_sub
      omega
    have hdp_at : ∀ s0, s0 ≤ t → s0 ≤ m₀ →
        s0 * (r - 1) + (b - s0) * (d - 1) ≤ (puncture F Uc (eMap z) b).card := by
      intro s0 hs0t hs0m0
      by_cases hs00 : s0 = 0
      · subst hs00
        have hstep0 : d ≤ (puncture F Uc (eMap z) 1).card := by
          have h1 := dpStep_sound_le_q hFfree hez hFdeg hd2 hdq (j := 0) (by omega)
            (fun h => absurd h (by omega)) (Nat.zero_le _) le_rfl
          have hst0 : dpStep q d 0 0 false = d := by simp [dpStep]
          simpa [hst0] using h1
        have hiter := dpIter_sound_le_q hFfree hez hFdeg hd2 hdq (b - 1) 1 0 d (by omega)
          (fun _ => Nat.zero_le _) hstep0 (Nat.zero_le d)
        have hlin := dpIter_linear_step_general (q := q) (d := d) (step := d - 1)
          (by omega) (by omega) (b - 1) 0 d (by omega) (by omega) (by
            right
            have h1 : m₀ * d ≤ m₀ * (r - 1) := Nat.mul_le_mul_left m₀ (by omega)
            have h2 : (b - (m₀ + 1)) * d + m₀ * d = (b - 1) * d := by
              rw [← Nat.add_mul]; congr 1; omega
            have h3 : (b - 1 - 1) * d ≤ (b - 1) * d := Nat.mul_le_mul_right d (Nat.sub_le _ _)
            omega)
        have hsum_d : d + (b - 1) * (d - 1) = b * (d - 1) + 1 := by
          cases b with
          | zero => omega
          | succ b' => simp only [Nat.add_sub_cancel, Nat.succ_mul]; omega
        rw [show 1 + (b - 1) = b by omega] at hiter
        simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero]
        have := hlin.trans hiter; omega
      · have hMc : s0 * (r - 1) + 1 ≤ (puncture F Uc (eMap z) s0).card := by
          have := hpure s0 hs0t; rwa [ite_eq_right hs00] at this
        have hjump_s0 : s0 * (r - 1) + 1 + (d - 1) ≤ (puncture F Uc (eMap z) (s0 + 1)).card := by
          have hsub_j : (puncture D V z (s0 + 1) \ (Bprev \ S_peel)).image eMap ⊆
              puncture F Uc (eMap z) (s0 + 1) := by
            intro x hx
            obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
            obtain ⟨hwp, hwBS⟩ := mem_sdiff.mp hw
            obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
            obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
            have hwkD := bfs_depth m w hwm
            have hw_in := (walk_in_layers_rb stepL m j z w hj1 (by omega) hz_in hwkD).1
            have hwUS : w ∈ U ∪ S_peel := by
              obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
              by_cases hck : c ≤ k
              · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
              · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
                have hwB : w ∈ Bprev := show w ∈ B (k + 1) from hceq ▸ hwc
                by_cases hwS : w ∈ S_peel
                · exact mem_union_right _ hwS
                · exact (hwBS (mem_sdiff.mpr ⟨hwB, hwS⟩)).elim
            have hwkUS := walk_into_US_rb stepL hj1 (by omega) hz_in hwUS hwkD
            have hwkF := lift_walk_rb heMem hFarc_e hwkUS
            have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
            have hball : eMap w ∈ ball F Uc (eMap z) (s0 + 1) :=
              mem_ball.mpr ⟨heMem w hwUS, m, hms, hwkF⟩
            rw [ball_eq_insert_puncture hez (s0 + 1), mem_insert] at hball
            exact hball.resolve_left hne
          have h1 := hlow z hzV (s0 + 1) (by omega)
          rw [ite_eq_right (by omega : s0 + 1 ≠ 0)] at h1
          have h2 := card_le_card_sdiff_add_card (s := puncture D V z (s0 + 1)) (t := Bprev \ S_peel)
          have hBS : (Bprev \ S_peel).card ≤ r - d := by
            have := card_sdiff_add_card_eq_card (hST.trans hTB)
            dsimp only [Bprev]
            have := hBhi (k + 1) (by omega) le_rfl; omega
          have h3 := card_le_card hsub_j
          rw [card_image_of_injective _ heInj] at h3
          have hmul : (s0 + 1) * (r - 1) = s0 * (r - 1) + (r - 1) := by ring
          omega
        have hiter := dpIter_sound_le_q hFfree hez hFdeg hd2 hdq (b - (s0 + 1)) (s0 + 1)
          (s0 * (r - 1) + 1) (s0 * (r - 1) + 1 + (d - 1)) (by omega)
          (fun _ => by simpa only [Nat.add_sub_cancel] using hMc) hjump_s0 (Nat.le_add_right _ _)
        have hlin := dpIter_linear_step_general (q := q) (d := d) (step := d - 1)
          (by omega) (by omega) (b - (s0 + 1)) (s0 * (r - 1) + 1) (s0 * (r - 1) + 1 + (d - 1))
          le_rfl (by omega) (by
            rcases Nat.eq_zero_or_pos (b - (s0 + 1)) with h0 | hpos
            · exact Or.inl h0
            · right
              have h1 : s0 * (r - 1) + (b - (s0 + 1)) * d ≤ m₀ * (r - 1) + (b - (m₀ + 1)) * d := by
                have hmd : (m₀ - s0) * d ≤ (m₀ - s0) * (r - 1) := Nat.mul_le_mul_left _ (by omega)
                have ha1 : s0 * (r - 1) + (m₀ - s0) * (r - 1) = m₀ * (r - 1) := by
                  rw [← Nat.add_mul, Nat.add_sub_of_le hs0m0]
                have ha2 : (b - (m₀ + 1)) * d + (m₀ - s0) * d = (b - (s0 + 1)) * d := by
                  rw [← Nat.add_mul]; congr 1; omega
                omega
              have h2 : (b - (s0 + 1) - 1) * d ≤ (b - (s0 + 1)) * d :=
                Nat.mul_le_mul_right d (Nat.sub_le _ _)
              omega)
        rw [show s0 + 1 + (b - (s0 + 1)) = b by omega] at hiter
        have hmul_b : (d - 1) + (b - (s0 + 1)) * (d - 1) = (b - s0) * (d - 1) := by
          conv_rhs => rw [show b - s0 = 1 + (b - (s0 + 1)) by omega]
          rw [Nat.add_mul, one_mul]
        have := hlin.trans hiter; omega
    unfold superBonus
    by_cases ht0 : t ≤ m₀
    · rw [ite_eq_left ht0]
      have h1 := hdp_at t le_rfl ht0
      omega
    · rw [ite_eq_right ht0]
      by_cases ht1 : t ≤ m₁
      · rw [ite_eq_left ht1]
        have h1 := hdp_at m₀ (by omega) le_rfl
        omega
      · rw [ite_eq_right ht1, Nat.add_zero]
        exact hpure_rel
  -- Step 3: Symmetric `(b, b)` double-counting on `U` + 1-line `δ_j ∈ {0, 1}` elimination!
  have hpt_pair : ∀ z ∈ U,
      (U.filter (fun y => RelV D V b y z)).card + (U.filter (fun x => RelV D V b z x)).card + 1 ≤ U.card := by
    intro z hzU
    let inB := U.filter (fun y => RelV D V b y z)
    let outB := U.filter (fun x => RelV D V b z x)
    have hdisj : Disjoint inB outB := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2b, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outB := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outB) ⊆ U :=
      insert_subset hzU (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outB] at hc; omega
  have hsum_in_out : ∑ z ∈ U, (U.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : 2 * ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card ≤ U.card * (U.card - 1) := by
    have h1 : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card +
          (U.filter (fun x => RelV D V b z x)).card + 1) ≤ ∑ _z ∈ U, U.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
      hsum_in_out] at h1
    have hmul : U.card * U.card = U.card * (U.card - 1) + U.card := by
      rcases Nat.eq_zero_or_pos U.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show U.card = (U.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) B := fun i₁ hi₁ i₂ hi₂ hne =>
    disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
      (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
  have hU_card : U.card = ∑ j ∈ Icc 1 k, (B j).card := card_biUnion hdisjU
  have hsum_lower : 2 * ∑ j ∈ Icc 1 k, (B j).card * ((k - j) * (r - 1) + superBonus r b d bill m₀ m₁ (k - j)) ≤
      U.card * (U.card - 1) := by
    calc 2 * ∑ j ∈ Icc 1 k, (B j).card * ((k - j) * (r - 1) + superBonus r b d bill m₀ m₁ (k - j))
        ≤ 2 * ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
          apply Nat.mul_le_mul_left 2
          change _ ≤ ∑ z ∈ (Icc 1 k).biUnion B, _
          rw [sum_biUnion hdisjU]
          refine sum_le_sum fun j hj => ?_
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun z hz => houtR_ge j hj z hz
      _ ≤ U.card * (U.card - 1) := hsum_upper
  let δ : ℕ → ℕ := fun t => r - (B (k - t)).card
  have hδ_le1 : ∀ t ∈ range k, δ t ≤ 1 := fun t ht => by
    have h1 := hBlo (k - t) (by have := mem_range.mp ht; omega) (by omega)
    dsimp only [δ, r]; omega
  have hreindex : ∀ (f : ℕ → ℕ), ∑ j ∈ Icc 1 k, f j = ∑ t ∈ range k, f (k - t) := fun f =>
    sum_bij (fun j _ => k - j) (fun j hj => mem_range.mpr (by have := mem_Icc.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h => by have := mem_Icc.mp hj₁; have := mem_Icc.mp hj₂; omega)
      (fun t ht => ⟨k - t, mem_Icc.mpr ⟨by have := mem_range.mp ht; omega, by omega⟩, by have := mem_range.mp ht; omega⟩)
      (fun j hj => by congr 1; have := mem_Icc.mp hj; omega)
  let Dsum : ℕ := ∑ t ∈ range k, δ t
  have hDsum_le : Dsum ≤ k := by
    calc Dsum = ∑ t ∈ range k, δ t := rfl
      _ ≤ ∑ _t ∈ range k, 1 := sum_le_sum hδ_le1
      _ = k := by rw [sum_const, card_range, smul_eq_mul, mul_one]
  have hU_eq : U.card + Dsum = k * r := by
    rw [hU_card, hreindex (fun j => (B j).card)]
    dsimp only [Dsum]
    rw [← sum_add_distrib]
    have hpt : ∀ t ∈ range k, (B (k - t)).card + δ t = r := fun t ht => by
      have h2 := hBhi (k - t) (by have := mem_range.mp ht; omega) (by omega)
      dsimp only [δ, r]; omega
    rw [sum_congr rfl hpt, sum_const, card_range, smul_eq_mul]
  have hsum_t : 2 * (∑ t ∈ range k, t) = k * (k - 1) := by
    have := Finset.sum_range_id_mul_two k; omega
  have hsum_δt : ∑ t ∈ range k, δ t * t ≤ Dsum * (k - 1) := by
    calc ∑ t ∈ range k, δ t * t
        ≤ ∑ t ∈ range k, δ t * (k - 1) := sum_le_sum fun t ht =>
          Nat.mul_le_mul_left _ (by have := mem_range.mp ht; omega)
      _ = Dsum * (k - 1) := by rw [← sum_mul]
  have hbon_term : (r - 1) * ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t ≤
      ∑ t ∈ range k, (B (k - t)).card * superBonus r b d bill m₀ m₁ t := by
    rw [mul_sum]
    exact sum_le_sum fun t ht => Nat.mul_le_mul_right _
      (hBlo (k - t) (by have := mem_range.mp ht; omega) (by omega))
  have hmain_re : 2 * ∑ t ∈ range k, (B (k - t)).card * (t * (r - 1) + superBonus r b d bill m₀ m₁ t) ≤
      U.card * (U.card - 1) := by
    rw [hreindex (fun j => (B j).card * ((k - j) * (r - 1) + superBonus r b d bill m₀ m₁ (k - j)))] at hsum_lower
    refine le_trans ?_ hsum_lower
    apply Nat.mul_le_mul_left 2
    refine le_of_eq (sum_congr rfl fun t ht => ?_)
    rw [show k - (k - t) = t by have := mem_range.mp ht; omega]
  have hsplit_Z : (∑ t ∈ range k, ((B (k - t)).card : ℤ) * ((t : ℤ) * ((r : ℤ) - 1))) =
      ((r : ℤ) - 1) * ((r : ℤ) * (∑ t ∈ range k, (t : ℤ)) - ∑ t ∈ range k, (δ t : ℤ) * (t : ℤ)) := by
    rw [mul_sub, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have h2 : (B (k - t)).card ≤ r := hBhi (k - t) (by have := mem_range.mp ht; omega) (by omega)
    have hδZ : ((B (k - t)).card : ℤ) = (r : ℤ) - (δ t : ℤ) := by
      dsimp only [δ]; rw [Nat.cast_sub h2]; ring
    rw [hδZ]; ring
  have hmain_Z : 2 * (∑ t ∈ range k, ((B (k - t)).card : ℤ) * ((t : ℤ) * ((r : ℤ) - 1))) +
      2 * ((r : ℤ) - 1) * (∑ t ∈ range k, (superBonus r b d bill m₀ m₁ t : ℤ)) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
    have h1 : ((2 * ∑ t ∈ range k, (B (k - t)).card * (t * (r - 1) + superBonus r b d bill m₀ m₁ t) : ℕ) : ℤ) ≤
        ((U.card * (U.card - 1) : ℕ) : ℤ) := by exact_mod_cast hmain_re
    have h2 : (((r - 1) * ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t : ℕ) : ℤ) ≤
        ((∑ t ∈ range k, (B (k - t)).card * superBonus r b d bill m₀ m₁ t : ℕ) : ℤ) := by
      exact_mod_cast hbon_term
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hUpos : 1 ≤ U.card := by
      have : r - 1 ≤ U.card := by
        rw [hU_card]
        exact (hBlo 1 le_rfl hk1).trans
          (single_le_sum (f := fun j => (B j).card) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hk1⟩))
      omega
    push_cast [Nat.cast_sub hr1, Nat.cast_sub hUpos] at h1 h2
    simp only [mul_add, sum_add_distrib] at h1
    linarith
  have hsum_t_Z : 2 * (∑ t ∈ range k, (t : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
    have h1 : ((2 * ∑ t ∈ range k, t : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hsum_t
    push_cast [Nat.cast_sub hk1] at h1; exact h1
  have hsum_δt_Z : ∑ t ∈ range k, (δ t : ℤ) * (t : ℤ) ≤ (Dsum : ℤ) * ((k : ℤ) - 1) := by
    have h1 : ((∑ t ∈ range k, δ t * t : ℕ) : ℤ) ≤ ((Dsum * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hsum_δt
    push_cast [Nat.cast_sub hk1] at h1; exact h1
  have hU_Z : (U.card : ℤ) = (k : ℤ) * (r : ℤ) - (Dsum : ℤ) := by
    have h1 : ((U.card + Dsum : ℕ) : ℤ) = ((k * r : ℕ) : ℤ) := by exact_mod_cast hU_eq
    push_cast at h1; linarith
  have hD_Z : (Dsum : ℤ) ≤ (k : ℤ) := by exact_mod_cast hDsum_le
  have hD0_Z : (0 : ℤ) ≤ (Dsum : ℤ) := Nat.cast_nonneg Dsum
  have hr_Z : (4 : ℤ) ≤ (r : ℤ) := by dsimp only [r]; omega
  have hk_Z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
  rw [hsplit_Z, hU_Z] at hmain_Z
  have hD_pos : (0 : ℤ) ≤ (Dsum : ℤ) * (2 * (r : ℤ) + 2 * (k : ℤ) - 3 - (Dsum : ℤ)) :=
    mul_nonneg hD0_Z (by linarith)
  have hterm1 : 2 * ((r : ℤ) - 1) * ((r : ℤ) * ∑ t ∈ range k, (t : ℤ)) =
      ((r : ℤ) - 1) * (r : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) := by
    linear_combination ((r : ℤ) - 1) * (r : ℤ) * hsum_t_Z
  have hterm2 : 2 * ((r : ℤ) - 1) * ∑ t ∈ range k, (δ t : ℤ) * (t : ℤ) ≤
      2 * ((r : ℤ) - 1) * ((Dsum : ℤ) * ((k : ℤ) - 1)) :=
    mul_le_mul_of_nonneg_left hsum_δt_Z (by linarith only [hr_Z])
  have hmain_exp : 2 * (((r : ℤ) - 1) * ((r : ℤ) * ∑ t ∈ range k, (t : ℤ) - ∑ t ∈ range k, (δ t : ℤ) * (t : ℤ))) =
      2 * ((r : ℤ) - 1) * ((r : ℤ) * ∑ t ∈ range k, (t : ℤ)) -
      2 * ((r : ℤ) - 1) * ∑ t ∈ range k, (δ t : ℤ) * (t : ℤ) := by ring
  have hdiff : ((k : ℤ) * (r : ℤ) - (Dsum : ℤ)) * ((k : ℤ) * (r : ℤ) - (Dsum : ℤ) - 1) -
      ((r : ℤ) - 1) * (r : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) +
      2 * ((r : ℤ) - 1) * ((Dsum : ℤ) * ((k : ℤ) - 1)) +
      (Dsum : ℤ) * (2 * (r : ℤ) + 2 * (k : ℤ) - 3 - (Dsum : ℤ)) =
      (k : ℤ) * (r : ℤ) * ((r : ℤ) + (k : ℤ) - 2) := by ring
  have hgoal_Z : 2 * ((r : ℤ) - 1) * (∑ t ∈ range k, (superBonus r b d bill m₀ m₁ t : ℤ)) ≤
      (k : ℤ) * (r : ℤ) * ((r : ℤ) + (k : ℤ) - 2) := by
    linarith only [hmain_Z, hmain_exp, hterm1, hterm2, hD_pos, hdiff]
  have hcast : ((2 * (r - 1) * ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t : ℕ) : ℤ) ≤
      ((k * r * (r + k - 2) : ℕ) : ℤ) := by
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hrk2 : 2 ≤ r + k := by dsimp only [r]; omega
    push_cast [Nat.cast_sub hr1, Nat.cast_sub hrk2]; exact hgoal_Z
  exact_mod_cast hcast

/-- Exact `Nat.sqrt` bracket for `dSym (2 * b)` when `150 ≤ b`. -/
theorem dSym_bounds {q b : ℕ} (hq300 : 300 ≤ q) (hb_eq : 2 * b = q) :
    let d := dSym q
    22 ≤ d ∧ d ≤ b ∧ 2 * (d - 3) ^ 2 ≤ 5 * b ∧ 5 * b + 1 ≤ 2 * (d - 2) ^ 2 := by
  intro d
  set s := Nat.sqrt (5 * q / 4)
  have h5q : 5 * q / 4 = 5 * b / 2 := by omega
  have hs_lo : s * s ≤ 5 * b / 2 := by rw [← h5q]; exact Nat.sqrt_le (5 * q / 4)
  have hs_hi : 5 * b / 2 < (s + 1) * (s + 1) := by rw [← h5q]; exact Nat.lt_succ_sqrt (5 * q / 4)
  have hd_eq : d = s + 3 := rfl
  have hs19 : 19 ≤ s := by
    by_contra hlt
    have : (s + 1) * (s + 1) ≤ 19 * 19 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hs_le_b : s + 3 ≤ b := by
    by_contra hgt
    have h1 : (b - 2) * (b - 2) ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 148 * (b - 2) ≤ (b - 2) * (b - 2) := Nat.mul_le_mul_right (b - 2) (by omega)
    omega
  refine ⟨by omega, by omega, ?_, ?_⟩
  · have : (d - 3) ^ 2 = s * s := by rw [hd_eq, Nat.add_sub_cancel, sq]
    rw [this]; omega
  · have : (d - 2) ^ 2 = (s + 1) * (s + 1) := by rw [hd_eq, show s + 3 - 2 = s + 1 by omega, sq]
    rw [this]; omega

set_option maxHeartbeats 600000 in
/-- **Pure-`ℤ` All-Positive Polynomial Contradiction (`super_relV_h_eq_d_contra_q3`, ALL Even `q ≥ 300`):**
With `d = dSym q`, `m₀ = d / 2 - 1`, `m₁ = d - 5`, `bill = d * d + 6`, and `r = q + 3`:
for EVERY `1 ≤ k ≤ b - 2`,
1. The `dpIter` linear-step budget holds at `m₀`, and
2. `k * r * (r + k - 2) < 2 * (r - 1) * ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t`! -/
theorem super_relV_h_eq_d_contra_q3 {q b k : ℕ}
    (hq300 : 300 ≤ q) (hb_eq : 2 * b = q) (hk1 : 1 ≤ k) (hkb : k ≤ b - 2) :
    let d := dSym q
    let m₀ := d / 2 - 1
    let m₁ := d - 5
    (m₀ + 1 ≤ b) ∧
    (m₀ * (q + 3 - 1) + 1 + (d - 1) + (b - (m₀ + 1)) * d + (d - 1) * d ≤ q * d) ∧
    (k * (q + 3) * (q + 3 + k - 2) <
      2 * (q + 3 - 1) * ∑ t ∈ range k, superBonus (q + 3) b d (d * d + 6) m₀ m₁ t) := by
  intro d m₀ m₁
  obtain ⟨hd22, hdb, hlo_sq, hhi_sq⟩ := dSym_bounds hq300 hb_eq
  set r := q + 3
  set bill := d * d + 6
  have hb150 : 150 ≤ b := by omega
  have hm0_le : 2 * m₀ ≤ d - 2 := by dsimp only [m₀]; omega
  have hm0_ge : d - 3 ≤ 2 * m₀ := by dsimp only [m₀]; omega
  have hm0_lt_m1 : m₀ < m₁ := by dsimp only [m₀, m₁]; omega
  have hm1_le_b2 : m₁ + 1 ≤ b - 2 := by dsimp only [m₁]; omega
  have hd_lo_Z : 2 * ((d : ℤ) - 3) ^ 2 ≤ 5 * (b : ℤ) := by
    have := (Nat.cast_le (α := ℤ)).mpr (show 2 * (d - 3) ^ 2 ≤ 5 * b from hlo_sq)
    push_cast [Nat.cast_sub (by omega : 3 ≤ d)] at this; exact this
  have hd_hi_Z : 5 * (b : ℤ) + 1 ≤ 2 * ((d : ℤ) - 2) ^ 2 := by
    have := (Nat.cast_le (α := ℤ)).mpr (show 5 * b + 1 ≤ 2 * (d - 2) ^ 2 from hhi_sq)
    push_cast [Nat.cast_sub (by omega : 2 ≤ d)] at this; exact this
  have hm0_hi_Z : 2 * (m₀ : ℤ) ≤ (d : ℤ) - 2 := by
    have := (Nat.cast_le (α := ℤ)).mpr hm0_le
    push_cast [Nat.cast_sub (by omega : 2 ≤ d)] at this; exact this
  have hm0_lo_Z : (d : ℤ) - 3 ≤ 2 * (m₀ : ℤ) := by
    have := (Nat.cast_le (α := ℤ)).mpr hm0_ge
    push_cast [Nat.cast_sub (by omega : 3 ≤ d)] at this; exact this
  have hdZ : (22 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd22
  have hbZ : (150 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb150
  have hdbZ : (d : ℤ) ≤ (b : ℤ) := by exact_mod_cast hdb
  have hqZ : (q : ℤ) = 2 * (b : ℤ) := by exact_mod_cast hb_eq.symm
  -- 1. Feasibility of `m₀`:
  have hfeas : m₀ * (q + 3 - 1) + 1 + (d - 1) + (b - (m₀ + 1)) * d + (d - 1) * d ≤ q * d := by
    have hZ : ((m₀ * (q + 3 - 1) + 1 + (d - 1) + (b - (m₀ + 1)) * d + (d - 1) * d : ℕ) : ℤ) ≤
        ((q * d : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ q + 3), Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_sub (by omega : m₀ + 1 ≤ b)]
      rw [hqZ]
      nlinarith only [hd_lo_Z, hm0_hi_Z, hm0_lo_Z, hdZ, hbZ]
    exact_mod_cast hZ
  -- Nonnegativity of `bonus(m₀)` and `bonus(m₁)` in `ℤ`:
  have hbm0_pos : bill ≤ (b - m₀) * (d - 1) := by
    have hZ : (bill : ℤ) ≤ (((b - m₀) * (d - 1) : ℕ) : ℤ) := by
      dsimp only [bill]
      push_cast [Nat.cast_sub (by omega : m₀ ≤ b), Nat.cast_sub (by omega : 1 ≤ d)]
      nlinarith only [hd_lo_Z, hm0_hi_Z, hdZ, hbZ, hdbZ]
    exact_mod_cast hZ
  have hbm1_pos : m₁ * (r - 1) + bill ≤ m₀ * (r - 1) + (b - m₀) * (d - 1) := by
    have hZ : ((m₁ * (r - 1) + bill : ℕ) : ℤ) ≤ ((m₀ * (r - 1) + (b - m₀) * (d - 1) : ℕ) : ℤ) := by
      dsimp only [m₁, r, bill]
      push_cast [Nat.cast_sub (by omega : 5 ≤ d), Nat.cast_sub (by omega : 1 ≤ q + 3),
        Nat.cast_sub (by omega : m₀ ≤ b), Nat.cast_sub (by omega : 1 ≤ d)]
      rw [hqZ]
      nlinarith only [hd_lo_Z, hd_hi_Z, hm0_lo_Z, hm0_hi_Z, hdZ, hbZ]
    exact_mod_cast hZ
  refine ⟨by omega, hfeas, ?_⟩
  -- 2. Split into 3 clean ranges of `k`: `k ≤ m₀ + 1`, `m₀ + 1 < k ≤ m₁ + 1`, and `m₁ + 1 < k ≤ b - 2`!
  by_cases hk_le0 : k ≤ m₀ + 1
  · -- Range A (`1 ≤ k ≤ m₀ + 1`): every term `t < k` has `bonus t ≥ (b - m₀) * (d - 1) - bill`!
    have hsum_ge : k * ((b - m₀) * (d - 1) - bill) ≤ ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t := by
      calc k * ((b - m₀) * (d - 1) - bill)
          = ∑ _t ∈ range k, ((b - m₀) * (d - 1) - bill) := by rw [sum_const, card_range, smul_eq_mul]
        _ ≤ ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t := sum_le_sum fun t ht => by
            unfold superBonus
            rw [ite_eq_left (by have := mem_range.mp ht; omega : t ≤ m₀)]
            exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by have := mem_range.mp ht; omega)) _
    have hZ : ((k * r * (r + k - 2) : ℕ) : ℤ) <
        ((2 * (r - 1) * (k * ((b - m₀) * (d - 1) - bill)) : ℕ) : ℤ) := by
      have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
      have hk0Z : (k : ℤ) ≤ (m₀ : ℤ) + 1 := by exact_mod_cast hk_le0
      have hbm0_pos' : d * d + 6 ≤ (b - m₀) * (d - 1) := hbm0_pos
      dsimp only [r, bill]
      push_cast [Nat.cast_sub (by omega : 2 ≤ q + 3 + k), Nat.cast_sub (by omega : 1 ≤ q + 3),
        Nat.cast_sub hbm0_pos', Nat.cast_sub (by omega : m₀ ≤ b), Nat.cast_sub (by omega : 1 ≤ d)]
      rw [hqZ]
      have hbon_5b : 5 * (b : ℤ) ≤ ((b : ℤ) - (m₀ : ℤ)) * ((d : ℤ) - 1) - ((d : ℤ) * (d : ℤ) + 6) := by
        nlinarith only [hd_lo_Z, hm0_hi_Z, hdZ, hbZ, hdbZ]
      have hk_le_b : (k : ℤ) ≤ (b : ℤ) - 1 := by linarith only [hk0Z, hm0_hi_Z, hdbZ, hdZ]
      have hfac : ((2 * (b : ℤ) + 3) * (2 * (b : ℤ) + 3 + (k : ℤ) - 2)) <
          2 * (2 * (b : ℤ) + 2) * (((b : ℤ) - (m₀ : ℤ)) * ((d : ℤ) - 1) - ((d : ℤ) * (d : ℤ) + 6)) := by
        nlinarith only [hbon_5b, hk_le_b, hbZ]
      nlinarith only [hfac, hk1Z]
    have hnat : k * r * (r + k - 2) < 2 * (r - 1) * (k * ((b - m₀) * (d - 1) - bill)) := by
      exact_mod_cast hZ
    have hmul := Nat.mul_le_mul_left (2 * (r - 1)) hsum_ge
    omega
  · -- For all `k > m₀ + 1`, first compute the exact closed-form `ℤ` sum `S₀` over `t ∈ range (m₀ + 1)`:
    have hsum0_eq : 2 * (∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) =
        ((m₀ : ℤ) + 1) * (2 * ((b : ℤ) * ((d : ℤ) - 1) - (bill : ℤ)) - ((d : ℤ) - 1) * (m₀ : ℤ)) := by
      have hpt : ∀ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ) =
          ((b : ℤ) - (t : ℤ)) * ((d : ℤ) - 1) - (bill : ℤ) := fun t ht => by
        have ht0 : t ≤ m₀ := by have := mem_range.mp ht; omega
        unfold superBonus; rw [ite_eq_left ht0]
        have hbt : bill ≤ (b - t) * (d - 1) :=
          hbm0_pos.trans (Nat.mul_le_mul_right _ (by omega))
        push_cast [Nat.cast_sub hbt, Nat.cast_sub (by omega : t ≤ b), Nat.cast_sub (by omega : 1 ≤ d)]
        ring
      rw [sum_congr rfl hpt]
      have hsum_id : 2 * (∑ t ∈ range (m₀ + 1), (t : ℤ)) = ((m₀ : ℤ) + 1) * (m₀ : ℤ) := by
        have h1 := Finset.sum_range_id_mul_two (m₀ + 1)
        simp only [Nat.add_sub_cancel] at h1
        have h2 : ((2 * ∑ t ∈ range (m₀ + 1), t : ℕ) : ℤ) = (((m₀ + 1) * m₀ : ℕ) : ℤ) := by
          exact_mod_cast (by rw [Nat.mul_comm]; exact h1 : 2 * ∑ t ∈ range (m₀ + 1), t = (m₀ + 1) * m₀)
        push_cast at h2; exact h2
      have hrew : ∑ t ∈ range (m₀ + 1), (((b : ℤ) - (t : ℤ)) * ((d : ℤ) - 1) - (bill : ℤ)) =
          ((m₀ : ℤ) + 1) * ((b : ℤ) * ((d : ℤ) - 1) - (bill : ℤ)) -
          ((d : ℤ) - 1) * (∑ t ∈ range (m₀ + 1), (t : ℤ)) := by
        have h1 : ∀ t ∈ range (m₀ + 1),
            ((b : ℤ) - (t : ℤ)) * ((d : ℤ) - 1) - (bill : ℤ) =
            ((b : ℤ) * ((d : ℤ) - 1) - (bill : ℤ)) - ((d : ℤ) - 1) * (t : ℤ) := fun _ _ => by ring
        rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range, ← mul_sum]
        simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      rw [hrew]; linear_combination -((d : ℤ) - 1) * hsum_id
    by_cases hk_le1 : k ≤ m₁ + 1
    · -- Range B (`m₀ + 1 < k ≤ m₁ + 1`): `S₀` alone beats `(m₁ + 1) * r * (r + m₁ - 1)` by `> 9×`!
      have hsub_sum : ∑ t ∈ range (m₀ + 1), superBonus r b d bill m₀ m₁ t ≤
          ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t :=
        sum_le_sum_of_subset (range_mono (by omega))
      have hZ : ((k * r * (r + k - 2) : ℕ) : ℤ) <
          2 * ((r : ℤ) - 1) * (∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) := by
        have hkZ : (k : ℤ) ≤ (d : ℤ) - 4 := by
          have := (Nat.cast_le (α := ℤ)).mpr hk_le1
          dsimp only [m₁] at this
          push_cast [Nat.cast_sub (by omega : 5 ≤ d)] at this; linarith
        have hk1Z : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk1
        push_cast [Nat.cast_sub (by omega : 2 ≤ r + k)]
        have hrZ : (r : ℤ) = 2 * (b : ℤ) + 3 := by dsimp only [r]; omega
        have hbillZ : (bill : ℤ) = (d : ℤ) * (d : ℤ) + 6 := by dsimp only [bill]; push_cast; ring
        rw [hrZ]
        rw [hbillZ] at hsum0_eq
        -- `2 * (2*b + 2) * S₀ = (2*b + 2) * (2 * S₀)`:
        have hLHS : 2 * (2 * (b : ℤ) + 3 - 1) * (∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) =
            (2 * (b : ℤ) + 2) * (2 * ∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) := by ring
        rw [hLHS, hsum0_eq]
        have h5cub : 25 * (d : ℤ) ^ 2 + 120 ≤ 5 * (b : ℤ) * ((d : ℤ) - 4) := by
          have h1 : 2 * ((d : ℤ) - 3) ^ 2 * ((d : ℤ) - 4) ≤ 5 * (b : ℤ) * ((d : ℤ) - 4) :=
            mul_le_mul_of_nonneg_right hd_lo_Z (by omega)
          have h2 : 2 * ((d : ℤ) - 3) ^ 2 * ((d : ℤ) - 4) - (25 * (d : ℤ) ^ 2 + 120) =
              2 * ((d : ℤ) - 22) ^ 3 + 87 * ((d : ℤ) - 22) ^ 2 + 990 * ((d : ℤ) - 22) + 776 := by ring
          have hv : (0 : ℤ) ≤ (d : ℤ) - 22 := by omega
          have h3 : (0 : ℤ) ≤ 2 * ((d : ℤ) - 22) ^ 3 + 87 * ((d : ℤ) - 22) ^ 2 + 990 * ((d : ℤ) - 22) + 776 := by
            positivity
          linarith only [h1, h2, h3]
        have hbd_lo : 3 * (b : ℤ) * (d : ℤ) ≤
            2 * (2 * ((b : ℤ) * ((d : ℤ) - 1) - ((d : ℤ) * (d : ℤ) + 6)) - ((d : ℤ) - 1) * (m₀ : ℤ)) := by
          nlinarith only [hm0_hi_Z, hdZ, hbZ, h5cub]
        have hm0_10 : (10 : ℤ) ≤ (m₀ : ℤ) + 1 := by linarith only [hm0_lo_Z, hdZ]
        have hinner : 15 * (b : ℤ) * (d : ℤ) ≤
            ((m₀ : ℤ) + 1) * (2 * ((b : ℤ) * ((d : ℤ) - 1) - ((d : ℤ) * (d : ℤ) + 6)) - ((d : ℤ) - 1) * (m₀ : ℤ)) := by
          have hbd0 : (0 : ℤ) ≤ 3 * (b : ℤ) * (d : ℤ) := by nlinarith only [hbZ, hdZ]
          nlinarith only [hm0_10, hbd_lo, hbd0]
        have hprod1 : (k : ℤ) * (2 * (b : ℤ) + 3) ≤ ((d : ℤ) - 4) * (2 * (b : ℤ) + 3) :=
          mul_le_mul_of_nonneg_right hkZ (by omega)
        have hprod2 : (k : ℤ) * (2 * (b : ℤ) + 3) * (2 * (b : ℤ) + 3 + (k : ℤ) - 2) ≤
            ((d : ℤ) - 4) * (2 * (b : ℤ) + 3) * (3 * (b : ℤ)) :=
          mul_le_mul hprod1 (by linarith only [hkZ, hdbZ]) (by linarith only [hk1Z, hbZ]) (by nlinarith only [hdZ, hbZ])
        have hprod3 : (2 * (b : ℤ) + 2) * (15 * (b : ℤ) * (d : ℤ)) ≤
            (2 * (b : ℤ) + 2) *
              (((m₀ : ℤ) + 1) * (2 * ((b : ℤ) * ((d : ℤ) - 1) - ((d : ℤ) * (d : ℤ) + 6)) - ((d : ℤ) - 1) * (m₀ : ℤ))) :=
          mul_le_mul_of_nonneg_left hinner (by omega)
        have hgap : ((d : ℤ) - 4) * (2 * (b : ℤ) + 3) * (3 * (b : ℤ)) <
            (2 * (b : ℤ) + 2) * (15 * (b : ℤ) * (d : ℤ)) := by
          have hid : (2 * (b : ℤ) + 2) * (15 * (b : ℤ) * (d : ℤ)) -
              ((d : ℤ) - 4) * (2 * (b : ℤ) + 3) * (3 * (b : ℤ)) =
              24 * (b : ℤ) ^ 2 * (d : ℤ) + 24 * (b : ℤ) ^ 2 + 21 * (b : ℤ) * (d : ℤ) + 36 * (b : ℤ) := by ring
          have hpos : (0 : ℤ) < 24 * (b : ℤ) ^ 2 * (d : ℤ) + 24 * (b : ℤ) ^ 2 + 21 * (b : ℤ) * (d : ℤ) + 36 * (b : ℤ) := by
            positivity
          linarith only [hid, hpos]
        linarith only [hprod2, hprod3, hgap]
      have hcast_l : ((2 * (r - 1) * ∑ t ∈ range (m₀ + 1), superBonus r b d bill m₀ m₁ t : ℕ) : ℤ) =
          2 * ((r : ℤ) - 1) * (∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) := by
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
      have hnat : k * r * (r + k - 2) < 2 * (r - 1) * ∑ t ∈ range (m₀ + 1), superBonus r b d bill m₀ m₁ t := by
        exact_mod_cast (hcast_l.symm ▸ hZ)
      have := Nat.mul_le_mul_left (2 * (r - 1)) hsub_sum
      omega
    · -- Range C (`m₁ + 1 < k ≤ b - 2`): full sum over `range (m₁ + 1)` beats `(b - 2) * r * (r + b - 4)`!
      have hsub_sum : ∑ t ∈ range (m₁ + 1), superBonus r b d bill m₀ m₁ t ≤
          ∑ t ∈ range k, superBonus r b d bill m₀ m₁ t :=
        sum_le_sum_of_subset (range_mono (by omega))
      have hrhs_le : k * r * (r + k - 2) ≤ (b - 2) * r * (r + b - 4) := by
        have h1 : k * r ≤ (b - 2) * r := Nat.mul_le_mul_right r hkb
        have h2 : r + k - 2 ≤ r + b - 4 := by omega
        exact Nat.mul_le_mul h1 h2
      -- Compute exact `ℤ` sum `S₁` over `Ico (m₀ + 1) (m₁ + 1)`:
      have hsplit_m1 : ∑ t ∈ range (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ) =
          (∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) +
          (∑ t ∈ Ico (m₀ + 1) (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) := by
        have hun : range (m₁ + 1) = range (m₀ + 1) ∪ Ico (m₀ + 1) (m₁ + 1) := by
          ext t; simp only [mem_range, mem_union, mem_Ico]; omega
        have hdj : Disjoint (range (m₀ + 1)) (Ico (m₀ + 1) (m₁ + 1)) :=
          disjoint_left.mpr fun t h1 h2 => by
            have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
        rw [hun, sum_union hdj]
      have hsum1_eq : 2 * (∑ t ∈ Ico (m₀ + 1) (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) =
          ((m₁ : ℤ) - (m₀ : ℤ)) *
            (2 * ((m₀ : ℤ) * ((r : ℤ) - 1) + ((b : ℤ) - (m₀ : ℤ)) * ((d : ℤ) - 1) - (bill : ℤ)) -
             ((r : ℤ) - 1) * ((m₀ : ℤ) + 1 + (m₁ : ℤ))) := by
        have hpt : ∀ t ∈ Ico (m₀ + 1) (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ) =
            ((m₀ : ℤ) * ((r : ℤ) - 1) + ((b : ℤ) - (m₀ : ℤ)) * ((d : ℤ) - 1) - (bill : ℤ)) -
            (t : ℤ) * ((r : ℤ) - 1) := fun t ht => by
          obtain ⟨htlo, hthi⟩ := mem_Ico.mp ht
          unfold superBonus
          rw [ite_eq_right (by omega : ¬ t ≤ m₀), ite_eq_left (by omega : t ≤ m₁)]
          have hsub1 : bill ≤ m₀ * (r - 1) + (b - m₀) * (d - 1) := by omega
          have hsub2 : t * (r - 1) ≤ m₀ * (r - 1) + (b - m₀) * (d - 1) - bill := by
            have : t * (r - 1) ≤ m₁ * (r - 1) := Nat.mul_le_mul_right _ (by omega)
            omega
          push_cast [Nat.cast_sub hsub2, Nat.cast_sub hsub1, Nat.cast_sub (by omega : 1 ≤ r),
            Nat.cast_sub (by omega : m₀ ≤ b), Nat.cast_sub (by omega : 1 ≤ d)]
          ring
        rw [sum_congr rfl hpt]
        have hsum_id_Ico : 2 * (∑ t ∈ Ico (m₀ + 1) (m₁ + 1), (t : ℤ)) =
            ((m₁ : ℤ) - (m₀ : ℤ)) * ((m₀ : ℤ) + 1 + (m₁ : ℤ)) := by
          have hun : range (m₁ + 1) = range (m₀ + 1) ∪ Ico (m₀ + 1) (m₁ + 1) := by
            ext t; simp only [mem_range, mem_union, mem_Ico]; omega
          have hdj : Disjoint (range (m₀ + 1)) (Ico (m₀ + 1) (m₁ + 1)) :=
            disjoint_left.mpr fun t h1 h2 => by
              have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
          have ha : 2 * (∑ t ∈ range (m₁ + 1), (t : ℤ)) = ((m₁ : ℤ) + 1) * (m₁ : ℤ) := by
            have h1 := Finset.sum_range_id_mul_two (m₁ + 1)
            simp only [Nat.add_sub_cancel] at h1
            have h2 : ((2 * ∑ t ∈ range (m₁ + 1), t : ℕ) : ℤ) = (((m₁ + 1) * m₁ : ℕ) : ℤ) := by
              exact_mod_cast (by rw [Nat.mul_comm]; exact h1 : 2 * ∑ t ∈ range (m₁ + 1), t = (m₁ + 1) * m₁)
            push_cast at h2; exact h2
          have hb0 : 2 * (∑ t ∈ range (m₀ + 1), (t : ℤ)) = ((m₀ : ℤ) + 1) * (m₀ : ℤ) := by
            have h1 := Finset.sum_range_id_mul_two (m₀ + 1)
            simp only [Nat.add_sub_cancel] at h1
            have h2 : ((2 * ∑ t ∈ range (m₀ + 1), t : ℕ) : ℤ) = (((m₀ + 1) * m₀ : ℕ) : ℤ) := by
              exact_mod_cast (by rw [Nat.mul_comm]; exact h1 : 2 * ∑ t ∈ range (m₀ + 1), t = (m₀ + 1) * m₀)
            push_cast at h2; exact h2
          rw [hun, sum_union hdj, mul_add] at ha
          linarith
        have hcard_Ico : ((Ico (m₀ + 1) (m₁ + 1)).card : ℤ) = (m₁ : ℤ) - (m₀ : ℤ) := by
          rw [Nat.card_Ico, Nat.cast_sub (by omega : m₀ + 1 ≤ m₁ + 1)]; push_cast; ring
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard_Ico, ← sum_mul]
        linear_combination -((r : ℤ) - 1) * hsum_id_Ico
      -- Evaluate `125 * (4 * (2 * (r - 1) * S_tot - (b - 2) * r * (r + b - 4))) > 0` via exact all-positive polynomial!
      set par : ℕ := d % 2
      have hpar_eq : 2 * m₀ + 2 + par = d := by dsimp only [m₀, par]; omega
      have hpar_cases : par = 0 ∨ par = 1 := by dsimp only [par]; omega
      set vZ : ℤ := (d : ℤ) - 22
      have hvZ : 0 ≤ vZ := by dsimp only [vZ]; omega
      set tZ : ℤ := 5 * (b : ℤ) - 2 * ((d : ℤ) - 3) ^ 2
      have htZ0 : 0 ≤ tZ := by dsimp only [tZ]; linarith only [hd_lo_Z]
      have htZhi : tZ ≤ 4 * (d : ℤ) - 11 := by dsimp only [tZ]; nlinarith only [hd_hi_Z]
      have h5b_eq : 5 * (b : ℤ) = 2 * ((d : ℤ) - 3) ^ 2 + tZ := by dsimp only [tZ]; ring
      have hdZ_eq : (d : ℤ) = vZ + 22 := by dsimp only [vZ]; ring
      have hS8_eq : 8 * (∑ t ∈ range (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) =
          6 * (b : ℤ) * (d : ℤ) ^ 2 - 4 * (b : ℤ) * (d : ℤ) * (par : ℤ) - 12 * (b : ℤ) * (d : ℤ) -
          2 * (b : ℤ) * (par : ℤ) ^ 2 + 28 * (b : ℤ) * (par : ℤ) - 64 * (b : ℤ) - 11 * (d : ℤ) ^ 3 +
          2 * (d : ℤ) ^ 2 * (par : ℤ) + 55 * (d : ℤ) ^ 2 + (d : ℤ) * (par : ℤ) ^ 2 -
          20 * (d : ℤ) * (par : ℤ) - 74 * (d : ℤ) - 3 * (par : ℤ) ^ 2 + 42 * (par : ℤ) + 128 := by
        have hm0Z : 2 * (m₀ : ℤ) = (d : ℤ) - 2 - (par : ℤ) := by
          have : ((2 * m₀ + 2 + par : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast hpar_eq
          push_cast at this; linarith
        have hm1Z : (m₁ : ℤ) = (d : ℤ) - 5 := by dsimp only [m₁]; exact Nat.cast_sub (by omega)
        have hrZ : (r : ℤ) = 2 * (b : ℤ) + 3 := by dsimp only [r]; omega
        have hbillZ : (bill : ℤ) = (d : ℤ) ^ 2 + 6 := by dsimp only [bill]; push_cast; ring
        have hcomb : 8 * (∑ t ∈ range (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) =
            4 * (2 * ∑ t ∈ range (m₀ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) +
            4 * (2 * ∑ t ∈ Ico (m₀ + 1) (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) := by
          rw [hsplit_m1]; ring
        rw [hcomb, hsum0_eq, hsum1_eq, hm1Z, hrZ, hbillZ]
        linear_combination
          (6 * (b : ℤ) * (d : ℤ) + 2 * (b : ℤ) * (par : ℤ) - 32 * (b : ℤ) - 3 * (d : ℤ) ^ 2 -
            (d : ℤ) * (par : ℤ) + 25 * (d : ℤ) + (m₀ : ℤ) * (-4 * (b : ℤ) + 2 * (d : ℤ) - 6) +
            3 * (par : ℤ) - 48) * hm0Z
      have hPfull_pos : 0 < ((r : ℤ) - 1) * (8 * ∑ t ∈ range (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) -
          4 * ((b : ℤ) - 2) * (r : ℤ) * ((r : ℤ) + (b : ℤ) - 4) := by
        set Pfull := ((r : ℤ) - 1) * (8 * ∑ t ∈ range (m₁ + 1), (superBonus r b d bill m₀ m₁ t : ℤ)) -
          4 * ((b : ℤ) - 2) * (r : ℤ) * ((r : ℤ) + (b : ℤ) - 4)
        suffices 0 < 125 * Pfull by linarith
        have hrZ : (r : ℤ) = 2 * (b : ℤ) + 3 := by dsimp only [r]; omega
        rcases hpar_cases with hpar0 | hpar1
        · have hparZ : (par : ℤ) = 0 := by exact_mod_cast hpar0
          set c0 : ℤ := 48 * (d : ℤ) ^ 6 - 1004 * (d : ℤ) ^ 5 + 3340 * (d : ℤ) ^ 4 +
            19910 * (d : ℤ) ^ 3 - 148590 * (d : ℤ) ^ 2 + 319636 * (d : ℤ) - 197728
          set c1 : ℤ := -48 * (d : ℤ) ^ 4 + 986 * (d : ℤ) ^ 3 - 9622 * (d : ℤ) ^ 2 +
            35444 * (d : ℤ) - 37868
          set c2 : ℤ := -12 * (7 * (d : ℤ) ^ 2 - 62 * (d : ℤ) + 153)
          have h125 : 125 * Pfull = c0 + c1 * tZ + c2 * tZ ^ 2 - 24 * tZ ^ 3 := by
            dsimp only [Pfull, c0, c1, c2]; rw [hS8_eq, hrZ, hparZ]
            linear_combination
              (-24 * (5 * (b : ℤ)) ^ 2 + (5 * (b : ℤ)) * (60 * (d : ℤ) ^ 2 - 120 * (d : ℤ) - 540 - 48 * ((d : ℤ) - 3) ^ 2 - 24 * tZ) +
               (-550 * (d : ℤ) ^ 3 + 3050 * (d : ℤ) ^ 2 - 4300 * (d : ℤ) + 4900) +
               (60 * (d : ℤ) ^ 2 - 120 * (d : ℤ) - 540) * (2 * ((d : ℤ) - 3) ^ 2 + tZ) -
               24 * (2 * ((d : ℤ) - 3) ^ 2 + tZ) ^ 2) * h5b_eq
          have hc1_neg : c1 ≤ 0 := by
            have hid : -c1 = 48 * vZ ^ 4 + 3238 * vZ ^ 3 + 83938 * vZ ^ 2 + 1000668 * vZ + 4660508 := by
              dsimp only [c1]; rw [hdZ_eq]; ring
            have : (0 : ℤ) ≤ -c1 := by rw [hid]; positivity
            linarith
          have hc2_neg : c2 ≤ 0 := by
            have hid : -c2 = 84 * vZ ^ 2 + 2952 * vZ + 26124 := by
              dsimp only [c2]; rw [hdZ_eq]; ring
            have : (0 : ℤ) ≤ -c2 := by rw [hid]; positivity
            linarith
          have ht1 : c1 * (4 * (d : ℤ) - 11) ≤ c1 * tZ := mul_le_mul_of_nonpos_left htZhi hc1_neg
          have ht2 : c2 * (4 * (d : ℤ) - 11) ^ 2 ≤ c2 * tZ ^ 2 :=
            mul_le_mul_of_nonpos_left (pow_le_pow_left₀ htZ0 htZhi 2) hc2_neg
          have ht3 : -24 * (4 * (d : ℤ) - 11) ^ 3 ≤ -24 * tZ ^ 3 :=
            mul_le_mul_of_nonpos_left (pow_le_pow_left₀ htZ0 htZhi 3) (by decide : (-24 : ℤ) ≤ 0)
          have hend : 0 < c0 + c1 * (4 * (d : ℤ) - 11) + c2 * (4 * (d : ℤ) - 11) ^ 2 -
              24 * (4 * (d : ℤ) - 11) ^ 3 := by
            have hid : c0 + c1 * (4 * (d : ℤ) - 11) + c2 * (4 * (d : ℤ) - 11) ^ 2 -
                24 * (4 * (d : ℤ) - 11) ^ 3 =
                48 * vZ ^ 6 + 5140 * vZ ^ 5 + 223388 * vZ ^ 4 + 4990960 * vZ ^ 3 +
                59334176 * vZ ^ 2 + 342233360 * vZ + 672617184 := by
              dsimp only [c0, c1, c2]; rw [hdZ_eq]; ring
            rw [hid]; positivity
          linarith
        · have hparZ : (par : ℤ) = 1 := by exact_mod_cast hpar1
          set c0 : ℤ := 48 * (d : ℤ) ^ 6 - 1164 * (d : ℤ) ^ 5 + 6500 * (d : ℤ) ^ 4 -
            4710 * (d : ℤ) ^ 3 - 52550 * (d : ℤ) ^ 2 + 129906 * (d : ℤ) - 45238
          set c1 : ℤ := -48 * (d : ℤ) ^ 4 + 826 * (d : ℤ) ^ 3 - 7522 * (d : ℤ) ^ 2 +
            26614 * (d : ℤ) - 25258
          set c2 : ℤ := -4 * (21 * (d : ℤ) ^ 2 - 176 * (d : ℤ) + 394)
          have h125 : 125 * Pfull = c0 + c1 * tZ + c2 * tZ ^ 2 - 24 * tZ ^ 3 := by
            dsimp only [Pfull, c0, c1, c2]; rw [hS8_eq, hrZ, hparZ]
            linear_combination
              (-24 * (5 * (b : ℤ)) ^ 2 + (5 * (b : ℤ)) * (60 * (d : ℤ) ^ 2 - 160 * (d : ℤ) - 280 - 48 * ((d : ℤ) - 3) ^ 2 - 24 * tZ) +
               (-550 * (d : ℤ) ^ 3 + 3150 * (d : ℤ) ^ 2 - 5450 * (d : ℤ) + 8150) +
               (60 * (d : ℤ) ^ 2 - 160 * (d : ℤ) - 280) * (2 * ((d : ℤ) - 3) ^ 2 + tZ) -
               24 * (2 * ((d : ℤ) - 3) ^ 2 + tZ) ^ 2) * h5b_eq
          have hc1_neg : c1 ≤ 0 := by
            have hid : -c1 = 48 * vZ ^ 4 + 3398 * vZ ^ 3 + 92398 * vZ ^ 2 + 1149418 * vZ + 5529438 := by
              dsimp only [c1]; rw [hdZ_eq]; ring
            have : (0 : ℤ) ≤ -c1 := by rw [hid]; positivity
            linarith
          have hc2_neg : c2 ≤ 0 := by
            have hid : -c2 = 84 * vZ ^ 2 + 2992 * vZ + 26744 := by
              dsimp only [c2]; rw [hdZ_eq]; ring
            have : (0 : ℤ) ≤ -c2 := by rw [hid]; positivity
            linarith
          have ht1 : c1 * (4 * (d : ℤ) - 11) ≤ c1 * tZ := mul_le_mul_of_nonpos_left htZhi hc1_neg
          have ht2 : c2 * (4 * (d : ℤ) - 11) ^ 2 ≤ c2 * tZ ^ 2 :=
            mul_le_mul_of_nonpos_left (pow_le_pow_left₀ htZ0 htZhi 2) hc2_neg
          have ht3 : -24 * (4 * (d : ℤ) - 11) ^ 3 ≤ -24 * tZ ^ 3 :=
            mul_le_mul_of_nonpos_left (pow_le_pow_left₀ htZ0 htZhi 3) (by decide : (-24 : ℤ) ≤ 0)
          have hend : 0 < c0 + c1 * (4 * (d : ℤ) - 11) + c2 * (4 * (d : ℤ) - 11) ^ 2 -
              24 * (4 * (d : ℤ) - 11) ^ 3 := by
            have hid : c0 + c1 * (4 * (d : ℤ) - 11) + c2 * (4 * (d : ℤ) - 11) ^ 2 -
                24 * (4 * (d : ℤ) - 11) ^ 3 =
                48 * vZ ^ 6 + 4980 * vZ ^ 5 + 208308 * vZ ^ 4 + 4423220 * vZ ^ 3 +
                48664156 * vZ ^ 2 + 242158520 * vZ + 298009464 := by
              dsimp only [c0, c1, c2]; rw [hdZ_eq]; ring
            rw [hid]; positivity
          linarith
      have hnat_m1 : (b - 2) * r * (r + b - 4) <
          2 * (r - 1) * ∑ t ∈ range (m₁ + 1), superBonus r b d bill m₀ m₁ t := by
        have hZ : (((b - 2) * r * (r + b - 4) : ℕ) : ℤ) <
            ((2 * (r - 1) * ∑ t ∈ range (m₁ + 1), superBonus r b d bill m₀ m₁ t : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub (by omega : 2 ≤ b), Nat.cast_sub (by omega : 4 ≤ r + b),
            Nat.cast_sub (by omega : 1 ≤ r)]
          linarith
        exact_mod_cast hZ
      have := Nat.mul_le_mul_left (2 * (r - 1)) hsub_sum
      omega

/-- **Theorem 1(1) — Exact `SuperRelV` Diagonal Monotonicity Step (ZERO `- 1` Error, ZERO `+ 1` Exception!):**
On any clean `b`-layer system `B 1 .. B b` (`q = 2 * b`, `r = q + Δ`, `|B i| ∈ {r - 1, r}`,
no non-drop fan layer `(B j ∩ fanNDelta).card ≤ q` when `|B (j + 1)| = r`), given ANY `d`
passing the `super_relV_h_eq_d_sum` contradiction for `1 ≤ k ≤ b - 2`:
for EVERY `x ∈ V`, EVERY `2 ≤ j ≤ b`, and EVERY `1 ≤ s ≤ b - 1`:
`min (B j ∩ revPuncture D V x s).card (r - d) ≤ (B (j - 1) ∩ revPuncture D V x (s + 1)).card`! -/
theorem diag_mono_super_relV_h_eq_d
    {D : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {q Δ b d x j s : ℕ}
    (free : QFree D V q) (hq4 : 4 ≤ q) (hb_eq : 2 * b = q)
    (hΔ1 : 1 ≤ Δ) (hΔltq : Δ < q)
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (hdb : d ≤ b)
    (hj2 : 2 ≤ j) (hjb : j ≤ b) (hs1 : 1 ≤ s) (hsb : s ≤ b - 1)
    (sub : ∀ i, 1 ≤ i → i ≤ b → B i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ b → 1 ≤ i₂ → i₂ ≤ b → i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B)
    (hBlo : ∀ i, 1 ≤ i → i ≤ b → q + Δ - 1 ≤ (B i).card)
    (hBhi : ∀ i, 1 ≤ i → i ≤ b → (B i).card ≤ q + Δ)
    (hdeg : ∀ v ∈ V, q + Δ ≤ (outN D V v).card)
    (hno_nondrop : ∀ i, 1 ≤ i → i ≤ b - 1 → (B (i + 1)).card = q + Δ →
      (B i ∩ fanNDelta D V q Δ).card ≤ q)
    (hsuper_contra : ∀ k, 1 ≤ k → k ≤ b - 2 →
      ∀ (T T_target : Finset ℕ) (loss : ℕ),
        T ⊆ B (k + 1) → T_target ⊆ V → Disjoint T T_target →
        (∀ z ∈ T, outN D V z ⊆ (Icc 1 k).biUnion B ∪ T ∪ T_target) →
        d ≤ T.card → T_target.card + loss < q + Δ →
        (loss = 0 → q < T.card → (B (k + 1) ∩ fanNDelta D V q Δ).card ≤ q) → False) :
    min (B j ∩ revPuncture D V x s).card (q + Δ - d) ≤
      (B (j - 1) ∩ revPuncture D V x (s + 1)).card := by
  classical
  set r := q + Δ
  set S := B (j - 1) ∩ revPuncture D V x (s + 1)
  set T := B (j - 1) \ S
  set A := B j ∩ revPuncture D V x s
  by_contra hlt
  have hS_lt_A : S.card < A.card := by omega
  have hS_lt_R : S.card < r - d := by omega
  have hT_ge_d : d ≤ T.card := by
    have h1 := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := B (j - 1)) (s₂ := revPuncture D V x (s + 1)))
    have h2 := hBlo (j - 1) (by omega) (by omega)
    have hT_eq : (B (j - 1) \ (B (j - 1) ∩ revPuncture D V x (s + 1))).card = T.card := rfl
    have hS_eq : (B (j - 1) ∩ revPuncture D V x (s + 1)).card = S.card := rfl
    rw [hT_eq, hS_eq] at h1
    omega
  have hT_no_A : ∀ u ∈ T, ∀ y ∈ A, D u y ≠ true := by
    intro u hu y hy huy
    have huB : u ∈ B (j - 1) := (mem_sdiff.mp hu).1
    have huNotS : u ∉ S := (mem_sdiff.mp hu).2
    have huV : u ∈ V := sub (j - 1) (by omega) (by omega) huB
    have hyRev : y ∈ revPuncture D V x s := (mem_inter.mp hy).2
    have hxP : x ∈ puncture D V y s := (mem_filter.mp hyRev).2
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxP
    obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
    have hwk := bfs_depth m x hxm
    have hyV : y ∈ V := (mem_filter.mp hyRev).1
    have hxV : x ∈ V := puncture_sub hyV hxP
    have hwk_u : Walk D V u x (m + 1) := .step hyV huy hwk
    have hux : x ≠ u := by
      intro heq
      subst heq
      exact free x (m + 1) (by omega) (by omega) hwk_u
    have hxBall : x ∈ ball D V u (s + 1) := mem_ball.mpr ⟨hxV, m + 1, by omega, hwk_u⟩
    rw [ball_eq_insert_puncture huV (s + 1), mem_insert] at hxBall
    have hxP_u : x ∈ puncture D V u (s + 1) := hxBall.resolve_left hux
    exact huNotS (mem_inter.mpr ⟨huB, mem_filter.mpr ⟨huV, hxP_u⟩⟩)
  set T_target := S ∪ (B j \ A)
  have hT_disj_Tt : Disjoint T T_target := by
    refine disjoint_union_right.mpr ⟨disjoint_sdiff_self_left, ?_⟩
    exact (disj (j - 1) j (by omega) (by omega) (by omega) hjb (by omega)).mono sdiff_subset sdiff_subset
  have hTtv : T_target ⊆ V := union_subset
    (inter_subset_left.trans (sub (j - 1) (by omega) (by omega)))
    (sdiff_subset.trans (sub j (by omega) hjb))
  have hdisj_SA : Disjoint S (B j \ A) :=
    (disj (j - 1) j (by omega) (by omega) (by omega) hjb (by omega)).mono inter_subset_left sdiff_subset
  have hTt_card : T_target.card = S.card + (B j).card - A.card := by
    rw [card_union_of_disjoint hdisj_SA]
    have := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := B j) (s₂ := revPuncture D V x s))
    dsimp only [A] at this ⊢; omega
  have hBj_le : (B j).card ≤ r := hBhi j (by omega) hjb
  have hloss_short : T_target.card + (r - 1 - T_target.card) < r := by omega
  -- Note: if `T_target.card = r - 1`, then `(B j).card = r` and `A.card = S.card + 1`!
  have hnoFan_cond : r - 1 - T_target.card = 0 → q < T.card →
      (B (j - 1) ∩ fanNDelta D V q Δ).card ≤ q := by
    intro h0 _
    have hBj_eq : (B j).card = r := by omega
    have h1 := hno_nondrop (j - 1) (by omega) (by omega) (by simpa [show j - 1 + 1 = j by omega] using hBj_eq)
    exact h1
  -- Split `j = 2` vs `3 ≤ j ≤ b`:
  by_cases hj_eq2 : j = 2
  · subst hj_eq2
    have hT_cl : ∀ u ∈ T, outN D V u ⊆ T ∪ T_target := by
      intro u hu y hy
      have hu1 : u ∈ B 1 := (mem_sdiff.mp hu).1
      have hst := stepL 1 le_rfl (by omega) u hu1 hy
      obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hst
      obtain ⟨hc1, hc2⟩ := mem_Icc.mp hc
      rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
      · by_cases hyS : y ∈ S
        · exact mem_union_right _ (mem_union_left _ hyS)
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hyc, hyS⟩)
      · have hyNotA : y ∉ A := fun hyA => hT_no_A u hu y hyA (mem_outN.mp hy).2
        exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hyc, hyNotA⟩))
    have hT_deg : ∀ u ∈ T, r - T_target.card ≤ (outN D T u).card := by
      intro u hu
      have hsplit : outN D V u ⊆ outN D T u ∪ T_target := fun y hy => by
        rcases mem_union.mp (hT_cl u hu hy) with hyT | hyTt
        · exact mem_union_left _ (mem_outN.mpr ⟨hyT, (mem_outN.mp hy).2⟩)
        · exact mem_union_right _ hyTt
      have hc := (hdeg u (sub 1 le_rfl (by omega) (mem_sdiff.mp hu).1)).trans
        ((card_le_card hsplit).trans (card_union_le _ _))
      omega
    have hTV : T ⊆ V := sdiff_subset.trans (sub 1 le_rfl (by omega))
    have hTle : T.card ≤ r := (card_le_card sdiff_subset).trans (hBhi 1 le_rfl (by omega))
    by_cases hTt_lt : T_target.card + 1 < r
    · have hbig := above_diagonal_all (q := q) (r := 2) (by omega) D T (card_pos.mp (by omega))
        (fun u hu => by have := hT_deg u hu; omega) (free.mono_set hTV)
      omega
    · have hTt_eq : T_target.card = r - 1 := by omega
      have hnosink : ∀ u ∈ T, 1 ≤ (outN D T u).card := fun u hu => by have := hT_deg u hu; omega
      by_cases hTq : T.card ≤ q
      · obtain ⟨u, hu, hsk⟩ := exists_sink (free.mono_set hTV) (card_pos.mp (by omega)) hTq
        obtain ⟨y, hy⟩ := card_pos.mp (hnosink u hu)
        exact hsk y (mem_outN.mp hy).1 (mem_outN.mp hy).2
      · obtain ⟨N', hN'T, hN'fan⟩ := exists_minFanDelta_of_closed_sinkFree (by omega) (by omega)
          free hTV hTtv hT_disj_Tt (card_pos.mp (by omega)) hTle (by omega) hnosink hT_cl
          (fun u hu => hdeg u (hTV hu))
        have hsub_i : N' ⊆ B 1 ∩ fanNDelta D V q Δ := fun w hw =>
          mem_inter.mpr ⟨(mem_sdiff.mp (hN'T hw)).1, mem_fanNDelta hN'fan hw⟩
        have hc := (hN'fan.2.2.2.1).trans (card_le_card hsub_i)
        have hnf : (B 1 ∩ fanNDelta D V q Δ).card ≤ q := hnoFan_cond (by omega) (by omega)
        omega
  · -- `3 ≤ j ≤ b`: apply `hsuper_contra` with `k = j - 2 ∈ [1, b - 2]`!
    set k := j - 2
    have hk1 : 1 ≤ k := by dsimp only [k]; omega
    have hkb : k ≤ b - 2 := by dsimp only [k]; omega
    have hk1_eq : k + 1 = j - 1 := by dsimp only [k]; omega
    have hclosedT : ∀ z ∈ T, outN D V z ⊆ (Icc 1 k).biUnion B ∪ T ∪ T_target := by
      intro z hz y hy
      have hzB : z ∈ B (j - 1) := (mem_sdiff.mp hz).1
      have hst := stepL (j - 1) (by omega) (by omega) z hzB hy
      obtain ⟨c, hc, hyc⟩ := mem_biUnion.mp hst
      obtain ⟨hc1, hcj⟩ := mem_Icc.mp hc
      by_cases hck : c ≤ k
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨hc1, hck⟩, hyc⟩))
      · by_cases hcj1 : c = j - 1
        · have hyB : y ∈ B (j - 1) := hcj1 ▸ hyc
          by_cases hyS : y ∈ S
          · exact mem_union_right _ (mem_union_left _ hyS)
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨hyB, hyS⟩))
        · have hcj_eq : c = j := by omega
          have hyBj : y ∈ B j := hcj_eq ▸ hyc
          have hyNotA : y ∉ A := fun hyA => hT_no_A z hz y hyA (mem_outN.mp hy).2
          exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hyBj, hyNotA⟩))
    exact hsuper_contra k hk1 hkb T T_target (r - 1 - T_target.card)
      (by simpa [hk1_eq] using sdiff_subset) hTtv hT_disj_Tt hclosedT hT_ge_d hloss_short
      (by simpa [hk1_eq] using hnoFan_cond)

/-- **Theorem 1(2) — Zero-`+1`-Error Non-Compounding Telescoping & Exact Triangular Weighted Sum:**
Given any `c : ℕ → ℕ → ℕ` and `dL : ℕ → ℕ` satisfying:
- `c 1 (b - 1) = 0` (since `x ∉ P_D(v, b) → dist(B_1, x) ≥ b`),
- `c k b ≤ c k (b - 1) + dL k` and `c k b ≤ r` for all `1 ≤ k ≤ b`,
- `min (c (k' + 1) (b - 1)) R ≤ c k' b` for all `1 ≤ k' < b` (Theorem 1(1)!),
with `0 < R ≤ r` and `M_cap := (r : ℝ) / (R : ℝ)`:
1. For every `1 ≤ k ≤ b`: `(c k b : ℝ) ≤ M_cap * ∑ j' ∈ Icc 1 k, (dL j' : ℝ)` (**ZERO `+ 1` error!**), and
2. **Exact Triangular Sum:**
   `∑ k ∈ Icc 1 b, (c k b : ℝ) ≤ M_cap * ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) * (dL j' : ℝ)`! -/
theorem diag_mono_noncompounding {b r R : ℕ} {c : ℕ → ℕ → ℕ} {dL : ℕ → ℕ}
    (hb1 : 1 ≤ b) (hRpos : 0 < R) (hRr : R ≤ r)
    (hc1 : c 1 (b - 1) = 0)
    (hsplit : ∀ k, 1 ≤ k → k ≤ b → c k b ≤ c k (b - 1) + dL k)
    (hcap : ∀ k, 1 ≤ k → k ≤ b → c k b ≤ r)
    (hstep : ∀ k', 1 ≤ k' → k' < b → min (c (k' + 1) (b - 1)) R ≤ c k' b) :
    (∀ k, 1 ≤ k → k ≤ b →
      (c k b : ℝ) ≤ ((r : ℝ) / (R : ℝ)) * ∑ j' ∈ Icc 1 k, (dL j' : ℝ)) ∧
    (∑ k ∈ Icc 1 b, (c k b : ℝ) ≤
      ((r : ℝ) / (R : ℝ)) * ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) * (dL j' : ℝ)) := by
  have hMge1 : (1 : ℝ) ≤ (r : ℝ) / (R : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr hRpos)).mpr (by exact_mod_cast hRr)
  have hpt : ∀ k, 1 ≤ k → k ≤ b →
      (c k b : ℝ) ≤ ((r : ℝ) / (R : ℝ)) * ∑ j' ∈ Icc 1 k, (dL j' : ℝ) := by
    intro k hk1 hkb
    -- Either `c (k' + 1) (b - 1) ≤ R` for all `1 ≤ k' < k` (clean telescope without `M_cap`),
    -- or let `k₀` be the smallest index `1 ≤ k₀ < k` with `R < c (k₀ + 1) (b - 1)`!
    have htelescope : ∀ m, 1 ≤ m → m ≤ k →
        (∀ j, 1 ≤ j → j < m → c (j + 1) (b - 1) ≤ R) →
        c m b ≤ ∑ j' ∈ Icc 1 m, dL j' := by
      intro m hm1 hmk hall
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm'0 : m' = 0
        · subst hm'0
          have h1 := hsplit 1 le_rfl (by omega)
          rw [hc1, zero_add] at h1
          simpa [Icc_self] using h1
        · have hprev := ih (by omega) (by omega) (fun j hj1 hjm => hall j hj1 (by omega))
          have hst := hstep m' (by omega) (by omega)
          have hleR := hall m' (by omega) (by omega)
          have hcm : c (m' + 1) (b - 1) ≤ c m' b := by omega
          have hsp := hsplit (m' + 1) (by omega) (by omega)
          rw [sum_Icc_succ_top (by omega : 1 ≤ m' + 1)]
          omega
    by_cases hall : ∀ j, 1 ≤ j → j < k → c (j + 1) (b - 1) ≤ R
    · have h1 : (c k b : ℝ) ≤ ∑ j' ∈ Icc 1 k, (dL j' : ℝ) := by
        exact_mod_cast htelescope k hk1 le_rfl hall
      have hnn : 0 ≤ ∑ j' ∈ Icc 1 k, (dL j' : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      nlinarith
    · push Not at hall
      have hex : ∃ j, 1 ≤ j ∧ j < k ∧ R < c (j + 1) (b - 1) := hall
      classical
      let k₀ := Nat.find hex
      have hk0_spec : 1 ≤ k₀ ∧ k₀ < k ∧ R < c (k₀ + 1) (b - 1) := Nat.find_spec hex
      have hk0_min : ∀ j, 1 ≤ j → j < k₀ → c (j + 1) (b - 1) ≤ R := fun j hj1 hjk0 => by
        by_contra hgt
        exact Nat.find_min hex hjk0 ⟨hj1, by omega, by omega⟩
      have htel0 : c k₀ b ≤ ∑ j' ∈ Icc 1 k₀, dL j' :=
        htelescope k₀ hk0_spec.1 (by omega) hk0_min
      have hst0 := hstep k₀ hk0_spec.1 (by omega)
      have hR_le_sum : R ≤ ∑ j' ∈ Icc 1 k, dL j' := by
        have hsub : ∑ j' ∈ Icc 1 k₀, dL j' ≤ ∑ j' ∈ Icc 1 k, dL j' :=
          sum_le_sum_of_subset (Icc_subset_Icc_right (by omega))
        omega
      have hR_le_R : (R : ℝ) ≤ ∑ j' ∈ Icc 1 k, (dL j' : ℝ) := by exact_mod_cast hR_le_sum
      have hck_le : (c k b : ℝ) ≤ (r : ℝ) := by exact_mod_cast hcap k hk1 hkb
      have hRposR : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hRpos
      calc (c k b : ℝ) ≤ (r : ℝ) := hck_le
        _ = ((r : ℝ) / (R : ℝ)) * (R : ℝ) := by field_simp [hRposR.ne']
        _ ≤ ((r : ℝ) / (R : ℝ)) * ∑ j' ∈ Icc 1 k, (dL j' : ℝ) :=
            mul_le_mul_of_nonneg_left hR_le_R (by positivity)
  refine ⟨hpt, ?_⟩
  calc ∑ k ∈ Icc 1 b, (c k b : ℝ)
      ≤ ∑ k ∈ Icc 1 b, ((r : ℝ) / (R : ℝ)) * ∑ j' ∈ Icc 1 k, (dL j' : ℝ) :=
        sum_le_sum fun k hk => hpt k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    _ = ((r : ℝ) / (R : ℝ)) * ∑ k ∈ Icc 1 b, ∑ j' ∈ Icc 1 k, (dL j' : ℝ) := by rw [← mul_sum]
    _ = ((r : ℝ) / (R : ℝ)) * ∑ j' ∈ Icc 1 b, ((b - j' + 1 : ℕ) : ℝ) * (dL j' : ℝ) := by
        congr 1
        have hrew : ∀ k ∈ Icc 1 b, ∑ j' ∈ Icc 1 k, (dL j' : ℝ) =
            ∑ j' ∈ Icc 1 b, if j' ≤ k then (dL j' : ℝ) else 0 := fun k hk => by
          rw [← sum_filter]
          congr 1; ext j'; simp only [mem_Icc, mem_filter]; have := (mem_Icc.mp hk).2; omega
        rw [sum_congr rfl hrew, sum_comm]
        refine sum_congr rfl fun j' hj' => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        congr 1
        have hfilt : (Icc 1 b).filter (fun k => j' ≤ k) = Icc j' b := by
          ext k; simp only [mem_filter, mem_Icc]; have := (mem_Icc.mp hj').1; omega
        rw [hfilt, Nat.card_Icc, show b + 1 - j' = b - j' + 1 by have := (mem_Icc.mp hj').2; omega]

/-! ### 3. Theorem 2 — `Mini-Gap B-In`: 12-Line `q`-Freeness Double-Counting & Markov Bound -/

/-- Exact layer index of `u` inside a disjoint `b`-layer system `B 1 .. B b` (`0` outside). -/
noncomputable def layerIdx (B : ℕ → Finset ℕ) (b u : ℕ) : ℕ := by
  classical exact ∑ j ∈ Icc 1 b, if u ∈ B j then j else 0

theorem layerIdx_eq {B : ℕ → Finset ℕ} {b j u : ℕ}
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ b → 1 ≤ i₂ → i₂ ≤ b → i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (hj1 : 1 ≤ j) (hjb : j ≤ b) (hu : u ∈ B j) : layerIdx B b u = j := by
  classical
  unfold layerIdx
  rw [sum_eq_single j]
  · exact ite_eq_left hu
  · intro i hi hij
    rw [ite_eq_right (fun hui => disjoint_left.mp (disj j i hj1 hjb (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 hij.symm) hu hui)]
  · intro hnot; exact (hnot (mem_Icc.mpr ⟨hj1, hjb⟩)).elim

/-- Exact BFS distance of `x ∈ puncture D V u b` from `u` (`0` outside). -/
noncomputable def bfsDist (D : CH.Digraph) (V : Finset ℕ) (u b x : ℕ) : ℕ := by
  classical exact ∑ s ∈ Icc 1 b, if x ∈ bfs D V u s then s else 0

theorem bfsDist_eq {D : CH.Digraph} {V : Finset ℕ} {u b s x : ℕ}
    (hs1 : 1 ≤ s) (hsb : s ≤ b) (hx : x ∈ bfs D V u s) : bfsDist D V u b x = s := by
  classical
  unfold bfsDist
  rw [sum_eq_single s]
  · exact ite_eq_left hx
  · intro t _ hts
    rw [ite_eq_right (fun hxt => disjoint_left.mp (bfs_disj s t hts.symm) hx hxt)]
  · intro hnot; exact (hnot (mem_Icc.mpr ⟨hs1, hsb⟩)).elim

/-- **Exact Layer-Deficit Monotonicity (`err_k_max_at_zero`):**
For ANY `δ : ℕ → ℕ` with `δ j ∈ {0, 1}` (`1 ≤ j ≤ b`), `1 ≤ k ≤ b`, `1 ≤ r`:
setting `A_sz := ∑ j ∈ Icc 1 k, (r - δ j)` and `B_sz := ∑ j ∈ Icc (k + 1) b, (r - δ j)`,
the deficit functional `2 * A_sz * B_sz + A_sz ^ 2 - 2 * ∑ j ∈ Icc 1 k, (r - δ j) * (b - j) * (r - 1)`
attains its exact global maximum at `δ ≡ 0`, bounded above by `k * r ^ 2 + (2 * k * b - k * (k + 1)) * r`! -/
theorem err_k_max_at_zero {b k r : ℕ} {δ : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ b) (hr1 : 1 ≤ r) (hδ : ∀ j, 1 ≤ j → j ≤ b → δ j ≤ 1) :
    let A_sz : ℤ := ∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ))
    let B_sz : ℤ := ∑ j ∈ Icc (k + 1) b, ((r : ℤ) - (δ j : ℤ))
    2 * A_sz * B_sz + A_sz ^ 2 -
      2 * ∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1) ≤
      (k : ℤ) * (r : ℤ) ^ 2 + (2 * (k : ℤ) * (b : ℤ) - (k : ℤ) * ((k : ℤ) + 1)) * (r : ℤ) := by
  intro A_sz B_sz
  set dA : ℤ := ∑ j ∈ Icc 1 k, (δ j : ℤ)
  set dB : ℤ := ∑ j ∈ Icc (k + 1) b, (δ j : ℤ)
  have hdA0 : 0 ≤ dA := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdB0 : 0 ≤ dB := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdA_le : dA ≤ (k : ℤ) := by
    calc dA = ∑ j ∈ Icc 1 k, (δ j : ℤ) := rfl
      _ ≤ ∑ _j ∈ Icc 1 k, (1 : ℤ) := sum_le_sum fun j hj => by
          exact_mod_cast hδ j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
      _ = (k : ℤ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, show k + 1 - 1 = k by omega]
  have hA_eq : A_sz = (k : ℤ) * (r : ℤ) - dA := by
    dsimp only [A_sz, dA]
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, show k + 1 - 1 = k by omega]
  have hB_eq : B_sz = ((b : ℤ) - (k : ℤ)) * (r : ℤ) - dB := by
    dsimp only [B_sz, dB]
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((b + 1 - (k + 1) : ℕ) : ℤ) = (b : ℤ) - (k : ℤ) := by
      have : b + 1 - (k + 1) = b - k := by omega
      rw [this, Nat.cast_sub hkb]
    rw [hcard]
  have hA_nn : 0 ≤ A_sz := by
    rw [hA_eq]; have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
    nlinarith
  have hsum_bj : 2 * ∑ j ∈ Icc 1 k, ((b : ℤ) - (j : ℤ)) =
      2 * (k : ℤ) * (b : ℤ) - (k : ℤ) * ((k : ℤ) + 1) := by
    have hsum_j_all : ∀ n : ℕ, 2 * ∑ j ∈ Icc 1 n, (j : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring
    have hsum_j := hsum_j_all k
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_sub, hsum_j]
    have : ((k + 1 - 1 : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [this]; ring
  have hsum_δbj : ∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ)) ≤ dA * (b : ℤ) := by
    calc ∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ))
        ≤ ∑ j ∈ Icc 1 k, (δ j : ℤ) * (b : ℤ) := sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (by have := (mem_Icc.mp hj).1; omega) (Nat.cast_nonneg _)
      _ = dA * (b : ℤ) := by rw [← sum_mul]
  have hsum_exp : 2 * ∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1) =
      (r : ℤ) * ((r : ℤ) - 1) * (2 * ∑ j ∈ Icc 1 k, ((b : ℤ) - (j : ℤ))) -
      2 * ((r : ℤ) - 1) * (∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ))) := by
    have hpt : ∀ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1) =
        (r : ℤ) * ((r : ℤ) - 1) * ((b : ℤ) - (j : ℤ)) -
        ((r : ℤ) - 1) * ((δ j : ℤ) * ((b : ℤ) - (j : ℤ))) := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  rw [hsum_exp, hsum_bj]
  have hhr : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
  have hdiff_dB : 2 * A_sz * B_sz + A_sz ^ 2 ≤
      2 * ((k : ℤ) * (r : ℤ) - dA) * (((b : ℤ) - (k : ℤ)) * (r : ℤ)) + ((k : ℤ) * (r : ℤ) - dA) ^ 2 := by
    rw [hA_eq, hB_eq]
    have : 0 ≤ 2 * ((k : ℤ) * (r : ℤ) - dA) * dB := mul_nonneg (mul_nonneg (by decide) (by linarith [hA_eq])) hdB0
    linarith
  have hdA_quad : 2 * ((r : ℤ) - 1) * (∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ))) ≤
      2 * ((r : ℤ) - 1) * (dA * (b : ℤ)) :=
    mul_le_mul_of_nonneg_left hsum_δbj (by linarith)
  -- Compare at `dB = 0`: the `dA` linear+quadratic term is `dA * (-2*b*r + dA + 2*b*(r-1)) = dA * (dA - 2*b) ≤ 0`!
  have hdA_neg : dA * (dA - 2 * (b : ℤ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdA0 (by have : (k : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr hkb; linarith)
  nlinarith

/-- Exact single-pass cut-difference lower bound (avoiding double-charging layer deficits `dA, dB`). -/
theorem cut_diff_lower_exact {b k r : ℕ} {δ : ℕ → ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ b) (hr1 : 1 ≤ r) (hδ : ∀ j, 1 ≤ j → j ≤ b → δ j ≤ 1) :
    let A_sz : ℤ := ∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ))
    let B_sz : ℤ := ∑ j ∈ Icc (k + 1) b, ((r : ℤ) - (δ j : ℤ))
    2 * (k : ℤ) * ((b : ℤ) - (k : ℤ)) * (r : ℤ) ^ 2 - 2 * (k : ℤ) * (r : ℤ) ^ 2 -
      2 * (3 * (k : ℤ) * (b : ℤ) - (k : ℤ) * (2 * (k : ℤ) + 1)) * (r : ℤ) ≤
      4 * (∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1)) -
        2 * A_sz * B_sz - 2 * A_sz ^ 2 := by
  intro A_sz B_sz
  set dA : ℤ := ∑ j ∈ Icc 1 k, (δ j : ℤ)
  set dB : ℤ := ∑ j ∈ Icc (k + 1) b, (δ j : ℤ)
  have hdA0 : 0 ≤ dA := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdB0 : 0 ≤ dB := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdA_le : dA ≤ (k : ℤ) := by
    calc dA = ∑ j ∈ Icc 1 k, (δ j : ℤ) := rfl
      _ ≤ ∑ _j ∈ Icc 1 k, (1 : ℤ) := sum_le_sum fun j hj => by
          exact_mod_cast hδ j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
      _ = (k : ℤ) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, show k + 1 - 1 = k by omega]
  have hdB_le : dB ≤ (b : ℤ) - (k : ℤ) := by
    calc dB = ∑ j ∈ Icc (k + 1) b, (δ j : ℤ) := rfl
      _ ≤ ∑ _j ∈ Icc (k + 1) b, (1 : ℤ) := sum_le_sum fun j hj => by
          exact_mod_cast hδ j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2
      _ = (b : ℤ) - (k : ℤ) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
            show b + 1 - (k + 1) = b - k by omega, Nat.cast_sub hkb]
  have hA_eq : A_sz = (k : ℤ) * (r : ℤ) - dA := by
    dsimp only [A_sz, dA]
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, show k + 1 - 1 = k by omega]
  have hB_eq : B_sz = ((b : ℤ) - (k : ℤ)) * (r : ℤ) - dB := by
    dsimp only [B_sz, dB]
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
    rw [show b + 1 - (k + 1) = b - k by omega, Nat.cast_sub hkb]
  have hsum_bj : 2 * ∑ j ∈ Icc 1 k, ((b : ℤ) - (j : ℤ)) =
      2 * (k : ℤ) * (b : ℤ) - (k : ℤ) * ((k : ℤ) + 1) := by
    have hsum_j_all : ∀ n : ℕ, 2 * ∑ j ∈ Icc 1 n, (j : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
      induction n with
      | zero => simp
      | succ m ih =>
        rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), mul_add, ih]; push_cast; ring
    have hsum_j := hsum_j_all k
    rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_sub, hsum_j]
    have : ((k + 1 - 1 : ℕ) : ℤ) = (k : ℤ) := by omega
    rw [this]; ring
  have hsum_δbj : ∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ)) ≤ dA * (b : ℤ) := by
    calc ∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ))
        ≤ ∑ j ∈ Icc 1 k, (δ j : ℤ) * (b : ℤ) := sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (by have := (mem_Icc.mp hj).1; omega) (Nat.cast_nonneg _)
      _ = dA * (b : ℤ) := by rw [← sum_mul]
  have hsum_exp : 4 * ∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1) =
      2 * (r : ℤ) * ((r : ℤ) - 1) * (2 * ∑ j ∈ Icc 1 k, ((b : ℤ) - (j : ℤ))) -
      4 * ((r : ℤ) - 1) * (∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ))) := by
    have hpt : ∀ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1) =
        (r : ℤ) * ((r : ℤ) - 1) * ((b : ℤ) - (j : ℤ)) -
        ((r : ℤ) - 1) * ((δ j : ℤ) * ((b : ℤ) - (j : ℤ))) := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, ← mul_sum]; ring
  have hhr : (1 : ℤ) ≤ (r : ℤ) := Nat.cast_le.mpr hr1
  have hkbZ : (k : ℤ) ≤ (b : ℤ) := Nat.cast_le.mpr hkb
  have hδ_mul : 4 * ((r : ℤ) - 1) * (∑ j ∈ Icc 1 k, (δ j : ℤ) * ((b : ℤ) - (j : ℤ))) ≤
      4 * ((r : ℤ) - 1) * (dA * (b : ℤ)) :=
    mul_le_mul_of_nonneg_left hsum_δbj (by linarith only [hhr])
  have hdiff :
      (2 * (r : ℤ) * ((r : ℤ) - 1) * (2 * (k : ℤ) * (b : ℤ) - (k : ℤ) * ((k : ℤ) + 1)) -
        4 * ((r : ℤ) - 1) * (dA * (b : ℤ)) -
        2 * ((k : ℤ) * (r : ℤ) - dA) * (((b : ℤ) - (k : ℤ)) * (r : ℤ) - dB) -
        2 * ((k : ℤ) * (r : ℤ) - dA) ^ 2) -
      (2 * (k : ℤ) * ((b : ℤ) - (k : ℤ)) * (r : ℤ) ^ 2 - 2 * (k : ℤ) * (r : ℤ) ^ 2 -
        2 * (3 * (k : ℤ) * (b : ℤ) - (k : ℤ) * (2 * (k : ℤ) + 1)) * (r : ℤ)) =
      2 * ((b : ℤ) - (k : ℤ)) * ((k : ℤ) - dA) * (r : ℤ) +
      2 * (k : ℤ) * dB * (r : ℤ) +
      2 * dA * (2 * (b : ℤ) - dA - dB) := by ring
  have ht1 : (0 : ℤ) ≤ 2 * ((b : ℤ) - (k : ℤ)) * ((k : ℤ) - dA) * (r : ℤ) :=
    mul_nonneg (mul_nonneg (by linarith only [hkbZ]) (by linarith only [hdA_le])) (by linarith only [hhr])
  have ht2 : (0 : ℤ) ≤ 2 * (k : ℤ) * dB * (r : ℤ) :=
    mul_nonneg (mul_nonneg (by omega) hdB0) (by linarith only [hhr])
  have ht3 : (0 : ℤ) ≤ 2 * dA * (2 * (b : ℤ) - dA - dB) :=
    mul_nonneg (by linarith only [hdA0]) (by have hb0 : (0 : ℤ) ≤ (b : ℤ) := Nat.cast_nonneg b; linarith only [hdA_le, hdB_le, hb0])
  rw [hsum_exp, hsum_bj, hA_eq, hB_eq]
  linarith only [hδ_mul, hdiff, ht1, ht2, ht3]

set_option maxHeartbeats 600000 in
/-- **Theorem 2(1–3) — Universal Ball-Delay & Joint Excess Double-Counting (`ball_double_count_short_long`):**
On ANY `q`-free `r`-out-regular digraph (`q = 2 * b`, `r = q + Δ`) and ANY clean `b`-layer ball
`P = (Icc 1 b).biUnion B` (`|B j| ∈ {r - 1, r}`, `stepL` closed on `1..b - 1`) with `RootStratified`
lower bound `m * (r - 1) ≤ (puncture D V u m).card`:
1. **Joint Long-Pair & Excess Bound (ZERO double-counting!):**
   `2 * S_long.card + 2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, ((puncture D V u (b - j)).card - (b - j) * (r - 1)) ≤ b * r ^ 2 + b ^ 2 * r`.
2. **Exact Cut-Antisymmetry Bound (every `1 ≤ k ≤ b - 1`):**
   `2 * (S_short ∩ (B_k ×ˢ A_k)).card ≤ k * r ^ 2 + (2 * k * b - k ^ 2) * r`.
3. **Exact Joint Long-Pair + Forward-Delay Bound (Zero Double-Counting!):**
   `6 * b * S_long.card + 6 * ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2) ≤ 6 * b ^ 2 * r ^ 2 + 7 * b ^ 3 * r`! -/
theorem ball_double_count_short_long
    {D : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {q b r : ℕ}
    (free : QFree D V q) (hb1 : 1 ≤ b) (hb_eq : 2 * b = q) (hr1 : 1 ≤ r)
    (sub : ∀ i, 1 ≤ i → i ≤ b → B i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ b → 1 ≤ i₂ → i₂ ≤ b → i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B)
    (hBlo : ∀ i, 1 ≤ i → i ≤ b → r - 1 ≤ (B i).card)
    (hBhi : ∀ i, 1 ≤ i → i ≤ b → (B i).card ≤ r)
    (hlow_rs : ∀ u ∈ (Icc 1 b).biUnion B, ∀ m, m ≤ b → m * (r - 1) ≤ (puncture D V u m).card) :
    let P := (Icc 1 b).biUnion B
    let S_short := (P ×ˢ P).filter (fun p => p.2 ∈ puncture D V p.1 (b - layerIdx B b p.1))
    let S_long := (P ×ˢ P).filter (fun p =>
      p.2 ∈ puncture D V p.1 b ∧ p.2 ∉ puncture D V p.1 (b - layerIdx B b p.1))
    (2 * S_long.card +
        2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, ((puncture D V u (b - j)).card - (b - j) * (r - 1)) ≤
      b * r ^ 2 + b ^ 2 * r) ∧
    (∀ k, 1 ≤ k → k ≤ b - 1 →
      2 * (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card ≤
        k * r ^ 2 + (2 * k * b - k ^ 2) * r) ∧
    (6 * b * S_long.card +
        6 * ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2) ≤
      6 * b ^ 2 * r ^ 2 + 7 * b ^ 3 * r) := by
  classical
  intro P S_short S_long
  have hPV : P ⊆ V := biUnion_subset.mpr fun i hi => sub i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  -- Key property 1: For `u ∈ B j`, `puncture D V u (b - j) ⊆ P` and `layerIdx x ≤ j + bfsDist u x`!
  have hpunc_in_P : ∀ j, 1 ≤ j → j ≤ b → ∀ u ∈ B j, puncture D V u (b - j) ⊆ P := by
    intro j hj1 hjb u hu x hx
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
    obtain ⟨hm1, hmbj⟩ := mem_Icc.mp hm
    have hwk := bfs_depth m x hxm
    have hu_in : u ∈ (Icc 1 j).biUnion B := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hu⟩
    have hx_in := (walk_in_layers_rb (k := b - 1) stepL m j u x hj1 (by omega) hu_in hwk).1
    obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx_in
    exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hxc⟩
  have htri_idx : ∀ p ∈ S_short, layerIdx B b p.2 ≤ layerIdx B b p.1 + bfsDist D V p.1 b p.2 := by
    intro ⟨u, x⟩ hp
    obtain ⟨huxP, hxp⟩ := mem_filter.mp hp
    obtain ⟨huP, hxP⟩ := mem_product.mp huxP
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huP
    obtain ⟨hj1, hjb⟩ := mem_Icc.mp hj
    have hlu : layerIdx B b u = j := layerIdx_eq disj hj1 hjb huj
    rw [hlu] at hxp ⊢
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
    obtain ⟨hm1, hmbj⟩ := mem_Icc.mp hm
    have hdist : bfsDist D V u b x = m := bfsDist_eq hm1 (by omega) hxm
    rw [hdist]
    have hwk := bfs_depth m x hxm
    have hu_in : u ∈ (Icc 1 j).biUnion B := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, huj⟩
    have hx_in := (walk_in_layers_rb (k := b - 1) stepL m j u x hj1 (by omega) hu_in hwk).1
    obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx_in
    have hlx : layerIdx B b x = c := layerIdx_eq disj (mem_Icc.mp hc).1 (by have := (mem_Icc.mp hc).2; omega) hxc
    rw [hlx]; exact (mem_Icc.mp hc).2
  -- Key property 2: Antisymmetry of `R_b := {(u, x) ∈ P ×ˢ P | x ∈ puncture D V u b}` (`q = 2 * b`)!
  let Rb := (P ×ˢ P).filter (fun p => p.2 ∈ puncture D V p.1 b)
  have hRb_antisym : ∀ u x, (u, x) ∈ Rb → (x, u) ∉ Rb := by
    intro u x h1 h2
    obtain ⟨_, hx1⟩ := mem_filter.mp h1
    obtain ⟨_, hu2⟩ := mem_filter.mp h2
    obtain ⟨m1, hm1, hxm1⟩ := mem_biUnion.mp hx1
    obtain ⟨m2, hm2, hum2⟩ := mem_biUnion.mp hu2
    exact free u (m1 + m2) (by have := (mem_Icc.mp hm1).1; have := (mem_Icc.mp hm2).1; omega)
      (by have := (mem_Icc.mp hm1).2; have := (mem_Icc.mp hm2).2; omega)
      ((bfs_depth m1 x hxm1).append (bfs_depth m2 u hum2))
  have hRb_anti_AA : ∀ A : Finset ℕ, 2 * (Rb ∩ (A ×ˢ A)).card ≤ A.card * A.card := by
    intro A
    let S1 := Rb ∩ (A ×ˢ A)
    let S2 := S1.image Prod.swap
    have hdisj12 : Disjoint S1 S2 := disjoint_left.mpr fun ⟨u, x⟩ h1 h2 => by
      obtain ⟨⟨a, c⟩, hac, heq⟩ := mem_image.mp h2
      have huc : u = c := congrArg Prod.fst heq.symm
      have hxa : x = a := congrArg Prod.snd heq.symm
      subst huc; subst hxa
      exact hRb_antisym u x (mem_inter.mp h1).1 (mem_inter.mp hac).1
    have hsub12 : S1 ∪ S2 ⊆ A ×ˢ A := union_subset inter_subset_right fun ⟨u, x⟩ h => by
      obtain ⟨⟨a, c⟩, hac, heq⟩ := mem_image.mp h
      obtain ⟨ha, hc⟩ := mem_product.mp (mem_inter.mp hac).2
      have huc : u = c := congrArg Prod.fst heq.symm
      have hxa : x = a := congrArg Prod.snd heq.symm
      exact mem_product.mpr ⟨huc ▸ hc, hxa ▸ ha⟩
    have hc := card_le_card hsub12
    rw [card_union_of_disjoint hdisj12, card_image_of_injective _ Prod.swap_injective, card_product] at hc
    dsimp only [S1] at hc
    omega
  have hRb_anti_AB : ∀ A C : Finset ℕ, Disjoint A C →
      (Rb ∩ (A ×ˢ C)).card + (Rb ∩ (C ×ˢ A)).card ≤ A.card * C.card := by
    intro A C _
    let S1 := Rb ∩ (A ×ˢ C)
    let S2 := (Rb ∩ (C ×ˢ A)).image Prod.swap
    have hdisj12 : Disjoint S1 S2 := disjoint_left.mpr fun ⟨u, x⟩ h1 h2 => by
      obtain ⟨⟨a, c⟩, hac, heq⟩ := mem_image.mp h2
      have huc : u = c := congrArg Prod.fst heq.symm
      have hxa : x = a := congrArg Prod.snd heq.symm
      subst huc; subst hxa
      exact hRb_antisym u x (mem_inter.mp h1).1 (mem_inter.mp hac).1
    have hsub12 : S1 ∪ S2 ⊆ A ×ˢ C := union_subset inter_subset_right fun ⟨u, x⟩ h => by
      obtain ⟨⟨a, c⟩, hac, heq⟩ := mem_image.mp h
      obtain ⟨ha, hc⟩ := mem_product.mp (mem_inter.mp hac).2
      have huc : u = c := congrArg Prod.fst heq.symm
      have hxa : x = a := congrArg Prod.snd heq.symm
      exact mem_product.mpr ⟨huc ▸ hc, hxa ▸ ha⟩
    have hc := card_le_card hsub12
    rw [card_union_of_disjoint hdisj12, card_image_of_injective _ Prod.swap_injective, card_product] at hc
    exact hc
  -- Key property 3: `S_short ⊆ Rb`, `S_long ⊆ Rb`, `Disjoint S_short S_long`, and exact fiber count of `S_short`!
  have hSshort_sub : S_short ⊆ Rb := fun ⟨u, x⟩ hp => by
    obtain ⟨hux, hxp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hux, puncture_mono (Nat.sub_le b _) hxp⟩
  have hSlong_sub : S_long ⊆ Rb := fun ⟨u, x⟩ hp => by
    obtain ⟨hux, hxp, _⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hux, hxp⟩
  have hdisj_SL : Disjoint S_short S_long := disjoint_left.mpr fun p h1 h2 =>
    (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
  have hshort_card_Ak : ∀ k, 1 ≤ k → k ≤ b →
      (S_short ∩ (((Icc 1 k).biUnion B) ×ˢ P)).card =
        ∑ j ∈ Icc 1 k, ∑ u ∈ B j, (puncture D V u (b - j)).card := by
    intro k hk1 hkb
    let Ak := (Icc 1 k).biUnion B
    have hdisj_k : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) B := fun i₁ hi₁ i₂ hi₂ hne =>
      disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
        (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
    have hfib : (S_short ∩ (Ak ×ˢ P)).card =
        ∑ u ∈ Ak, (P.filter (fun x => x ∈ puncture D V u (b - layerIdx B b u))).card := by
      have heq : S_short ∩ (Ak ×ˢ P) =
          (Ak.sigma (fun u => P.filter (fun x => x ∈ puncture D V u (b - layerIdx B b u)))).map
            ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩ := by
        ext ⟨u, x⟩
        simp only [mem_inter, mem_filter, mem_product, mem_map, mem_sigma, S_short]
        constructor
        · rintro ⟨⟨⟨_, hxP⟩, hxp⟩, huA, _⟩
          exact ⟨⟨u, x⟩, ⟨huA, hxP, hxp⟩, rfl⟩
        · rintro ⟨⟨u', x'⟩, ⟨huA, hxP, hxp⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have huP : u' ∈ P := by
            obtain ⟨i, hi, hui⟩ := mem_biUnion.mp huA
            exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1, by have := (mem_Icc.mp hi).2; omega⟩, hui⟩
          exact ⟨⟨⟨huP, hxP⟩, hxp⟩, huA, hxP⟩
      rw [heq, card_map, card_sigma]
    rw [hfib, sum_biUnion hdisj_k]
    refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => ?_
    rw [layerIdx_eq disj (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hu]
    congr 1; ext x; simp only [mem_filter, and_iff_right_iff_imp]
    exact fun hx => hpunc_in_P j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) u hu hx
  -- Key property 4: `err_k` bound for every `1 ≤ k ≤ b`!
  let δ : ℕ → ℕ := fun j => r - (B j).card
  have hδ : ∀ j, 1 ≤ j → j ≤ b → δ j ≤ 1 := fun j hj1 hjb => by
    have := hBlo j hj1 hjb; dsimp only [δ]; omega
  have hAk_card : ∀ k, 1 ≤ k → k ≤ b →
      (((Icc 1 k).biUnion B).card : ℤ) = ∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) := fun k _ hkb => by
    have hdj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) B := fun i₁ hi₁ i₂ hi₂ hne =>
      disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
        (mem_Icc.mp hi₂).1 (by have := (mem_Icc.mp hi₂).2; omega) hne
    rw [card_biUnion hdj, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hle := hBhi j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)
    dsimp only [δ]; rw [Nat.cast_sub hle]; ring
  have hBk_card : ∀ k, 1 ≤ k → k ≤ b →
      (((Icc (k + 1) b).biUnion B).card : ℤ) = ∑ j ∈ Icc (k + 1) b, ((r : ℤ) - (δ j : ℤ)) := fun k _ _ => by
    have hdj : Set.PairwiseDisjoint (Icc (k + 1) b : Set ℕ) B := fun i₁ hi₁ i₂ hi₂ hne =>
      disj i₁ i₂ (by have := (mem_Icc.mp hi₁).1; omega) (mem_Icc.mp hi₁).2
        (by have := (mem_Icc.mp hi₂).1; omega) (mem_Icc.mp hi₂).2 hne
    rw [card_biUnion hdj, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hle := hBhi j (by have := (mem_Icc.mp hj).1; omega) (mem_Icc.mp hj).2
    dsimp only [δ]; rw [Nat.cast_sub hle]; ring
  -- Helper: `2 * ∑_{j=1}^k ∑_{u ∈ B j} |P(u, b - j)|` lower bound via `RootStratified` + excess `E_u`:
  have hshort_low_k : ∀ k, 1 ≤ k → k ≤ b →
      (∑ j ∈ Icc 1 k, ((r : ℤ) - (δ j : ℤ)) * ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1)) +
      (∑ j ∈ Icc 1 k, ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ)) =
      ((S_short ∩ (((Icc 1 k).biUnion B) ×ˢ P)).card : ℤ) := by
    intro k hk1 hkb
    rw [hshort_card_Ak k hk1 hkb, Nat.cast_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj1 := (mem_Icc.mp hj).1
    have hjb : j ≤ b := by have := (mem_Icc.mp hj).2; omega
    rw [Nat.cast_sum]
    have hpt : ∀ u ∈ B j, (((puncture D V u (b - j)).card : ℤ)) =
        ((b : ℤ) - (j : ℤ)) * ((r : ℤ) - 1) +
        (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) := fun u hu => by
      have huP : u ∈ P := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hu⟩
      have hge := hlow_rs u huP (b - j) (Nat.sub_le b j)
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub hjb, Nat.cast_sub hr1]; ring
    rw [sum_congr rfl hpt, sum_add_distrib, sum_const, nsmul_eq_mul]
    have hBjZ : ((B j).card : ℤ) = (r : ℤ) - (δ j : ℤ) := by
      have := hBhi j hj1 hjb; dsimp only [δ]; rw [Nat.cast_sub this]; ring
    rw [hBjZ]; ring
  -- PART (1): Plug `k = b` (`A_b = P`, `B_b = ∅`)!
  have hpart1 : 2 * S_long.card +
      2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, ((puncture D V u (b - j)).card - (b - j) * (r - 1)) ≤
      b * r ^ 2 + b ^ 2 * r := by
    have hSL_le : 2 * S_short.card + 2 * S_long.card ≤ P.card * P.card := by
      have hsub : S_short ∪ S_long ⊆ Rb ∩ (P ×ˢ P) := union_subset
        (subset_inter hSshort_sub (filter_subset _ _))
        (subset_inter hSlong_sub (filter_subset _ _))
      have hc := (card_le_card hsub).trans (by
        have := hRb_anti_AA P; omega : (Rb ∩ (P ×ˢ P)).card ≤ P.card * P.card / 2)
      rw [card_union_of_disjoint hdisj_SL] at hc
      have := hRb_anti_AA P
      have hc2 := card_le_card hsub
      rw [card_union_of_disjoint hdisj_SL] at hc2
      omega
    have hSb_eq : S_short ∩ (P ×ˢ P) = S_short := inter_eq_left.mpr (filter_subset _ _)
    have hlow_b := hshort_low_k b hb1 le_rfl
    rw [hSb_eq] at hlow_b
    have herr_b := err_k_max_at_zero hb1 le_rfl hr1 hδ
    have hBb0 : ∑ j ∈ Icc (b + 1) b, ((r : ℤ) - (δ j : ℤ)) = 0 := by
      have hemp : Icc (b + 1) b = ∅ := Icc_eq_empty (by omega)
      rw [hemp, sum_empty]
    have hAb_eq := hAk_card b hb1 le_rfl
    have hSL_Z : 2 * (S_short.card : ℤ) + 2 * (S_long.card : ℤ) ≤ (P.card : ℤ) ^ 2 := by
      have h1 : ((2 * S_short.card + 2 * S_long.card : ℕ) : ℤ) ≤ ((P.card * P.card : ℕ) : ℤ) := by
        exact_mod_cast hSL_le
      push_cast at h1; linarith [sq (P.card : ℤ)]
    have hEb_eq : ∑ j ∈ Icc 1 b, ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) =
        ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) := by
      have heq : Icc 1 b = insert b (Icc 1 (b - 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [heq, sum_insert (by simp only [mem_Icc]; omega)]
      have h0 : ∑ u ∈ B b, (((puncture D V u (b - b)).card - (b - b) * (r - 1) : ℕ) : ℤ) = 0 := by
        refine sum_eq_zero fun u _ => ?_
        rw [Nat.sub_self, Nat.zero_mul, Nat.sub_zero]
        have hemp : puncture D V u 0 = ∅ := by unfold puncture; simp
        rw [hemp, card_empty]; rfl
      rw [h0, zero_add]
    have hZ : 2 * (S_long.card : ℤ) +
        2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) ≤
        (b : ℤ) * (r : ℤ) ^ 2 + (b : ℤ) ^ 2 * (r : ℤ) := by
      rw [hBb0] at herr_b
      rw [← hAb_eq] at herr_b
      have hbr_nn : (0 : ℤ) ≤ (b : ℤ) * (r : ℤ) := by positivity
      linarith
    have hcast : ((2 * S_long.card +
        2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, ((puncture D V u (b - j)).card - (b - j) * (r - 1)) : ℕ) : ℤ) ≤
        ((b * r ^ 2 + b ^ 2 * r : ℕ) : ℤ) := by
      push_cast; exact hZ
    exact_mod_cast hcast
  -- PART (2): Cut-antisymmetry bound for every `1 ≤ k ≤ b - 1` (plus exact cut-difference lower bound)!
  have hcut_both : ∀ k, 1 ≤ k → k ≤ b - 1 →
      let Ak := (Icc 1 k).biUnion B
      let Bk := (Icc (k + 1) b).biUnion B
      2 * ((S_short ∩ (Bk ×ˢ Ak)).card : ℤ) ≤
        (k : ℤ) * (r : ℤ) ^ 2 + (2 * (k : ℤ) * (b : ℤ) - (k : ℤ) * ((k : ℤ) + 1)) * (r : ℤ) ∧
      2 * (k : ℤ) * ((b : ℤ) - (k : ℤ)) * (r : ℤ) ^ 2 - 2 * (k : ℤ) * (r : ℤ) ^ 2 -
        2 * (3 * (k : ℤ) * (b : ℤ) - (k : ℤ) * (2 * (k : ℤ) + 1)) * (r : ℤ) ≤
        2 * (((S_short ∩ (Ak ×ˢ Bk)).card : ℤ) - ((S_short ∩ (Bk ×ˢ Ak)).card : ℤ)) := by
    intro k hk1 hkb Ak Bk
    have hdisjAB : Disjoint Ak Bk := disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨i₁, hi₁, hx₁⟩ := mem_biUnion.mp h1
      obtain ⟨i₂, hi₂, hx₂⟩ := mem_biUnion.mp h2
      exact disjoint_left.mp (disj i₁ i₂ (mem_Icc.mp hi₁).1 (by have := (mem_Icc.mp hi₁).2; omega)
        (by have := (mem_Icc.mp hi₂).1; omega) (mem_Icc.mp hi₂).2
        (by have := (mem_Icc.mp hi₁).2; have := (mem_Icc.mp hi₂).1; omega)) hx₁ hx₂
    have hP_eq : P = Ak ∪ Bk := by
      ext x; simp only [P, Ak, Bk, mem_biUnion, mem_union, mem_Icc]
      constructor
      · rintro ⟨i, ⟨hi1, hib⟩, hxi⟩
        by_cases hik : i ≤ k
        · exact Or.inl ⟨i, ⟨hi1, hik⟩, hxi⟩
        · exact Or.inr ⟨i, ⟨by omega, hib⟩, hxi⟩
      · rintro (⟨i, ⟨hi1, hik⟩, hxi⟩ | ⟨i, ⟨hik, hib⟩, hxi⟩)
        · exact ⟨i, ⟨hi1, by omega⟩, hxi⟩
        · exact ⟨i, ⟨by omega, hib⟩, hxi⟩
    have hsplit_AP : (S_short ∩ (Ak ×ˢ P)).card =
        (S_short ∩ (Ak ×ˢ Ak)).card + (S_short ∩ (Ak ×ˢ Bk)).card := by
      have hun : S_short ∩ (Ak ×ˢ P) = (S_short ∩ (Ak ×ˢ Ak)) ∪ (S_short ∩ (Ak ×ˢ Bk)) := by
        rw [hP_eq, product_union, inter_union_distrib_left]
      have hdj : Disjoint (S_short ∩ (Ak ×ˢ Ak)) (S_short ∩ (Ak ×ˢ Bk)) :=
        disjoint_left.mpr fun ⟨_, x⟩ h1 h2 =>
          disjoint_left.mp hdisjAB (mem_product.mp (mem_inter.mp h1).2).2 (mem_product.mp (mem_inter.mp h2).2).2
      rw [hun, card_union_of_disjoint hdj]
    have hAA_le : 2 * (S_short ∩ (Ak ×ˢ Ak)).card ≤ Ak.card * Ak.card :=
      (Nat.mul_le_mul_left 2 (card_le_card (inter_subset_inter hSshort_sub Subset.rfl))).trans (hRb_anti_AA Ak)
    have hAB_le : (S_short ∩ (Ak ×ˢ Bk)).card + (S_short ∩ (Bk ×ˢ Ak)).card ≤ Ak.card * Bk.card :=
      (Nat.add_le_add (card_le_card (inter_subset_inter hSshort_sub Subset.rfl))
        (card_le_card (inter_subset_inter hSshort_sub Subset.rfl))).trans (hRb_anti_AB Ak Bk hdisjAB)
    have hlow_k := hshort_low_k k hk1 (by omega)
    have herr_k := err_k_max_at_zero hk1 (by omega : k ≤ b) hr1 hδ
    rw [← hAk_card k hk1 (by omega), ← hBk_card k hk1 (by omega)] at herr_k
    have hdiff_k := cut_diff_lower_exact hk1 (by omega : k ≤ b) hr1 hδ
    rw [← hAk_card k hk1 (by omega), ← hBk_card k hk1 (by omega)] at hdiff_k
    have hE_nn : (0 : ℤ) ≤ ∑ j ∈ Icc 1 k, ∑ u ∈ B j,
        (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hsplit_Z : ((S_short ∩ (Ak ×ˢ P)).card : ℤ) =
        ((S_short ∩ (Ak ×ˢ Ak)).card : ℤ) + ((S_short ∩ (Ak ×ˢ Bk)).card : ℤ) := by
      exact_mod_cast hsplit_AP
    have hAA_Z : 2 * ((S_short ∩ (Ak ×ˢ Ak)).card : ℤ) ≤ (Ak.card : ℤ) ^ 2 := by
      have h1 : ((2 * (S_short ∩ (Ak ×ˢ Ak)).card : ℕ) : ℤ) ≤ ((Ak.card * Ak.card : ℕ) : ℤ) := by
        exact_mod_cast hAA_le
      push_cast at h1; linarith [sq (Ak.card : ℤ)]
    have hAB_Z : ((S_short ∩ (Ak ×ˢ Bk)).card : ℤ) + ((S_short ∩ (Bk ×ˢ Ak)).card : ℤ) ≤
        (Ak.card : ℤ) * (Bk.card : ℤ) := by exact_mod_cast hAB_le
    constructor
    · linarith only [hlow_k, herr_k, hE_nn, hsplit_Z, hAA_Z, hAB_Z]
    · linarith only [hlow_k, hdiff_k, hE_nn, hsplit_Z, hAA_Z, hAB_Z]
  have hpart2 : ∀ k, 1 ≤ k → k ≤ b - 1 →
      2 * (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card ≤
        k * r ^ 2 + (2 * k * b - k ^ 2) * r := by
    intro k hk1 hkb
    have h1 := (hcut_both k hk1 hkb).1
    have hZ : ((2 * (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card : ℕ) : ℤ) ≤
        ((k * r ^ 2 + (2 * k * b - k ^ 2) * r : ℕ) : ℤ) := by
      have hk2_le : k ^ 2 ≤ 2 * k * b := by
        rw [sq]; exact (Nat.mul_le_mul_left k (by omega : k ≤ 2 * b)).trans (by rw [Nat.mul_left_comm, Nat.mul_assoc])
      push_cast [Nat.cast_sub hk2_le]
      have hkr_nn : (0 : ℤ) ≤ (k : ℤ) * (r : ℤ) := by positivity
      linarith
    exact_mod_cast hZ
  -- PART (3): Exact Joint Long-Pair + Forward-Delay Bound (Zero Double-Counting!)
  have hpart3 : 6 * b * S_long.card +
      6 * ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2) ≤
      6 * b ^ 2 * r ^ 2 + 7 * b ^ 3 * r := by
    -- Cast delay sum to `ℤ`: `∑ ℓ = ∑ bfsDist - ∑ (layerIdx x - layerIdx u)`.
    have hdelay_Z : (∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℤ)) =
        (∑ p ∈ S_short, (bfsDist D V p.1 b p.2 : ℤ)) -
        (∑ p ∈ S_short, ((layerIdx B b p.2 : ℤ) - (layerIdx B b p.1 : ℤ))) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun p hp => ?_
      rw [Nat.cast_sub (by have := htri_idx p hp; omega)]; push_cast; ring
    -- Upper bound on `∑_{S_short} bfsDist` (keeping exact `(r - 1)` from Abel summation!):
    have hdist_ub : 6 * (∑ p ∈ S_short, (bfsDist D V p.1 b p.2 : ℤ)) ≤
        ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) +
        6 * (b : ℤ) * (∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ)) := by
      have hfib_dist : ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 : ℤ) =
          ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, ∑ x ∈ puncture D V u (b - j), (bfsDist D V u b x : ℤ) := by
        have hstep : ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 : ℤ) =
            ∑ u ∈ P, ∑ x ∈ P.filter (fun x => x ∈ puncture D V u (b - layerIdx B b u)),
              (bfsDist D V u b x : ℤ) := by
          rw [show S_short = (P ×ˢ P).filter (fun p => p.2 ∈ puncture D V p.1 (b - layerIdx B b p.1)) from rfl,
              sum_filter, sum_product]
          exact sum_congr rfl fun u _ => (sum_filter _ _).symm
        rw [hstep]
        have hdjP : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) B := fun i₁ hi₁ i₂ hi₂ hne =>
          disj i₁ i₂ (mem_Icc.mp hi₁).1 (mem_Icc.mp hi₁).2 (mem_Icc.mp hi₂).1 (mem_Icc.mp hi₂).2 hne
        rw [sum_biUnion hdjP]
        have heq_b : Icc 1 b = insert b (Icc 1 (b - 1)) := by
          ext j; simp only [mem_Icc, mem_insert]; omega
        rw [heq_b, sum_insert (by simp only [mem_Icc]; omega)]
        have hb0 : ∑ u ∈ B b, ∑ x ∈ P.filter (fun x => x ∈ puncture D V u (b - layerIdx B b u)),
            (bfsDist D V u b x : ℤ) = 0 := by
          refine sum_eq_zero fun u hu => ?_
          rw [layerIdx_eq disj hb1 le_rfl hu, Nat.sub_self]
          have hemp : puncture D V u 0 = ∅ := by unfold puncture; simp
          rw [hemp]; simp
        rw [hb0, zero_add]
        refine sum_congr rfl fun j hj => sum_congr rfl fun u hu => ?_
        rw [layerIdx_eq disj (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hu]
        have hfilt : P.filter (fun x => x ∈ puncture D V u (b - j)) = puncture D V u (b - j) := by
          ext x; simp only [mem_filter, and_iff_right_iff_imp]
          exact fun hx => hpunc_in_P j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) u hu hx
        rw [hfilt]
      have habel_u : ∀ m ≤ b, ∀ u ∈ P,
          2 * ∑ x ∈ puncture D V u m, (bfsDist D V u b x : ℤ) ≤
            (m : ℤ) * ((m : ℤ) + 1) * ((r : ℤ) - 1) +
            2 * (b : ℤ) * (((puncture D V u m).card - m * (r - 1) : ℕ) : ℤ) := by
        intro m hmb u huP
        have hdj_bfs : Set.PairwiseDisjoint (Icc 1 m : Set ℕ) (bfs D V u) := fun s₁ _ s₂ _ hne => bfs_disj s₁ s₂ hne
        have hsum_s : ∑ x ∈ puncture D V u m, (bfsDist D V u b x : ℤ) =
            ∑ s ∈ Icc 1 m, (s : ℤ) * ((bfs D V u s).card : ℤ) := by
          unfold puncture
          rw [sum_biUnion hdj_bfs]
          refine sum_congr rfl fun s hs => ?_
          have hpt : ∀ x ∈ bfs D V u s, (bfsDist D V u b x : ℤ) = (s : ℤ) := fun x hx => by
            rw [bfsDist_eq (mem_Icc.mp hs).1 (by have := (mem_Icc.mp hs).2; omega) hx]
          rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul, mul_comm]
        have habel_all : ∀ n : ℕ, ∑ s ∈ Icc 1 n, (s : ℤ) * ((bfs D V u s).card : ℤ) =
            (n : ℤ) * ((puncture D V u n).card : ℤ) -
            ∑ t ∈ Icc 1 (n - 1), ((puncture D V u t).card : ℤ) := fun n => by
          induction n with
          | zero => simp [puncture]
          | succ m' ih =>
            rw [sum_Icc_succ_top (by omega : 1 ≤ m' + 1), ih]
            have hpm : ((puncture D V u (m' + 1)).card : ℤ) =
                ((puncture D V u m').card : ℤ) + ((bfs D V u (m' + 1)).card : ℤ) := by
              have hcard : (puncture D V u (m' + 1)).card = (puncture D V u m').card + (bfs D V u (m' + 1)).card := by
                unfold puncture
                rw [card_biUnion (fun s₁ _ s₂ _ hne => bfs_disj s₁ s₂ hne),
                    card_biUnion (fun s₁ _ s₂ _ hne => bfs_disj s₁ s₂ hne),
                    sum_Icc_succ_top (by omega : 1 ≤ m' + 1)]
              exact_mod_cast hcard
            rcases Nat.eq_zero_or_pos m' with rfl | hm'p
            · simp [puncture]
            · rw [show m' + 1 - 1 = m' by omega]
              have hsplit_t : ∑ t ∈ Icc 1 m', ((puncture D V u t).card : ℤ) =
                  (∑ t ∈ Icc 1 (m' - 1), ((puncture D V u t).card : ℤ)) +
                  ((puncture D V u m').card : ℤ) := by
                conv_lhs => rw [show m' = (m' - 1) + 1 by omega]
                rw [sum_Icc_succ_top (by omega : 1 ≤ (m' - 1) + 1), show m' - 1 + 1 = m' by omega]
              rw [hsplit_t, hpm]
              push_cast; ring
        have habel_id := habel_all m
        have hlow_sum : ((m : ℤ) - 1) * (m : ℤ) * ((r : ℤ) - 1) ≤
            2 * ∑ t ∈ Icc 1 (m - 1), ((puncture D V u t).card : ℤ) := by
          have h1 : ∑ t ∈ Icc 1 (m - 1), (t : ℤ) * ((r : ℤ) - 1) ≤
              ∑ t ∈ Icc 1 (m - 1), ((puncture D V u t).card : ℤ) :=
            sum_le_sum fun t ht => by
              have hge := hlow_rs u huP t (by have := (mem_Icc.mp ht).2; omega)
              have hZ : ((t * (r - 1) : ℕ) : ℤ) ≤ ((puncture D V u t).card : ℤ) := by exact_mod_cast hge
              push_cast [Nat.cast_sub hr1] at hZ; exact hZ
          have h2 : 2 * ∑ t ∈ Icc 1 (m - 1), (t : ℤ) = ((m : ℤ) - 1) * (m : ℤ) := by
            rcases Nat.eq_zero_or_pos m with rfl | hmp
            · simp
            · have hrec : ∀ n : ℕ, 2 * ∑ t ∈ Icc 1 n, (t : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
                induction n with
                | zero => simp
                | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
              have := hrec (m - 1)
              rw [Nat.cast_sub hmp] at this; exact this.trans (by push_cast; ring)
          rw [← sum_mul] at h1
          have := mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 2)
          have h3 : 2 * ((∑ t ∈ Icc 1 (m - 1), (t : ℤ)) * ((r : ℤ) - 1)) =
              (2 * ∑ t ∈ Icc 1 (m - 1), (t : ℤ)) * ((r : ℤ) - 1) := by ring
          rw [h3, h2] at this; exact this
        have hpm_eq : ((puncture D V u m).card : ℤ) =
            (m : ℤ) * ((r : ℤ) - 1) + (((puncture D V u m).card - m * (r - 1) : ℕ) : ℤ) := by
          have hge := hlow_rs u huP m hmb
          rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub hr1]; ring
        rw [hsum_s, habel_id, hpm_eq]
        have hm_le_b : (m : ℤ) ≤ (b : ℤ) := by exact_mod_cast hmb
        have hE_nn : (0 : ℤ) ≤ (((puncture D V u m).card - m * (r - 1) : ℕ) : ℤ) := Nat.cast_nonneg _
        have h1 : (m : ℤ) * (((puncture D V u m).card - m * (r - 1) : ℕ) : ℤ) ≤
            (b : ℤ) * (((puncture D V u m).card - m * (r - 1) : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_right hm_le_b hE_nn
        have hid : 2 * ((m : ℤ) * ((m : ℤ) * ((r : ℤ) - 1))) - ((m : ℤ) - 1) * (m : ℤ) * ((r : ℤ) - 1) =
            (m : ℤ) * ((m : ℤ) + 1) * ((r : ℤ) - 1) := by ring
        linarith
      rw [hfib_dist]
      have hsum_j : 2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, ∑ x ∈ puncture D V u (b - j), (bfsDist D V u b x : ℤ) ≤
          ∑ j ∈ Icc 1 (b - 1), ((r : ℤ) * (((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) * ((r : ℤ) - 1)) +
            2 * (b : ℤ) * ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ)) := by
        rw [mul_sum]
        refine sum_le_sum fun j hj => ?_
        have hj1 := (mem_Icc.mp hj).1
        have hjb : j ≤ b := by have := (mem_Icc.mp hj).2; omega
        rw [mul_sum]
        calc ∑ u ∈ B j, 2 * ∑ x ∈ puncture D V u (b - j), (bfsDist D V u b x : ℤ)
            ≤ ∑ u ∈ B j, (((b - j : ℕ) : ℤ) * (((b - j : ℕ) : ℤ) + 1) * ((r : ℤ) - 1) +
                2 * (b : ℤ) * (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ)) :=
              sum_le_sum fun u hu => habel_u (b - j) (Nat.sub_le b j) u
                (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjb⟩, hu⟩)
          _ = ((B j).card : ℤ) * (((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) * ((r : ℤ) - 1)) +
              2 * (b : ℤ) * ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) := by
              rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, Nat.cast_sub hjb]
          _ ≤ (r : ℤ) * (((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) * ((r : ℤ) - 1)) +
              2 * (b : ℤ) * ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) := by
              have hBle : ((B j).card : ℤ) ≤ (r : ℤ) := by exact_mod_cast hBhi j hj1 hjb
              have hnn : (0 : ℤ) ≤ ((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) * ((r : ℤ) - 1) := by
                have : (j : ℤ) ≤ (b : ℤ) := by exact_mod_cast hjb
                have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
                positivity
              linarith [mul_le_mul_of_nonneg_right hBle hnn]
      have hcube_id : 3 * ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) =
          ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) := by
        have hre : ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) =
            ∑ m ∈ Icc 1 (b - 1), (m : ℤ) * ((m : ℤ) + 1) :=
          sum_bij (fun j _ => b - j) (fun j hj => mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).2; omega,
              by have := (mem_Icc.mp hj).1; omega⟩)
            (fun j₁ hj₁ j₂ hj₂ h => by have := (mem_Icc.mp hj₁).2; have := (mem_Icc.mp hj₂).2; omega)
            (fun m hm => ⟨b - m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).2; omega,
              by have := (mem_Icc.mp hm).1; omega⟩, by have := (mem_Icc.mp hm).2; omega⟩)
            (fun j hj => by rw [Nat.cast_sub (by have := (mem_Icc.mp hj).2; omega)])
        rw [hre]
        have hind : ∀ n : ℕ, 3 * ∑ m ∈ Icc 1 n, (m : ℤ) * ((m : ℤ) + 1) =
            (n : ℤ) * ((n : ℤ) + 1) * ((n : ℤ) + 2) := fun n => by
          induction n with
          | zero => simp
          | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
        have := hind (b - 1)
        rw [Nat.cast_sub hb1] at this; exact this.trans (by ring)
      rw [sum_add_distrib] at hsum_j
      have hE_pull : ∑ j ∈ Icc 1 (b - 1), 2 * (b : ℤ) * ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) =
          2 * (b : ℤ) * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j, (((puncture D V u (b - j)).card - (b - j) * (r - 1) : ℕ) : ℤ) :=
        (mul_sum _ _ _).symm
      rw [hE_pull] at hsum_j
      have hfac : 3 * ∑ j ∈ Icc 1 (b - 1), (r : ℤ) * (((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) * ((r : ℤ) - 1)) =
          ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) := by
        have h1 : ∑ j ∈ Icc 1 (b - 1), (r : ℤ) * (((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) * ((r : ℤ) - 1)) =
            (r : ℤ) * ((r : ℤ) - 1) * ∑ j ∈ Icc 1 (b - 1), ((b : ℤ) - (j : ℤ)) * (((b : ℤ) - (j : ℤ)) + 1) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
        rw [h1]; linear_combination (r : ℤ) * ((r : ℤ) - 1) * hcube_id
      linarith only [hsum_j, hfac]
    -- Lower bound on `∑_{S_short} (layerIdx x - layerIdx u)` via cut telescoping!
    have hcut_lb : ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) * (r : ℤ) ^ 2 -
        3 * ((b : ℤ) - 1) * (b : ℤ) * (r : ℤ) ^ 2 -
        (b : ℤ) * ((b : ℤ) - 1) * (5 * (b : ℤ) - 1) * (r : ℤ) ≤
        6 * ∑ p ∈ S_short, ((layerIdx B b p.2 : ℤ) - (layerIdx B b p.1 : ℤ)) := by
      have htele : ∑ p ∈ S_short, ((layerIdx B b p.2 : ℤ) - (layerIdx B b p.1 : ℤ)) =
          ∑ k ∈ Icc 1 (b - 1),
            (((S_short ∩ (((Icc 1 k).biUnion B) ×ˢ ((Icc (k + 1) b).biUnion B))).card : ℤ) -
             ((S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card : ℤ)) := by
        have hpt : ∀ p ∈ S_short, ((layerIdx B b p.2 : ℤ) - (layerIdx B b p.1 : ℤ)) =
            ∑ k ∈ Icc 1 (b - 1),
              ((if layerIdx B b p.1 ≤ k ∧ k < layerIdx B b p.2 then (1 : ℤ) else 0) -
               (if k < layerIdx B b p.1 ∧ layerIdx B b p.2 ≤ k then (1 : ℤ) else 0)) := by
          intro ⟨u, x⟩ hp
          obtain ⟨huP, hxP⟩ := mem_product.mp (mem_filter.mp hp).1
          obtain ⟨j1, hj1, huj⟩ := mem_biUnion.mp huP
          obtain ⟨j2, hj2, hxj⟩ := mem_biUnion.mp hxP
          rw [layerIdx_eq disj (mem_Icc.mp hj1).1 (mem_Icc.mp hj1).2 huj,
              layerIdx_eq disj (mem_Icc.mp hj2).1 (mem_Icc.mp hj2).2 hxj]
          have h1b := (mem_Icc.mp hj1).1; have h1e := (mem_Icc.mp hj1).2
          have h2b := (mem_Icc.mp hj2).1; have h2e := (mem_Icc.mp hj2).2
          rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
            mul_one, mul_one]
          by_cases hle : j1 ≤ j2
          · have hf1 : (Icc 1 (b - 1)).filter (fun k => j1 ≤ k ∧ k < j2) = Icc j1 (j2 - 1) := by
              ext k; simp only [mem_filter, mem_Icc]; omega
            have hf2 : (Icc 1 (b - 1)).filter (fun k => k < j1 ∧ j2 ≤ k) = ∅ := by
              ext k; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
            rw [hf1, hf2, card_empty, Nat.card_Icc]; push_cast
            have : j2 - 1 + 1 - j1 = j2 - j1 := by omega
            rw [this, Nat.cast_sub hle]; ring
          · have hf1 : (Icc 1 (b - 1)).filter (fun k => j1 ≤ k ∧ k < j2) = ∅ := by
              ext k; simp only [mem_filter, mem_Icc, notMem_empty, iff_false]; omega
            have hf2 : (Icc 1 (b - 1)).filter (fun k => k < j1 ∧ j2 ≤ k) = Icc j2 (j1 - 1) := by
              ext k; simp only [mem_filter, mem_Icc]; omega
            rw [hf1, hf2, card_empty, Nat.card_Icc]; push_cast
            have : j1 - 1 + 1 - j2 = j1 - j2 := by omega
            rw [this, Nat.cast_sub (by omega : j2 ≤ j1)]; ring
        rw [sum_congr rfl hpt, sum_comm]
        refine sum_congr rfl fun k hk => ?_
        rw [sum_sub_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_one]
        congr 3
        · ext ⟨u, x⟩
          simp only [mem_filter, mem_inter, mem_product]
          constructor
          · rintro ⟨hp, h1, h2⟩
            obtain ⟨huP, hxP⟩ := mem_product.mp (mem_filter.mp hp).1
            obtain ⟨j1, hj1, huj⟩ := mem_biUnion.mp huP
            obtain ⟨j2, hj2, hxj⟩ := mem_biUnion.mp hxP
            rw [layerIdx_eq disj (mem_Icc.mp hj1).1 (mem_Icc.mp hj1).2 huj] at h1
            rw [layerIdx_eq disj (mem_Icc.mp hj2).1 (mem_Icc.mp hj2).2 hxj] at h2
            exact ⟨hp, mem_biUnion.mpr ⟨j1, mem_Icc.mpr ⟨(mem_Icc.mp hj1).1, h1⟩, huj⟩,
              mem_biUnion.mpr ⟨j2, mem_Icc.mpr ⟨by omega, (mem_Icc.mp hj2).2⟩, hxj⟩⟩
          · rintro ⟨hp, huA, hxB⟩
            obtain ⟨j1, hj1, huj⟩ := mem_biUnion.mp huA
            obtain ⟨j2, hj2, hxj⟩ := mem_biUnion.mp hxB
            rw [layerIdx_eq disj (mem_Icc.mp hj1).1 (by have := (mem_Icc.mp hj1).2; have := (mem_Icc.mp hk).2; omega) huj,
                layerIdx_eq disj (by have := (mem_Icc.mp hj2).1; omega) (mem_Icc.mp hj2).2 hxj]
            exact ⟨hp, (mem_Icc.mp hj1).2, by have := (mem_Icc.mp hj2).1; omega⟩
        · ext ⟨u, x⟩
          simp only [mem_filter, mem_inter, mem_product]
          constructor
          · rintro ⟨hp, h1, h2⟩
            obtain ⟨huP, hxP⟩ := mem_product.mp (mem_filter.mp hp).1
            obtain ⟨j1, hj1, huj⟩ := mem_biUnion.mp huP
            obtain ⟨j2, hj2, hxj⟩ := mem_biUnion.mp hxP
            rw [layerIdx_eq disj (mem_Icc.mp hj1).1 (mem_Icc.mp hj1).2 huj] at h1
            rw [layerIdx_eq disj (mem_Icc.mp hj2).1 (mem_Icc.mp hj2).2 hxj] at h2
            exact ⟨hp, mem_biUnion.mpr ⟨j1, mem_Icc.mpr ⟨by omega, (mem_Icc.mp hj1).2⟩, huj⟩,
              mem_biUnion.mpr ⟨j2, mem_Icc.mpr ⟨(mem_Icc.mp hj2).1, h2⟩, hxj⟩⟩
          · rintro ⟨hp, huB, hxA⟩
            obtain ⟨j1, hj1, huj⟩ := mem_biUnion.mp huB
            obtain ⟨j2, hj2, hxj⟩ := mem_biUnion.mp hxA
            rw [layerIdx_eq disj (by have := (mem_Icc.mp hj1).1; omega) (mem_Icc.mp hj1).2 huj,
                layerIdx_eq disj (mem_Icc.mp hj2).1 (by have := (mem_Icc.mp hj2).2; have := (mem_Icc.mp hk).2; omega) hxj]
            exact ⟨hp, by have := (mem_Icc.mp hj1).1; omega, (mem_Icc.mp hj2).2⟩
      rw [htele]
      have hterm : ∀ k ∈ Icc 1 (b - 1),
          2 * (k : ℤ) * ((b : ℤ) - (k : ℤ)) * (r : ℤ) ^ 2 -
          2 * (k : ℤ) * (r : ℤ) ^ 2 -
          2 * (3 * (k : ℤ) * (b : ℤ) - (k : ℤ) * (2 * (k : ℤ) + 1)) * (r : ℤ) ≤
          2 * ((((S_short ∩ (((Icc 1 k).biUnion B) ×ˢ ((Icc (k + 1) b).biUnion B))).card : ℤ)) -
               (((S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card : ℤ))) :=
        fun k hk => (hcut_both k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).2
      -- Sum `hterm` over `k ∈ Icc 1 (b - 1)` using standard `∑ k`, `∑ k^2` formulas:
      have hsum_k : 2 * ∑ k ∈ Icc 1 (b - 1), (k : ℤ) = ((b : ℤ) - 1) * (b : ℤ) := by
        have hind : ∀ n : ℕ, 2 * ∑ k ∈ Icc 1 n, (k : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
          induction n with
          | zero => simp
          | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
        have := hind (b - 1); rw [Nat.cast_sub hb1] at this; exact this.trans (by ring)
      have hsum_k2 : 6 * ∑ k ∈ Icc 1 (b - 1), (k : ℤ) ^ 2 = ((b : ℤ) - 1) * (b : ℤ) * (2 * (b : ℤ) - 1) := by
        have hind : ∀ n : ℕ, 6 * ∑ k ∈ Icc 1 n, (k : ℤ) ^ 2 =
            (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := fun n => by
          induction n with
          | zero => simp
          | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
        have := hind (b - 1); rw [Nat.cast_sub hb1] at this; exact this.trans (by ring)
      have hsum_all := sum_le_sum hterm
      rw [← mul_sum] at hsum_all
      have hsum_lhs : 3 * ∑ k ∈ Icc 1 (b - 1),
          (2 * (k : ℤ) * ((b : ℤ) - (k : ℤ)) * (r : ℤ) ^ 2 -
           2 * (k : ℤ) * (r : ℤ) ^ 2 -
           2 * (3 * (k : ℤ) * (b : ℤ) - (k : ℤ) * (2 * (k : ℤ) + 1)) * (r : ℤ)) =
          ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) * (r : ℤ) ^ 2 -
          3 * ((b : ℤ) - 1) * (b : ℤ) * (r : ℤ) ^ 2 -
          (b : ℤ) * ((b : ℤ) - 1) * (5 * (b : ℤ) - 1) * (r : ℤ) := by
        have hrew : ∀ k ∈ Icc 1 (b - 1),
            2 * (k : ℤ) * ((b : ℤ) - (k : ℤ)) * (r : ℤ) ^ 2 -
            2 * (k : ℤ) * (r : ℤ) ^ 2 -
            2 * (3 * (k : ℤ) * (b : ℤ) - (k : ℤ) * (2 * (k : ℤ) + 1)) * (r : ℤ) =
            (2 * (b : ℤ) * (r : ℤ) ^ 2 - 2 * (r : ℤ) ^ 2 - 6 * (b : ℤ) * (r : ℤ) + 2 * (r : ℤ)) * (k : ℤ) +
            (-2 * (r : ℤ) ^ 2 + 4 * (r : ℤ)) * (k : ℤ) ^ 2 := fun _ _ => by ring
        rw [sum_congr rfl hrew, sum_add_distrib, ← mul_sum, ← mul_sum]
        linear_combination
          (3 * (b : ℤ) * (r : ℤ) ^ 2 - 3 * (r : ℤ) ^ 2 - 9 * (b : ℤ) * (r : ℤ) + 3 * (r : ℤ)) * hsum_k +
          (-(r : ℤ) ^ 2 + 2 * (r : ℤ)) * hsum_k2
      have h3 := mul_le_mul_of_nonneg_left hsum_all (by decide : (0 : ℤ) ≤ 3)
      linarith
    have hZ : 6 * (b : ℤ) * (S_long.card : ℤ) +
        6 * (∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℤ)) ≤
        6 * (b : ℤ) ^ 2 * (r : ℤ) ^ 2 + 7 * (b : ℤ) ^ 3 * (r : ℤ) := by
      have h1 : ((2 * S_long.card + 2 * ∑ j ∈ Icc 1 (b - 1), ∑ u ∈ B j,
          ((puncture D V u (b - j)).card - (b - j) * (r - 1)) : ℕ) : ℤ) ≤
          ((b * r ^ 2 + b ^ 2 * r : ℕ) : ℤ) := by exact_mod_cast hpart1
      push_cast at h1
      have h3b := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℤ) ≤ 3 * (b : ℤ))
      have hpoly :
          ((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) * (r : ℤ) * ((r : ℤ) - 1) +
          3 * (b : ℤ) * ((b : ℤ) * (r : ℤ) ^ 2 + (b : ℤ) ^ 2 * (r : ℤ)) -
          (((b : ℤ) - 1) * (b : ℤ) * ((b : ℤ) + 1) * (r : ℤ) ^ 2 -
           3 * ((b : ℤ) - 1) * (b : ℤ) * (r : ℤ) ^ 2 -
           (b : ℤ) * ((b : ℤ) - 1) * (5 * (b : ℤ) - 1) * (r : ℤ)) =
          6 * (b : ℤ) ^ 2 * (r : ℤ) ^ 2 + 7 * (b : ℤ) ^ 3 * (r : ℤ) -
          3 * (b : ℤ) * (r : ℤ) ^ 2 - 2 * (b : ℤ) * (3 * (b : ℤ) - 1) * (r : ℤ) := by ring
      have hrem_nn : (0 : ℤ) ≤ 3 * (b : ℤ) * (r : ℤ) ^ 2 + 2 * (b : ℤ) * (3 * (b : ℤ) - 1) * (r : ℤ) := by
        have h3b1 : (0 : ℤ) ≤ 3 * (b : ℤ) - 1 := by omega
        positivity
      linarith
    have hcast : ((6 * b * S_long.card +
        6 * ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2) : ℕ) : ℤ) ≤
        ((6 * b ^ 2 * r ^ 2 + 7 * b ^ 3 * r : ℕ) : ℤ) := by
      push_cast; exact hZ
    exact_mod_cast hcast
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Theorem 2B — Universal Same-Layer & `O(1 / √b)` Backward-Pair Markov Bound (ANY Subset `S ⊆ V`):**
On any clean `b`-layer system `B 1 .. B b` (`2 * b = q`, `|B i| ∈ {r - 1, r}`, `RootStratified`):
1. **Universal Same-Layer Bound:**
   `2 * |{(u, x) ∈ S_short : layerIdx x = layerIdx u}| ≤ b * r ^ 2`.
2. **Universal `O(1 / √b)` Backward-Pair Markov Bound (for EVERY cutoff `Δ₀ ≥ 1`):**
   `4 * Δ₀ * |{(u, x) ∈ S_short : layerIdx x < layerIdx u}| ≤ 4 * Δ₀ ^ 2 * b * r ^ 2 + b ^ 2 * r ^ 2 + 2 * b ^ 3 * r`.
(Zero `Layer-Locking` required — powers both `EvenSubdiag3` and general Linear Cone subsets `S_tri` / `S_half`!) -/
theorem ball_same_layer_and_backward_markov
    {D : CH.Digraph} {V : Finset ℕ} {B : ℕ → Finset ℕ} {q b r Δ₀ : ℕ}
    (free : QFree D V q) (hb1 : 1 ≤ b) (hb_eq : 2 * b = q) (hr1 : 1 ≤ r) (hΔ0 : 1 ≤ Δ₀)
    (sub : ∀ i, 1 ≤ i → i ≤ b → B i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ b → 1 ≤ i₂ → i₂ ≤ b → i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B)
    (hBlo : ∀ i, 1 ≤ i → i ≤ b → r - 1 ≤ (B i).card)
    (hBhi : ∀ i, 1 ≤ i → i ≤ b → (B i).card ≤ r)
    (hlow_rs : ∀ u ∈ (Icc 1 b).biUnion B, ∀ m, m ≤ b → m * (r - 1) ≤ (puncture D V u m).card) :
    let P := (Icc 1 b).biUnion B
    let S_short := (P ×ˢ P).filter (fun p => p.2 ∈ puncture D V p.1 (b - layerIdx B b p.1))
    let S_same := S_short.filter (fun p => layerIdx B b p.2 = layerIdx B b p.1)
    let S_back := S_short.filter (fun p => layerIdx B b p.2 < layerIdx B b p.1)
    (2 * S_same.card ≤ b * r ^ 2) ∧
    (4 * Δ₀ * S_back.card ≤ 4 * Δ₀ ^ 2 * b * r ^ 2 + b ^ 2 * r ^ 2 + 2 * b ^ 3 * r) := by
  classical
  intro P S_short S_same S_back
  have hPV : P ⊆ V := biUnion_subset.mpr fun i hi => sub i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
  have hdc := ball_double_count_short_long free hb1 hb_eq hr1 sub disj stepL hBlo hBhi hlow_rs
  -- Antisymmetry of `R_b` inside `P ×ˢ P`:
  let R_b := (P ×ˢ P).filter (fun p => p.2 ∈ puncture D V p.1 b)
  have hRb_asym : ∀ u x, (u, x) ∈ R_b → (x, u) ∉ R_b := by
    intro u x h1 h2
    have hux := (mem_filter.mp h1).2
    have hxu := (mem_filter.mp h2).2
    obtain ⟨m₁, hm₁, hxm₁⟩ := mem_biUnion.mp hux
    obtain ⟨m₂, hm₂, hum₂⟩ := mem_biUnion.mp hxu
    have h1r := bfs_depth m₁ x hxm₁
    have h2r := bfs_depth m₂ u hum₂
    exact free u (m₁ + m₂)
      (by have := (mem_Icc.mp hm₁).1; have := (mem_Icc.mp hm₂).1; omega)
      (by have := (mem_Icc.mp hm₁).2; have := (mem_Icc.mp hm₂).2; omega)
      (h1r.append h2r)
  -- PART (1): Same-layer pairs `2 * |S_same| ≤ b * r ^ 2`:
  have hsame : 2 * S_same.card ≤ b * r ^ 2 := by
    have hsub_biU : S_same ⊆ (Icc 1 b).biUnion (fun t => R_b ∩ (B t ×ˢ B t)) := by
      intro ⟨u, x⟩ hp
      obtain ⟨hsh, heq⟩ := mem_filter.mp hp
      obtain ⟨hprod, hxp⟩ := mem_filter.mp hsh
      obtain ⟨huP, hxP⟩ := mem_product.mp hprod
      obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huP
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxP
      rw [layerIdx_eq disj (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj,
          layerIdx_eq disj (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hxt] at heq
      have hsub_p : puncture D V u (b - layerIdx B b u) ⊆ puncture D V u b :=
        biUnion_subset_biUnion_of_subset_left _ (Icc_subset_Icc_right (Nat.sub_le b _))
      exact mem_biUnion.mpr ⟨t, ht, mem_inter.mpr ⟨mem_filter.mpr ⟨hprod, hsub_p hxp⟩,
        mem_product.mpr ⟨heq ▸ huj, hxt⟩⟩⟩
    have hcard_each : ∀ t ∈ Icc 1 b, 2 * (R_b ∩ (B t ×ˢ B t)).card ≤ r ^ 2 := by
      intro t ht
      let X := R_b ∩ (B t ×ˢ B t)
      let Xswap := X.image Prod.swap
      have hdisj_sw : Disjoint X Xswap := disjoint_left.mpr fun p hp1 hp2 => by
        obtain ⟨q', hq', rfl⟩ := mem_image.mp hp2
        exact hRb_asym q'.1 q'.2 (mem_inter.mp hq').1 (mem_inter.mp hp1).1
      have hsub_sq : X ∪ Xswap ⊆ B t ×ˢ B t := union_subset inter_subset_right fun p hp => by
        obtain ⟨q', hq', rfl⟩ := mem_image.mp hp
        exact mem_product.mpr ⟨(mem_product.mp (mem_inter.mp hq').2).2, (mem_product.mp (mem_inter.mp hq').2).1⟩
      have hsw_card : Xswap.card = X.card := card_image_of_injective X Prod.swap_injective
      have h2X : 2 * X.card ≤ (B t).card * (B t).card := by
        have := (card_le_card hsub_sq).trans (card_product (B t) (B t)).le
        rw [card_union_of_disjoint hdisj_sw, hsw_card] at this; omega
      have hBt : (B t).card ≤ r := hBhi t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
      calc 2 * X.card ≤ (B t).card * (B t).card := h2X
        _ ≤ r * r := Nat.mul_le_mul hBt hBt
        _ = r ^ 2 := (sq r).symm
    calc 2 * S_same.card
        ≤ 2 * ((Icc 1 b).biUnion (fun t => R_b ∩ (B t ×ˢ B t))).card :=
          Nat.mul_le_mul_left 2 (card_le_card hsub_biU)
      _ ≤ 2 * ∑ t ∈ Icc 1 b, (R_b ∩ (B t ×ˢ B t)).card :=
          Nat.mul_le_mul_left 2 card_biUnion_le
      _ = ∑ t ∈ Icc 1 b, 2 * (R_b ∩ (B t ×ˢ B t)).card := mul_sum _ _ _
      _ ≤ ∑ _t ∈ Icc 1 b, r ^ 2 := sum_le_sum hcard_each
      _ = b * r ^ 2 := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show b + 1 - 1 = b by omega]
  -- PART (2): Split `S_back` into `S_near` (`j(u) - j(x) ≤ Δ₀`) and `S_far` (`j(u) - j(x) > Δ₀`):
  let S_near := S_back.filter (fun p => layerIdx B b p.1 - layerIdx B b p.2 ≤ Δ₀)
  let S_far := S_back.filter (fun p => Δ₀ < layerIdx B b p.1 - layerIdx B b p.2)
  have hsplit_back : S_back.card = S_near.card + S_far.card := by
    have hun : S_back = S_near ∪ S_far := by
      ext p; simp only [S_near, S_far, mem_union, mem_filter, ← and_or_left, iff_self_and]; intro _; omega
    have hdj : Disjoint S_near S_far := disjoint_left.mpr fun p h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [hun, card_union_of_disjoint hdj]
  have hnear_le : S_near.card ≤ Δ₀ * b * r ^ 2 := by
    have hsub : S_near ⊆ (Icc 1 b).biUnion (fun j => B j ×ˢ (Icc (max 1 (j - Δ₀)) (j - 1)).biUnion B) := by
      intro ⟨u, x⟩ hp
      obtain ⟨hbk, hle⟩ := mem_filter.mp hp
      obtain ⟨hsh, hlt⟩ := mem_filter.mp hbk
      obtain ⟨huP, hxP⟩ := mem_product.mp (mem_filter.mp hsh).1
      obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huP
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxP
      rw [layerIdx_eq disj (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj,
          layerIdx_eq disj (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hxt] at hlt hle
      exact mem_biUnion.mpr ⟨j, hj, mem_product.mpr ⟨huj,
        mem_biUnion.mpr ⟨t, mem_Icc.mpr ⟨max_le (mem_Icc.mp ht).1 (by omega), by omega⟩, hxt⟩⟩⟩
    calc S_near.card
        ≤ ((Icc 1 b).biUnion (fun j => B j ×ˢ (Icc (max 1 (j - Δ₀)) (j - 1)).biUnion B)).card := card_le_card hsub
      _ ≤ ∑ j ∈ Icc 1 b, (B j ×ˢ (Icc (max 1 (j - Δ₀)) (j - 1)).biUnion B).card := card_biUnion_le
      _ ≤ ∑ _j ∈ Icc 1 b, Δ₀ * r ^ 2 := sum_le_sum fun j hj => by
          rw [card_product]
          have hBj : (B j).card ≤ r := hBhi j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
          have hsec : ((Icc (max 1 (j - Δ₀)) (j - 1)).biUnion B).card ≤ Δ₀ * r := by
            calc ((Icc (max 1 (j - Δ₀)) (j - 1)).biUnion B).card
                ≤ ∑ t ∈ Icc (max 1 (j - Δ₀)) (j - 1), (B t).card := card_biUnion_le
              _ ≤ ∑ _t ∈ Icc (max 1 (j - Δ₀)) (j - 1), r := sum_le_sum fun t ht =>
                  hBhi t (le_trans (le_max_left 1 _) (mem_Icc.mp ht).1)
                    (by have := (mem_Icc.mp ht).2; have := (mem_Icc.mp hj).2; omega)
              _ ≤ Δ₀ * r := by
                  rw [sum_const, Nat.card_Icc, smul_eq_mul]
                  exact Nat.mul_le_mul_right r (by have := le_max_right 1 (j - Δ₀); omega)
          calc (B j).card * ((Icc (max 1 (j - Δ₀)) (j - 1)).biUnion B).card
              ≤ r * (Δ₀ * r) := Nat.mul_le_mul hBj hsec
            _ = Δ₀ * r ^ 2 := by ring
      _ = Δ₀ * b * r ^ 2 := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show b + 1 - 1 = b by omega]; ring
  have hfar_le : 4 * Δ₀ * S_far.card ≤ b ^ 2 * r ^ 2 + 2 * b ^ 3 * r := by
    -- Every `p ∈ S_far` crosses at least `Δ₀` cuts `k ∈ Icc 1 (b - 1)`!
    have hmarkov : Δ₀ * S_far.card ≤
        ∑ k ∈ Icc 1 (b - 1), (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card := by
      have hpt : ∀ p ∈ S_far, Δ₀ ≤
          ∑ k ∈ Icc 1 (b - 1), if p ∈ S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B)) then 1 else 0 := by
        intro ⟨u, x⟩ hp
        obtain ⟨hbk, hgt⟩ := mem_filter.mp hp
        obtain ⟨hsh, _⟩ := mem_filter.mp hbk
        obtain ⟨huP, hxP⟩ := mem_product.mp (mem_filter.mp hsh).1
        obtain ⟨j1, hj1, huj⟩ := mem_biUnion.mp huP
        obtain ⟨j2, hj2, hxj⟩ := mem_biUnion.mp hxP
        rw [layerIdx_eq disj (mem_Icc.mp hj1).1 (mem_Icc.mp hj1).2 huj,
            layerIdx_eq disj (mem_Icc.mp hj2).1 (mem_Icc.mp hj2).2 hxj] at hgt
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        have hsub_cuts : Icc j2 (j1 - 1) ⊆ (Icc 1 (b - 1)).filter
            (fun k => (u, x) ∈ S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))) := by
          intro k hk
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).1; have := (mem_Icc.mp hj2).1; omega,
            by have := (mem_Icc.mp hk).2; have := (mem_Icc.mp hj1).2; omega⟩,
            mem_inter.mpr ⟨hsh, mem_product.mpr ⟨
              mem_biUnion.mpr ⟨j1, mem_Icc.mpr ⟨by have := (mem_Icc.mp hk).2; omega, (mem_Icc.mp hj1).2⟩, huj⟩,
              mem_biUnion.mpr ⟨j2, mem_Icc.mpr ⟨(mem_Icc.mp hj2).1, (mem_Icc.mp hk).1⟩, hxj⟩⟩⟩⟩
        have hc := card_le_card hsub_cuts
        rw [Nat.card_Icc] at hc; omega
      calc Δ₀ * S_far.card
          = ∑ _p ∈ S_far, Δ₀ := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ S_far, ∑ k ∈ Icc 1 (b - 1),
              if p ∈ S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B)) then 1 else 0 :=
            sum_le_sum hpt
        _ = ∑ k ∈ Icc 1 (b - 1), ∑ p ∈ S_far,
              if p ∈ S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B)) then 1 else 0 := sum_comm
        _ ≤ ∑ k ∈ Icc 1 (b - 1), (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card := by
            refine sum_le_sum fun k _ => ?_
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            exact card_le_card fun p hp => (mem_filter.mp hp).2
    have hsum_cut : 2 * ∑ k ∈ Icc 1 (b - 1),
        (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card ≤
        ∑ k ∈ Icc 1 (b - 1), (k * r ^ 2 + (2 * k * b - k ^ 2) * r) := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => hdc.2.1 k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    have hsum_ub : 2 * ∑ k ∈ Icc 1 (b - 1), (k * r ^ 2 + (2 * k * b - k ^ 2) * r) ≤
        b ^ 2 * r ^ 2 + 2 * b ^ 3 * r := by
      have hZ : ((2 * ∑ k ∈ Icc 1 (b - 1), (k * r ^ 2 + (2 * k * b - k ^ 2) * r) : ℕ) : ℤ) ≤
          ((b ^ 2 * r ^ 2 + 2 * b ^ 3 * r : ℕ) : ℤ) := by
        have hsum_k : 2 * ∑ k ∈ Icc 1 (b - 1), (k : ℤ) = ((b : ℤ) - 1) * (b : ℤ) := by
          have hind : ∀ n : ℕ, 2 * ∑ k ∈ Icc 1 n, (k : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := fun n => by
            induction n with
            | zero => simp
            | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
          have := hind (b - 1); rw [Nat.cast_sub hb1] at this; exact this.trans (by ring)
        have hsum_k2 : 6 * ∑ k ∈ Icc 1 (b - 1), (k : ℤ) ^ 2 = ((b : ℤ) - 1) * (b : ℤ) * (2 * (b : ℤ) - 1) := by
          have hind : ∀ n : ℕ, 6 * ∑ k ∈ Icc 1 n, (k : ℤ) ^ 2 =
              (n : ℤ) * ((n : ℤ) + 1) * (2 * (n : ℤ) + 1) := fun n => by
            induction n with
            | zero => simp
            | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
          have := hind (b - 1); rw [Nat.cast_sub hb1] at this; exact this.trans (by ring)
        have hrew : ((∑ k ∈ Icc 1 (b - 1), (k * r ^ 2 + (2 * k * b - k ^ 2) * r) : ℕ) : ℤ) =
            ((r : ℤ) ^ 2 + 2 * (b : ℤ) * (r : ℤ)) * (∑ k ∈ Icc 1 (b - 1), (k : ℤ)) -
            (r : ℤ) * (∑ k ∈ Icc 1 (b - 1), (k : ℤ) ^ 2) := by
          push_cast
          have hpt : ∀ k ∈ Icc 1 (b - 1),
              (k : ℤ) * (r : ℤ) ^ 2 + ((2 * k * b - k ^ 2 : ℕ) : ℤ) * (r : ℤ) =
              ((r : ℤ) ^ 2 + 2 * (b : ℤ) * (r : ℤ)) * (k : ℤ) - (r : ℤ) * (k : ℤ) ^ 2 := fun k hk => by
            have hk2 : k ^ 2 ≤ 2 * k * b := by
              have := (mem_Icc.mp hk).2
              rw [sq]; exact (Nat.mul_le_mul_left k (by omega : k ≤ 2 * b)).trans (by rw [Nat.mul_left_comm, Nat.mul_assoc])
            rw [Nat.cast_sub hk2]; push_cast; ring
          rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum, ← mul_sum]
        push_cast [hrew]
        have h6 : 6 * (2 * (((r : ℤ) ^ 2 + 2 * (b : ℤ) * (r : ℤ)) * (∑ k ∈ Icc 1 (b - 1), (k : ℤ)) -
            (r : ℤ) * (∑ k ∈ Icc 1 (b - 1), (k : ℤ) ^ 2))) =
            6 * ((b : ℤ) - 1) * (b : ℤ) * (r : ℤ) ^ 2 +
            2 * ((b : ℤ) - 1) * (b : ℤ) * (4 * (b : ℤ) + 1) * (r : ℤ) := by
          linear_combination
            (6 * (r : ℤ) ^ 2 + 12 * (b : ℤ) * (r : ℤ)) * hsum_k - 2 * (r : ℤ) * hsum_k2
        have hpoly : 6 * ((b : ℤ) ^ 2 * (r : ℤ) ^ 2 + 2 * (b : ℤ) ^ 3 * (r : ℤ)) -
            (6 * ((b : ℤ) - 1) * (b : ℤ) * (r : ℤ) ^ 2 +
             2 * ((b : ℤ) - 1) * (b : ℤ) * (4 * (b : ℤ) + 1) * (r : ℤ)) =
            6 * (b : ℤ) * (r : ℤ) ^ 2 + 4 * (b : ℤ) ^ 3 * (r : ℤ) +
            6 * (b : ℤ) ^ 2 * (r : ℤ) + 2 * (b : ℤ) * (r : ℤ) := by ring
        have hnn : (0 : ℤ) ≤ 6 * (b : ℤ) * (r : ℤ) ^ 2 + 4 * (b : ℤ) ^ 3 * (r : ℤ) +
            6 * (b : ℤ) ^ 2 * (r : ℤ) + 2 * (b : ℤ) * (r : ℤ) := by positivity
        linarith
      exact_mod_cast hZ
    have h4 : 4 * Δ₀ * S_far.card ≤
        4 * ∑ k ∈ Icc 1 (b - 1), (S_short ∩ (((Icc (k + 1) b).biUnion B) ×ˢ ((Icc 1 k).biUnion B))).card := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 hmarkov
    have h2 := Nat.mul_le_mul_left 2 hsum_cut
    omega
  refine ⟨hsame, ?_⟩
  have h1 := Nat.mul_le_mul_left (4 * Δ₀) hnear_le
  have hmul : 4 * Δ₀ * (Δ₀ * b * r ^ 2) = 4 * Δ₀ ^ 2 * b * r ^ 2 := by ring
  rw [hmul] at h1
  rw [hsplit_back, Nat.mul_add]
  omega

/-! ### 4. Lemma 3.1, Theorem 2(4) (`Mini-Gap B-In`), & Theorem 3 (`Mini-Gap B-Out`) -/

/-- Geometric potential weight `w_s := (1 + 1 / b) ^ (s - 1)`. -/
noncomputable def geomWeight (b s : ℕ) : ℝ :=
  (1 + 1 / (b : ℝ)) ^ (s - 1)

theorem geomWeight_pos {b s : ℕ} (hb : 1 ≤ b) : 0 < geomWeight b s := by
  unfold geomWeight
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

theorem geomWeight_ge_one {b s : ℕ} (hb : 1 ≤ b) : 1 ≤ geomWeight b s := by
  unfold geomWeight
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  exact one_le_pow₀ (by linarith [div_pos zero_lt_one hbpos])

theorem geomWeight_mono {b s₁ s₂ : ℕ} (hb : 1 ≤ b) (h : s₁ ≤ s₂) :
    geomWeight b s₁ ≤ geomWeight b s₂ := by
  unfold geomWeight
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  exact pow_le_pow_right₀ (by linarith [div_pos zero_lt_one hbpos]) (Nat.sub_le_sub_right h 1)

theorem geomWeight_succ {b s : ℕ} (hs : 1 ≤ s) :
    geomWeight b (s + 1) = (1 + 1 / (b : ℝ)) * geomWeight b s := by
  unfold geomWeight
  have hsub : s + 1 - 1 = (s - 1) + 1 := by omega
  rw [hsub, pow_succ']

theorem geomWeight_le_pow_b {b s : ℕ} (hb : 1 ≤ b) (hsb : s ≤ b) :
    geomWeight b s ≤ (1 + 1 / (b : ℝ)) ^ b := by
  unfold geomWeight
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  exact pow_le_pow_right₀ (by linarith [div_pos zero_lt_one hbpos]) (by omega)

theorem geomWeight_pow_b_le_exp {b : ℕ} (hb : 1 ≤ b) :
    (1 + 1 / (b : ℝ)) ^ b ≤ Real.exp 1 := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : 1 + 1 / (b : ℝ) ≤ Real.exp (1 / (b : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (b : ℝ))]
  have hnn : (0 : ℝ) ≤ 1 + 1 / (b : ℝ) := by positivity
  calc (1 + 1 / (b : ℝ)) ^ b
      ≤ (Real.exp (1 / (b : ℝ))) ^ b := pow_le_pow_left₀ hnn h1 b
    _ = Real.exp ((b : ℝ) * (1 / (b : ℝ))) := (Real.exp_nat_mul _ b).symm
    _ = Real.exp 1 := by congr 1; field_simp [hbpos.ne']

theorem geomWeight_diff_le {b a ℓ : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) (hab : a + ℓ ≤ b) :
    geomWeight b (a + ℓ) - geomWeight b a ≤ ((1 + 1 / (b : ℝ)) ^ b / (b : ℝ)) * (ℓ : ℝ) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  induction ℓ with
  | zero => simp
  | succ ℓ' ih =>
    have hstep : geomWeight b (a + (ℓ' + 1)) - geomWeight b (a + ℓ') =
        (1 / (b : ℝ)) * geomWeight b (a + ℓ') := by
      rw [show a + (ℓ' + 1) = (a + ℓ') + 1 by omega, geomWeight_succ (by omega)]
      ring
    have hle : geomWeight b (a + ℓ') ≤ (1 + 1 / (b : ℝ)) ^ b :=
      geomWeight_le_pow_b hb (by omega)
    have hih := ih (by omega)
    have hstep_le : (1 / (b : ℝ)) * geomWeight b (a + ℓ') ≤ (1 + 1 / (b : ℝ)) ^ b / (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
      linarith [show (1 / (b : ℝ)) * (1 + 1 / (b : ℝ)) ^ b = (1 + 1 / (b : ℝ)) ^ b / (b : ℝ) by ring]
    push_cast
    linarith

theorem geomWeight_sum_Icc_pred {b t : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ t) :
    ∑ j ∈ Icc 1 (t - 1), geomWeight b (t - j) = (b : ℝ) * (geomWeight b t - 1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  induction t with
  | zero => omega
  | succ t' ih =>
    rcases Nat.eq_zero_or_pos t' with rfl | ht'p
    · simp [geomWeight]
    · have hrew : ∑ j ∈ Icc 1 t', geomWeight b (t' + 1 - j) =
          geomWeight b t' + ∑ j ∈ Icc 1 (t' - 1), geomWeight b (t' - j) := by
        have hbij : ∑ j ∈ Icc 1 t', geomWeight b (t' + 1 - j) =
            ∑ m ∈ Icc 1 t', geomWeight b m :=
          sum_bij (fun j _ => t' + 1 - j)
            (fun j hj => mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).2; omega, by have := (mem_Icc.mp hj).1; omega⟩)
            (fun j₁ hj₁ j₂ hj₂ h => by have := (mem_Icc.mp hj₁).2; have := (mem_Icc.mp hj₂).2; omega)
            (fun m hm => ⟨t' + 1 - m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).2; omega,
              by have := (mem_Icc.mp hm).1; omega⟩, by have := (mem_Icc.mp hm).2; omega⟩)
            (fun _ _ => rfl)
        have hbij2 : ∑ j ∈ Icc 1 (t' - 1), geomWeight b (t' - j) =
            ∑ m ∈ Icc 1 (t' - 1), geomWeight b m :=
          sum_bij (fun j _ => t' - j)
            (fun j hj => mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).2; omega, by have := (mem_Icc.mp hj).1; omega⟩)
            (fun j₁ hj₁ j₂ hj₂ h => by have := (mem_Icc.mp hj₁).2; have := (mem_Icc.mp hj₂).2; omega)
            (fun m hm => ⟨t' - m, mem_Icc.mpr ⟨by have := (mem_Icc.mp hm).2; omega,
              by have := (mem_Icc.mp hm).1; omega⟩, by have := (mem_Icc.mp hm).2; omega⟩)
            (fun _ _ => rfl)
        rw [hbij, hbij2]
        have hun : Icc 1 t' = insert t' (Icc 1 (t' - 1)) := by
          ext m; simp only [mem_Icc, mem_insert]; omega
        rw [hun, sum_insert (by simp only [mem_Icc]; omega)]
      rw [show t' + 1 - 1 = t' by omega, hrew, ih ht'p, geomWeight_succ ht'p]
      field_simp [hbpos.ne']; ring

theorem geomWeight_sum_sub_one {b : ℕ} (hb : 1 ≤ b) :
    ∑ t ∈ Icc 1 b, (geomWeight b t - 1) = (b : ℝ) * ((1 + 1 / (b : ℝ)) ^ b - 2) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_w : ∑ t ∈ Icc 1 b, geomWeight b t = (b : ℝ) * ((1 + 1 / (b : ℝ)) ^ b - 1) := by
    have h1 := geomWeight_sum_Icc_pred hb (by omega : 1 ≤ b + 1)
    have hbij : ∑ j ∈ Icc 1 b, geomWeight b (b + 1 - j) = ∑ t ∈ Icc 1 b, geomWeight b t :=
      sum_bij (fun j _ => b + 1 - j)
        (fun j hj => mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).2; omega, by have := (mem_Icc.mp hj).1; omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h => by have := (mem_Icc.mp hj₁).2; have := (mem_Icc.mp hj₂).2; omega)
        (fun t ht => ⟨b + 1 - t, mem_Icc.mpr ⟨by have := (mem_Icc.mp ht).2; omega,
          by have := (mem_Icc.mp ht).1; omega⟩, by have := (mem_Icc.mp ht).2; omega⟩)
        (fun _ _ => rfl)
    rw [show b + 1 - 1 = b by omega, hbij] at h1
    simpa [geomWeight] using h1
  rw [sum_sub_distrib, hsum_w, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have : b + 1 - 1 = b := by omega
  rw [this]; ring

/-- **Lemma 3.1 (Exact 2-Line Telescoping Identity):**
For every `1 ≤ k₀ ≤ b` and `w_s := (1 + 1 / b) ^ (s - 1)`:
`(1 / (b * w_{k₀})) * ∑_{s = k₀ + 1}^b (w_s - w_{k₀}) * (s / b) = (b - k₀) * (b - k₀ + 1) / (2 * b ^ 2)`! -/
theorem geom_series_exact_id {b k₀ : ℕ} (hb : 1 ≤ b) (hk0 : 1 ≤ k₀) (hk0b : k₀ ≤ b) :
    (1 / ((b : ℝ) * geomWeight b k₀)) *
      ∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ)) =
      ((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwpos : 0 < geomWeight b k₀ := geomWeight_pos hb
  set ρ : ℝ := 1 + 1 / (b : ℝ)
  -- Exact telescoping step: `((s - b) * ρ^s) - ((s - 1 - b) * ρ^(s - 1)) = (s / b) * w_s`:
  have hstep : ∀ s : ℕ, 1 ≤ s →
      ((s : ℝ) - (b : ℝ)) * ρ ^ s - (((s : ℝ) - 1) - (b : ℝ)) * ρ ^ (s - 1) =
      geomWeight b s * ((s : ℝ) / (b : ℝ)) := by
    intro s hs
    have hpow : ρ ^ s = ρ * ρ ^ (s - 1) := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    dsimp only [geomWeight]
    rw [hpow]
    dsimp only [ρ]
    field_simp [hbpos.ne']; ring
  -- Sum of `w_s * (s / b)` over `s ∈ Icc (k₀ + 1) m` equals `((m - b) * ρ^m) - ((k₀ - b) * ρ^k₀)`:
  have htele_m : ∀ m, k₀ ≤ m →
      ∑ s ∈ Icc (k₀ + 1) m, geomWeight b s * ((s : ℝ) / (b : ℝ)) =
      ((m : ℝ) - (b : ℝ)) * ρ ^ m - ((k₀ : ℝ) - (b : ℝ)) * ρ ^ k₀ := by
    intro m hkm
    induction m with
    | zero => omega
    | succ m' ih =>
      by_cases hkm' : k₀ ≤ m'
      · rw [sum_Icc_succ_top (by omega : k₀ + 1 ≤ m' + 1), ih hkm', ← hstep (m' + 1) (by omega)]
        rw [show m' + 1 - 1 = m' by omega]
        push_cast; ring
      · have heq : m' + 1 = k₀ := by omega
        subst heq
        have hemp : Icc (m' + 1 + 1) (m' + 1) = ∅ := Icc_eq_empty (by omega)
        rw [hemp, sum_empty]; ring
  have hsum_w : ∑ s ∈ Icc (k₀ + 1) b, geomWeight b s * ((s : ℝ) / (b : ℝ)) =
      ((b : ℝ) - (k₀ : ℝ)) * ρ * geomWeight b k₀ := by
    have h1 := htele_m b hk0b
    have hpow : ρ ^ k₀ = ρ * geomWeight b k₀ := by
      dsimp only [geomWeight]
      have : k₀ = (k₀ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [h1, hpow]; ring
  have hsum_s : 2 * ∑ s ∈ Icc (k₀ + 1) b, (s : ℝ) = ((b : ℝ) - (k₀ : ℝ)) * ((b : ℝ) + (k₀ : ℝ) + 1) := by
    have hind : ∀ m, k₀ ≤ m →
        2 * ∑ s ∈ Icc (k₀ + 1) m, (s : ℝ) = ((m : ℝ) - (k₀ : ℝ)) * ((m : ℝ) + (k₀ : ℝ) + 1) := by
      intro m hkm
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hkm' : k₀ ≤ m'
        · rw [sum_Icc_succ_top (by omega : k₀ + 1 ≤ m' + 1), mul_add, ih hkm']
          push_cast; ring
        · have heq : m' + 1 = k₀ := by omega
          subst heq
          have hemp : Icc (m' + 1 + 1) (m' + 1) = ∅ := Icc_eq_empty (by omega)
          rw [hemp, sum_empty]; ring
    exact hind b hk0b
  have hsplit : ∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ)) =
      (∑ s ∈ Icc (k₀ + 1) b, geomWeight b s * ((s : ℝ) / (b : ℝ))) -
      (geomWeight b k₀ / (b : ℝ)) * (∑ s ∈ Icc (k₀ + 1) b, (s : ℝ)) := by
    have hpt : ∀ s ∈ Icc (k₀ + 1) b,
        (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ)) =
        geomWeight b s * ((s : ℝ) / (b : ℝ)) - (geomWeight b k₀ / (b : ℝ)) * (s : ℝ) := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_sub_distrib, ← mul_sum]
  rw [hsplit, hsum_w, Nat.cast_sub hk0b]
  have hsum_s' : ∑ s ∈ Icc (k₀ + 1) b, (s : ℝ) = ((b : ℝ) - (k₀ : ℝ)) * ((b : ℝ) + (k₀ : ℝ) + 1) / 2 := by
    linarith
  rw [hsum_s']
  dsimp only [ρ]
  field_simp [hbpos.ne', hwpos.ne']; ring

/-- **Lagrange Upper Bound on Geometric-Weighted Sequence (`k₀` Cutoff):**
Given `0 ≤ T s ≤ (s / b) * C_tri` (`1 ≤ s ≤ b`) and `(1 / b) * ∑_{s=1}^b T s ≤ U`,
`(1 / b) * ∑_{s=1}^b w_s * T s ≤ w_{k₀} * U + C_tri * w_{k₀} * (b - k₀) * (b - k₀ + 1) / (2 * b ^ 2)`! -/
theorem geom_series_lagrange_upper {b k₀ : ℕ} {T : ℕ → ℝ} {C_tri U : ℝ}
    (hb : 1 ≤ b) (hk0 : 1 ≤ k₀) (hk0b : k₀ ≤ b)
    (hT_nn : ∀ s ∈ Icc 1 b, 0 ≤ T s)
    (hT_cap : ∀ s ∈ Icc 1 b, T s ≤ ((s : ℝ) / (b : ℝ)) * C_tri)
    (hU : (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, T s ≤ U) :
    (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, geomWeight b s * T s ≤
      geomWeight b k₀ * U +
      C_tri * geomWeight b k₀ * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwpos : 0 < geomWeight b k₀ := geomWeight_pos hb
  have hdecomp : (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, geomWeight b s * T s =
      geomWeight b k₀ * ((1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, T s) +
      (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, (geomWeight b s - geomWeight b k₀) * T s := by
    have hpt : ∀ s ∈ Icc 1 b, geomWeight b s * T s =
        geomWeight b k₀ * T s + (geomWeight b s - geomWeight b k₀) * T s := fun _ _ => by ring
    rw [sum_congr rfl hpt, sum_add_distrib, ← mul_sum]; ring
  have hsplit : Icc 1 b = Icc 1 k₀ ∪ Icc (k₀ + 1) b := by
    ext s; simp only [mem_Icc, mem_union]; omega
  have hdj : Disjoint (Icc 1 k₀) (Icc (k₀ + 1) b) :=
    disjoint_left.mpr fun s h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  have hlo_nonpos : ∑ s ∈ Icc 1 k₀, (geomWeight b s - geomWeight b k₀) * T s ≤ 0 := by
    refine sum_nonpos fun s hs => ?_
    have hws : geomWeight b s ≤ geomWeight b k₀ := geomWeight_mono hb (mem_Icc.mp hs).2
    have hnn := hT_nn s (mem_Icc.mpr ⟨(mem_Icc.mp hs).1, (mem_Icc.mp hs).2.trans hk0b⟩)
    nlinarith
  have hhi_le : ∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * T s ≤
      C_tri * ∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ)) := by
    rw [mul_sum]
    refine sum_le_sum fun s hs => ?_
    have hws : geomWeight b k₀ ≤ geomWeight b s := geomWeight_mono hb (by have := (mem_Icc.mp hs).1; omega)
    have hcap := hT_cap s (mem_Icc.mpr ⟨by have := (mem_Icc.mp hs).1; omega, (mem_Icc.mp hs).2⟩)
    nlinarith
  have hid := geom_series_exact_id hb hk0 hk0b
  have hsum_exact : (1 / (b : ℝ)) *
      ∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ)) =
      geomWeight b k₀ * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) := by
    have h1 := congrArg (fun x => geomWeight b k₀ * x) hid
    rw [← mul_assoc] at h1
    have hcancel : geomWeight b k₀ * (1 / ((b : ℝ) * geomWeight b k₀)) = 1 / (b : ℝ) := by
      field_simp [hbpos.ne', hwpos.ne']
    rw [hcancel] at h1; exact h1
  have hsum_split : ∑ s ∈ Icc 1 b, (geomWeight b s - geomWeight b k₀) * T s =
      (∑ s ∈ Icc 1 k₀, (geomWeight b s - geomWeight b k₀) * T s) +
      (∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * T s) := by
    rw [hsplit, sum_union hdj]
  rw [hdecomp, hsum_split]
  have h1 : geomWeight b k₀ * ((1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, T s) ≤ geomWeight b k₀ * U :=
    mul_le_mul_of_nonneg_left hU hwpos.le
  have h2 : (1 / (b : ℝ)) * (∑ s ∈ Icc 1 k₀, (geomWeight b s - geomWeight b k₀) * T s +
      ∑ s ∈ Icc (k₀ + 1) b, (geomWeight b s - geomWeight b k₀) * T s) ≤
      C_tri * geomWeight b k₀ * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) := by
    have h3 : (1 / (b : ℝ)) * (C_tri * ∑ s ∈ Icc (k₀ + 1) b,
        (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ))) =
        C_tri * ((1 / (b : ℝ)) * ∑ s ∈ Icc (k₀ + 1) b,
          (geomWeight b s - geomWeight b k₀) * ((s : ℝ) / (b : ℝ))) := by ring
    have h4 := mul_le_mul_of_nonneg_left (add_le_add hlo_nonpos hhi_le) (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    rw [zero_add, h3, hsum_exact] at h4
    linarith [show C_tri * (geomWeight b k₀ * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2))) =
      C_tri * geomWeight b k₀ * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) by ring]
  linarith

/-- **Exact 1-Line Triangular Lagrange Upper Bound (`m₀` Cutoff):**
Given `0 ≤ D_s j ≤ C_cap / b` (`1 ≤ j ≤ b`) and `∑_{j=1}^b D_s j ≤ D_tot`,
`∑_{j=1}^b ((b - j + 1) / b) * D_s j ≤ ((b - m₀) / b) * D_tot + C_cap * m₀ * (m₀ + 1) / (2 * b ^ 2)`! -/
theorem triangular_lagrange_upper {b m₀ : ℕ} {D_s : ℕ → ℝ} {C_cap D_tot : ℝ}
    (hb : 1 ≤ b) (hm0 : m₀ ≤ b)
    (hD_nn : ∀ j ∈ Icc 1 b, 0 ≤ D_s j)
    (hD_cap : ∀ j ∈ Icc 1 b, D_s j ≤ C_cap / (b : ℝ))
    (hD_sum : ∑ j ∈ Icc 1 b, D_s j ≤ D_tot) :
    ∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / (b : ℝ)) * D_s j ≤
      (((b - m₀ : ℕ) : ℝ) / (b : ℝ)) * D_tot +
      C_cap * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdecomp : ∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / (b : ℝ)) * D_s j =
      (((b - m₀ : ℕ) : ℝ) / (b : ℝ)) * (∑ j ∈ Icc 1 b, D_s j) +
      ∑ j ∈ Icc 1 b, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hjb : j ≤ b := (mem_Icc.mp hj).2
    rw [Nat.cast_add, Nat.cast_sub hjb, Nat.cast_sub hm0, Nat.cast_one]
    ring
  have hsplit : Icc 1 b = Icc 1 m₀ ∪ Icc (m₀ + 1) b := by
    ext j; simp only [mem_Icc, mem_union]; omega
  have hdj : Disjoint (Icc 1 m₀) (Icc (m₀ + 1) b) :=
    disjoint_left.mpr fun j h1 h2 => by have := (mem_Icc.mp h1).2; have := (mem_Icc.mp h2).1; omega
  have hhi_nonpos : ∑ j ∈ Icc (m₀ + 1) b, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j) ≤ 0 := by
    refine sum_nonpos fun j hj => ?_
    have hjm : (m₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (mem_Icc.mp hj).1
    have hnn := hD_nn j (mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩)
    have hdiv : ((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hbpos.le
    exact mul_nonpos_of_nonpos_of_nonneg hdiv hnn
  have hlo_le : ∑ j ∈ Icc 1 m₀, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j) ≤
      C_cap * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) := by
    have hpt : ∀ j ∈ Icc 1 m₀, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j) ≤
        (((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * (C_cap / (b : ℝ)) := fun j hj => by
      have hpos : 0 ≤ ((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ) := by
        have hjm : (j : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast (mem_Icc.mp hj).2
        exact div_nonneg (by linarith) hbpos.le
      exact mul_le_mul_of_nonneg_left (hD_cap j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hm0⟩)) hpos
    have hsum_j : 2 * ∑ j ∈ Icc 1 m₀, ((m₀ : ℝ) + 1 - (j : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) := by
      have hind : ∀ n : ℕ, 2 * ∑ j ∈ Icc 1 n, (j : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := fun n => by
        induction n with
        | zero => simp
        | succ n' ih' => rw [sum_Icc_succ_top (by omega : 1 ≤ n' + 1), mul_add, ih']; push_cast; ring
      rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hc : ((m₀ + 1 - 1 : ℕ) : ℝ) = (m₀ : ℝ) := by
        rcases Nat.eq_zero_or_pos m₀ with rfl | hp <;> simp
      rw [hc, mul_sub, hind m₀]; ring
    calc ∑ j ∈ Icc 1 m₀, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j)
        ≤ ∑ j ∈ Icc 1 m₀, (((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * (C_cap / (b : ℝ)) := sum_le_sum hpt
      _ = (C_cap / (b : ℝ) ^ 2) * ∑ j ∈ Icc 1 m₀, ((m₀ : ℝ) + 1 - (j : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      _ = C_cap * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) := by
          have : ∑ j ∈ Icc 1 m₀, ((m₀ : ℝ) + 1 - (j : ℝ)) = (m₀ : ℝ) * ((m₀ : ℝ) + 1) / 2 := by linarith
          rw [this]; ring
  have hsum_split : ∑ j ∈ Icc 1 b, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j) =
      (∑ j ∈ Icc 1 m₀, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j)) +
      (∑ j ∈ Icc (m₀ + 1) b, ((((m₀ : ℝ) + 1 - (j : ℝ)) / (b : ℝ)) * D_s j)) := by
    rw [hsplit, sum_union hdj]
  rw [hdecomp, hsum_split]
  have h1 : (((b - m₀ : ℕ) : ℝ) / (b : ℝ)) * (∑ j ∈ Icc 1 b, D_s j) ≤
      (((b - m₀ : ℕ) : ℝ) / (b : ℝ)) * D_tot :=
    mul_le_mul_of_nonneg_left hD_sum (by positivity)
  linarith

/-- Capped per-layer `S`-fraction at BFS layer `s` from `u`: `fFrac u s ∈ [0, 1]`. -/
noncomputable def fFrac (D : CH.Digraph) (V S : Finset ℕ) (r u s : ℕ) : ℝ :=
  min 1 (((bfs D V u s ∩ S).card : ℝ) / (r : ℝ))

/-- Geometric-weighted `b`-step `S`-potential `Φ̃(u) := ∑_{s=1}^b w_s * fFrac u s`. -/
noncomputable def geomPot (D : CH.Digraph) (V S : Finset ℕ) (b r u : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 b, geomWeight b s * fFrac D V S r u s

theorem fFrac_nonneg (D : CH.Digraph) (V S : Finset ℕ) (r u s : ℕ) :
    0 ≤ fFrac D V S r u s := by
  unfold fFrac; exact le_min zero_le_one (by positivity)

theorem fFrac_le_one (D : CH.Digraph) (V S : Finset ℕ) (r u s : ℕ) :
    fFrac D V S r u s ≤ 1 := by
  unfold fFrac; exact min_le_left _ _

theorem geomPot_nonneg {D : CH.Digraph} {V S : Finset ℕ} {b r u : ℕ} (hb : 1 ≤ b) :
    0 ≤ geomPot D V S b r u :=
  sum_nonneg fun s _ => mul_nonneg (geomWeight_pos hb).le (fFrac_nonneg D V S r u s)

theorem geomPot_le_bound {D : CH.Digraph} {V S : Finset ℕ} {b r u : ℕ} (hb : 1 ≤ b) :
    geomPot D V S b r u ≤ (b : ℝ) * ((1 + 1 / (b : ℝ)) ^ b - 1) := by
  have h1 : geomPot D V S b r u ≤ ∑ s ∈ Icc 1 b, geomWeight b s :=
    sum_le_sum fun s _ => by
      have := mul_le_mul_of_nonneg_left (fFrac_le_one D V S r u s) (geomWeight_pos (s := s) hb).le
      linarith
  have h2 := geomWeight_sum_sub_one hb
  rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at h2
  have hc : b + 1 - 1 = b := by omega
  rw [hc] at h2
  linarith

set_option maxHeartbeats 600000 in
/-- **Theorem 2(4) — Sharp `O(1 / b)` `Mini-Gap B-In` Potential Step Bound on `V_0` (ZERO Double-Counting!):**
On any clean `b`-layer system `B 1 .. B b` (`P := ⋃_{j=1}^b B j`, disjoint internal set `P_int`,
`2 * b = q`, `|B j| ∈ {r - 1, r}`, `RootStratified`, zero backward pairs on `S ⊆ V` from `Layer-Locking`):
for ANY nonnegative transition weights `K` with `K u ≤ (1 + ε) / (b * r)` on `P` and
`∑_{u ∈ P_int} K u ≤ (1 + ε) / (2 * b)`, setting
- `fLayer t := ((B t ∩ S).card : ℝ) / (r : ℝ)`,
- `fOut u s := min 1 (((bfs D V u s ∩ (S \ P)).card : ℝ) / (r : ℝ))`,
- `T_out s := ∑ u ∈ P, K u * fOut u s`,
and allowing an exception set `X_exc` of `S`-vertices where `hno_back` is waived (contributing
at most `X_exc.card / r`), we have the exact zero-double-counting step bound:
`(1 / b) * (∑ u ∈ P ∪ P_int, K u * geomPot u) - (1 / b) * (∑ t ∈ Icc 1 b, w_t * fLayer t) ≤`
`  (1 / b) * ∑ s ∈ Icc 1 b, w_s * T_out s - (1 / b) * ∑ t ∈ Icc 1 b, fLayer t +`
`  ε * (w_b^full - 2) + ((1 + ε) / b) * (w_b^full * (3 / 2 + (7 / 6) * (b / r) + |X_exc| / r) + (w_b^full - 1) / 2)`! -/
theorem geom_potential_step_in_bound
    {D : CH.Digraph} {V S P_int X_exc : Finset ℕ} {B : ℕ → Finset ℕ} {K : ℕ → ℝ} {q b r : ℕ} {ε : ℝ}
    (free : QFree D V q) (hb1 : 1 ≤ b) (hb_eq : 2 * b = q) (hr1 : 1 ≤ r) (hε : 0 ≤ ε)
    (sub : ∀ i, 1 ≤ i → i ≤ b → B i ⊆ V)
    (disj : ∀ i₁ i₂, 1 ≤ i₁ → i₁ ≤ b → 1 ≤ i₂ → i₂ ≤ b → i₁ ≠ i₂ → Disjoint (B i₁) (B i₂))
    (stepL : ∀ i, 1 ≤ i → i ≤ b - 1 → ∀ v ∈ B i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion B)
    (hBlo : ∀ i, 1 ≤ i → i ≤ b → r - 1 ≤ (B i).card)
    (hBhi : ∀ i, 1 ≤ i → i ≤ b → (B i).card ≤ r)
    (hlow_rs : ∀ u ∈ (Icc 1 b).biUnion B, ∀ m, m ≤ b → m * (r - 1) ≤ (puncture D V u m).card)
    (hno_back : ∀ t ∈ Icc 1 b, ∀ x ∈ (B t ∩ S) \ X_exc, ∀ j ∈ Icc (t + 1) b, ∀ u ∈ B j,
      x ∉ puncture D V u (b - j))
    (hdisj_int : Disjoint ((Icc 1 b).biUnion B) P_int)
    (hK_nn : ∀ u ∈ ((Icc 1 b).biUnion B) ∪ P_int, 0 ≤ K u)
    (hK_ub : ∀ u ∈ (Icc 1 b).biUnion B, K u ≤ (1 + ε) / ((b : ℝ) * (r : ℝ)))
    (hK_int : ∑ u ∈ P_int, K u ≤ (1 + ε) / (2 * (b : ℝ))) :
    let P := (Icc 1 b).biUnion B
    let fLayer := fun t => ((B t ∩ S).card : ℝ) / (r : ℝ)
    let fOut := fun u s => min 1 (((bfs D V u s ∩ (S \ P)).card : ℝ) / (r : ℝ))
    let T_out := fun s => ∑ u ∈ P, K u * fOut u s
    let wb := (1 + 1 / (b : ℝ)) ^ b
    (1 / (b : ℝ)) * (∑ u ∈ P ∪ P_int, K u * geomPot D V S b r u) -
      (1 / (b : ℝ)) * (∑ t ∈ Icc 1 b, geomWeight b t * fLayer t) ≤
      (1 / (b : ℝ)) * (∑ s ∈ Icc 1 b, geomWeight b s * T_out s) -
      (1 / (b : ℝ)) * (∑ t ∈ Icc 1 b, fLayer t) +
      ε * (wb - 2) +
      ((1 + ε) / (b : ℝ)) *
        (wb * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)) + (X_exc.card : ℝ) / (r : ℝ)) + (wb - 1) / 2) := by
  classical
  intro P fLayer fOut T_out wb
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1ε : (0 : ℝ) ≤ 1 + ε := by linarith
  have hwb_ge1 : (1 : ℝ) ≤ wb := one_le_pow₀ (by linarith [div_pos zero_lt_one hbpos])
  -- Split `P ∪ P_int`:
  rw [sum_union hdisj_int]
  -- 1. Bound internal `P_int` contribution:
  have hint_le : (1 / (b : ℝ)) * (∑ u ∈ P_int, K u * geomPot D V S b r u) ≤
      ((1 + ε) / (b : ℝ)) * ((wb - 1) / 2) := by
    have h1 : ∑ u ∈ P_int, K u * geomPot D V S b r u ≤
        (∑ u ∈ P_int, K u) * ((b : ℝ) * (wb - 1)) := by
      rw [sum_mul]
      exact sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_left (geomPot_le_bound hb1) (hK_nn u (mem_union_right _ hu))
    have h2 : (∑ u ∈ P_int, K u) * ((b : ℝ) * (wb - 1)) ≤
        ((1 + ε) / (2 * (b : ℝ))) * ((b : ℝ) * (wb - 1)) :=
      mul_le_mul_of_nonneg_right hK_int (mul_nonneg hbpos.le (by linarith))
    have h3 : (1 / (b : ℝ)) * (((1 + ε) / (2 * (b : ℝ))) * ((b : ℝ) * (wb - 1))) =
        ((1 + ε) / (b : ℝ)) * ((wb - 1) / 2) := by field_simp [hbpos.ne']
    calc (1 / (b : ℝ)) * (∑ u ∈ P_int, K u * geomPot D V S b r u)
        ≤ (1 / (b : ℝ)) * (((1 + ε) / (2 * (b : ℝ))) * ((b : ℝ) * (wb - 1))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = ((1 + ε) / (b : ℝ)) * ((wb - 1) / 2) := h3
  -- 2. Split `fFrac u s ≤ fIn u s + fOut u s` for every `u ∈ P`:
  let fIn := fun u s => ((bfs D V u s ∩ (S ∩ P)).card : ℝ) / (r : ℝ)
  have hf_split : ∀ u s, fFrac D V S r u s ≤ fIn u s + fOut u s := by
    intro u s
    have hsub : bfs D V u s ∩ S ⊆ (bfs D V u s ∩ (S ∩ P)) ∪ (bfs D V u s ∩ (S \ P)) := by
      intro x hx
      obtain ⟨hxb, hxS⟩ := mem_inter.mp hx
      by_cases hxP : x ∈ P
      · exact mem_union_left _ (mem_inter.mpr ⟨hxb, mem_inter.mpr ⟨hxS, hxP⟩⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hxb, mem_sdiff.mpr ⟨hxS, hxP⟩⟩)
    have hcard : ((bfs D V u s ∩ S).card : ℝ) ≤
        ((bfs D V u s ∩ (S ∩ P)).card : ℝ) + ((bfs D V u s ∩ (S \ P)).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have ha : 0 ≤ ((bfs D V u s ∩ (S ∩ P)).card : ℝ) / (r : ℝ) := by positivity
    unfold fFrac
    dsimp only [fIn, fOut]
    by_cases hc : 1 ≤ ((bfs D V u s ∩ (S \ P)).card : ℝ) / (r : ℝ)
    · rw [min_eq_left hc]
      exact (min_le_left _ _).trans (by linarith)
    · push Not at hc
      rw [min_eq_right hc.le]
      refine (min_le_right _ _).trans ?_
      rw [← add_div]
      exact div_le_div_of_nonneg_right hcard hrpos.le
  have hP_split : ∑ u ∈ P, K u * geomPot D V S b r u ≤
      (∑ u ∈ P, K u * ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s) +
      (∑ s ∈ Icc 1 b, geomWeight b s * T_out s) := by
    have h1 : ∑ u ∈ P, K u * geomPot D V S b r u ≤
        ∑ u ∈ P, K u * ((∑ s ∈ Icc 1 b, geomWeight b s * fIn u s) +
          (∑ s ∈ Icc 1 b, geomWeight b s * fOut u s)) := by
      refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (hK_nn u (mem_union_left _ hu))
      rw [← sum_add_distrib]
      exact sum_le_sum fun s _ => by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hf_split u s) (geomWeight_pos hb1).le
    refine h1.trans (le_of_eq ?_)
    have h2 : ∑ u ∈ P, K u * ((∑ s ∈ Icc 1 b, geomWeight b s * fIn u s) +
        (∑ s ∈ Icc 1 b, geomWeight b s * fOut u s)) =
        (∑ u ∈ P, K u * ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s) +
        (∑ u ∈ P, ∑ s ∈ Icc 1 b, K u * (geomWeight b s * fOut u s)) := by
      simp_rw [mul_add, sum_add_distrib, mul_sum]
    rw [h2]; congr 1
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [T_out]; rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  -- 3. Bound the `fIn` double sum using `ball_double_count_short_long` + `ball_same_layer_and_backward_markov`!
  let S_short := (P ×ˢ P).filter (fun p => p.2 ∈ puncture D V p.1 (b - layerIdx B b p.1))
  let S_long := (P ×ˢ P).filter (fun p =>
    p.2 ∈ puncture D V p.1 b ∧ p.2 ∉ puncture D V p.1 (b - layerIdx B b p.1))
  let S_fwd := S_short.filter (fun p => layerIdx B b p.1 < layerIdx B b p.2)
  let S_same := S_short.filter (fun p => layerIdx B b p.2 = layerIdx B b p.1)
  have hdc := ball_double_count_short_long free hb1 hb_eq hr1 sub disj stepL hBlo hBhi hlow_rs
  have hsb := ball_same_layer_and_backward_markov free hb1 hb_eq hr1 le_rfl sub disj stepL hBlo hBhi hlow_rs
  -- Rewrite `∑_{u ∈ P} ∑_{s=1}^b w_s * |(bfs u s) ∩ (S ∩ P)|` as a pair sum over `R_S ⊆ (P ×ˢ P)`:
  let R_S := (P ×ˢ (S ∩ P)).filter (fun p => p.2 ∈ puncture D V p.1 b)
  have hfin_eq : ∑ u ∈ P, K u * ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s ≤
      ((1 + ε) / ((b : ℝ) * (r : ℝ) ^ 2)) * ∑ p ∈ R_S, geomWeight b (bfsDist D V p.1 b p.2) := by
    have hK_step : ∑ u ∈ P, K u * ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s ≤
        ((1 + ε) / ((b : ℝ) * (r : ℝ))) * ∑ u ∈ P, ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s := by
      rw [mul_sum]
      refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hK_ub u hu) ?_
      exact sum_nonneg fun s _ => mul_nonneg (geomWeight_pos hb1).le (by positivity)
    refine hK_step.trans (le_of_eq ?_)
    have hrew_u : ∀ u ∈ P, ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s =
        (1 / (r : ℝ)) * ∑ x ∈ (S ∩ P).filter (fun x => x ∈ puncture D V u b), geomWeight b (bfsDist D V u b x) := by
      intro u _
      have hfilt_eq : (S ∩ P).filter (fun x => x ∈ puncture D V u b) =
          (Icc 1 b).biUnion (fun s => bfs D V u s ∩ (S ∩ P)) := by
        ext x; simp only [mem_filter, mem_biUnion, mem_inter, puncture]
        constructor
        · rintro ⟨hxSP, s, hs, hxs⟩; exact ⟨s, hs, hxs, hxSP⟩
        · rintro ⟨s, hs, hxs, hxSP⟩; exact ⟨hxSP, s, hs, hxs⟩
      have hdj_s : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (fun s => bfs D V u s ∩ (S ∩ P)) :=
        fun s₁ _ s₂ _ hne => (bfs_disj s₁ s₂ hne).mono inter_subset_left inter_subset_left
      rw [hfilt_eq, sum_biUnion hdj_s, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have hpt : ∀ x ∈ bfs D V u s ∩ (S ∩ P), geomWeight b (bfsDist D V u b x) = geomWeight b s := fun x hx => by
        rw [bfsDist_eq (mem_Icc.mp hs).1 (mem_Icc.mp hs).2 (mem_inter.mp hx).1]
      rw [sum_congr rfl hpt, sum_const, nsmul_eq_mul]
      dsimp only [fIn]; ring
    rw [sum_congr rfl hrew_u, ← mul_sum]
    have hRS_eq : ∑ u ∈ P, ∑ x ∈ (S ∩ P).filter (fun x => x ∈ puncture D V u b), geomWeight b (bfsDist D V u b x) =
        ∑ p ∈ R_S, geomWeight b (bfsDist D V p.1 b p.2) := by
      rw [show R_S = (P ×ˢ (S ∩ P)).filter (fun p => p.2 ∈ puncture D V p.1 b) from rfl,
          sum_filter, sum_product]
      exact sum_congr rfl fun u _ => sum_filter _ _
    rw [hRS_eq]; ring
  -- Partition `R_S` into `R_S ∩ S_fwd`, `R_S ∩ S_same`, and `R_S ∩ S_long` (since `R_S ∩ S_back = ∅` by `hno_back`!):
  let S_exc := R_S.filter (fun p => p.2 ∈ X_exc)
  have hRS_sub : R_S ⊆ ((R_S ∩ S_fwd) ∪ (R_S ∩ S_same) ∪ (R_S ∩ S_long)) ∪
      (S_exc \ ((R_S ∩ S_fwd) ∪ (R_S ∩ S_same) ∪ (R_S ∩ S_long))) := by
    intro ⟨u, x⟩ hp
    obtain ⟨hprod, hxp⟩ := mem_filter.mp hp
    obtain ⟨huP, hxSP⟩ := mem_product.mp hprod
    obtain ⟨hxS, hxP⟩ := mem_inter.mp hxSP
    by_cases hsh : x ∈ puncture D V u (b - layerIdx B b u)
    · have hp_sh : (u, x) ∈ S_short := mem_filter.mpr ⟨mem_product.mpr ⟨huP, hxP⟩, hsh⟩
      obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huP
      obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxP
      have hlj := layerIdx_eq disj (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj
      have hlt := layerIdx_eq disj (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hxt
      rcases lt_trichotomy j t with hlt' | rfl | hgt'
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hp, mem_filter.mpr ⟨hp_sh, by omega⟩⟩)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hp, mem_filter.mpr ⟨hp_sh, by omega⟩⟩)))
      · by_cases hxE : x ∈ X_exc
        · by_cases hmem3 : (u, x) ∈ (R_S ∩ S_fwd) ∪ (R_S ∩ S_same) ∪ (R_S ∩ S_long)
          · exact mem_union_left _ hmem3
          · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp, hxE⟩, hmem3⟩)
        · exfalso
          rw [hlj] at hsh
          exact hno_back t ht x (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxt, hxS⟩, hxE⟩)
            j (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hj).2⟩) u huj hsh
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hp, mem_filter.mpr ⟨mem_product.mpr ⟨huP, hxP⟩, hxp, hsh⟩⟩))
  have hRS_sum_le : ∑ p ∈ R_S, geomWeight b (bfsDist D V p.1 b p.2) ≤
      (∑ p ∈ R_S ∩ S_fwd, geomWeight b (bfsDist D V p.1 b p.2)) +
      (∑ p ∈ R_S ∩ S_same, geomWeight b (bfsDist D V p.1 b p.2)) +
      (∑ p ∈ R_S ∩ S_long, geomWeight b (bfsDist D V p.1 b p.2)) +
      (∑ p ∈ S_exc, geomWeight b (bfsDist D V p.1 b p.2)) := by
    have hnn : ∀ p : ℕ × ℕ, 0 ≤ geomWeight b (bfsDist D V p.1 b p.2) := fun _ => (geomWeight_pos hb1).le
    have h1 := sum_le_sum_of_subset_of_nonneg hRS_sub fun p _ _ => hnn p
    have hdj1 : Disjoint (R_S ∩ S_fwd) (R_S ∩ S_same) :=
      disjoint_left.mpr fun p h1 h2 => by
        have := (mem_filter.mp (mem_inter.mp h1).2).2
        have := (mem_filter.mp (mem_inter.mp h2).2).2; omega
    have hdj2 : Disjoint ((R_S ∩ S_fwd) ∪ (R_S ∩ S_same)) (R_S ∩ S_long) :=
      disjoint_left.mpr fun p h1 h2 => by
        have hnot := (mem_filter.mp (mem_inter.mp h2).2).2.2
        rcases mem_union.mp h1 with ha | hb
        · exact hnot (mem_filter.mp (mem_filter.mp (mem_inter.mp ha).2).1).2
        · exact hnot (mem_filter.mp (mem_filter.mp (mem_inter.mp hb).2).1).2
    have hdj3 : Disjoint ((R_S ∩ S_fwd) ∪ (R_S ∩ S_same) ∪ (R_S ∩ S_long))
        (S_exc \ ((R_S ∩ S_fwd) ∪ (R_S ∩ S_same) ∪ (R_S ∩ S_long))) := disjoint_sdiff
    rw [sum_union hdj3, sum_union hdj2, sum_union hdj1] at h1
    have hle_exc : ∑ p ∈ S_exc \ ((R_S ∩ S_fwd) ∪ (R_S ∩ S_same) ∪ (R_S ∩ S_long)),
        geomWeight b (bfsDist D V p.1 b p.2) ≤ ∑ p ∈ S_exc, geomWeight b (bfsDist D V p.1 b p.2) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun p _ _ => hnn p
    linarith
  -- Triangle inequality `layerIdx x ≤ layerIdx u + bfsDist u x` on `S_short`:
  have htri_idx : ∀ p ∈ S_short, layerIdx B b p.2 ≤ layerIdx B b p.1 + bfsDist D V p.1 b p.2 := by
    intro ⟨u, x⟩ hp
    obtain ⟨hprod, hxp⟩ := mem_filter.mp hp
    obtain ⟨huP, hxP⟩ := mem_product.mp hprod
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huP
    obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxP
    rw [layerIdx_eq disj (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj] at hxp ⊢
    rw [layerIdx_eq disj (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hxt]
    obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
    have hm1 := (mem_Icc.mp hm).1; have hmb := (mem_Icc.mp hm).2
    rw [bfsDist_eq hm1 (by omega) hxm]
    have hstep_m : ∀ s ≤ b - j, ∀ w ∈ bfs D V u s, w ∈ (Icc 1 (j + s)).biUnion B := by
      intro s hs
      induction s with
      | zero =>
        intro w hw
        have hw' : w = u := by simpa [bfs] using hw
        subst hw'
        exact mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩, huj⟩
      | succ s' ih =>
        intro w hw
        obtain ⟨y, hy, hyw⟩ := bfs_parent (sub j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj) (by omega) hw
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp (ih (by omega) y hy)
        have hwV : w ∈ V := bfs_sub (sub j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj) (s' + 1) hw
        have hwin := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) y hyi
          (mem_outN.mpr ⟨hwV, hyw⟩)
        obtain ⟨i', hi', hwi'⟩ := mem_biUnion.mp hwin
        exact mem_biUnion.mpr ⟨i', mem_Icc.mpr ⟨(mem_Icc.mp hi').1,
          by have := (mem_Icc.mp hi').2; have := (mem_Icc.mp hi).2; omega⟩, hwi'⟩
    obtain ⟨i', hi', hxi'⟩ := mem_biUnion.mp (hstep_m m hmb x hxm)
    have hteq : t = i' := by
      by_contra hne
      exact disjoint_left.mp (disj t i' (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 (mem_Icc.mp hi').1
        (by have := (mem_Icc.mp hi').2; omega) hne) hxt hxi'
    have := (mem_Icc.mp hi').2; omega
  -- Bound `R_S ∩ S_fwd`: split `w_{bfsDist} ≤ w_{j(x) - j(u)} + (wb / b) * ℓ(u, x)`:
  have hfwd_le : ∑ p ∈ R_S ∩ S_fwd, geomWeight b (bfsDist D V p.1 b p.2) ≤
      (b : ℝ) * (r : ℝ) ^ 2 * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) +
      (wb / (b : ℝ)) * ∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ) := by
    have hpt : ∀ p ∈ R_S ∩ S_fwd, geomWeight b (bfsDist D V p.1 b p.2) ≤
        geomWeight b (layerIdx B b p.2 - layerIdx B b p.1) +
        (wb / (b : ℝ)) * ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ) := by
      intro ⟨u, x⟩ hp
      have hp_sh := (mem_filter.mp (mem_inter.mp hp).2).1
      have hlt := (mem_filter.mp (mem_inter.mp hp).2).2
      have htri := htri_idx (u, x) hp_sh
      dsimp only at hlt htri
      have hxp := (mem_filter.mp (mem_inter.mp hp).1).2
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
      have hdist_eq : bfsDist D V u b x = m := bfsDist_eq (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hxm
      have hdist_le_b : bfsDist D V u b x ≤ b := by rw [hdist_eq]; exact (mem_Icc.mp hm).2
      have ha1 : 1 ≤ layerIdx B b x - layerIdx B b u := by omega
      have hsum_eq : (layerIdx B b x - layerIdx B b u) + (bfsDist D V u b x + layerIdx B b u - layerIdx B b x) =
          bfsDist D V u b x := by omega
      have hdiff := geomWeight_diff_le hb1 ha1 (hsum_eq.le.trans hdist_le_b)
      rw [hsum_eq] at hdiff
      linarith
    have h1 := sum_le_sum hpt
    rw [sum_add_distrib, ← mul_sum] at h1
    have hbase_le : ∑ p ∈ R_S ∩ S_fwd, geomWeight b (layerIdx B b p.2 - layerIdx B b p.1) ≤
        (b : ℝ) * (r : ℝ) ^ 2 * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) := by
      let BaseSet := (Icc 1 b).biUnion fun t =>
        ((Icc 1 (t - 1)).biUnion B) ×ˢ (B t ∩ S)
      have hsub_base : R_S ∩ S_fwd ⊆ BaseSet := by
        intro ⟨u, x⟩ hp
        obtain ⟨huP, hxSP⟩ := mem_product.mp (mem_filter.mp (mem_inter.mp hp).1).1
        obtain ⟨hxS, hxP⟩ := mem_inter.mp hxSP
        have hlt := (mem_filter.mp (mem_inter.mp hp).2).2
        obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huP
        obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hxP
        rw [layerIdx_eq disj (mem_Icc.mp hj).1 (mem_Icc.mp hj).2 huj,
            layerIdx_eq disj (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 hxt] at hlt
        exact mem_biUnion.mpr ⟨t, ht, mem_product.mpr ⟨
          mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by omega⟩, huj⟩,
          mem_inter.mpr ⟨hxt, hxS⟩⟩⟩
      have h1_sub : ∑ p ∈ R_S ∩ S_fwd, geomWeight b (layerIdx B b p.2 - layerIdx B b p.1) ≤
          ∑ p ∈ BaseSet, geomWeight b (layerIdx B b p.2 - layerIdx B b p.1) :=
        sum_le_sum_of_subset_of_nonneg hsub_base fun p _ _ => (geomWeight_pos hb1).le
      have hdj_t : Set.PairwiseDisjoint (Icc 1 b : Set ℕ) (fun t => ((Icc 1 (t - 1)).biUnion B) ×ˢ (B t ∩ S)) := by
        intro t₁ ht₁ t₂ ht₂ hne
        exact disjoint_left.mpr fun ⟨_, x⟩ h1 h2 =>
          disjoint_left.mp (disj t₁ t₂ (mem_Icc.mp ht₁).1 (mem_Icc.mp ht₁).2
            (mem_Icc.mp ht₂).1 (mem_Icc.mp ht₂).2 hne)
            (mem_inter.mp (mem_product.mp h1).2).1 (mem_inter.mp (mem_product.mp h2).2).1
      rw [sum_biUnion hdj_t] at h1_sub
      refine h1_sub.trans ?_
      rw [mul_sum]
      refine sum_le_sum fun t ht => ?_
      have hdj_j : Set.PairwiseDisjoint (Icc 1 (t - 1) : Set ℕ) B := fun j₁ hj₁ j₂ hj₂ hne =>
        disj j₁ j₂ (mem_Icc.mp hj₁).1 (by have := (mem_Icc.mp hj₁).2; have := (mem_Icc.mp ht).2; omega)
          (mem_Icc.mp hj₂).1 (by have := (mem_Icc.mp hj₂).2; have := (mem_Icc.mp ht).2; omega) hne
      rw [sum_product, sum_biUnion hdj_j]
      have hinner : ∑ j ∈ Icc 1 (t - 1), ∑ u ∈ B j, ∑ x ∈ B t ∩ S,
          geomWeight b (layerIdx B b x - layerIdx B b u) =
          ∑ j ∈ Icc 1 (t - 1), ((B j).card : ℝ) * ((B t ∩ S).card : ℝ) * geomWeight b (t - j) := by
        refine sum_congr rfl fun j hj => ?_
        have hpt_ux : ∀ u ∈ B j, ∑ x ∈ B t ∩ S, geomWeight b (layerIdx B b x - layerIdx B b u) =
            ((B t ∩ S).card : ℝ) * geomWeight b (t - j) := fun u hu => by
          have hpt_x : ∀ x ∈ B t ∩ S, geomWeight b (layerIdx B b x - layerIdx B b u) = geomWeight b (t - j) :=
            fun x hx => by
              rw [layerIdx_eq disj (mem_Icc.mp ht).1 (mem_Icc.mp ht).2 (mem_inter.mp hx).1,
                  layerIdx_eq disj (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; have := (mem_Icc.mp ht).2; omega) hu]
          rw [sum_congr rfl hpt_x, sum_const, nsmul_eq_mul]
        rw [sum_congr rfl hpt_ux, sum_const, nsmul_eq_mul]; ring
      rw [hinner]
      calc ∑ j ∈ Icc 1 (t - 1), ((B j).card : ℝ) * ((B t ∩ S).card : ℝ) * geomWeight b (t - j)
          ≤ ∑ j ∈ Icc 1 (t - 1), (r : ℝ) * ((B t ∩ S).card : ℝ) * geomWeight b (t - j) :=
            sum_le_sum fun j hj => by
              have hBj : ((B j).card : ℝ) ≤ (r : ℝ) := by
                exact_mod_cast hBhi j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; have := (mem_Icc.mp ht).2; omega)
              have hnn : 0 ≤ ((B t ∩ S).card : ℝ) * geomWeight b (t - j) :=
                mul_nonneg (Nat.cast_nonneg _) (geomWeight_pos hb1).le
              nlinarith
        _ = (r : ℝ) * ((B t ∩ S).card : ℝ) * ∑ j ∈ Icc 1 (t - 1), geomWeight b (t - j) := by
            rw [← mul_sum]
        _ = (b : ℝ) * (r : ℝ) ^ 2 * ((geomWeight b t - 1) * fLayer t) := by
            rw [geomWeight_sum_Icc_pred hb1 (mem_Icc.mp ht).1]
            dsimp only [fLayer]; field_simp [hrpos.ne']
    have hdel_le : ∑ p ∈ R_S ∩ S_fwd, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ) ≤
        ∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (inter_subset_right.trans (filter_subset _ _)) fun _ _ _ => Nat.cast_nonneg _
    have hdel_mul := mul_le_mul_of_nonneg_left hdel_le (by positivity : (0 : ℝ) ≤ wb / (b : ℝ))
    linarith
  -- Bound `R_S ∩ S_same` and `R_S ∩ S_long` using `geomWeight b (bfsDist ...) ≤ wb`:
  have hsame_sum : ∑ p ∈ R_S ∩ S_same, geomWeight b (bfsDist D V p.1 b p.2) ≤ wb * (S_same.card : ℝ) := by
    calc ∑ p ∈ R_S ∩ S_same, geomWeight b (bfsDist D V p.1 b p.2)
        ≤ ∑ _p ∈ R_S ∩ S_same, wb := sum_le_sum fun ⟨u, x⟩ hp => by
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp (mem_filter.mp (mem_inter.mp hp).1).2
          rw [bfsDist_eq (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hxm]
          exact geomWeight_le_pow_b hb1 (mem_Icc.mp hm).2
      _ = ((R_S ∩ S_same).card : ℝ) * wb := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (S_same.card : ℝ) * wb := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) (by positivity)
      _ = wb * (S_same.card : ℝ) := mul_comm _ _
  have hlong_sum : ∑ p ∈ R_S ∩ S_long, geomWeight b (bfsDist D V p.1 b p.2) ≤ wb * (S_long.card : ℝ) := by
    calc ∑ p ∈ R_S ∩ S_long, geomWeight b (bfsDist D V p.1 b p.2)
        ≤ ∑ _p ∈ R_S ∩ S_long, wb := sum_le_sum fun ⟨u, x⟩ hp => by
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp (mem_filter.mp (mem_inter.mp hp).1).2
          rw [bfsDist_eq (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hxm]
          exact geomWeight_le_pow_b hb1 (mem_Icc.mp hm).2
      _ = ((R_S ∩ S_long).card : ℝ) * wb := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (S_long.card : ℝ) * wb := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right) (by positivity)
      _ = wb * (S_long.card : ℝ) := mul_comm _ _
  -- Combine `S_long` + delay (from `hdc.2.2` — ZERO double counting!) + `S_same` (from `hsb.1`):
  have hcomb_dc : (wb / (b : ℝ)) * (∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ)) +
      wb * (S_long.card : ℝ) + wb * (S_same.card : ℝ) ≤
      wb * ((b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)))) := by
    have h3R : 6 * (b : ℝ) * (S_long.card : ℝ) +
        6 * ∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ) ≤
        6 * (b : ℝ) ^ 2 * (r : ℝ) ^ 2 + 7 * (b : ℝ) ^ 3 * (r : ℝ) := by
      have hcast : ((6 * b * S_long.card +
          6 * ∑ p ∈ S_short, (bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2) : ℕ) : ℝ) ≤
          ((6 * b ^ 2 * r ^ 2 + 7 * b ^ 3 * r : ℕ) : ℝ) := by exact_mod_cast hdc.2.2
      push_cast at hcast; exact hcast
    have hsR : 2 * (S_same.card : ℝ) ≤ (b : ℝ) * (r : ℝ) ^ 2 := by
      have hcast : ((2 * S_same.card : ℕ) : ℝ) ≤ ((b * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hsb.1
      push_cast at hcast; exact hcast
    have hdiv : (1 / (b : ℝ)) * (∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ)) +
        (S_long.card : ℝ) + (S_same.card : ℝ) ≤
        (b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ))) := by
      have hstep1 : (1 / (6 * (b : ℝ))) * (6 * (b : ℝ) * (S_long.card : ℝ) +
          6 * ∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ)) ≤
          (1 / (6 * (b : ℝ))) * (6 * (b : ℝ) ^ 2 * (r : ℝ) ^ 2 + 7 * (b : ℝ) ^ 3 * (r : ℝ)) :=
        mul_le_mul_of_nonneg_left h3R (by positivity)
      have heq1 : (1 / (6 * (b : ℝ))) * (6 * (b : ℝ) * (S_long.card : ℝ) +
          6 * ∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ)) =
          (S_long.card : ℝ) + (1 / (b : ℝ)) * ∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ) := by
        field_simp [hbpos.ne']
      have heq2 : (1 / (6 * (b : ℝ))) * (6 * (b : ℝ) ^ 2 * (r : ℝ) ^ 2 + 7 * (b : ℝ) ^ 3 * (r : ℝ)) +
          ((b : ℝ) * (r : ℝ) ^ 2) / 2 =
          (b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ))) := by
        field_simp [hbpos.ne', hrpos.ne']; ring
      rw [heq1] at hstep1
      linarith
    have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ wb)
    linarith [show wb * ((1 / (b : ℝ)) * (∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ)) +
      (S_long.card : ℝ) + (S_same.card : ℝ)) =
      (wb / (b : ℝ)) * (∑ p ∈ S_short, ((bfsDist D V p.1 b p.2 + layerIdx B b p.1 - layerIdx B b p.2 : ℕ) : ℝ)) +
      wb * (S_long.card : ℝ) + wb * (S_same.card : ℝ) by ring]
  -- 4. Base telescoping `((1 + ε) / b) * ∑ (w_t - 1) * fLayer t - (1 / b) * ∑ w_t * fLayer t ≤ -(1 / b) * ∑ fLayer t + ε * (wb - 2)`:
  have hbase_tele : ((1 + ε) / (b : ℝ)) * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) -
      (1 / (b : ℝ)) * (∑ t ∈ Icc 1 b, geomWeight b t * fLayer t) ≤
      -(1 / (b : ℝ)) * (∑ t ∈ Icc 1 b, fLayer t) + ε * (wb - 2) := by
    have hdiff_id : ((1 + ε) / (b : ℝ)) * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) -
        (1 / (b : ℝ)) * (∑ t ∈ Icc 1 b, geomWeight b t * fLayer t) =
        -(1 / (b : ℝ)) * (∑ t ∈ Icc 1 b, fLayer t) +
        (ε / (b : ℝ)) * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) := by
      have h1 : ∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t =
          (∑ t ∈ Icc 1 b, geomWeight b t * fLayer t) - ∑ t ∈ Icc 1 b, fLayer t := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      rw [h1]; ring
    rw [hdiff_id]
    have hf_le1 : ∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t ≤ ∑ t ∈ Icc 1 b, (geomWeight b t - 1) := by
      refine sum_le_sum fun t ht => ?_
      have hw1 : 0 ≤ geomWeight b t - 1 := by linarith [geomWeight_ge_one (s := t) hb1]
      have hf1 : fLayer t ≤ 1 := by
        dsimp only [fLayer]
        rw [div_le_one hrpos]
        exact_mod_cast (card_le_card inter_subset_left).trans (hBhi t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hf_le1 (by positivity : (0 : ℝ) ≤ ε / (b : ℝ))
    rw [geomWeight_sum_sub_one hb1] at hmul
    have hsimp : (ε / (b : ℝ)) * ((b : ℝ) * (wb - 2)) = ε * (wb - 2) := by
      dsimp only [wb]; field_simp [hbpos.ne']
    linarith
  have hexc_sum : ∑ p ∈ S_exc, geomWeight b (bfsDist D V p.1 b p.2) ≤
      wb * ((b : ℝ) * (r : ℝ) * (X_exc.card : ℝ)) := by
    have hP_le : P.card ≤ b * r := by
      calc P.card ≤ ∑ i ∈ Icc 1 b, (B i).card := card_biUnion_le
        _ ≤ ∑ _i ∈ Icc 1 b, r := sum_le_sum fun i hi => hBhi i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
        _ = b * r := by rw [sum_const, Nat.card_Icc, smul_eq_mul, show b + 1 - 1 = b by omega]
    have hsub_exc : S_exc ⊆ P ×ˢ X_exc := fun ⟨u, x⟩ hp => by
      obtain ⟨hR, hxE⟩ := mem_filter.mp hp
      exact mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hR).1).1, hxE⟩
    have hcard_exc : (S_exc.card : ℝ) ≤ (b : ℝ) * (r : ℝ) * (X_exc.card : ℝ) := by
      have h1 : S_exc.card ≤ b * r * X_exc.card :=
        (card_le_card hsub_exc).trans (by rw [card_product]; exact Nat.mul_le_mul_right _ hP_le)
      exact_mod_cast h1
    calc ∑ p ∈ S_exc, geomWeight b (bfsDist D V p.1 b p.2)
        ≤ ∑ _p ∈ S_exc, wb := sum_le_sum fun ⟨u, x⟩ hp => by
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp (mem_filter.mp (mem_filter.mp hp).1).2
          rw [bfsDist_eq (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hxm]
          exact geomWeight_le_pow_b hb1 (mem_Icc.mp hm).2
      _ = (S_exc.card : ℝ) * wb := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((b : ℝ) * (r : ℝ) * (X_exc.card : ℝ)) * wb := mul_le_mul_of_nonneg_right hcard_exc (by positivity)
      _ = wb * ((b : ℝ) * (r : ℝ) * (X_exc.card : ℝ)) := mul_comm _ _
  -- Assemble all pieces!
  have hfin_tot : (1 / (b : ℝ)) * (∑ u ∈ P, K u * ∑ s ∈ Icc 1 b, geomWeight b s * fIn u s) ≤
      ((1 + ε) / (b : ℝ)) * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) +
      ((1 + ε) / (b : ℝ)) * (wb * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)) + (X_exc.card : ℝ) / (r : ℝ))) := by
    have hRS_bound : ∑ p ∈ R_S, geomWeight b (bfsDist D V p.1 b p.2) ≤
        (b : ℝ) * (r : ℝ) ^ 2 * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) +
        wb * ((b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)) + (X_exc.card : ℝ) / (r : ℝ))) := by
      have hid_exc : wb * ((b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)))) +
          wb * ((b : ℝ) * (r : ℝ) * (X_exc.card : ℝ)) =
          wb * ((b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)) + (X_exc.card : ℝ) / (r : ℝ))) := by
        field_simp [hrpos.ne']
      linarith
    have h1 := mul_le_mul_of_nonneg_left (hfin_eq.trans (mul_le_mul_of_nonneg_left hRS_bound (by positivity)))
      (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
    have heq_rhs : (1 / (b : ℝ)) * (((1 + ε) / ((b : ℝ) * (r : ℝ) ^ 2)) *
        ((b : ℝ) * (r : ℝ) ^ 2 * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) +
         wb * ((b : ℝ) * (r : ℝ) ^ 2 * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)) + (X_exc.card : ℝ) / (r : ℝ))))) =
        ((1 + ε) / (b : ℝ)) * (∑ t ∈ Icc 1 b, (geomWeight b t - 1) * fLayer t) +
        ((1 + ε) / (b : ℝ)) * (wb * (3 / 2 + (7 / 6) * ((b : ℝ) / (r : ℝ)) + (X_exc.card : ℝ) / (r : ℝ))) := by
      field_simp [hbpos.ne', hrpos.ne']
    linarith
  have hP_scaled := mul_le_mul_of_nonneg_left hP_split (by positivity : (0 : ℝ) ≤ 1 / (b : ℝ))
  rw [mul_add] at hP_scaled
  linarith

/-- **Theorem 3 — Double-Lagrange `(k₀, m₀)` Excess-Augmented `b`-Step Fan Conservation (`Mini-Gap B-Out`):**
Combines:
- Markov stationarity `E_μ[K_ψ Φ̃ - Φ̃] = 0`,
- Theorem 2(4) (`V_0` step bound with error `eta_in`) + `V \ V_0` split `(E1s, E2)`,
- 1-line triangle cap `0 ≤ T_out s ≤ (s / b) * C_tri` + Lemma 3.1 (`geom_series_lagrange_upper` at `k₀`),
- Theorem 1(2) exact triangular sum bound + `triangular_lagrange_upper` at `m₀` on `D_j` (`0 ≤ D_j ≤ C_cap / b`, `∑ D_j ≤ delta_unc`)!
Yields the exact excess-augmented `E_μ[δ_b^{unc}]` lower bound (with ZERO `Real.log`, ZERO `Real.sqrt`, ZERO integrals!). -/
theorem excess_aug_fan_conservation
    {b k₀ m₀ : ℕ} {T_out D_s : ℕ → ℝ}
    {pF0 eta_in E1s E2 delta_unc M_eff C_tri C_cap : ℝ}
    (hb : 1 ≤ b) (hk0 : 1 ≤ k₀) (hk0b : k₀ ≤ b) (hm0 : m₀ < b)
    (hMeff : 0 < M_eff)
    (hstep_avg : pF0 - ((1 + 1 / (b : ℝ)) ^ b - 1) * E1s - (1 + 1 / (b : ℝ)) ^ b * E2 - eta_in ≤
      (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, geomWeight b s * T_out s)
    (hT_nn : ∀ s ∈ Icc 1 b, 0 ≤ T_out s)
    (hT_cap : ∀ s ∈ Icc 1 b, T_out s ≤ ((s : ℝ) / (b : ℝ)) * C_tri)
    (hT_tri : (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, T_out s ≤
      M_eff * ∑ j ∈ Icc 1 b, (((b - j + 1 : ℕ) : ℝ) / (b : ℝ)) * D_s j)
    (hD_nn : ∀ j ∈ Icc 1 b, 0 ≤ D_s j)
    (hD_cap : ∀ j ∈ Icc 1 b, D_s j ≤ C_cap / (b : ℝ))
    (hD_sum : ∑ j ∈ Icc 1 b, D_s j ≤ delta_unc) :
    let wb := (1 + 1 / (b : ℝ)) ^ b
    let lam := geomWeight b k₀
    let fac := ((b - m₀ : ℕ) : ℝ) / (b : ℝ)
    (1 / (lam * M_eff * fac)) * (pF0 - eta_in) -
      (C_tri / (M_eff * fac)) * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) -
      (C_cap / fac) * (((m₀ : ℝ) * ((m₀ : ℝ) + 1)) / (2 * (b : ℝ) ^ 2)) ≤
      delta_unc + ((wb - 1) / (lam * M_eff * fac)) * E1s + (wb / (lam * M_eff * fac)) * E2 := by
  intro wb lam fac
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam : 0 < lam := geomWeight_pos hb
  have hfac : 0 < fac := div_pos (Nat.cast_pos.mpr (by omega)) hbpos
  have hden : 0 < lam * M_eff * fac := by positivity
  have htri_ub := triangular_lagrange_upper hb hm0.le hD_nn hD_cap hD_sum
  have hU : (1 / (b : ℝ)) * ∑ s ∈ Icc 1 b, T_out s ≤
      M_eff * (fac * delta_unc + C_cap * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * (b : ℝ) ^ 2))) :=
    hT_tri.trans (mul_le_mul_of_nonneg_left htri_ub hMeff.le)
  have hlag := geom_series_lagrange_upper hb hk0 hk0b hT_nn hT_cap hU
  have hcomb : pF0 - (wb - 1) * E1s - wb * E2 - eta_in ≤
      lam * (M_eff * (fac * delta_unc + C_cap * ((m₀ : ℝ) * ((m₀ : ℝ) + 1) / (2 * (b : ℝ) ^ 2)))) +
      C_tri * lam * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) :=
    hstep_avg.trans hlag
  have hmul : (lam * M_eff * fac) *
      ((1 / (lam * M_eff * fac)) * (pF0 - eta_in) -
       (C_tri / (M_eff * fac)) * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) -
       (C_cap / fac) * (((m₀ : ℝ) * ((m₀ : ℝ) + 1)) / (2 * (b : ℝ) ^ 2))) ≤
      (lam * M_eff * fac) *
      (delta_unc + ((wb - 1) / (lam * M_eff * fac)) * E1s + (wb / (lam * M_eff * fac)) * E2) := by
    have hL : (lam * M_eff * fac) *
        ((1 / (lam * M_eff * fac)) * (pF0 - eta_in) -
         (C_tri / (M_eff * fac)) * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) -
         (C_cap / fac) * (((m₀ : ℝ) * ((m₀ : ℝ) + 1)) / (2 * (b : ℝ) ^ 2))) =
        (pF0 - eta_in) -
        C_tri * lam * (((b - k₀ : ℕ) : ℝ) * (((b - k₀ : ℕ) : ℝ) + 1) / (2 * (b : ℝ) ^ 2)) -
        lam * M_eff * C_cap * (((m₀ : ℝ) * ((m₀ : ℝ) + 1)) / (2 * (b : ℝ) ^ 2)) := by
      field_simp [hlam.ne', hMeff.ne', hfac.ne']
    have hR : (lam * M_eff * fac) *
        (delta_unc + ((wb - 1) / (lam * M_eff * fac)) * E1s + (wb / (lam * M_eff * fac)) * E2) =
        lam * M_eff * fac * delta_unc + (wb - 1) * E1s + wb * E2 := by
      field_simp [hlam.ne', hMeff.ne', hfac.ne']
    rw [hL, hR]; linarith
  exact le_of_mul_le_mul_left hmul hden

/-- info: 'LeanCH.Subdiagonal.diag_mono_super_relV_h_eq_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms diag_mono_super_relV_h_eq_d

/-- info: 'LeanCH.Subdiagonal.ball_double_count_short_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ball_double_count_short_long

/-- info: 'LeanCH.Subdiagonal.ball_same_layer_and_backward_markov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ball_same_layer_and_backward_markov

/-- info: 'LeanCH.Subdiagonal.geom_potential_step_in_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geom_potential_step_in_bound

end LeanCH.Subdiagonal

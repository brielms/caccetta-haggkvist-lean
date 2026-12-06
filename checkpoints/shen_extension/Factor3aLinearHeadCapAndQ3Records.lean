import checkpoints.shen_extension.Factor3aPowerAndJensen
import checkpoints.shen_extension.Factor3aCorePack
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Factor 3a (`SharedParent`): All-`3 ≤ q` Linear Head-Cap, New `q = 5, 6` Floors, and Structural Laws (`Factor3aLinearHeadCapAndQ3Records.lean`, Module #34)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of the
Front C tight-regular theorems:

1. **5-Line All-`3 ≤ q` Linear Global Head-Cap (`global_linear_head_cap`)**:
   In pure `ℕ` (zero Jensen quadratic, zero LP):
   `Q * (s * s) + Mnum * K ≤ Mnum * s`
   whenever `∀ p ∈ V, Q * (V.card - (ball D V p (q - 2)).card) ≤ Mnum` and
   `∀ p ∈ V, ∀ w ∈ V, (outN D (inN D V p) w).card + K ≤ (inN D V p).card`.
   - **`shared_parent_q5_gt_73`**: upgrades `q = 5` from `67 ≤ s` to **`74 ≤ s`** (`+7`).
   - **`shared_parent_q6_gt_5049`** & **`shared_parent_q6_gt_5050`**: upgrades `q = 6` from
     `4491 ≤ s` to **`5051 ≤ s`** (`+560`, using linear head-cap for `s ≤ 5049` plus exact
     integer ball growth at `s = 5050`).
2. **Universal All-`3 ≤ q` Max In-Degree Cap (`max_indegree_ball_cap`)**:
   `q * |A_p| + (q - 1) * |B'_{q-2}(p)| + q * (q - 1) + 1 ≤ q * (q - 1) * s`,
   specializing to `3 * |A_p| + 7 ≤ 4 * s` (`q = 3`), `16 * |A_p| + 55 ≤ 27 * s` (`q = 4`),
   and `125 * |A_p| + 561 ≤ 256 * s` (`q = 5`).
3. **All-`3 ≤ q` `B'_p` / `O_p` Min-Out-Degree Deficit Law (`bprime_min_out_deficit`, `q3_op_min_out_deficit`)**:
   Whenever `k_p = s - |R_p|` satisfies `1 ≤ k_p`,
   `(2 * q - 1) * e(B'_p, B'_p) + |B'_p| * (q * k_p + 1) ≤ q * |B'_p| * (|B'_p| - 1)`.
   At `q = 3` (`s - 1 ≤ |A_p|`), `5 * e(O_p, O_p) + s * (3 * |A_p| + 10) ≤ 6 * s * s`.
4. **Universal In-Degree Distribution & Variance Exchange (`indegree_distribution_exchange`, `indegree_variance_exchange`)**:
   `∑ p ∈ V, ∑ u ∈ inN D V p, f (|inN D V u|) = s * ∑ p ∈ V, f (|inN D V p|)`.
5. **All-`3 ≤ q` Three-Way Deadlock (`three_way_deadlock_local`), Double-Miss Law (`double_miss_law`),
   Multi-Vertex Head-Caps (`multi_head_cap`, `q3_pair_miss_nonempty`, `q4_pair_miss_cap`),
   and `q = 3` Hompe Pair-`NoHost` Cap (`q3_hompe_pair_nohost_cap`)**.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.Factor3aLinearHeadCapAndQ3Records

open Finset BRq2 BRq3 BR45 BypassRepair BypassBankReplay JointShortcutReplay
open PairPowerDomination MinimalPowerDescent Factor3aPowerAndJensen
open scoped Classical

/-! ### Section 0: Exact Double-Counting & Ball Helpers -/

/-- Double-counting identity on any `s`-out-regular carrier:
`∑ p ∈ V, ∑ u ∈ inN D V p, f ((inN D V u).card) = s * ∑ p ∈ V, f ((inN D V p).card)`. -/
theorem indegree_distribution_exchange_nat {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (reg : OutEq s D V) (f : ℕ → ℕ) :
    ∑ p ∈ V, ∑ u ∈ inN D V p, f (inN D V u).card =
      s * ∑ p ∈ V, f (inN D V p).card := by
  have h1 : ∀ p ∈ V, ∑ u ∈ inN D V p, f (inN D V u).card =
      ∑ u ∈ V, if D u p = true then f (inN D V u).card else 0 := by
    intro p _
    rw [inN, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ u ∈ V, (∑ p ∈ V, if D u p = true then f (inN D V u).card else 0) =
      s * f (inN D V u).card := by
    intro u hu
    rw [← Finset.sum_filter, ← outN, Finset.sum_const, smul_eq_mul, reg u hu]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]

/-- Integer-valued in-degree distribution exchange on any `s`-out-regular carrier. -/
theorem indegree_distribution_exchange {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (reg : OutEq s D V) (f : ℕ → ℤ) :
    ∑ p ∈ V, ∑ u ∈ inN D V p, f (inN D V u).card =
      (s : ℤ) * ∑ p ∈ V, f (inN D V p).card := by
  have h1 : ∀ p ∈ V, ∑ u ∈ inN D V p, f (inN D V u).card =
      ∑ u ∈ V, if D u p = true then f (inN D V u).card else 0 := by
    intro p _
    rw [inN, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ u ∈ V, (∑ p ∈ V, if D u p = true then f (inN D V u).card else 0) =
      (s : ℤ) * f (inN D V u).card := by
    intro u hu
    rw [← Finset.sum_filter, ← outN, Finset.sum_const, nsmul_eq_mul, reg u hu]
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum]

/-- Universal variance-exchange identity on any `s`-out-regular carrier:
`∑ p ∈ V, ∑ u ∈ inN D V p, (|inN p| - s)^2` equals `s * ∑ p ∈ V, (|inN p| - s)^2`. -/
theorem indegree_variance_exchange {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (reg : OutEq s D V) :
    ∑ p ∈ V, ∑ u ∈ inN D V p, (((inN D V u).card : ℤ) - (s : ℤ)) ^ 2 =
      (s : ℤ) * ∑ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2 :=
  indegree_distribution_exchange reg (fun d => ((d : ℤ) - (s : ℤ)) ^ 2)

private theorem sum_in_eq_local {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} (reg : OutEq s D V) :
    ∑ p ∈ V, (inN D V p).card = s * V.card := by
  have hio : ∑ p ∈ V, (inN D V p).card = ∑ u ∈ V, (outN D V u).card :=
    (Compose.ThinRigid.sum_out_eq_sum_in D V).symm
  rw [hio, Finset.sum_congr rfl (fun u hu => reg u hu), Finset.sum_const, smul_eq_mul,
    Nat.mul_comm V.card s]

private theorem sum_in_in_eq_local {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} (reg : OutEq s D V) :
    ∑ p ∈ V, ∑ u ∈ inN D V p, (inN D V u).card = s * (s * V.card) := by
  have h := indegree_distribution_exchange_nat reg id
  simpa [sum_in_eq_local reg] using h

private theorem ball_one_erase_eq_outN {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 1 ≤ q) (free : QFree D V q) (reg : OutEq s D V) (pv : p ∈ V) :
    ((ball D V p 1).erase p).card = s := by
  have heq : (ball D V p 1).erase p = outN D V p := by
    ext z
    simp only [mem_erase, mem_ball_one pv]
    constructor
    · rintro ⟨hne, rfl | hz⟩
      · exact absurd rfl hne
      · exact hz
    · intro hz
      exact ⟨fun h => loopfree free hq pv (h ▸ (mem_outN.mp hz).2), Or.inr hz⟩
  rw [heq, reg p pv]

private theorem ball_disjoint_inN {D : CH.Digraph} {V : Finset ℕ} {q p : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (pv : p ∈ V) :
    Disjoint (ball D V p (q - 2)) (inN D V p) := by
  rw [disjoint_left]
  intro u huB huA
  obtain ⟨_, j, hj, w⟩ := mem_ball.mp huB
  exact free p (j + 1) (by omega) (by omega) (w.snoc pv (mem_inN.mp huA).2)

private theorem no_arc_ball_to_inN {D : CH.Digraph} {V : Finset ℕ} {q p : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (pv : p ∈ V) :
    ∀ x ∈ ball D V p (q - 2), ∀ u ∈ inN D V p, D x u ≠ true := by
  intro x hxB u huA hxu
  obtain ⟨_, j, hj, w⟩ := mem_ball.mp hxB
  exact free p (j + 2) (by omega) (by omega)
    ((w.snoc (mem_inN.mp huA).1 hxu).snoc pv (mem_inN.mp huA).2)

private theorem bprime_card_bounds {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pv : p ∈ V) :
    s ≤ ((ball D V p (q - 2)).erase p).card ∧
      ((ball D V p (q - 2)).erase p).card ≤ q * (s - 1) := by
  set B' := (ball D V p (q - 2)).erase p
  have hB'V : B' ⊆ V := fun z hz => (mem_ball.mp (mem_erase.mp hz).2).1
  have hOsub : outN D V p ⊆ B' := by
    intro y hy
    have hyV := (mem_outN.mp hy).1
    have hpy := (mem_outN.mp hy).2
    have hne : y ≠ p := fun h => loopfree free (by omega) pv (h ▸ hpy)
    exact mem_erase.mpr ⟨hne, mem_ball.mpr ⟨hyV, 1, by omega, .step hyV hpy (.refl y)⟩⟩
  have hge : s ≤ B'.card := by
    rw [← reg p pv]
    exact card_le_card hOsub
  obtain ⟨u, huV, hup, _⟩ := pair_cover_of_k_fold (by omega) hs free reg order lower pv pv
  have hup_ne : u ≠ p := fun h => loopfree free (by omega) pv (h ▸ hup)
  have hu_not : u ∉ B' := by
    intro huB'
    obtain ⟨_, j, hj, w⟩ := mem_ball.mp (mem_erase.mp huB').2
    exact free p (j + 1) (by omega) (by omega) (w.snoc pv hup)
  have hsub : B' ⊆ (V.erase p).erase u := fun z hz =>
    mem_erase.mpr ⟨fun h => hu_not (h ▸ hz), mem_erase.mpr ⟨(mem_erase.mp hz).1, hB'V hz⟩⟩
  have hc := card_le_card hsub
  have hu_er : u ∈ V.erase p := mem_erase.mpr ⟨hup_ne, huV⟩
  rw [card_erase_of_mem hu_er, card_erase_of_mem pv, order] at hc
  exact ⟨hge, by omega⟩

/-! ### Section 1: 5-Line All-`3 ≤ q` Linear Global Head-Cap & New `q = 5, 6` Record Floors -/

/-- **All-`3 ≤ q` Linear Global Head-Cap** (pure `ℕ`, zero Jensen, zero LP):
If `∀ p ∈ V, Q * (V.card - |ball D V p (q - 2)|) ≤ Mnum` and
`∀ p, w ∈ V, |outN D (inN D V p) w| + K ≤ |inN D V p|`, then
`Q * (s * s) + Mnum * K ≤ Mnum * s`. -/
theorem global_linear_head_cap {D : CH.Digraph} {V : Finset ℕ} {q s K Q Mnum : ℕ}
    (hq : 3 ≤ q) (_hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2)
    (hM : ∀ p ∈ V, Q * (V.card - (ball D V p (q - 2)).card) ≤ Mnum)
    (hcap : ∀ p ∈ V, ∀ w ∈ V, (outN D (inN D V p) w).card + K ≤ (inN D V p).card) :
    Q * (s * s) + Mnum * K ≤ Mnum * s := by
  have hlocal : ∀ p ∈ V,
      Q * (∑ u ∈ inN D V p, (inN D V u).card) + Mnum * K ≤ Mnum * (inN D V p).card := by
    intro p pv
    set A := inN D V p
    set B := ball D V p (q - 2)
    set C := V \ B
    have hBV : B ⊆ V := fun _ h => (mem_ball.mp h).1
    have hCcard : C.card = V.card - B.card := card_sdiff_of_subset hBV
    have hnoBA := no_arc_ball_to_inN hq free pv
    have hAK : K ≤ A.card := by
      have hc : (outN D A p).card + K ≤ A.card := hcap p pv p pv
      omega
    have hin_eq : ∀ u ∈ A, inN D V u = inN D C u := by
      intro u huA
      ext x
      simp only [mem_inN, C, mem_sdiff]
      exact ⟨fun ⟨hxV, hxu⟩ => ⟨⟨hxV, fun hxB => hnoBA x hxB u huA hxu⟩, hxu⟩,
        fun ⟨⟨hxV, _⟩, hxu⟩ => ⟨hxV, hxu⟩⟩
    have hsum_eq : ∑ u ∈ A, (inN D V u).card = ∑ w ∈ C, (outN D A w).card := by
      calc ∑ u ∈ A, (inN D V u).card
          = ∑ u ∈ A, (inN D C u).card := Finset.sum_congr rfl (fun u hu => by rw [hin_eq u hu])
        _ = ∑ w ∈ C, (outN D A w).card := by
            simpa only [inN, outN] using BR45.dcount A C (fun u w => D w u = true)
    have hsum_le : ∑ w ∈ C, (outN D A w).card ≤ C.card * (A.card - K) := by
      calc ∑ w ∈ C, (outN D A w).card
          ≤ ∑ _w ∈ C, (A.card - K) := Finset.sum_le_sum fun w hwC => by
            have hc : (outN D A w).card + K ≤ A.card := hcap p pv w (mem_sdiff.mp hwC).1
            omega
        _ = C.card * (A.card - K) := BR45.sum_const' C (A.card - K)
    have hQmul : Q * (∑ u ∈ A, (inN D V u).card) ≤ Mnum * (A.card - K) := by
      rw [hsum_eq]
      calc Q * (∑ w ∈ C, (outN D A w).card)
          ≤ Q * (C.card * (A.card - K)) := Nat.mul_le_mul_left Q hsum_le
        _ = (Q * (V.card - B.card)) * (A.card - K) := by rw [hCcard]; ring
        _ ≤ Mnum * (A.card - K) := Nat.mul_le_mul_right (A.card - K) (hM p pv)
    have hsub_add : Mnum * (A.card - K) + Mnum * K = Mnum * A.card := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hAK]
    omega
  have hsum := Finset.sum_le_sum hlocal
  have hLHS : ∑ p ∈ V, (Q * (∑ u ∈ inN D V p, (inN D V u).card) + Mnum * K) =
      Q * (s * (s * V.card)) + V.card * (Mnum * K) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.mul_sum, sum_in_in_eq_local reg]
    · rw [Finset.sum_const, smul_eq_mul]
  have hRHS : ∑ p ∈ V, Mnum * (inN D V p).card = Mnum * (s * V.card) := by
    rw [← Finset.mul_sum, sum_in_eq_local reg]
  rw [hLHS, hRHS] at hsum
  have hVpos : 0 < V.card := by omega
  have hfac : (Q * (s * s) + Mnum * K) * V.card ≤ (Mnum * s) * V.card := by
    have hL : (Q * (s * s) + Mnum * K) * V.card =
        Q * (s * (s * V.card)) + V.card * (Mnum * K) := by ring
    have hR : (Mnum * s) * V.card = Mnum * (s * V.card) := by ring
    rw [hL, hR]
    exact hsum
  exact Nat.le_of_mul_le_mul_right hfac hVpos

/-- **New Factor 3a `q = 5` Floor (`74 ≤ s`, kills `s = 2..73`)**:
Upgrades `shared_parent_q5_gt_66` (`67 ≤ s`) by `+7` via `global_linear_head_cap` alone. -/
theorem shared_parent_q5_gt_73 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 5) (reg : OutEq s D V)
    (order : V.card = 5 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 5 t) :
    74 ≤ s := by
  have hs56 : 56 ≤ s := shared_parent_q5_ge_fifty_six hs free reg order lower
  have hM : ∀ p ∈ V, 25 * (V.card - (ball D V p 3).card) ≤ 64 * s - 109 := by
    intro p pv
    have hb1 := ball_one_erase_eq_outN (by omega) free reg pv
    have hb2 : 4 * ((ball D V p 1).erase p).card + 5 * s + 1 ≤ 5 * ((ball D V p 2).erase p).card :=
      ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb3 : 4 * ((ball D V p 2).erase p).card + 5 * s + 1 ≤ 5 * ((ball D V p 3).erase p).card :=
      ball_growth_linear_step (r := 2) (by omega) hs free reg order lower pv (by omega) (by omega)
    rw [hb1] at hb2
    have hcard : (ball D V p 3).card = ((ball D V p 3).erase p).card + 1 :=
      (card_erase_add_one (self_mem_ball pv)).symm
    have hble : (ball D V p 3).card ≤ V.card := card_le_card (fun _ h => (mem_ball.mp h).1)
    omega
  have hlin := global_linear_head_cap (q := 5) (K := 44) (Q := 25) (Mnum := 64 * s - 109)
    (by omega) hs free reg order hM
    (fun p pv w wv => q5_in_head_cap hs free reg order lower pv wv)
  have hZ : ((25 * (s * s) + (64 * s - 109) * 44 : ℕ) : ℤ) ≤
      (((64 * s - 109) * s : ℕ) : ℤ) := Nat.cast_le.mpr hlin
  have hMz : ((64 * s - 109 : ℕ) : ℤ) = 64 * (s : ℤ) - 109 := by
    rw [Nat.cast_sub (by omega : 109 ≤ 64 * s)]; push_cast; ring
  push_cast at hZ
  rw [hMz] at hZ
  by_contra! hs73
  have hprod : 0 ≤ ((s : ℤ) - 56) * (73 - (s : ℤ)) := mul_nonneg (by omega) (by omega)
  have hid :
      (64 * (s : ℤ) - 109) * (s : ℤ) - (25 * ((s : ℤ) * (s : ℤ)) + (64 * (s : ℤ) - 109) * 44) =
        -(39 * (((s : ℤ) - 56) * (73 - (s : ℤ)))) + (2106 * (s : ℤ) - 154636) := by ring
  linarith

/-- **New Factor 3a `q = 6` Linear Floor (`5050 ≤ s`, kills `s = 2..5049`)**:
Upgrades `shared_parent_q6_gt_4490` (`4491 ≤ s`) by `+559` via `global_linear_head_cap`. -/
theorem shared_parent_q6_gt_5049 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 6) (reg : OutEq s D V)
    (order : V.card = 6 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 6 t) :
    5050 ≤ s := by
  have hs3966 : 3966 ≤ s := shared_parent_q6_ge_3966 hs free reg order lower
  have hM : ∀ p ∈ V, 216 * (V.card - (ball D V p 4).card) ≤ 625 * s - 1171 := by
    intro p pv
    have hb1 := ball_one_erase_eq_outN (by omega) free reg pv
    have hb2 : 5 * ((ball D V p 1).erase p).card + 6 * s + 1 ≤ 6 * ((ball D V p 2).erase p).card :=
      ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb3 : 5 * ((ball D V p 2).erase p).card + 6 * s + 1 ≤ 6 * ((ball D V p 3).erase p).card :=
      ball_growth_linear_step (r := 2) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb4 : 5 * ((ball D V p 3).erase p).card + 6 * s + 1 ≤ 6 * ((ball D V p 4).erase p).card :=
      ball_growth_linear_step (r := 3) (by omega) hs free reg order lower pv (by omega) (by omega)
    rw [hb1] at hb2
    have hcard : (ball D V p 4).card = ((ball D V p 4).erase p).card + 1 :=
      (card_erase_add_one (self_mem_ball pv)).symm
    have hble : (ball D V p 4).card ≤ V.card := card_le_card (fun _ h => (mem_ball.mp h).1)
    omega
  have hlin := global_linear_head_cap (q := 6) (K := 3304) (Q := 216) (Mnum := 625 * s - 1171)
    (by omega) hs free reg order hM
    (fun p pv w wv => q6_in_head_cap hs free reg order lower pv wv)
  have hZ : ((216 * (s * s) + (625 * s - 1171) * 3304 : ℕ) : ℤ) ≤
      (((625 * s - 1171) * s : ℕ) : ℤ) := Nat.cast_le.mpr hlin
  have hMz : ((625 * s - 1171 : ℕ) : ℤ) = 625 * (s : ℤ) - 1171 := by
    rw [Nat.cast_sub (by omega : 1171 ≤ 625 * s)]; push_cast; ring
  push_cast at hZ
  rw [hMz] at hZ
  by_contra! hs5049
  have hprod : 0 ≤ ((s : ℤ) - 3966) * (5049 - (s : ℤ)) := mul_nonneg (by omega) (by omega)
  have hid :
      (625 * (s : ℤ) - 1171) * (s : ℤ) -
          (216 * ((s : ℤ) * (s : ℤ)) + (625 * (s : ℤ) - 1171) * 3304) =
        -(409 * (((s : ℤ) - 3966) * (5049 - (s : ℤ)))) + (1620964 * (s : ℤ) - 8186083622) := by
    ring
  linarith

/-- **New Factor 3a `q = 6` Exact-Ball Floor (`5051 ≤ s`, kills `s = 2..5050`)**:
Eliminates `s = 5050` using exact integer ceiling rounding in `ball_growth_linear_step`
(`M(5050) ≤ 14606`, leaving deficit `-424 < 0`). -/
theorem shared_parent_q6_gt_5050 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 6) (reg : OutEq s D V)
    (order : V.card = 6 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 6 t) :
    5051 ≤ s := by
  have hs5050 : 5050 ≤ s := shared_parent_q6_gt_5049 hs free reg order lower
  by_contra! hle
  have hs_eq : s = 5050 := by omega
  subst hs_eq
  have hM : ∀ p ∈ V, 1 * (V.card - (ball D V p 4).card) ≤ 14606 := by
    intro p pv
    have hb1 := ball_one_erase_eq_outN (by omega) free reg pv
    have hb2 : 5 * ((ball D V p 1).erase p).card + 6 * 5050 + 1 ≤
        6 * ((ball D V p 2).erase p).card :=
      ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb3 : 5 * ((ball D V p 2).erase p).card + 6 * 5050 + 1 ≤
        6 * ((ball D V p 3).erase p).card :=
      ball_growth_linear_step (r := 2) (by omega) hs free reg order lower pv (by omega) (by omega)
    have hb4 : 5 * ((ball D V p 3).erase p).card + 6 * 5050 + 1 ≤
        6 * ((ball D V p 4).erase p).card :=
      ball_growth_linear_step (r := 3) (by omega) hs free reg order lower pv (by omega) (by omega)
    rw [hb1] at hb2
    have hcard : (ball D V p 4).card = ((ball D V p 4).erase p).card + 1 :=
      (card_erase_add_one (self_mem_ball pv)).symm
    have hble : (ball D V p 4).card ≤ V.card := card_le_card (fun _ h => (mem_ball.mp h).1)
    omega
  have hlin := global_linear_head_cap (q := 6) (K := 3304) (Q := 1) (Mnum := 14606)
    (by omega) hs free reg order hM
    (fun p pv w wv => q6_in_head_cap hs free reg order lower pv wv)
  omega

/-! ### Section 2: Universal All-`3 ≤ q` Max In-Degree Cap & `B'_p` / `O_p` Deficit Law -/

/-- **Universal All-`3 ≤ q` Max In-Degree Cap**:
On any tight-regular `QFree q` carrier with lower-degree `NoHost`, every `p ∈ V` satisfies
`q * |inN D V p| + (q - 1) * |(ball D V p (q - 2)).erase p| + q * (q - 1) + 1 ≤ q * (q - 1) * s`. -/
theorem max_indegree_ball_cap {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pv : p ∈ V) :
    q * (inN D V p).card + (q - 1) * ((ball D V p (q - 2)).erase p).card + q * (q - 1) + 1 ≤
      q * (q - 1) * s := by
  set B := ball D V p (q - 2)
  set B' := B.erase p
  set A := inN D V p
  set R := V \ (B ∪ A)
  have hBV : B ⊆ V := fun _ h => (mem_ball.mp h).1
  have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
  have hB'V : B' ⊆ V := (erase_subset p B).trans hBV
  have hdisjBA : Disjoint B A := ball_disjoint_inN hq free pv
  have hBcard : B.card = B'.card + 1 := (card_erase_add_one (self_mem_ball pv)).symm
  have hBA_le : B.card + A.card ≤ V.card := by
    rw [← card_union_of_disjoint hdisjBA]
    exact card_le_card (union_subset hBV hAV)
  have hRcard : R.card = V.card - B.card - A.card := by
    rw [card_sdiff_of_subset (union_subset hBV hAV), card_union_of_disjoint hdisjBA]
    omega
  obtain ⟨hB'_ge, hB'_le⟩ := bprime_card_bounds hq hs free reg order lower pv
  change s ≤ B'.card at hB'_ge
  change B'.card ≤ q * (s - 1) at hB'_le
  have hB'_ne : B'.Nonempty := card_pos.mp (by omega)
  set d := (B'.card - 1) / q
  set t := d + 1
  have ht0 : 0 < t := Nat.succ_pos d
  have hdiv : q * d + (B'.card - 1) % q = B'.card - 1 := Nat.div_add_mod (B'.card - 1) q
  have hmod : (B'.card - 1) % q < q := Nat.mod_lt (B'.card - 1) (by omega)
  have ht_lt : t < s := by
    by_contra! hge
    have hmul : q * (s - 1) ≤ q * d := Nat.mul_le_mul_left q (by omega)
    omega
  have hB'_qt : B'.card ≤ q * t := by
    rw [show q * t = q * d + q by rw [Nat.mul_add, Nat.mul_one]]
    omega
  have hno := lower t ht0 ht_lt D B' hB'_ne hB'_qt (free.mono_set hB'V)
  push Not at hno
  obtain ⟨z, hzB', hzdeg⟩ := hno
  have hzV : z ∈ V := hB'V hzB'
  have hzB : z ∈ B := (mem_erase.mp hzB').2
  obtain ⟨_, jz, hjz, wz⟩ := mem_ball.mp hzB
  have hout_sub : outN D V z ⊆ outN D B' z ∪ R := by
    intro y hy
    have hyV := (mem_outN.mp hy).1
    have hzy := (mem_outN.mp hy).2
    by_cases hyB' : y ∈ B'
    · exact mem_union_left R (mem_outN.mpr ⟨hyB', hzy⟩)
    · refine mem_union_right _ (mem_sdiff.mpr ⟨hyV, ?_⟩)
      intro hyBA
      rcases mem_union.mp hyBA with hyB | hyA
      · have hyp : y = p := by
          by_contra hne
          exact hyB' (mem_erase.mpr ⟨hne, hyB⟩)
        exact free p (jz + 1) (by omega) (by omega) (wz.snoc pv (hyp ▸ hzy))
      · exact no_arc_ball_to_inN hq free pv z hzB y hyA hzy
  have hs_le : s ≤ (outN D B' z).card + R.card := by
    rw [← reg z hzV]
    exact (card_le_card hout_sub).trans (card_union_le _ _)
  have hstep : s ≤ d + R.card := by omega
  have hmul : q * s ≤ q * d + q * R.card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left q hstep
  have hqd_le : q * d + 1 ≤ B'.card := by omega
  have hqR : q * R.card + q * B'.card + q * A.card + q = q * V.card := by
    have hsumR : R.card + B'.card + A.card + 1 = V.card := by omega
    calc q * R.card + q * B'.card + q * A.card + q
        = q * (R.card + B'.card + A.card + 1) := by ring
      _ = q * V.card := by rw [hsumR]
  have hqV : q * V.card = q * (q * (s - 1)) + 2 * q := by rw [order]; ring
  have hqq : q * (q - 1) + q = q * q := by
    have h1 := Nat.mul_add q (q - 1) 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.mul_one] at h1
    exact h1.symm
  have hqB' : (q - 1) * B'.card + B'.card = q * B'.card := by
    have h1 := Nat.add_mul (q - 1) 1 B'.card
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.one_mul] at h1
    exact h1.symm
  have hqs_mul : q * (q * (s - 1)) + q * q = q * (q * s) := by
    have h1 : q * (s - 1) + q = q * s := by
      have h2 := Nat.mul_add q (s - 1) 1
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s), Nat.mul_one] at h2
      exact h2.symm
    calc q * (q * (s - 1)) + q * q = q * (q * (s - 1) + q) := by ring
      _ = q * (q * s) := by rw [h1]
  have hqsq : q * (q - 1) * s + q * s = q * (q * s) := by
    calc q * (q - 1) * s + q * s = (q * (q - 1) + q) * s := by ring
      _ = (q * q) * s := by rw [hqq]
      _ = q * (q * s) := by ring
  omega

/-- **`q = 3` Universal Max In-Degree Cap**: `3 * |inN D V p| + 7 ≤ 4 * s`. -/
theorem q3_max_indegree_cap {D : CH.Digraph} {V : Finset ℕ} {s p : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    (pv : p ∈ V) :
    3 * (inN D V p).card + 7 ≤ 4 * s := by
  have hcap := max_indegree_ball_cap (by omega : 3 ≤ 3) hs free reg order lower pv
  have hb1 := ball_one_erase_eq_outN (by omega) free reg pv
  rw [show 3 - 2 = 1 by omega, hb1] at hcap
  omega

/-- **`q = 4` Universal Max In-Degree Cap**: `16 * |inN D V p| + 55 ≤ 27 * s`. -/
theorem q4_max_indegree_cap {D : CH.Digraph} {V : Finset ℕ} {s p : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 4 t)
    (pv : p ∈ V) :
    16 * (inN D V p).card + 55 ≤ 27 * s := by
  have hcap := max_indegree_ball_cap (by omega : 3 ≤ 4) hs free reg order lower pv
  simp only [show 4 - 2 = 2 by omega, show 4 - 1 = 3 by omega] at hcap
  have hb1 := ball_one_erase_eq_outN (by omega) free reg pv
  have hb2 : 3 * ((ball D V p 1).erase p).card + 4 * s + 1 ≤ 4 * ((ball D V p 2).erase p).card :=
    ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
  rw [hb1] at hb2
  omega

/-- **`q = 5` Universal Max In-Degree Cap**: `125 * |inN D V p| + 561 ≤ 256 * s`. -/
theorem q5_max_indegree_cap {D : CH.Digraph} {V : Finset ℕ} {s p : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 5) (reg : OutEq s D V)
    (order : V.card = 5 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 5 t)
    (pv : p ∈ V) :
    125 * (inN D V p).card + 561 ≤ 256 * s := by
  have hcap := max_indegree_ball_cap (by omega : 3 ≤ 5) hs free reg order lower pv
  simp only [show 5 - 2 = 3 by omega, show 5 - 1 = 4 by omega] at hcap
  have hb1 := ball_one_erase_eq_outN (by omega) free reg pv
  have hb2 : 4 * ((ball D V p 1).erase p).card + 5 * s + 1 ≤ 5 * ((ball D V p 2).erase p).card :=
    ball_growth_linear_step (r := 1) (by omega) hs free reg order lower pv (by omega) (by omega)
  have hb3 : 4 * ((ball D V p 2).erase p).card + 5 * s + 1 ≤ 5 * ((ball D V p 3).erase p).card :=
    ball_growth_linear_step (r := 2) (by omega) hs free reg order lower pv (by omega) (by omega)
  rw [hb1] at hb2
  omega

/-- **All-`3 ≤ q` `B'_p` Min-Out-Degree Deficit Law**:
Let `U = (ball D V p (q - 2)).erase p` and `R = V \ (ball D V p (q - 2) ∪ inN D V p)`.
Whenever `R.card < s` (so every `z ∈ U` has internal out-degree `≥ k := s - R.card ≥ 1`),
`(2 * q - 1) * (∑ z ∈ U, (outN D U z).card) + U.card * (q * (s - R.card) + 1) ≤ q * U.card * (U.card - 1)`. -/
theorem bprime_min_out_deficit {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pv : p ∈ V)
    (hRlt : (V \ (ball D V p (q - 2) ∪ inN D V p)).card < s) :
    (2 * q - 1) * (∑ z ∈ (ball D V p (q - 2)).erase p,
        (outN D ((ball D V p (q - 2)).erase p) z).card) +
      ((ball D V p (q - 2)).erase p).card *
        (q * (s - (V \ (ball D V p (q - 2) ∪ inN D V p)).card) + 1) ≤
      q * ((ball D V p (q - 2)).erase p).card * (((ball D V p (q - 2)).erase p).card - 1) := by
  set B := ball D V p (q - 2)
  set U := B.erase p
  set A := inN D V p
  set R := V \ (B ∪ A)
  set k := s - R.card
  have hk1 : 1 ≤ k := by omega
  have hUV : U ⊆ V := fun _ hz => (mem_ball.mp (mem_erase.mp hz).2).1
  obtain ⟨hU_ge, hU_le⟩ := bprime_card_bounds hq hs free reg order lower pv
  have hout_ge_k : ∀ z ∈ U, k ≤ (outN D U z).card := by
    intro z hzU
    have hzV : z ∈ V := hUV hzU
    have hzB : z ∈ B := (mem_erase.mp hzU).2
    obtain ⟨_, jz, hjz, wz⟩ := mem_ball.mp hzB
    have hsub : outN D V z ⊆ outN D U z ∪ R := by
      intro y hy
      have hyV := (mem_outN.mp hy).1
      have hzy := (mem_outN.mp hy).2
      by_cases hyU : y ∈ U
      · exact mem_union_left R (mem_outN.mpr ⟨hyU, hzy⟩)
      · refine mem_union_right _ (mem_sdiff.mpr ⟨hyV, ?_⟩)
        intro hyBA
        rcases mem_union.mp hyBA with hyB | hyA
        · have hyp : y = p := by
            by_contra hne
            exact hyU (mem_erase.mpr ⟨hne, hyB⟩)
          exact free p (jz + 1) (by omega) (by omega) (wz.snoc pv (hyp ▸ hzy))
        · exact no_arc_ball_to_inN hq free pv z hzB y hyA hzy
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [reg z hzV] at hc
    omega
  have hpt : ∀ z ∈ U,
      (q - 1) * (outN D U z).card + q * (inN D U z).card + (q * k + 1) ≤ q * (U.card - 1) := by
    intro z hzU
    set N := outN D U z
    set I := inN D U z
    set M := (U.erase z) \ (N ∪ I)
    have hNV : N ⊆ V := outN_subset.trans hUV
    have hN_ge : k ≤ N.card := hout_ge_k z hzU
    have hN_ne : N.Nonempty := card_pos.mp (by omega)
    have hN_le : N.card ≤ q * (s - 1) := (card_le_card outN_subset).trans hU_le
    set d := (N.card - 1) / q
    set t := d + 1
    have hdiv : q * d + (N.card - 1) % q = N.card - 1 := Nat.div_add_mod (N.card - 1) q
    have hmod : (N.card - 1) % q < q := Nat.mod_lt (N.card - 1) (by omega)
    have ht_lt : t < s := by
      by_contra! hge
      have hmul : q * (s - 1) ≤ q * d := Nat.mul_le_mul_left q (by omega)
      omega
    have hN_qt : N.card ≤ q * t := by
      rw [show q * t = q * d + q by rw [Nat.mul_add, Nat.mul_one]]
      omega
    have ht0 : 0 < t := Nat.succ_pos d
    have hno := lower t ht0 ht_lt D N hN_ne hN_qt (free.mono_set hNV)
    push Not at hno
    obtain ⟨u, huN, hudeg⟩ := hno
    have huU : u ∈ U := (mem_outN.mp huN).1
    have hzu : D z u = true := (mem_outN.mp huN).2
    have hout_u_sub : outN D U u ⊆ outN D N u ∪ M := by
      intro w hw
      have hwU := (mem_outN.mp hw).1
      have huw := (mem_outN.mp hw).2
      by_cases hwN : w ∈ N
      · exact mem_union_left M (mem_outN.mpr ⟨hwN, huw⟩)
      · refine mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_, hwU⟩, ?_⟩)
        · intro hwz
          exact digonfree free (by omega) (hUV hzU) (hUV huU) hzu (hwz ▸ huw)
        · intro hwNI
          rcases mem_union.mp hwNI with hwN' | hwI
          · exact hwN hwN'
          · exact free z 3 (by omega) (by omega)
              (.step (hUV huU) hzu (.step (hUV hwU) huw (.step (hUV hzU) (mem_inN.mp hwI).2 (.refl z))))
    have hk_u : k ≤ (outN D N u).card + M.card :=
      (hout_ge_k u huU).trans ((card_le_card hout_u_sub).trans (card_union_le _ _))
    have hNI_sub : N ∪ I ⊆ U.erase z := by
      intro w hw
      rcases mem_union.mp hw with hwN | hwI
      · exact mem_erase.mpr ⟨fun h => loopfree free (by omega) (hUV hzU) (h ▸ (mem_outN.mp hwN).2),
          (mem_outN.mp hwN).1⟩
      · exact mem_erase.mpr ⟨fun h => loopfree free (by omega) (hUV hzU) (h ▸ (mem_inN.mp hwI).2),
          (mem_inN.mp hwI).1⟩
    have hdisjNI : Disjoint N I := by
      rw [disjoint_left]
      intro w hwN hwI
      exact digonfree free (by omega) (hUV hzU) (hUV (mem_outN.mp hwN).1)
        (mem_outN.mp hwN).2 (mem_inN.mp hwI).2
    have hMcard : M.card + N.card + I.card = U.card - 1 := by
      have h1 : M.card + (N ∪ I).card = (U.erase z).card := card_sdiff_add_card_eq_card hNI_sub
      rw [card_union_of_disjoint hdisjNI, card_erase_of_mem hzU] at h1
      omega
    have hmul : q * k ≤ q * d + q * M.card := by
      have hkd : k ≤ d + M.card := by omega
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left q hkd
    have hqN : (q - 1) * N.card + N.card = q * N.card := by
      have h1 := Nat.add_mul (q - 1) 1 N.card
      rw [Nat.sub_add_cancel (by omega : 1 ≤ q), Nat.one_mul] at h1
      exact h1.symm
    have hqM : q * M.card + q * N.card + q * I.card = q * (U.card - 1) := by
      calc q * M.card + q * N.card + q * I.card
          = q * (M.card + N.card + I.card) := by ring
        _ = q * (U.card - 1) := by rw [hMcard]
    omega
  have hsum := Finset.sum_le_sum hpt
  have hio : ∑ z ∈ U, (inN D U z).card = ∑ z ∈ U, (outN D U z).card :=
    (Compose.ThinRigid.sum_out_eq_sum_in D U).symm
  have hLHS : ∑ z ∈ U, ((q - 1) * (outN D U z).card + q * (inN D U z).card + (q * k + 1)) =
      (2 * q - 1) * (∑ z ∈ U, (outN D U z).card) + U.card * (q * k + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ z ∈ U, (q - 1) * (outN D U z).card = (q - 1) * ∑ z ∈ U, (outN D U z).card :=
      (Finset.mul_sum _ _ _).symm
    have h2 : ∑ z ∈ U, q * (inN D U z).card = q * ∑ z ∈ U, (outN D U z).card := by
      rw [← Finset.mul_sum, hio]
    have h3 : ∑ _z ∈ U, (q * k + 1) = U.card * (q * k + 1) := by
      rw [Finset.sum_const, smul_eq_mul]
    rw [h1, h2, h3, ← Nat.add_mul]
    congr 2
    omega
  have hRHS : ∑ _z ∈ U, q * (U.card - 1) = q * U.card * (U.card - 1) := by
    rw [Finset.sum_const, smul_eq_mul]; ring
  rw [hLHS, hRHS] at hsum
  exact hsum

/-- **`q = 3` `O_p` Min-Out-Degree Deficit Law**:
Whenever `s - 1 ≤ |inN D V p|`,
`5 * (∑ z ∈ outN D V p, (outN D (outN D V p) z).card) + s * (3 * (inN D V p).card + 10) ≤ 6 * s * s`. -/
theorem q3_op_min_out_deficit {D : CH.Digraph} {V : Finset ℕ} {s p : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    (pv : p ∈ V) (ha : s - 1 ≤ (inN D V p).card) :
    5 * (∑ z ∈ outN D V p, (outN D (outN D V p) z).card) +
        s * (3 * (inN D V p).card + 10) ≤ 6 * s * s := by
  have hB1 : (ball D V p 1).erase p = outN D V p := by
    ext z
    simp only [mem_erase, mem_ball_one pv]
    exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne,
      fun hz => ⟨fun h => loopfree free (by omega) pv (h ▸ (mem_outN.mp hz).2), Or.inr hz⟩⟩
  have hB1_card : (ball D V p 1).card = s + 1 := by
    have hpB1 : p ∈ ball D V p 1 := mem_ball.mpr ⟨pv, 0, Nat.zero_le 1, .refl p⟩
    have h := card_erase_add_one hpB1
    rw [hB1, reg p pv] at h
    exact h.symm
  have hBV : ball D V p 1 ⊆ V := fun _ h => (mem_ball.mp h).1
  have hAV : inN D V p ⊆ V := fun _ h => (mem_inN.mp h).1
  have hdisj : Disjoint (ball D V p 1) (inN D V p) := ball_disjoint_inN (by omega) free pv
  have hRcard : (V \ (ball D V p 1 ∪ inN D V p)).card = 2 * s - 2 - (inN D V p).card := by
    rw [card_sdiff_of_subset (union_subset hBV hAV), card_union_of_disjoint hdisj, hB1_card, order]
    omega
  have hBA_le : (ball D V p 1).card + (inN D V p).card ≤ V.card := by
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset hBV hAV)
  have hRlt : (V \ (ball D V p 1 ∪ inN D V p)).card < s := by omega
  have hdef := bprime_min_out_deficit (by omega : 3 ≤ 3) hs free reg order lower pv hRlt
  simp only [show 3 - 2 = 1 by omega, show 2 * 3 - 1 = 5 by omega] at hdef
  rw [hB1, reg p pv, hRcard] at hdef
  have hmul_sub : 3 * (s - (2 * s - 2 - (inN D V p).card)) + 1 + 3 * s =
      3 * (inN D V p).card + 7 := by omega
  have h1 : s * (3 * (s - (2 * s - 2 - (inN D V p).card)) + 1) + 3 * s * s + 3 * s =
      s * (3 * (inN D V p).card + 10) := by
    calc s * (3 * (s - (2 * s - 2 - (inN D V p).card)) + 1) + 3 * s * s + 3 * s
        = s * ((3 * (s - (2 * s - 2 - (inN D V p).card)) + 1 + 3 * s) + 3) := by ring
      _ = s * (3 * (inN D V p).card + 10) := by rw [hmul_sub]
  have h2 : 3 * s * (s - 1) + 3 * s = 3 * s * s := by
    have h3 : (s - 1) + 1 = s := by omega
    calc 3 * s * (s - 1) + 3 * s = 3 * s * ((s - 1) + 1) := by ring
      _ = 3 * s * s := by rw [h3]
  have hadd := Nat.add_le_add_right hdef (3 * s * s + 3 * s)
  have h6 : 3 * s * s + 3 * s * s = 6 * s * s := by ring
  omega

/-! ### Section 3: Three-Way Deadlock, Double-Miss Law, Multi-Vertex Head-Caps & Hompe Pair Cap -/

/-- **All-`3 ≤ q` Three-Way Deadlock Assignment (`PairCover` + Digon-Free + Out-Budget + 3-Cycle Parent-Cap)**:
For every `p ∈ V`, choosing a `PairCover` parent `par w ∈ A_p` for each `w ∈ R_p` yields
parent multiplicities `c u = |{w ∈ R_p : par w = u}|` simultaneously satisfying:
1. `∑ u ∈ A_p, c u = R_p.card`,
2. Digon-free `A–R`: `(inN D R_p u).card + c u ≤ R_p.card`,
3. Out-degree budget: `c u + (outN D A_p u).card + (outN D B'_p u).card + 1 ≤ s`,
4. 3-cycle Parent-Cap: `∀ w ∈ R_p, (outN D A_p w).card + (inN D A_p (par w)).card + 1 ≤ A_p.card`. -/
theorem three_way_deadlock_local {D : CH.Digraph} {V : Finset ℕ} {q s p : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pv : p ∈ V) :
    let A := inN D V p
    let B' := (ball D V p (q - 2)).erase p
    let R := V \ (ball D V p (q - 2) ∪ A)
    ∃ par : ℕ → ℕ,
      (∀ w ∈ R, par w ∈ A ∧ D (par w) w = true) ∧
      (∑ u ∈ A, (R.filter (fun w => par w = u)).card = R.card) ∧
      (∀ u ∈ A, (inN D R u).card + (R.filter (fun w => par w = u)).card ≤ R.card) ∧
      (∀ u ∈ A, (R.filter (fun w => par w = u)).card + (outN D A u).card +
          (outN D B' u).card + 1 ≤ s) ∧
      (∀ w ∈ R, (outN D A w).card + (inN D A (par w)).card + 1 ≤ A.card) := by
  intro A B' R
  have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
  have hBV : ball D V p (q - 2) ⊆ V := fun _ h => (mem_ball.mp h).1
  have hB'V : B' ⊆ V := (erase_subset p _).trans hBV
  have hRV : R ⊆ V := sdiff_subset
  have hpar_ex : ∀ w, ∃ u, w ∈ R → u ∈ A ∧ D u w = true := by
    intro w
    by_cases hwR : w ∈ R
    · obtain ⟨u, huV, hup, huw⟩ :=
        pair_cover_of_k_fold (by omega) hs free reg order lower pv (hRV hwR)
      exact ⟨u, fun _ => ⟨mem_inN.mpr ⟨huV, hup⟩, huw⟩⟩
    · exact ⟨0, fun h => absurd h hwR⟩
  choose par hpar using hpar_ex
  refine ⟨par, hpar, ?_, ?_, ?_, ?_⟩
  · have hpart := Finset.card_eq_sum_card_fiberwise (f := par) (s := R) (t := A)
      (fun w hw => (hpar w hw).1)
    exact hpart.symm
  · intro u huA
    have hdisj : Disjoint (inN D R u) (R.filter (fun w => par w = u)) := by
      rw [disjoint_left]
      intro w hwu hwc
      have hwR := (mem_inN.mp hwu).1
      have hwu_arc := (mem_inN.mp hwu).2
      have hpar_eq := (mem_filter.mp hwc).2
      have huw_arc : D u w = true := hpar_eq ▸ (hpar w hwR).2
      exact digonfree free (by omega) (hRV hwR) (hAV huA) hwu_arc huw_arc
    have hsub : inN D R u ∪ R.filter (fun w => par w = u) ⊆ R :=
      union_subset (fun _ h => (mem_inN.mp h).1) (filter_subset _ _)
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card hsub
  · intro u huA
    have hCsub : R.filter (fun w => par w = u) ⊆ outN D R u := by
      intro w hw
      have hwR := (mem_filter.mp hw).1
      have hpar_eq := (mem_filter.mp hw).2
      exact mem_outN.mpr ⟨hwR, hpar_eq ▸ (hpar w hwR).2⟩
    have hdisjBA : Disjoint (ball D V p (q - 2)) A := ball_disjoint_inN hq free pv
    have hdisjRA : Disjoint R A := disjoint_left.mpr fun x hxR hxA =>
      (mem_sdiff.mp hxR).2 (mem_union_right _ hxA)
    have hdisjRB' : Disjoint R B' := disjoint_left.mpr fun x hxR hxB' =>
      (mem_sdiff.mp hxR).2 (mem_union_left _ (mem_erase.mp hxB').2)
    have hdisjAB' : Disjoint A B' := disjoint_left.mpr fun x hxA hxB' =>
      disjoint_left.mp hdisjBA (mem_erase.mp hxB').2 hxA
    have hp_not_R : p ∉ R := fun hpR => (mem_sdiff.mp hpR).2 (mem_union_left _ (self_mem_ball pv))
    have hp_not_A : p ∉ A := fun hpA => loopfree free (by omega) pv (mem_inN.mp hpA).2
    have hp_not_B' : p ∉ B' := notMem_erase p _
    have hp_out : p ∈ outN D V u := mem_outN.mpr ⟨pv, (mem_inN.mp huA).2⟩
    have hsub : insert p (outN D R u ∪ outN D A u ∪ outN D B' u) ⊆ outN D V u := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx3
      · exact hp_out
      · rcases mem_union.mp hx3 with hx2 | hxB'
        · rcases mem_union.mp hx2 with hxR | hxA
          · exact mem_outN.mpr ⟨hRV (mem_outN.mp hxR).1, (mem_outN.mp hxR).2⟩
          · exact mem_outN.mpr ⟨hAV (mem_outN.mp hxA).1, (mem_outN.mp hxA).2⟩
        · exact mem_outN.mpr ⟨hB'V (mem_outN.mp hxB').1, (mem_outN.mp hxB').2⟩
    have hdisj1 : Disjoint (outN D R u) (outN D A u) :=
      Finset.disjoint_filter_filter hdisjRA
    have hdisj2 : Disjoint (outN D R u ∪ outN D A u) (outN D B' u) := by
      rw [disjoint_union_left]
      exact ⟨Finset.disjoint_filter_filter hdisjRB', Finset.disjoint_filter_filter hdisjAB'⟩
    have hp_not_3 : p ∉ outN D R u ∪ outN D A u ∪ outN D B' u := by
      intro h
      rcases mem_union.mp h with h2 | hB'
      · rcases mem_union.mp h2 with hR | hA
        · exact hp_not_R (mem_outN.mp hR).1
        · exact hp_not_A (mem_outN.mp hA).1
      · exact hp_not_B' (mem_outN.mp hB').1
    have hc := card_le_card hsub
    rw [card_insert_of_notMem hp_not_3, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hdisj1, reg u (hAV huA)] at hc
    have hcR := card_le_card hCsub
    omega
  · intro w hwR
    have huA : par w ∈ A := (hpar w hwR).1
    have huw : D (par w) w = true := (hpar w hwR).2
    have hpar_not_in : par w ∉ inN D A (par w) := fun h =>
      loopfree free (by omega) (hAV huA) (mem_inN.mp h).2
    have hdisj : Disjoint (outN D A w) (insert (par w) (inN D A (par w))) := by
      rw [disjoint_left]
      intro z hzOut hzIn
      have hzA := (mem_outN.mp hzOut).1
      have hwz := (mem_outN.mp hzOut).2
      rcases mem_insert.mp hzIn with rfl | hzIn'
      · exact digonfree free (by omega) (hAV huA) (hRV hwR) huw hwz
      · exact free (par w) 3 (by omega) (by omega)
          (.step (hRV hwR) huw (.step (hAV hzA) hwz (.step (hAV huA) (mem_inN.mp hzIn').2 (.refl _))))
    have hsub : outN D A w ∪ insert (par w) (inN D A (par w)) ⊆ A :=
      union_subset outN_subset (insert_subset huA (fun _ h => (mem_inN.mp h).1))
    have hc := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_insert_of_notMem hpar_not_in] at hc
    omega

/-- **All-`3 ≤ q` Double-Miss Law**:
Given a uniform head-cap `K`, for every `p ∈ V`, `w ∈ V`, and `x ∈ inN D V p \ outN D (inN D V p) w`:
`K + 1 ≤ (inN D V p \ outN D (inN D V p) w).card + (inN D (V \ (ball D V p (q - 2) ∪ inN D V p)) x).card`. -/
theorem double_miss_law {D : CH.Digraph} {V : Finset ℕ} {q K p w x : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q)
    (hcap : ∀ x' ∈ V, ∀ w' ∈ V, (outN D (inN D V x') w').card + K ≤ (inN D V x').card)
    (pv : p ∈ V) (wv : w ∈ V)
    (hx : x ∈ inN D V p \ outN D (inN D V p) w) :
    K + 1 ≤ (inN D V p \ outN D (inN D V p) w).card +
      (inN D (V \ (ball D V p (q - 2) ∪ inN D V p)) x).card := by
  set A := inN D V p
  set B := ball D V p (q - 2)
  set R := V \ (B ∪ A)
  set Sw := A \ outN D A w
  have hxA : x ∈ A := (mem_sdiff.mp hx).1
  have hxV : x ∈ V := (mem_inN.mp hxA).1
  have hnoBA := no_arc_ball_to_inN hq free pv
  have hsub : inN D V x \ outN D (inN D V x) w ⊆ Sw.erase x ∪ inN D R x := by
    intro y hy
    have hyIn := (mem_sdiff.mp hy).1
    have hyNotOut := (mem_sdiff.mp hy).2
    have hyV := (mem_inN.mp hyIn).1
    have hyx := (mem_inN.mp hyIn).2
    have hne : y ≠ x := fun h => loopfree free (by omega) hxV (h ▸ hyx)
    have hwy : D w y ≠ true := fun h => hyNotOut (mem_outN.mpr ⟨hyIn, h⟩)
    by_cases hyA : y ∈ A
    · exact mem_union_left _ (mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hyA, fun h => hwy (mem_outN.mp h).2⟩⟩)
    · refine mem_union_right _ (mem_inN.mpr ⟨mem_sdiff.mpr ⟨hyV, ?_⟩, hyx⟩)
      intro hyBA
      rcases mem_union.mp hyBA with hyB | hyA'
      · exact hnoBA y hyB x hxA hyx
      · exact hyA hyA'
  have hc_miss : K ≤ (inN D V x \ outN D (inN D V x) w).card := by
    rw [card_sdiff_of_subset outN_subset]
    have h := hcap x hxV w wv
    omega
  have hle := hc_miss.trans ((card_le_card hsub).trans (card_union_le _ _))
  rw [card_erase_of_mem hx] at hle
  have hSw_pos : 1 ≤ Sw.card := card_pos.mpr ⟨x, hx⟩
  omega

/-- **All-`3 ≤ q` Multi-Vertex Head-Cap `K_q(m)`**:
For any `p ∈ V` and any subset `W ⊆ V` whose uncovered set
`S = inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)` satisfies `W.card + minParents q S.card < V.card`,
necessarily `1 < (minParents q)^[q - 2] (W.card + minParents q S.card)`. -/
theorem multi_head_cap {D : CH.Digraph} {V W : Finset ℕ} {q s p : ℕ}
    (hq : 3 ≤ q) (hs : 2 ≤ s) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost q t)
    (pv : p ∈ V) (hWV : W ⊆ V)
    (hsmall_V : W.card + minParents q
      (inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)).card < V.card) :
    1 < (minParents q)^[q - 2]
      (W.card + minParents q (inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)).card) := by
  by_contra! hsmall
  set A := inN D V p
  set S := A \ W.biUnion (fun w => outN D A w)
  have hAV : A ⊆ V := fun _ h => (mem_inN.mp h).1
  have hpnot : p ∉ A := fun h => loopfree free (by omega) pv (mem_inN.mp h).2
  have hAlt : A.card < V.card := by
    have her : A ⊆ V.erase p := fun z hz => mem_erase.mpr ⟨fun h => hpnot (h ▸ hz), hAV hz⟩
    have hc := card_le_card her
    rw [card_erase_of_mem pv] at hc
    have hVpos : 0 < V.card := by omega
    omega
  have hSsub : S ⊆ V := sdiff_subset.trans hAV
  have hSlt : S.card < V.card := lt_of_le_of_lt (card_le_card sdiff_subset) hAlt
  obtain ⟨P, hPV, hPcard, hPcov⟩ := greedy_parent_cover (by omega) hs free reg order lower hSsub hSlt
  set Q := W ∪ P
  have hQV : Q ⊆ V := union_subset hWV hPV
  have hQcard : Q.card ≤ W.card + minParents q S.card :=
    (card_union_le W P).trans (Nat.add_le_add_left hPcard W.card)
  have hQlt : Q.card < V.card := lt_of_le_of_lt hQcard hsmall_V
  have hQsmall : (minParents q)^[q - 2] Q.card ≤ 1 :=
    (iter_minParents_mono hQcard).trans hsmall
  obtain ⟨r, hrV, hrwalk⟩ :=
    multi_step_ancestor (by omega) hs free reg order lower (q - 2) hQV hQlt hQsmall
  obtain ⟨a, haV, hap, har⟩ := pair_cover_of_k_fold (by omega) hs free reg order lower pv hrV
  have haA : a ∈ A := mem_inN.mpr ⟨haV, hap⟩
  have hwalk_ra : Walk D V r a (q - 2 + 1) := by
    by_cases hcov : a ∈ W.biUnion (fun w => outN D A w)
    · obtain ⟨w, hwW, hwa⟩ := mem_biUnion.mp hcov
      exact (hrwalk w (mem_union_left P hwW)).snoc haV (mem_outN.mp hwa).2
    · obtain ⟨u, huP, hua⟩ := hPcov a (mem_sdiff.mpr ⟨haA, hcov⟩)
      exact (hrwalk u (mem_union_right W huP)).snoc haV hua
  exact free r (q - 2 + 1 + 1) (by omega) (by omega) (hwalk_ra.snoc hrV har)

/-- **`q = 3` Pairwise-Intersecting Miss Sets (`K_3(2) = 1`)**:
For any `p, w₁, w₂ ∈ V`, there is a vertex `a ∈ inN D V p` missed by BOTH `w₁` and `w₂`. -/
theorem q3_pair_miss_nonempty {D : CH.Digraph} {V : Finset ℕ} {s p w₁ w₂ : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    (pv : p ∈ V) (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V) :
    ((inN D V p \ outN D (inN D V p) w₁) ∩ (inN D V p \ outN D (inN D V p) w₂)).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  set W : Finset ℕ := {w₁, w₂}
  have hWV : W ⊆ V := insert_subset hw₁ (singleton_subset_iff.mpr hw₂)
  have hWcard : W.card ≤ 2 := card_le_two
  have hSempty : inN D V p \ W.biUnion (fun w => outN D (inN D V p) w) = ∅ := by
    ext a
    simp only [mem_sdiff, mem_biUnion, W, mem_insert, mem_singleton, notMem_empty, iff_false]
    rintro ⟨haA, hmiss⟩
    have ha1 : a ∉ outN D (inN D V p) w₁ := fun h => hmiss ⟨w₁, Or.inl rfl, h⟩
    have ha2 : a ∉ outN D (inN D V p) w₂ := fun h => hmiss ⟨w₂, Or.inr rfl, h⟩
    have hmem : a ∈ (inN D V p \ outN D (inN D V p) w₁) ∩ (inN D V p \ outN D (inN D V p) w₂) :=
      mem_inter.mpr ⟨mem_sdiff.mpr ⟨haA, ha1⟩, mem_sdiff.mpr ⟨haA, ha2⟩⟩
    rw [hne] at hmem
    exact notMem_empty a hmem
  have hsmallV : W.card + minParents 3 (inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)).card <
      V.card := by
    rw [hSempty, card_empty, minParents_zero]
    omega
  have hcap := multi_head_cap (by omega : 3 ≤ 3) hs free reg order lower pv hWV hsmallV
  rw [hSempty, card_empty, minParents_zero, Nat.add_zero] at hcap
  change 1 < minParents 3 W.card at hcap
  have hmp : minParents 3 W.card ≤ 1 := (minParents_mono hWcard).trans (by simp [minParents])
  omega

/-- **`q = 4` Pairwise Miss Cap (`K_4(2) = 5`)**:
For any `p, w₁, w₂ ∈ V`, at least `5` vertices of `inN D V p` are missed by BOTH `w₁` and `w₂`. -/
theorem q4_pair_miss_cap {D : CH.Digraph} {V : Finset ℕ} {s p w₁ w₂ : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 4 t)
    (pv : p ∈ V) (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V) :
    5 ≤ ((inN D V p \ outN D (inN D V p) w₁) ∩ (inN D V p \ outN D (inN D V p) w₂)).card := by
  by_contra! hlt
  set W : Finset ℕ := {w₁, w₂}
  have hWV : W ⊆ V := insert_subset hw₁ (singleton_subset_iff.mpr hw₂)
  have hWcard : W.card ≤ 2 := card_le_two
  have hSeq : inN D V p \ W.biUnion (fun w => outN D (inN D V p) w) =
      (inN D V p \ outN D (inN D V p) w₁) ∩ (inN D V p \ outN D (inN D V p) w₂) := by
    ext a
    simp only [mem_sdiff, mem_biUnion, mem_inter, W, mem_insert, mem_singleton]
    constructor
    · rintro ⟨ha, hno⟩
      exact ⟨⟨ha, fun h => hno ⟨w₁, Or.inl rfl, h⟩⟩, ⟨ha, fun h => hno ⟨w₂, Or.inr rfl, h⟩⟩⟩
    · rintro ⟨⟨ha, h1⟩, ⟨_, h2⟩⟩
      refine ⟨ha, ?_⟩
      rintro ⟨w, rfl | rfl, hw⟩
      · exact h1 hw
      · exact h2 hw
  have hm2 : minParents 4 2 ≤ 1 := by simp [minParents]
  have hm4 : minParents 4 4 ≤ 2 := by
    rw [minParents_step (by omega : 3 ≤ 4)]
    have hstep : minParents 4 (4 - ((4 - 2) / 4 + 2)) ≤ 1 := by
      have : 4 - ((4 - 2) / 4 + 2) = 2 := by omega
      rw [this]; exact hm2
    omega
  have hmpS : minParents 4 (inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)).card ≤ 2 := by
    rw [hSeq]
    exact (minParents_mono (by omega : _ ≤ 4)).trans hm4
  have hsmallV : W.card + minParents 4 (inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)).card <
      V.card := by omega
  have hcap := multi_head_cap (by omega : 3 ≤ 4) hs free reg order lower pv hWV hsmallV
  rw [show 4 - 2 = 2 by omega] at hcap
  have hle4 : W.card + minParents 4 (inN D V p \ W.biUnion (fun w => outN D (inN D V p) w)).card ≤ 4 := by
    omega
  have hiter : (minParents 4)^[2] 4 ≤ 1 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
    exact (minParents_mono hm4).trans hm2
  have hbad := (iter_minParents_mono (q := 4) (d := 2) hle4).trans hiter
  omega

/-- **`q = 3` Hompe Pair-`NoHost` Cap**:
For any `a, b ∈ V` with a common out-neighbor (`(outN D V a ∩ outN D V b).Nonempty`),
`3 * ({a, b} ∪ inN D V a ∪ inN D V b).card + 2 * (outN D V a ∩ outN D V b).card + 4 ≤ 6 * s`. -/
theorem q3_hompe_pair_nohost_cap {D : CH.Digraph} {V : Finset ℕ} {s a b : ℕ}
    (hs : 2 ≤ s) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (lower : ∀ t, 0 < t → t < s → NoHost 3 t)
    (ha : a ∈ V) (hb : b ∈ V)
    (hne : (outN D V a ∩ outN D V b).Nonempty) :
    3 * (({a, b} : Finset ℕ) ∪ inN D V a ∪ inN D V b).card +
      2 * (outN D V a ∩ outN D V b).card + 4 ≤ 6 * s := by
  set U := outN D V a ∩ outN D V b
  set K := ({a, b} : Finset ℕ) ∪ inN D V a ∪ inN D V b
  have hUV : U ⊆ V := inter_subset_left.trans outN_subset
  have hKV : K ⊆ V :=
    union_subset (union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
      (fun _ h => (mem_inN.mp h).1)) (fun _ h => (mem_inN.mp h).1)
  have hdisjKU : Disjoint K U := by
    rw [disjoint_left]
    intro z hzK hzU
    have haz := (mem_outN.mp (mem_inter.mp hzU).1).2
    have hbz := (mem_outN.mp (mem_inter.mp hzU).2).2
    rcases mem_union.mp hzK with hz2 | hzIb
    · rcases mem_union.mp hz2 with hzab | hzIa
      · rcases mem_insert.mp hzab with rfl | hzb
        · exact loopfree free (by omega) ha haz
        · rw [mem_singleton.mp hzb] at hbz
          exact loopfree free (by omega) hb hbz
      · exact digonfree free (by omega) ha (hUV hzU) haz (mem_inN.mp hzIa).2
    · exact digonfree free (by omega) hb (hUV hzU) hbz (mem_inN.mp hzIb).2
  have hU_le_s : U.card ≤ s := by
    rw [← reg a ha]
    exact card_le_card inter_subset_left
  have hU_le : U.card ≤ 3 * (s - 1) := by omega
  set d := (U.card - 1) / 3
  set t := d + 1
  have hdiv : 3 * d + (U.card - 1) % 3 = U.card - 1 := Nat.div_add_mod (U.card - 1) 3
  have hmod : (U.card - 1) % 3 < 3 := Nat.mod_lt (U.card - 1) (by omega)
  have ht_lt : t < s := by
    by_contra! hge
    have hmul : 3 * (s - 1) ≤ 3 * d := Nat.mul_le_mul_left 3 (by omega)
    omega
  have hU_qt : U.card ≤ 3 * t := by omega
  have hno := lower t (by omega) ht_lt D U hne hU_qt (free.mono_set hUV)
  push Not at hno
  obtain ⟨z, hzU, hzdeg⟩ := hno
  have hzV : z ∈ V := hUV hzU
  have haz : D a z = true := (mem_outN.mp (mem_inter.mp hzU).1).2
  have hbz : D b z = true := (mem_outN.mp (mem_inter.mp hzU).2).2
  have hout_sub : outN D V z ⊆ outN D U z ∪ (V \ (K ∪ U)) := by
    intro y hy
    have hyV := (mem_outN.mp hy).1
    have hzy := (mem_outN.mp hy).2
    by_cases hyU : y ∈ U
    · exact mem_union_left _ (mem_outN.mpr ⟨hyU, hzy⟩)
    · refine mem_union_right _ (mem_sdiff.mpr ⟨hyV, ?_⟩)
      intro hyKU
      rcases mem_union.mp hyKU with hyK | hyU'
      · rcases mem_union.mp hyK with hy2 | hyIb
        · rcases mem_union.mp hy2 with hyab | hyIa
          · rcases mem_insert.mp hyab with rfl | hyb
            · exact digonfree free (by omega) ha hzV haz hzy
            · rw [mem_singleton.mp hyb] at hzy
              exact digonfree free (by omega) hb hzV hbz hzy
          · exact free a 3 (by omega) le_rfl
              (.step hzV haz (.step hyV hzy (.step ha (mem_inN.mp hyIa).2 (.refl a))))
        · exact free b 3 (by omega) le_rfl
            (.step hzV hbz (.step hyV hzy (.step hb (mem_inN.mp hyIb).2 (.refl b))))
      · exact hyU hyU'
  have hKU_le : K.card + U.card ≤ V.card := by
    rw [← card_union_of_disjoint hdisjKU]
    exact card_le_card (union_subset hKV hUV)
  have hdiff : (V \ (K ∪ U)).card = V.card - K.card - U.card := by
    rw [card_sdiff_of_subset (union_subset hKV hUV), card_union_of_disjoint hdisjKU]
    omega
  have hU1 : 1 ≤ U.card := card_pos.mpr hne
  have hc := (card_le_card hout_sub).trans (card_union_le _ _)
  rw [reg z hzV, hdiff] at hc
  omega

/-! ### Section 4: `CHGraphFamilies` Zero-Bloat Carrier Wrappers & Catalog Registrations -/

theorem carrier_q5_gt_73 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 5) (reg : OutEq s D V)
    (order : V.card = 5 * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 5 t) : 74 ≤ s :=
  shared_parent_q5_gt_73 hs free reg order lower

theorem carrier_q6_gt_5050 {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 6) (reg : OutEq s D V)
    (order : V.card = 6 * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 6 t) : 5051 ≤ s :=
  shared_parent_q6_gt_5050 hs free reg order lower

theorem carrier_max_indegree_ball_cap {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}
    (hq : 3 ≤ q) (free : QFree D V q) (reg : OutEq s D V)
    (order : V.card = q * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost q t) :
    ∀ p ∈ V,
      q * (inN D V p).card + (q - 1) * ((ball D V p (q - 2)).erase p).card +
        q * (q - 1) + 1 ≤ q * (q - 1) * s :=
  fun _ pv => max_indegree_ball_cap hq hs free reg order lower pv

theorem carrier_q3_max_indegree_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    ∀ p ∈ V, 3 * (inN D V p).card + 7 ≤ 4 * s :=
  fun _ pv => q3_max_indegree_cap hs free reg order lower pv

theorem carrier_q3_op_min_out_deficit {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    ∀ p ∈ V, s - 1 ≤ (inN D V p).card →
      5 * (∑ z ∈ outN D V p, (outN D (outN D V p) z).card) +
        s * (3 * (inN D V p).card + 10) ≤ 6 * s * s :=
  fun _ pv ha => q3_op_min_out_deficit hs free reg order lower pv ha

theorem carrier_indegree_variance_exchange {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (reg : OutEq s D V) :
    ∑ p ∈ V, ∑ u ∈ inN D V p, (((inN D V u).card : ℤ) - (s : ℤ)) ^ 2 =
      (s : ℤ) * ∑ p ∈ V, (((inN D V p).card : ℤ) - (s : ℤ)) ^ 2 :=
  indegree_variance_exchange reg

theorem carrier_q3_pair_miss_nonempty {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    ∀ p ∈ V, ∀ w₁ ∈ V, ∀ w₂ ∈ V,
      ((inN D V p \ outN D (inN D V p) w₁) ∩
        (inN D V p \ outN D (inN D V p) w₂)).Nonempty :=
  fun _ pv _ hw₁ _ hw₂ => q3_pair_miss_nonempty hs free reg order lower pv hw₁ hw₂

theorem carrier_q3_hompe_pair_nohost_cap {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) (hs : 2 ≤ s)
    (lower : ∀ t, 0 < t → t < s → NoHost 3 t) :
    ∀ a ∈ V, ∀ b ∈ V, (outN D V a ∩ outN D V b).Nonempty →
      3 * (({a, b} : Finset ℕ) ∪ inN D V a ∪ inN D V b).card +
        2 * (outN D V a ∩ outN D V b).card + 4 ≤ 6 * s :=
  fun _ ha _ hb hne => q3_hompe_pair_nohost_cap hs free reg order lower ha hb hne

ch_catalog_forward carrier_q5_gt_73 [free, reg, order, hs, lower]
ch_catalog_forward carrier_q6_gt_5050 [free, reg, order, hs, lower]
ch_catalog_forward carrier_max_indegree_ball_cap [hq, free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_max_indegree_cap [free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_op_min_out_deficit [free, reg, order, hs, lower]
ch_catalog_forward carrier_indegree_variance_exchange [reg]
ch_catalog_forward carrier_q3_pair_miss_nonempty [free, reg, order, hs, lower]
ch_catalog_forward carrier_q3_hompe_pair_nohost_cap [free, reg, order, hs, lower]

ch_catalog_axioms indegree_distribution_exchange_nat
ch_catalog_axioms indegree_distribution_exchange
ch_catalog_axioms indegree_variance_exchange
ch_catalog_axioms global_linear_head_cap
ch_catalog_axioms shared_parent_q5_gt_73
ch_catalog_axioms shared_parent_q6_gt_5049
ch_catalog_axioms shared_parent_q6_gt_5050
ch_catalog_axioms max_indegree_ball_cap
ch_catalog_axioms q3_max_indegree_cap
ch_catalog_axioms q4_max_indegree_cap
ch_catalog_axioms q5_max_indegree_cap
ch_catalog_axioms bprime_min_out_deficit
ch_catalog_axioms q3_op_min_out_deficit
ch_catalog_axioms three_way_deadlock_local
ch_catalog_axioms double_miss_law
ch_catalog_axioms multi_head_cap
ch_catalog_axioms q3_pair_miss_nonempty
ch_catalog_axioms q4_pair_miss_cap
ch_catalog_axioms q3_hompe_pair_nohost_cap
ch_catalog_axioms carrier_q5_gt_73
ch_catalog_axioms carrier_q6_gt_5050
ch_catalog_axioms carrier_max_indegree_ball_cap
ch_catalog_axioms carrier_q3_max_indegree_cap
ch_catalog_axioms carrier_q3_op_min_out_deficit
ch_catalog_axioms carrier_indegree_variance_exchange
ch_catalog_axioms carrier_q3_pair_miss_nonempty
ch_catalog_axioms carrier_q3_hompe_pair_nohost_cap

end LeanCH.BR.Closure.Factor3aLinearHeadCapAndQ3Records

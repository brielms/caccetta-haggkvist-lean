/-
  LeanCH/DATG/OAIAndMinimalCE.lean
  §§5.6–5.8: Direct OAI Seymour bridge, unified coffee drop, saturated-prime-minimal CH(3) CE reduction, and signless-Laplacian defect bounds.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.HodgeAndFredholm
import OAI.Combinatorics.SecondNeighborhood.Main

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.6. Direct `OAI` Seymour Bridge (Regular & Weighted-Eulerian `CH(3)`),
          Astra #2 §5.1 / Neon #1 Thm 61 Equalizer Split, and
          Repaired Unified Coffee Drop (`phiUSC` / `phiUSCVecPlus` —
          Neon #1 Thms 62, 63, 64A, 64C)
    *(Note: Barrier 18 (`D_60`, `n = 60`, `g = 149/450 < 1/3`) falsified the
     unequalized conjecture `psiCX ≥ 0` while all proved §5.5 identities remain
     valid. `phiUSC` fixes the divergence leak and agrees identically with
     `psiCX` and `2 T_3 - (3a - 1)²` on every `RowEqualized` half-diagonal kernel.)*
    ========================================================================== -/

/-! ### Block A — Direct `OAI` Seymour Bridge & Regular / Weighted-Eulerian `CH(3)` -/

/-- Exact integer-weight blow-up of `OAI.SeymourSecondNeighborhood.exists_goodVertex`. -/
private lemma nat_weighted_seymour_second_neighborhood {n : ℕ}
    (D : OrientedDigraph n) (m : Fin n → ℕ) (hm : 0 < ∑ i : Fin n, m i) :
    ∃ i : Fin n,
      ∑ j ∈ D.outNbrs i, m j ≤
      ∑ k ∈ (Finset.univ.filter fun k : Fin n =>
        k ≠ i ∧ D.adj i k = false ∧ ∃ j : Fin n, D.adj i j = true ∧ D.adj j k = true), m k := by
  classical
  have hex : ∃ i : Fin n, 0 < m i := by
    by_contra h; push Not at h
    have hz : ∑ i : Fin n, m i = 0 := Finset.sum_eq_zero fun i _ => Nat.le_zero.mp (h i)
    omega
  obtain ⟨i0, hi0⟩ := hex
  let V := Σ i : Fin n, Fin (m i)
  let : Nonempty V := ⟨⟨i0, ⟨0, hi0⟩⟩⟩
  let R : V → V → Prop := fun a b => D.adj a.1 b.1 = true
  have horiented : OAI.SeymourSecondNeighborhood.IsOriented R :=
    ⟨fun a => by simp [R, D.irrefl a.1],
     fun {a b} hab hba => by
       have := D.antisymm a.1 b.1 hab
       simp [R, this] at hba⟩
  obtain ⟨a, hgood⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex R horiented
  let F := OAI.SeymourSecondNeighborhood.firstNeighbors R a
  let S := OAI.SeymourSecondNeighborhood.secondNeighbors R a
  let Sbase : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
    k ≠ a.1 ∧ D.adj a.1 k = false ∧ ∃ j : Fin n, D.adj a.1 j = true ∧ D.adj j k = true
  have hF_eq : F = (D.outNbrs a.1).sigma fun j => (Finset.univ : Finset (Fin (m j))) := by
    ext b
    constructor
    · intro hb
      have hR : R a b := (OAI.SeymourSecondNeighborhood.mem_firstNeighbors (r := R)).mp hb
      exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩, Finset.mem_univ _⟩
    · intro hb
      have hR : D.adj a.1 b.1 = true := (Finset.mem_filter.mp (Finset.mem_sigma.mp hb).1).2
      exact (OAI.SeymourSecondNeighborhood.mem_firstNeighbors (r := R)).mpr hR
  have hS_sub : S ⊆ Sbase.sigma fun k => (Finset.univ : Finset (Fin (m k))) := by
    intro b hb
    obtain ⟨_, hnot, y, hay, hyb⟩ := OAI.SeymourSecondNeighborhood.mem_secondNeighbors.mp hb
    have hne : b.1 ≠ a.1 := by
      intro heq
      have hyb' : D.adj y.1 a.1 = true := by rwa [← heq]
      have := D.antisymm a.1 y.1 hay
      rw [this] at hyb'; exact Bool.false_ne_true hyb'
    have hfalse : D.adj a.1 b.1 = false := Bool.eq_false_iff.mpr hnot
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hfalse, y.1, hay, hyb⟩, Finset.mem_univ _⟩
  have hF_card : F.card = ∑ j ∈ D.outNbrs a.1, m j := by
    rw [hF_eq, Finset.card_sigma]
    exact Finset.sum_congr rfl fun j _ => by simp
  have hS_card : S.card ≤ ∑ k ∈ Sbase, m k := by
    calc S.card ≤ (Sbase.sigma fun k => (Finset.univ : Finset (Fin (m k)))).card :=
          Finset.card_le_card hS_sub
      _ = ∑ k ∈ Sbase, m k := by
          rw [Finset.card_sigma]
          exact Finset.sum_congr rfl fun k _ => by simp
  refine ⟨a.1, ?_⟩
  change F.card ≤ S.card at hgood
  dsimp only [Sbase] at hS_card
  omega

/-- **Direct Real-Weighted `OAI` Seymour Second Neighborhood Theorem:**
    For every nonempty oriented graph `D : OrientedDigraph n` and every probability
    vector `x ∈ Δ_n`, some vertex `i` has `x(N⁺(i)) ≤ x(N⁺⁺(i))`. -/
theorem weighted_seymour_second_neighborhood {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (x : Fin n → ℝ)
    (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    ∃ i : Fin n,
      ∑ j ∈ D.outNbrs i, x j ≤
      ∑ k ∈ (Finset.univ.filter fun k : Fin n =>
        k ≠ i ∧ D.adj i k = false ∧ ∃ j : Fin n, D.adj i j = true ∧ D.adj j k = true), x k := by
  classical
  let Sbase (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun k : Fin n =>
    k ≠ i ∧ D.adj i k = false ∧ ∃ j : Fin n, D.adj i j = true ∧ D.adj j k = true
  have hgood_M : ∀ t : ℕ, ∃ i : Fin n,
      let M : ℕ := n + 1 + t
      ∑ j ∈ D.outNbrs i, Nat.floor ((M : ℝ) * x j) ≤
      ∑ k ∈ Sbase i, Nat.floor ((M : ℝ) * x k) := by
    intro t
    set M : ℕ := n + 1 + t
    have hsum_pos : 0 < ∑ i : Fin n, Nat.floor ((M : ℝ) * x i) := by
      have hreal : (1 : ℝ) ≤ ∑ i : Fin n, (Nat.floor ((M : ℝ) * x i) : ℝ) := by
        have hpt : ∀ i : Fin n, (M : ℝ) * x i - 1 ≤ (Nat.floor ((M : ℝ) * x i) : ℝ) :=
          fun i => le_of_lt (Nat.sub_one_lt_floor _)
        calc (1 : ℝ) = (M : ℝ) - (n : ℝ) - (t : ℝ) := by push_cast [M]; ring
          _ ≤ (M : ℝ) - (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
          _ = ∑ i : Fin n, ((M : ℝ) * x i - 1) := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum, mul_one]
                simp
          _ ≤ ∑ i : Fin n, (Nat.floor ((M : ℝ) * x i) : ℝ) :=
                Finset.sum_le_sum fun i _ => hpt i
      have hnat_r : (0 : ℝ) < ((∑ i : Fin n, Nat.floor ((M : ℝ) * x i) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]; linarith
      exact Nat.cast_pos.mp hnat_r
    exact nat_weighted_seymour_second_neighborhood D (fun i => Nat.floor ((M : ℝ) * x i)) hsum_pos
  choose f hf using hgood_M
  obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber f
  refine ⟨i, ?_⟩
  by_contra hlt; push Not at hlt
  set ε : ℝ := (∑ j ∈ D.outNbrs i, x j) - (∑ k ∈ Sbase i, x k)
  have hε : 0 < ε := sub_pos.mpr hlt
  obtain ⟨T, hT⟩ := exists_nat_gt ((n : ℝ) / ε)
  have hinf_set : (f ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi_inf
  obtain ⟨t, ht_mem, ht_ge⟩ := hinf_set.exists_gt T
  have hfi : f t = i := ht_mem
  have hM_ineq := hf t
  rw [hfi] at hM_ineq
  set M : ℕ := n + 1 + t
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_gt : (n : ℝ) / ε < (M : ℝ) := by
    have : (T : ℝ) < (M : ℝ) := by
      have : T < M := by omega
      exact_mod_cast this
    linarith
  have hcast : ∑ j ∈ D.outNbrs i, (Nat.floor ((M : ℝ) * x j) : ℝ) ≤
      ∑ k ∈ Sbase i, (Nat.floor ((M : ℝ) * x k) : ℝ) := by
    exact_mod_cast hM_ineq
  have hlb : (M : ℝ) * (∑ j ∈ D.outNbrs i, x j) - (n : ℝ) ≤
      ∑ j ∈ D.outNbrs i, (Nat.floor ((M : ℝ) * x j) : ℝ) := by
    calc (M : ℝ) * (∑ j ∈ D.outNbrs i, x j) - (n : ℝ)
        ≤ (M : ℝ) * (∑ j ∈ D.outNbrs i, x j) - ((D.outNbrs i).card : ℝ) := by
            have : ((D.outNbrs i).card : ℝ) ≤ (n : ℝ) := by
              have hcard := Finset.card_le_univ (D.outNbrs i)
              rw [Fintype.card_fin] at hcard
              exact_mod_cast hcard
            linarith
      _ = ∑ j ∈ D.outNbrs i, ((M : ℝ) * x j - 1) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; simp
      _ ≤ ∑ j ∈ D.outNbrs i, (Nat.floor ((M : ℝ) * x j) : ℝ) :=
            Finset.sum_le_sum fun j _ => le_of_lt (Nat.sub_one_lt_floor _)
  have hub : ∑ k ∈ Sbase i, (Nat.floor ((M : ℝ) * x k) : ℝ) ≤
      (M : ℝ) * (∑ k ∈ Sbase i, x k) := by
    calc ∑ k ∈ Sbase i, (Nat.floor ((M : ℝ) * x k) : ℝ)
        ≤ ∑ k ∈ Sbase i, ((M : ℝ) * x k) :=
            Finset.sum_le_sum fun k _ => Nat.floor_le (mul_nonneg (le_of_lt hM_pos) (hx_nn k))
      _ = (M : ℝ) * (∑ k ∈ Sbase i, x k) := by rw [← Finset.mul_sum]
  have hMε : (M : ℝ) * ε ≤ (n : ℝ) := by
    have : (M : ℝ) * ((∑ j ∈ D.outNbrs i, x j) - (∑ k ∈ Sbase i, x k)) ≤ (n : ℝ) := by
      linarith [hlb, hcast, hub]
    exact this
  have hcontra : (n : ℝ) < (M : ℝ) * ε := by
    rwa [div_lt_iff₀ hε] at hM_gt
  linarith

/-- **Direct Weighted `OAI` Triangle-Free Row Bound:**
    For every nonempty triangle-free `D : OrientedDigraph n` and every `x ∈ Δ_n`,
    some vertex `i` satisfies `x_i + 2 x(O_i) + x(I_i) ≤ 1`. -/
theorem weighted_oai_triangle_free_row_le_one {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedTriangle)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    ∃ i : Fin n,
      x i + 2 * (∑ j ∈ D.outNbrs i, x j) + (∑ j ∈ D.inNbrs i, x j) ≤ 1 := by
  obtain ⟨i, hgood⟩ := weighted_seymour_second_neighborhood hn D x hx_nn hx_sum
  have hSeq : (Finset.univ.filter fun k : Fin n =>
      k ≠ i ∧ D.adj i k = false ∧ ∃ j : Fin n, D.adj i j = true ∧ D.adj j k = true) =
      D.secondOutNbrs i := by
    ext k
    simp only [OrientedDigraph.secondOutNbrs, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hno, j, hij, hjk⟩
      refine ⟨hne, by simp [hno], ?_, j, hij, hjk⟩
      intro hki; exact hfree ⟨i, j, k, hij, hjk, hki⟩
    · rintro ⟨hne, hno, _, j, hij, hjk⟩
      exact ⟨hne, Bool.eq_false_iff.mpr hno, j, hij, hjk⟩
  rw [hSeq] at hgood
  have hOI : Disjoint (D.outNbrs i) (D.inNbrs i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rw [D.antisymm i j h1] at h2; exact Bool.false_ne_true h2
  have hOS : Disjoint (D.outNbrs i) (D.secondOutNbrs i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 =>
      (Finset.mem_filter.mp hj2).2.2.1 hj1
  have hIS : Disjoint (D.inNbrs i) (D.secondOutNbrs i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 =>
      (Finset.mem_filter.mp hj2).2.2.2.1 hj1
  have hi_not : i ∉ D.outNbrs i ∪ D.inNbrs i ∪ D.secondOutNbrs i := by
    intro hi
    simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
      OrientedDigraph.secondOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with (h1 | h2) | h3
    · rw [D.irrefl i] at h1; exact Bool.false_ne_true h1
    · rw [D.irrefl i] at h2; exact Bool.false_ne_true h2
    · exact h3.1 rfl
  have hpart_le : ∑ j ∈ insert i (D.outNbrs i ∪ D.inNbrs i ∪ D.secondOutNbrs i), x j ≤ 1 := by
    rw [← hx_sum]
    exact Finset.sum_le_univ_sum_of_nonneg hx_nn
  rw [Finset.sum_insert hi_not,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hOS, hIS⟩),
      Finset.sum_union hOI] at hpart_le
  exact ⟨i, by linarith [hgood, hpart_le]⟩

/-- **Weighted-Eulerian `CH(3)` Closed Unconditionally via `OAI`:**
    On any triangle-free `D` and any `x ∈ Δ_n` with `x(O_i) = x(I_i)` for all `i`,
    some vertex satisfies `x_i + 3 x(O_i) ≤ 1`. -/
theorem weighted_eulerian_ch3_closed_via_OAI {n : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedTriangle)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ∃ i : Fin n, x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨i, hi⟩ := weighted_oai_triangle_free_row_le_one hn D hfree x hx_nn hx_sum
  exact ⟨i, by linarith [hi, heul i]⟩

/-- **100% of Regular `CH(3)` Closed Unconditionally via `OAI`:**
    Every nonempty `k`-regular triangle-free oriented graph on `n` vertices satisfies `3 * k + 1 ≤ n`. -/
theorem regular_ch3_closed_via_OAI {n k : ℕ} (hn : 0 < n)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedTriangle)
    (hreg : ∀ i : Fin n, D.outDeg i = k ∧ D.inDeg i = k) :
    3 * k + 1 ≤ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / (n : ℝ)
  have hx_nn : ∀ i : Fin n, 0 ≤ x i := fun _ => div_nonneg zero_le_one (le_of_lt hn_pos)
  have hx_sum : ∑ i : Fin n, x i = 1 := by
    simp [x, ne_of_gt hn_pos]
  have heul : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j := fun i => by
    simp only [x, Finset.sum_const, nsmul_eq_mul]
    have h1 : (D.outNbrs i).card = k := (hreg i).1
    have h2 : (D.inNbrs i).card = k := (hreg i).2
    rw [h1, h2]
  obtain ⟨i, hi⟩ := weighted_eulerian_ch3_closed_via_OAI hn D hfree x hx_nn hx_sum heul
  simp only [x, Finset.sum_const, nsmul_eq_mul] at hi
  have h1 : (D.outNbrs i).card = k := (hreg i).1
  rw [h1] at hi
  have hmul : (n : ℝ) * ((1 : ℝ) / (n : ℝ) + 3 * ((k : ℝ) * ((1 : ℝ) / (n : ℝ)))) ≤ (n : ℝ) * 1 :=
    mul_le_mul_of_nonneg_left hi (le_of_lt hn_pos)
  have hsimp : (1 : ℝ) + 3 * (k : ℝ) ≤ (n : ℝ) := by
    field_simp [ne_of_gt hn_pos] at hmul; linarith
  have hnat : ((3 * k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by push_cast; linarith
  exact_mod_cast hnat

/-! ### Block B — Astra #2 §5.1 & Neon #1 Thm 61 Equalizer Split & Skew Derivative -/

/-- Exact operator `I + 3 G` for a zero-diagonal oriented matrix `A` (`G = J - I - A - Aᵀ`). -/
private def onePlus3G {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then 1 else 3 * (1 - A i j - A j i)

/-- Exact rising interpolation operator `C_t = I + (2 + t) A + (1 - t) Aᵀ`. -/
def ctOp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (if i = j then 1 else 0) + (2 + t) * A i j + (1 - t) * A j i

/-- **Exact Rising-Interpolation Equalizer Split & Lifted Energy (`Neon #1 Thm 61A–C`):**
    For any zero-diagonal `A` and equalizers `C_t x = lam • 1`, `C_tᵀ p = lam • 1`
    with `∑ x = ∑ p = 1` and `1 + 2t ≠ 0` (`m = (x + p) / 2`, `d = p - x`):
    1. `(I + 3G) m + ((1 + 2t)/2) U d = (3 - 2 lam) • 1`,
    2. `(1 + 2t) U m = -(1/2) (I + 3G) d`,
    3. `xᵀ (I + 3G) x = 3 - 2 lam` and `pᵀ (I + 3G) p = 3 - 2 lam`,
    4. `mᵀ (I + 3G) m = (3 - 2 lam) - (1/4) dᵀ (I + 3G) d`,
    5. `mᵀ C_0 m = lam + (1/8) dᵀ (I + 3G) d`. -/
theorem neon_thm61_equalizer_split_and_lifted_energy {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i : Fin n, A i i = 0)
    (t lam : ℝ) (_ht : 1 + 2 * t ≠ 0)
    (x p : Fin n → ℝ) (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n, ∑ j : Fin n, ctOp A t i j * x j = lam)
    (heq_p : ∀ i : Fin n, ∑ j : Fin n, ctOp A t j i * p j = lam) :
    let m (i : Fin n) : ℝ := (x i + p i) / 2
    let d (i : Fin n) : ℝ := p i - x i
    let Q (v w : Fin n → ℝ) : ℝ := ∑ i : Fin n, ∑ j : Fin n, v i * onePlus3G A i j * w j
    let Um (i : Fin n) : ℝ := ∑ j : Fin n, (A i j - A j i) * m j
    let Ud (i : Fin n) : ℝ := ∑ j : Fin n, (A i j - A j i) * d j
    (∀ i : Fin n, (∑ j : Fin n, onePlus3G A i j * m j) + ((1 + 2 * t) / 2) * Ud i = 3 - 2 * lam) ∧
    (∀ i : Fin n, (1 + 2 * t) * Um i = -(1 / 2) * (∑ j : Fin n, onePlus3G A i j * d j)) ∧
    Q x x = 3 - 2 * lam ∧
    Q p p = 3 - 2 * lam ∧
    Q m m = (3 - 2 * lam) - (1 / 4) * Q d d ∧
    (∑ i : Fin n, ∑ j : Fin n, m i * ctOp A 0 i j * m j) = lam + (1 / 8) * Q d d := by
  intro m d Q Um Ud
  have hQ_sym_ent : ∀ i j : Fin n, onePlus3G A j i = onePlus3G A i j := fun i j => by
    dsimp only [onePlus3G, Matrix.of_apply]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]; ring
  have hQ_sym : ∀ v w : Fin n → ℝ, Q w v = Q v w := fun v w => by
    dsimp only [Q]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hQ_sym_ent j i]; ring
  have hU_skew : ∀ v w : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, v i * (A i j - A j i) * w j =
      -(∑ i : Fin n, ∑ j : Fin n, w i * (A i j - A j i) * v j) := fun v w => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hUm_zero : ∑ i : Fin n, m i * Um i = 0 := by
    have h := hU_skew m m
    have heq0 : ∑ i : Fin n, m i * Um i = ∑ i : Fin n, ∑ j : Fin n, m i * (A i j - A j i) * m j :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [Um]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [h, heq0]
  have hCt_decomp : ∀ (s : ℝ) (i j : Fin n),
      ctOp A s i j = (3 / 2) - (1 / 2) * onePlus3G A i j + ((1 + 2 * s) / 2) * (A i j - A j i) :=
    fun s i j => by
      dsimp only [ctOp, onePlus3G, Matrix.of_apply]
      by_cases h : i = j
      · subst h; simp [hdiag i]; ring
      · simp [h]; ring
  have hCtT_decomp : ∀ (s : ℝ) (i j : Fin n),
      ctOp A s j i = (3 / 2) - (1 / 2) * onePlus3G A i j - ((1 + 2 * s) / 2) * (A i j - A j i) :=
    fun s i j => by
      rw [hCt_decomp s j i, hQ_sym_ent i j]; ring
  have hhm : ∑ i : Fin n, m i = 1 := by
    dsimp only [m]; simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hx, hp]; norm_num
  have hhd : ∑ i : Fin n, d i = 0 := by
    dsimp only [d]; rw [Finset.sum_sub_distrib, hp, hx]; ring
  have hEq1 : ∀ i : Fin n,
      (∑ j : Fin n, onePlus3G A i j * m j) + ((1 + 2 * t) / 2) * Ud i = 3 - 2 * lam := fun i => by
    have h1 := heq_x i
    have h2 := heq_p i
    have hx_exp : ∑ j : Fin n, ctOp A t i j * x j =
        (3 / 2) - (1 / 2) * (∑ j, onePlus3G A i j * x j) +
        ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * x j) := by
      simp_rw [hCt_decomp t i]
      calc ∑ j, ((3 / 2) - (1 / 2) * onePlus3G A i j + ((1 + 2 * t) / 2) * (A i j - A j i)) * x j
          = (3 / 2) * (∑ j, x j) - (1 / 2) * (∑ j, onePlus3G A i j * x j) +
            ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * x j) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hx, mul_one]
    have hp_exp : ∑ j : Fin n, ctOp A t j i * p j =
        (3 / 2) - (1 / 2) * (∑ j, onePlus3G A i j * p j) -
        ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * p j) := by
      simp_rw [hCtT_decomp t i]
      calc ∑ j, ((3 / 2) - (1 / 2) * onePlus3G A i j - ((1 + 2 * t) / 2) * (A i j - A j i)) * p j
          = (3 / 2) * (∑ j, p j) - (1 / 2) * (∑ j, onePlus3G A i j * p j) -
            ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * p j) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              simp_rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hp, mul_one]
    have hQm : ∑ j, onePlus3G A i j * m j =
        ((∑ j, onePlus3G A i j * x j) + (∑ j, onePlus3G A i j * p j)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [m]; ring
    have hUd : Ud i = (∑ j, (A i j - A j i) * p j) - (∑ j, (A i j - A j i) * x j) := by
      dsimp only [Ud]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring
    rw [hx_exp] at h1; rw [hp_exp] at h2; rw [hQm, hUd]; linarith
  have hEq2 : ∀ i : Fin n,
      (1 + 2 * t) * Um i = -(1 / 2) * (∑ j : Fin n, onePlus3G A i j * d j) := fun i => by
    have h1 := heq_x i
    have h2 := heq_p i
    have hx_exp : ∑ j : Fin n, ctOp A t i j * x j =
        (3 / 2) - (1 / 2) * (∑ j, onePlus3G A i j * x j) +
        ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * x j) := by
      simp_rw [hCt_decomp t i]
      calc ∑ j, ((3 / 2) - (1 / 2) * onePlus3G A i j + ((1 + 2 * t) / 2) * (A i j - A j i)) * x j
          = (3 / 2) * (∑ j, x j) - (1 / 2) * (∑ j, onePlus3G A i j * x j) +
            ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * x j) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hx, mul_one]
    have hp_exp : ∑ j : Fin n, ctOp A t j i * p j =
        (3 / 2) - (1 / 2) * (∑ j, onePlus3G A i j * p j) -
        ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * p j) := by
      simp_rw [hCtT_decomp t i]
      calc ∑ j, ((3 / 2) - (1 / 2) * onePlus3G A i j - ((1 + 2 * t) / 2) * (A i j - A j i)) * p j
          = (3 / 2) * (∑ j, p j) - (1 / 2) * (∑ j, onePlus3G A i j * p j) -
            ((1 + 2 * t) / 2) * (∑ j, (A i j - A j i) * p j) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              simp_rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [hp, mul_one]
    have hUm_eq : Um i = ((∑ j, (A i j - A j i) * x j) + (∑ j, (A i j - A j i) * p j)) / 2 := by
      dsimp only [Um]; rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [m]; ring
    have hQd_eq : ∑ j, onePlus3G A i j * d j =
        (∑ j, onePlus3G A i j * p j) - (∑ j, onePlus3G A i j * x j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring
    rw [hx_exp] at h1; rw [hp_exp] at h2; rw [hUm_eq, hQd_eq]; linarith
  have hQmd : Q m d = 0 := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => congrArg (m i * ·) (hEq2 i)
    have hL : ∑ i, m i * ((1 + 2 * t) * Um i) = (1 + 2 * t) * (∑ i, m i * Um i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ i, m i * (-(1 / 2) * ∑ j, onePlus3G A i j * d j) = -(1 / 2) * Q m d := by
      dsimp only [Q]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR, hUm_zero, mul_zero] at h; linarith
  have hdUm : (1 + 2 * t) * (∑ i, d i * Um i) = -(1 / 2) * Q d d := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => congrArg (d i * ·) (hEq2 i)
    have hL : ∑ i, d i * ((1 + 2 * t) * Um i) = (1 + 2 * t) * (∑ i, d i * Um i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ i, d i * (-(1 / 2) * ∑ j, onePlus3G A i j * d j) = -(1 / 2) * Q d d := by
      dsimp only [Q]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [h, hL, hR]
  have hmUd_eq : ∑ i, m i * Ud i = -(∑ i, d i * Um i) := by
    have h1 : ∑ i, m i * Ud i = ∑ i, ∑ j, m i * (A i j - A j i) * d j :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [Ud]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ i, d i * Um i = ∑ i, ∑ j, d i * (A i j - A j i) * m j :=
      Finset.sum_congr rfl fun i _ => by
        dsimp only [Um]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, h2]; exact hU_skew m d
  have hQmm : Q m m = (3 - 2 * lam) - (1 / 4) * Q d d := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => congrArg (m i * ·) (hEq1 i)
    have hL : ∑ i, m i * ((∑ j, onePlus3G A i j * m j) + ((1 + 2 * t) / 2) * Ud i) =
        Q m m + ((1 + 2 * t) / 2) * (∑ i, m i * Ud i) := by
      dsimp only [Q]; simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ i, m i * (3 - 2 * lam) = 3 - 2 * lam := by
      rw [← Finset.sum_mul, hhm, one_mul]
    rw [hL, hR, hmUd_eq] at h
    have hterm : ((1 + 2 * t) / 2) * -(∑ i, d i * Um i) = (1 / 4) * Q d d := by
      have : (1 + 2 * t) * (∑ i, d i * Um i) = -(1 / 2) * Q d d := hdUm
      linarith
    linarith [h, hterm]
  have hQxx : Q x x = 3 - 2 * lam := by
    have hexp : Q x x = Q m m - Q m d + (1 / 4) * Q d d := by
      have h1 : Q x x = Q m m - (1 / 2) * Q m d - (1 / 2) * Q d m + (1 / 4) * Q d d := by
        dsimp only [Q]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by dsimp only [m, d]; ring
      rw [h1, hQ_sym m d]; ring
    rw [hexp, hQmd, hQmm]; ring
  have hQpp : Q p p = 3 - 2 * lam := by
    have hexp : Q p p = Q m m + Q m d + (1 / 4) * Q d d := by
      have h1 : Q p p = Q m m + (1 / 2) * Q m d + (1 / 2) * Q d m + (1 / 4) * Q d d := by
        dsimp only [Q]; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          simp_rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by dsimp only [m, d]; ring
      rw [h1, hQ_sym m d]; ring
    rw [hexp, hQmd, hQmm]; ring
  have hmC0m : (∑ i : Fin n, ∑ j : Fin n, m i * ctOp A 0 i j * m j) = lam + (1 / 8) * Q d d := by
    have hexp : ∑ i : Fin n, ∑ j : Fin n, m i * ctOp A 0 i j * m j =
        (3 / 2) * (∑ i, m i) * (∑ j, m j) - (1 / 2) * Q m m + (1 / 2) * (∑ i, m i * Um i) := by
      have hUterm : ∑ i, m i * Um i = ∑ i, ∑ j, m i * (A i j - A j i) * m j :=
        Finset.sum_congr rfl fun i _ => by
          dsimp only [Um]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hUterm]
      have h1 : (3 / 2) * (∑ i, m i) * (∑ j, m j) = ∑ i, ∑ j, m i * (3 / 2) * m j := by
        have hinner : (3 / 2) * (∑ i, m i) = ∑ i, (3 / 2) * m i := Finset.mul_sum _ _ _
        calc (3 / 2) * (∑ i, m i) * (∑ j, m j)
            = (∑ i, (3 / 2) * m i) * (∑ j, m j) := by rw [hinner]
          _ = ∑ i, ((3 / 2) * m i) * (∑ j, m j) := Finset.sum_mul Finset.univ (fun i => (3 / 2) * m i) (∑ j, m j)
          _ = ∑ i, ∑ j, m i * (3 / 2) * m j :=
                Finset.sum_congr rfl fun i _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]; dsimp only [Q]; rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          rw [hCt_decomp 0 i j]; ring
    rw [hexp, hhm, hUm_zero, hQmm]; ring
  exact ⟨hEq1, hEq2, hQxx, hQpp, hQmm, hmC0m⟩

/-- **Exact Rising-Interpolation Skew Derivative (`Astra #2 §5.1 Eq. (2)`):**
    If `C_t x = lam • 1`, `C_tᵀ p = lam • 1`, `∑ x = ∑ p = 1`, and `1 + 2t ≠ 0`, then
    `pᵀ (A - Aᵀ) x = -(dᵀ (I + 3G) d) / (2 * (1 + 2 * t))`. -/
theorem astra_ct_skew_derivative_eq_neg_gap_quad {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i : Fin n, A i i = 0)
    (t lam : ℝ) (ht : 1 + 2 * t ≠ 0)
    (x p : Fin n → ℝ) (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n, ∑ j : Fin n, ctOp A t i j * x j = lam)
    (heq_p : ∀ i : Fin n, ∑ j : Fin n, ctOp A t j i * p j = lam) :
    ∑ i : Fin n, ∑ j : Fin n, p i * (A i j - A j i) * x j =
      -(∑ i : Fin n, ∑ j : Fin n, (p i - x i) * onePlus3G A i j * (p j - x j)) /
        (2 * (1 + 2 * t)) := by
  have ⟨_, hEq2, _, _, _, _⟩ :=
    neon_thm61_equalizer_split_and_lifted_energy A hdiag t lam ht x p hx hp heq_x heq_p
  dsimp only at hEq2
  have hU_skew : ∀ v w : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, v i * (A i j - A j i) * w j =
      -(∑ i : Fin n, ∑ j : Fin n, w i * (A i j - A j i) * v j) := fun v w => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hLHS : ∑ i, ∑ j, p i * (A i j - A j i) * x j =
      ∑ i, ∑ j, (p i - x i) * (A i j - A j i) * ((x j + p j) / 2) := by
    have hpUx_neg : ∑ i, ∑ j, x i * (A i j - A j i) * p j =
        -(∑ i, ∑ j, p i * (A i j - A j i) * x j) := hU_skew x p
    have hpp : ∑ i, ∑ j, p i * (A i j - A j i) * p j = 0 := by linarith [hU_skew p p]
    have hxx : ∑ i, ∑ j, x i * (A i j - A j i) * x j = 0 := by linarith [hU_skew x x]
    have hexp : ∑ i, ∑ j, (p i - x i) * (A i j - A j i) * ((x j + p j) / 2) =
        (1 / 2) * (∑ i, ∑ j, p i * (A i j - A j i) * x j) +
        (1 / 2) * (∑ i, ∑ j, p i * (A i j - A j i) * p j) -
        (1 / 2) * (∑ i, ∑ j, x i * (A i j - A j i) * x j) -
        (1 / 2) * (∑ i, ∑ j, x i * (A i j - A j i) * p j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, hpp, hxx, hpUx_neg]; ring
  have hdUm := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => congrArg ((p i - x i) * ·) (hEq2 i)
  have hmul : (1 + 2 * t) * (∑ i, ∑ j, (p i - x i) * (A i j - A j i) * ((x j + p j) / 2)) =
      -(1 / 2) * (∑ i, ∑ j, (p i - x i) * onePlus3G A i j * (p j - x j)) := by
    have hL : ∑ i, (p i - x i) * ((1 + 2 * t) * ∑ j, (A i j - A j i) * ((x j + p j) / 2)) =
        (1 + 2 * t) * (∑ i, ∑ j, (p i - x i) * (A i j - A j i) * ((x j + p j) / 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ i, (p i - x i) * (-(1 / 2) * ∑ j, onePlus3G A i j * (p j - x j)) =
        -(1 / 2) * (∑ i, ∑ j, (p i - x i) * onePlus3G A i j * (p j - x j)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hdUm, hL, hR]
  rw [hLHS, eq_div_iff (mul_ne_zero (by norm_num) ht)]
  linarith [hmul]

/-! ### Block C — Repaired Unified Coffee Drop (`phiUSC` / `phiUSCVecPlus`) &
        Universal Closures (`Neon #1 Thms 62, 63, 64A, 64C`) -/

/-- Repaired scalar Unified Coffee Drop functional `Φ_USC = 2 T_3 + 3 Var_x(s) - (3 s̄ - 1)²`. -/
noncomputable def phiUSC {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  unequalizedPhi C x

/-- Inner product on `Fin r → ℝ`. -/
def dotV {r : ℕ} (u v : Fin r → ℝ) : ℝ := ∑ t : Fin r, u t * v t

/-- Repaired vector Unified Coffee Drop functional `Φ_USC(V, x)` (`Neon #1 R15 §2`). -/
noncomputable def phiUSCVec {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (e0 : Fin r → ℝ) (V : Fin n → Fin n → (Fin r → ℝ)) : ℝ :=
  (3 / 4) * (meanGapG G x * (1 - 2 * meanGapG G x) + 2 * gapVarG G x - (1 / 3) * gapTripleG G x +
    (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * dotV (V k i) (V k j)) -
    (∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j)))

/-- Subcritical-adjusted Unified Coffee Drop functional `Φ_USC^+(V, x)` (`Neon #1 R15 §5`). -/
noncomputable def phiUSCVecPlus {n r : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (e0 : Fin r → ℝ) (V : Fin n → Fin n → (Fin r → ℝ)) : ℝ :=
  phiUSCVec G x e0 V + (1 / 4) * (max 0 (3 * meanGapG G x - 1)) ^ 2

/-- On every `RowEqualized` half-diagonal kernel, `phiUSC C x = 2 T_3 - (3a - 1)² = psiCX C x`. -/
theorem phiUSC_eq_two_T3_sub_sq_of_rowEqualized {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (h : SoftKernel C x) (hHalf : IsHalfDiag C) (heq : RowEqualized C x a) :
    phiUSC C x = 2 * tracePow C x 3 - (3 * a - 1) ^ 2 ∧ phiUSC C x = psiCX C x := by
  have hm : meanScore C x = a := by
    unfold meanScore; unfold RowEqualized at heq
    calc ∑ i, x i * rowScore C x i = ∑ i, x i * a := Finset.sum_congr rfl fun i _ => by rw [heq i]
      _ = a := by rw [← Finset.sum_mul, h.x_sum, one_mul]
  have hv : outScoreVar C x = 0 := by
    unfold outScoreVar
    exact Finset.sum_eq_zero fun i _ => by rw [heq i, hm]; ring
  have h1 : phiUSC C x = 2 * tracePow C x 3 - (3 * a - 1) ^ 2 := by
    unfold phiUSC unequalizedPhi; rw [hv, hm]; ring
  exact ⟨h1, by rw [h1, psiCX_eq_two_T3_sub_sq h hHalf heq]⟩

/-- Helper: vector Bochner–Weitzenböck identity (summing `weighted_simplicial_bochner_weitzenbock` over `Fin r`). -/
private lemma vec_bochner_weitzenbock {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (u : Fin n → Fin n → (Fin r → ℝ))
    (hu : ∀ i j : Fin n, ∀ t : Fin r, u j i t = -u i j t) :
    let V (i j : Fin n) (t : Fin r) : ℝ := Woff G i j * u i j t;
    (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * dotV (V k i) (V k j)) =
      (∑ k : Fin n, x k * dotV (fun t => ∑ i, x i * V k i t) (fun t => ∑ i, x i * V k i t)) +
      (1 / 6) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i *
          dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t)) -
      (∑ k : Fin n, ∑ i : Fin n, x k * x i ^ 2 * Woff G k i ^ 2 * dotV (u k i) (u k i)) -
      (1 / 2) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * dotV (u i j) (u i j)) := by
  intro V
  have hcoord : ∀ t : Fin r,
      (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * V k i t * V k j t) =
      (∑ k, x k * (∑ i, x i * V k i t) ^ 2) +
      (1 / 6) * (∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * (u i j t + u j k t + u k i t) ^ 2) -
      (∑ k, ∑ i, x k * x i ^ 2 * Woff G k i ^ 2 * u k i t ^ 2) -
      (1 / 2) * (∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * u i j t ^ 2) := fun t => by
    have hb := weighted_simplicial_bochner_weitzenbock hG (fun i j => u i j t) (fun i j => hu i j t)
    dsimp only at hb; linarith [hb]
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl fun t _ => hcoord t
  have hLHS : ∑ t : Fin r, ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * V k i t * V k j t =
      ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV (V k i) (V k j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [dotV]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hD : ∑ t : Fin r, ∑ k, x k * (∑ i, x i * V k i t) ^ 2 =
      ∑ k, x k * dotV (fun t => ∑ i, x i * V k i t) (fun t => ∑ i, x i * V k i t) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => by
      dsimp only [dotV]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hU : ∑ t : Fin r, ∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * (u i j t + u j k t + u k i t) ^ 2 =
      ∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i *
          dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [dotV]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hdiag : ∑ t : Fin r, ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i ^ 2 * u k i t ^ 2 =
      ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i ^ 2 * dotV (u k i) (u k i) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [dotV]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have htri : ∑ t : Fin r, ∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * u i j t ^ 2 =
      ∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * dotV (u i j) (u i j) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [dotV]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hLHS, hD, hU, hdiag, htri] at hsum; exact hsum

/-- **Theorem 62(2) — Unconditional Closure for ALL `g ≥ 1/3` (`Neon #1 R15 §5`):**
    On any `0/1` gap kernel `(G, x)` with `1/3 ≤ meanGapG G x`, any unit vector `e0`, and any
    skew 1-cochain `u` (`‖u i j‖ ≤ 1`) satisfying the active triangle curl cuts
    `‖u i j + u j k + u k i‖² ≥ 1`, `0 ≤ phiUSCVecPlus G x e0 V` holds unconditionally! -/
theorem phiUSCVec_nonneg_of_gap_ge_third {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (h01 : ∀ i j : Fin n, G i j = 0 ∨ G i j = 1)
    (hg : 1 / 3 ≤ meanGapG G x)
    (e0 : Fin r → ℝ) (he0 : dotV e0 e0 = 1)
    (u : Fin n → Fin n → (Fin r → ℝ))
    (hu_skew : ∀ i j : Fin n, ∀ t : Fin r, u j i t = -u i j t)
    (hu_norm : ∀ i j : Fin n, dotV (u i j) (u i j) ≤ 1)
    (hu_curl : ∀ i j k : Fin n, 0 < Woff G i j * Woff G j k * Woff G k i →
      1 ≤ dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t)) :
    0 ≤ phiUSCVecPlus G x e0 (fun i j t => Woff G i j * u i j t) := by
  let V (i j : Fin n) (t : Fin r) : ℝ := Woff G i j * u i j t
  have hW_sq : ∀ i j : Fin n, Woff G i j ^ 2 = Woff G i j := fun i j => by
    dsimp only [Woff]; by_cases h : i = j
    · simp [h]
    · rcases h01 i j with h0 | h1
      · simp [h, h0]
      · simp [h, h1]
  have hW_nn : ∀ i j : Fin n, 0 ≤ Woff G i j := fun i j => by
    dsimp only [Woff]; split_ifs
    · norm_num
    · linarith [hG.le_one i j]
  have hboch := vec_bochner_weitzenbock hG u hu_skew
  dsimp only at hboch
  -- Exact Hodge divergence square completion
  have hdiv_sq : ∑ k : Fin n, x k * dotV (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t)
        (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t) =
      (∑ k : Fin n, x k * dotV (fun t => ∑ i, x i * V k i t) (fun t => ∑ i, x i * V k i t)) -
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j)) +
      gapVarG G x := by
    have hV_skew : ∀ k i : Fin n, ∀ t : Fin r, V i k t = -V k i t := fun k i t => by
      dsimp only [V, Woff]
      by_cases h : k = i
      · simp [h]
      · simp [h, Ne.symm h, hG.symm k i, hu_skew k i t]
    have hlin_eq : 2 * (∑ k : Fin n, x k * (gapDegG G x k - meanGapG G x) *
          dotV e0 (fun t => ∑ i, x i * V k i t)) =
        ∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j) := by
      have hconst : ∑ k : Fin n, ∑ i : Fin n, x k * x i * dotV e0 (V k i) = 0 := by
        have hneg : ∑ k : Fin n, ∑ i : Fin n, x k * x i * dotV e0 (V k i) =
            -(∑ k : Fin n, ∑ i : Fin n, x k * x i * dotV e0 (V k i)) := by
          calc ∑ k : Fin n, ∑ i : Fin n, x k * x i * dotV e0 (V k i)
              = ∑ i : Fin n, ∑ k : Fin n, x k * x i * dotV e0 (V k i) := Finset.sum_comm
            _ = ∑ i : Fin n, ∑ k : Fin n, -(x i * x k * dotV e0 (V i k)) :=
                  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
                    have hd : dotV e0 (V k i) = -dotV e0 (V i k) := by
                      dsimp only [dotV]; rw [← Finset.sum_neg_distrib]
                      exact Finset.sum_congr rfl fun t _ => by rw [hV_skew i k t]; ring
                    rw [hd]; ring
            _ = -(∑ k : Fin n, ∑ i : Fin n, x k * x i * dotV e0 (V k i)) := by
                  simp_rw [Finset.sum_neg_distrib]
        linarith
      have hL : ∑ k : Fin n, x k * (gapDegG G x k - meanGapG G x) *
            dotV e0 (fun t => ∑ i, x i * V k i t) =
          (∑ k, ∑ i, x k * x i * gapDegG G x k * dotV e0 (V k i)) -
          meanGapG G x * (∑ k, ∑ i, x k * x i * dotV e0 (V k i)) := by
        rw [Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdot : dotV e0 (fun t => ∑ i, x i * V k i t) = ∑ i, x i * dotV e0 (V k i) := by
          dsimp only [dotV]
          calc ∑ t, e0 t * ∑ i, x i * V k i t
              = ∑ t, ∑ i, x i * (e0 t * V k i t) :=
                  Finset.sum_congr rfl fun t _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = ∑ i, ∑ t, x i * (e0 t * V k i t) := Finset.sum_comm
            _ = ∑ i, x i * ∑ t, e0 t * V k i t := Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum]
        rw [hdot, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hflip : ∑ i : Fin n, ∑ j : Fin n, x i * x j * gapDegG G x j * dotV e0 (V i j) =
          -(∑ i : Fin n, ∑ j : Fin n, x i * x j * gapDegG G x i * dotV e0 (V i j)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by
          have hd : dotV e0 (V j i) = -dotV e0 (V i j) := by
            dsimp only [dotV]; rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun t _ => by rw [hV_skew i j t]; ring
          rw [hd]; ring
      rw [hL, hconst, mul_zero, sub_zero]
      have hR : ∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j) =
          (∑ i, ∑ j, x i * x j * gapDegG G x i * dotV e0 (V i j)) -
          (∑ i, ∑ j, x i * x j * gapDegG G x j * dotV e0 (V i j)) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hR, hflip]; ring
    have hpt : ∀ k : Fin n,
        x k * dotV (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t)
          (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t) =
        x k * dotV (fun t => ∑ i, x i * V k i t) (fun t => ∑ i, x i * V k i t) -
        2 * (x k * (gapDegG G x k - meanGapG G x) * dotV e0 (fun t => ∑ i, x i * V k i t)) +
        x k * (gapDegG G x k - meanGapG G x) ^ 2 := fun k => by
      have hexp : dotV (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t)
            (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t) =
          dotV (fun t => ∑ i, x i * V k i t) (fun t => ∑ i, x i * V k i t) -
          2 * (gapDegG G x k - meanGapG G x) * dotV e0 (fun t => ∑ i, x i * V k i t) +
          (gapDegG G x k - meanGapG G x) ^ 2 * dotV e0 e0 := by
        dsimp only [dotV]
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp, he0]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlin_eq]; rfl
  -- Exact `0/1` counting identity: `triW + 3 * diagW + ∑ x_i³ = 1 - 3g + 3(g² + σ²) - Z`
  have hcount :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * Woff G i j * Woff G j k * Woff G k i) +
      3 * (∑ k : Fin n, ∑ i : Fin n, x k * x i ^ 2 * Woff G k i) +
      (∑ i : Fin n, x i ^ 3) =
      1 - 3 * meanGapG G x + 3 * (meanGapG G x ^ 2 + gapVarG G x) - gapTripleG G x := by
    let D (i j : Fin n) : ℝ := if i = j then 1 else 0
    have hW_sub : ∀ i j : Fin n, Woff G i j = (1 - G i j) - D i j := fun i j => by
      dsimp only [Woff, D]; by_cases h : i = j
      · subst h; simp [hG.diag_zero i]
      · simp [h]
    have htri_pt : ∀ i j k : Fin n,
        Woff G i j * Woff G j k * Woff G k i +
        (D i j * Woff G i k + D j k * Woff G j i + D k i * Woff G k j) +
        D i j * D j k =
        (1 - G i j) * (1 - G j k) * (1 - G k i) := fun i j k => by
      by_cases h1 : i = j <;> by_cases h2 : j = k <;> by_cases h3 : k = i
      · subst h1; subst h2; simp [D, Woff, hG.diag_zero i]
      · exact absurd (h1.trans h2).symm h3
      · subst h1; subst h3; exact absurd rfl h2
      · subst h1; simp [D, Woff, h3, Ne.symm h3, hG.diag_zero i, hG.symm i k]
        rcases h01 i k with h0 | h1'
        · rw [h0]; ring
        · rw [h1']; ring
      · subst h2; subst h3; exact absurd rfl h1
      · subst h2; simp [D, Woff, h1, Ne.symm h1, hG.diag_zero j, hG.symm i j]
        rcases h01 i j with h0 | h1'
        · rw [h0]; ring
        · rw [h1']; ring
      · subst h3; simp [D, Woff, h2, Ne.symm h2, hG.diag_zero k, hG.symm j k]
        rcases h01 j k with h0 | h1'
        · rw [h0]; ring
        · rw [h1']; ring
      · simp [D, Woff, h1, h2, h3]
    have hvar : gapVarG G x + meanGapG G x ^ 2 = ∑ i, x i * gapDegG G x i ^ 2 := by
      unfold gapVarG
      have hpt : ∀ i, x i * (gapDegG G x i - meanGapG G x) ^ 2 =
          x i * gapDegG G x i ^ 2 - 2 * meanGapG G x * (x i * gapDegG G x i) +
            meanGapG G x ^ 2 * x i := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hm : ∑ i, x i * gapDegG G x i = meanGapG G x := rfl
      rw [hm, hG.x_sum]; ring
    have hs0 : ∑ i, ∑ j, ∑ k, x i * x j * x k = 1 := by
      calc ∑ i, ∑ j, ∑ k, x i * x j * x k
          = ∑ i, x i * (∑ j, x j * ∑ k, x k) :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = (∑ i, x i) * ((∑ j, x j) * (∑ k, x k)) := by
              rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = 1 := by rw [hG.x_sum]; norm_num
    have hs1 : ∑ i, ∑ j, ∑ k, x i * x j * x k * G i j = meanGapG G x := by
      calc ∑ i, ∑ j, ∑ k, x i * x j * x k * G i j
          = ∑ i, x i * (∑ j, (G i j * x j) * ∑ k, x k) :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
                  rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i, x i * gapDegG G x i :=
              Finset.sum_congr rfl fun i _ => by
                rw [hG.x_sum]; simp [gapDegG]
        _ = meanGapG G x := rfl
    have hs2 : ∑ i, ∑ j, ∑ k, x i * x j * x k * G j k = meanGapG G x := by
      have : ∑ i, ∑ j, ∑ k, x i * x j * x k * G j k = ∑ j, ∑ k, ∑ i, x j * x k * x i * G j k := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact hs1
    have hs3 : ∑ i, ∑ j, ∑ k, x i * x j * x k * G k i = meanGapG G x := by
      have : ∑ i, ∑ j, ∑ k, x i * x j * x k * G k i = ∑ i, ∑ k, ∑ j, x i * x k * x j * G i k :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun j _ => by rw [hG.symm k i]; ring
      rw [this]; exact hs1
    have hd1 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (G i j * G j k) = ∑ i, x i * gapDegG G x i ^ 2 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      unfold gapDegG
      calc ∑ i, ∑ k, x i * x j * x k * (G i j * G j k)
          = ∑ i, (x j * (G j i * x i)) * ∑ k, G j k * x k :=
              Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [hG.symm i j]; ring
        _ = (x j * ∑ i, G j i * x i) * ∑ k, G j k * x k := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = x j * (∑ k, G j k * x k) ^ 2 := by ring
    have hd2 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (G j k * G k i) = ∑ i, x i * gapDegG G x i ^ 2 := by
      have : ∑ i, ∑ j, ∑ k, x i * x j * x k * (G j k * G k i) =
          ∑ j, ∑ k, ∑ i, x j * x k * x i * (G j k * G k i) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by ring
      rw [this]; exact hd1
    have hd3 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (G k i * G i j) = ∑ i, x i * gapDegG G x i ^ 2 := by
      have : ∑ i, ∑ j, ∑ k, x i * x j * x k * (G k i * G i j) =
          ∑ k, ∑ i, ∑ j, x k * x i * x j * (G k i * G i j) := by
        calc ∑ i, ∑ j, ∑ k, x i * x j * x k * (G k i * G i j)
            = ∑ i, ∑ k, ∑ j, x k * x i * x j * (G k i * G i j) :=
                Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := Finset.sum_comm
      rw [this]; exact hd1
    have h111 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          x i * x j * x k * ((1 - G i j) * (1 - G j k) * (1 - G k i)) =
        1 - 3 * meanGapG G x + 3 * (meanGapG G x ^ 2 + gapVarG G x) - gapTripleG G x := by
      have hexp : ∀ i j k : Fin n,
          x i * x j * x k * ((1 - G i j) * (1 - G j k) * (1 - G k i)) =
          x i * x j * x k - x i * x j * x k * G i j - x i * x j * x k * G j k -
          x i * x j * x k * G k i + x i * x j * x k * (G i j * G j k) +
          x i * x j * x k * (G j k * G k i) + x i * x j * x k * (G k i * G i j) -
          x i * x j * x k * G i j * G j k * G k i := fun _ _ _ => by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hZdef : ∑ i, ∑ j, ∑ k, x i * x j * x k * G i j * G j k * G k i = gapTripleG G x := rfl
      have hneg3 : ∑ i, ∑ j, ∑ k,
          (x i * x j * x k - x i * x j * x k * G i j - x i * x j * x k * G j k - x i * x j * x k * G k i) =
          (∑ i, ∑ j, ∑ k, x i * x j * x k) - (∑ i, ∑ j, ∑ k, x i * x j * x k * G i j) -
          (∑ i, ∑ j, ∑ k, x i * x j * x k * G j k) - (∑ i, ∑ j, ∑ k, x i * x j * x k * G k i) := by
        simp_rw [Finset.sum_sub_distrib]
      rw [hneg3, hs0, hs1, hs2, hs3, hd1, hd2, hd3, hZdef, ← hvar]; ring
    have hDW1 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (D i j * Woff G i k) =
        ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i := by
      have h1 : ∀ i : Fin n, ∑ j, ∑ k, x i * x j * x k * (D i j * Woff G i k) =
          ∑ k, x k * x i ^ 2 * Woff G k i := fun i => by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
        have hWs : Woff G i k = Woff G k i := by
          dsimp only [Woff]; by_cases h : i = k
          · simp [h]
          · simp [h, Ne.symm h, hG.symm k i]
        trans (∑ j, if i = j then x i * x j * x k * Woff G i k else 0)
        · exact Finset.sum_congr rfl fun j _ => by dsimp only [D]; split_ifs <;> ring
        · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hWs]; ring
      simp_rw [h1]; exact Finset.sum_comm
    have hDW2 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (D j k * Woff G j i) =
        ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i := by
      have hsw : ∑ i, ∑ j, ∑ k, x i * x j * x k * (D j k * Woff G j i) =
          ∑ j, ∑ k, ∑ i, x j * x k * x i * (D j k * Woff G j i) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by ring
      rw [hsw]; exact hDW1
    have hDW3 : ∑ i, ∑ j, ∑ k, x i * x j * x k * (D k i * Woff G k j) =
        ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i := by
      have hsw : ∑ i, ∑ j, ∑ k, x i * x j * x k * (D k i * Woff G k j) =
          ∑ k, ∑ i, ∑ j, x k * x i * x j * (D k i * Woff G k j) := by
        calc ∑ i, ∑ j, ∑ k, x i * x j * x k * (D k i * Woff G k j)
            = ∑ i, ∑ k, ∑ j, x k * x i * x j * (D k i * Woff G k j) :=
                Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := Finset.sum_comm
      rw [hsw]; exact hDW1
    have hDD : ∑ i, ∑ j, ∑ k, x i * x j * x k * (D i j * D j k) = ∑ i : Fin n, x i ^ 3 :=
      Finset.sum_congr rfl fun i _ => by
        trans (∑ j, if i = j then x i * x j * x j else 0)
        · refine Finset.sum_congr rfl fun j _ => ?_
          trans (∑ k, if j = k then x i * x j * x k * D i j else 0)
          · exact Finset.sum_congr rfl fun k _ => by dsimp only [D]; split_ifs <;> ring
          · simp [D]
        · simp; ring
    have htot : ∑ i, ∑ j, ∑ k, x i * x j * x k *
          (Woff G i j * Woff G j k * Woff G k i +
           (D i j * Woff G i k + D j k * Woff G j i + D k i * Woff G k j) + D i j * D j k) =
        ∑ i, ∑ j, ∑ k, x i * x j * x k * ((1 - G i j) * (1 - G j k) * (1 - G k i)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by rw [htri_pt i j k]
    simp_rw [mul_add, Finset.sum_add_distrib] at htot
    have htri_assoc : ∑ i, ∑ j, ∑ k, x i * x j * x k * (Woff G i j * Woff G j k * Woff G k i) =
        ∑ i, ∑ j, ∑ k, x i * x j * x k * Woff G i j * Woff G j k * Woff G k i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
    rw [htri_assoc, h111, hDW1, hDW2, hDW3, hDD] at htot
    linarith [htot]
  -- Nonnegative decomposition when `g ≥ 1/3`
  have hdiv_nn : 0 ≤ ∑ k : Fin n, x k * dotV (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t)
      (fun t => (∑ i, x i * V k i t) - (gapDegG G x k - meanGapG G x) * e0 t) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hG.x_nonneg k) (Finset.sum_nonneg fun t _ => mul_self_nonneg _)
  have hcurl_ge : ∑ i, ∑ j, ∑ k, x i * x j * x k * Woff G i j * Woff G j k * Woff G k i ≤
      ∑ i, ∑ j, ∑ k, x i * x j * x k * Woff G i j * Woff G j k * Woff G k i *
        dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
      have hw : 0 ≤ x i * x j * x k * Woff G i j * Woff G j k * Woff G k i :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG.x_nonneg i) (hG.x_nonneg j))
          (hG.x_nonneg k)) (hW_nn i j)) (hW_nn j k)) (hW_nn k i)
      by_cases h0 : Woff G i j * Woff G j k * Woff G k i = 0
      · have hz : x i * x j * x k * Woff G i j * Woff G j k * Woff G k i = 0 := by
          linear_combination x i * x j * x k * h0
        simp [hz]
      · have hpos : 0 < Woff G i j * Woff G j k * Woff G k i :=
          lt_of_le_of_ne (mul_nonneg (mul_nonneg (hW_nn i j) (hW_nn j k)) (hW_nn k i)) (Ne.symm h0)
        nlinarith [hw, hu_curl i j k hpos]
  have hdiag_le : ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i ^ 2 * dotV (u k i) (u k i) ≤
      ∑ k, ∑ i, x k * x i ^ 2 * Woff G k i :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => by
      rw [hW_sq k i]
      have hw : 0 ≤ x k * x i ^ 2 * Woff G k i :=
        mul_nonneg (mul_nonneg (hG.x_nonneg k) (sq_nonneg _)) (hW_nn k i)
      nlinarith [hw, hu_norm k i]
  have htri_le : ∑ i, ∑ j, ∑ k, x i * x j * x k * Woff G i j * Woff G j k * Woff G k i * dotV (u i j) (u i j) ≤
      ∑ i, ∑ j, ∑ k, x i * x j * x k * Woff G i j * Woff G j k * Woff G k i :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
      have hw : 0 ≤ x i * x j * x k * Woff G i j * Woff G j k * Woff G k i :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG.x_nonneg i) (hG.x_nonneg j))
          (hG.x_nonneg k)) (hW_nn i j)) (hW_nn j k)) (hW_nn k i)
      nlinarith [hw, hu_norm i j]
  have hx3_nn : 0 ≤ ∑ i : Fin n, x i ^ 3 :=
    Finset.sum_nonneg fun i _ => pow_nonneg (hG.x_nonneg i) 3
  unfold phiUSCVecPlus phiUSCVec
  rw [max_eq_right (by linarith : 0 ≤ 3 * meanGapG G x - 1)]
  linarith [hboch, hdiv_sq, hdiv_nn, hcurl_ge, hdiag_le, htri_le, hcount, hx3_nn]

/-- **Theorem 62(3) — Unconditional Closure for ALL `Z ≤ 3 σ²` (incl. ALL `Z = 0`):**
    If every gap pair `(i, j)` and root `k` satisfy the gap-wedge cut
    `⟨(1 - G_{ki}) e0 + V_{ki}, (1 - G_{kj}) e0 + V_{kj}⟩ ≥ 0` and `gapTripleG G x ≤ 3 * gapVarG G x`,
    then `0 ≤ phiUSCVecPlus G x e0 V` unconditionally (kills Barrier 19 in 1 line!). -/
theorem phiUSCVec_nonneg_of_gapTriple_le_three_gapVar {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (e0 : Fin r → ℝ) (he0 : dotV e0 e0 = 1)
    (V : Fin n → Fin n → (Fin r → ℝ))
    (hV_skew : ∀ i j : Fin n, ∀ t : Fin r, V j i t = -V i j t)
    (hwedge : ∀ k i j : Fin n, 0 < G i j →
      0 ≤ dotV (fun t => (1 - G k i) * e0 t + V k i t) (fun t => (1 - G k j) * e0 t + V k j t))
    (hZ : gapTripleG G x ≤ 3 * gapVarG G x) :
    0 ≤ phiUSCVecPlus G x e0 V := by
  have hSout_nn : 0 ≤ ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * G i j *
        dotV (fun t => (1 - G k i) * e0 t + V k i t) (fun t => (1 - G k j) * e0 t + V k j t) :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
      by_cases h0 : G i j = 0
      · simp [h0]
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG.x_nonneg k) (hG.x_nonneg i))
          (hG.x_nonneg j)) (hG.nonneg i j))
          (hwedge k i j (lt_of_le_of_ne (hG.nonneg i j) (Ne.symm h0)))
  have hWWG := trWWG_eq hG
  have hcross : 2 * ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * G i j * (1 - G k i) * dotV e0 (V k j) =
      -(∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j)) := by
    have hGG0 : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * G i j * G k i * dotV e0 (V k j) = 0 := by
      have hneg : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * G i j * G k i * dotV e0 (V k j) =
          -(∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
            x k * x i * x j * G i j * G k i * dotV e0 (V k j)) := by
        calc ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * G k i * dotV e0 (V k j)
            = ∑ i, ∑ k, ∑ j, x k * x i * x j * G i j * G k i * dotV e0 (V k j) := Finset.sum_comm
          _ = ∑ i, ∑ j, ∑ k, x k * x i * x j * G i j * G k i * dotV e0 (V k j) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ j, ∑ i, ∑ k, x k * x i * x j * G i j * G k i * dotV e0 (V k j) := Finset.sum_comm
          _ = -(∑ j, ∑ i, ∑ k, x j * x i * x k * G i k * G j i * dotV e0 (V j k)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => by
                  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by
                    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by
                      have hd : dotV e0 (V j k) = -dotV e0 (V k j) := by
                        dsimp only [dotV]; rw [← Finset.sum_neg_distrib]
                        exact Finset.sum_congr rfl fun t _ => by rw [hV_skew k j t]; ring
                      rw [hd, hG.symm i k, hG.symm i j]; ring
      linarith
    have hsplit : ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * dotV e0 (V k j) =
        (∑ k, ∑ j, x k * x j * gapDegG G x j * dotV e0 (V k j)) -
        (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * G k i * dotV e0 (V k j)) := by
      have hsub : ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * dotV e0 (V k j) =
          (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV e0 (V k j)) -
          (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * G k i * dotV e0 (V k j)) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => by
        unfold gapDegG; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [hG.symm i j]; ring
    have hflip : ∑ k, ∑ j, x k * x j * gapDegG G x k * dotV e0 (V k j) =
        -(∑ k, ∑ j, x k * x j * gapDegG G x j * dotV e0 (V k j)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by
          have hd : dotV e0 (V j k) = -dotV e0 (V k j) := by
            dsimp only [dotV]; rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun t _ => by rw [hV_skew k j t]; ring
          rw [hd]; ring
    have hsub : ∑ i, ∑ j, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j) =
        (∑ k, ∑ j, x k * x j * gapDegG G x k * dotV e0 (V k j)) -
        (∑ k, ∑ j, x k * x j * gapDegG G x j * dotV e0 (V k j)) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsplit, hGG0, sub_zero, hsub, hflip]; ring
  have hexp : ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j *
        dotV (fun t => (1 - G k i) * e0 t + V k i t) (fun t => (1 - G k j) * e0 t + V k j t) =
      (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * (1 - G k j)) +
      (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV (V k i) (V k j)) +
      2 * (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * dotV e0 (V k j)) := by
    have hsym_cross : ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k j) * dotV e0 (V k i) =
        ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * dotV e0 (V k j) :=
      Finset.sum_congr rfl fun k _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by rw [hG.symm i j]; ring
    have hpt : ∀ k i j : Fin n,
        dotV (fun t => (1 - G k i) * e0 t + V k i t) (fun t => (1 - G k j) * e0 t + V k j t) =
        (1 - G k i) * (1 - G k j) + dotV (V k i) (V k j) +
        (1 - G k i) * dotV e0 (V k j) + (1 - G k j) * dotV e0 (V k i) := fun k i j => by
      dsimp only [dotV]
      calc ∑ t, ((1 - G k i) * e0 t + V k i t) * ((1 - G k j) * e0 t + V k j t)
          = (1 - G k i) * (1 - G k j) * (∑ t, e0 t * e0 t) + (∑ t, V k i t * V k j t) +
            (1 - G k i) * (∑ t, e0 t * V k j t) + (1 - G k j) * (∑ t, e0 t * V k i t) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              simp_rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by rw [show (∑ t : Fin r, e0 t * e0 t) = 1 from he0, mul_one]
    have hflat : ∀ k i j : Fin n,
        x k * x i * x j * G i j * ((1 - G k i) * (1 - G k j) + dotV (V k i) (V k j) +
          (1 - G k i) * dotV e0 (V k j) + (1 - G k j) * dotV e0 (V k i)) =
        x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) +
        x k * x i * x j * G i j * dotV (V k i) (V k j) +
        x k * x i * x j * G i j * (1 - G k i) * dotV e0 (V k j) +
        x k * x i * x j * G i j * (1 - G k j) * dotV e0 (V k i) := fun _ _ _ => by ring
    simp_rw [hpt, hflat, Finset.sum_add_distrib]
    rw [hsym_cross]; ring
  have hbonus : 0 ≤ (1 / 4 : ℝ) * (max 0 (3 * meanGapG G x - 1)) ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  unfold phiUSCVecPlus phiUSCVec
  linarith [hSout_nn, hexp, hWWG, hcross, hZ, hbonus]

/-- **Core Spectral Bessel + Cauchy–Schwarz Lower Bound (powering both Thm 63 & Thm 64A):**
    For any symmetric matrix `M` whose weighted matrix `M_X = diag(√x) * M * diag(√x)` is PSD,
    any unit vector `e0`, and any skew vector 1-cochain `V`, setting `g = meanGapG M x` and
    `s = ∑ i, x i * (gapDegG M x i)²` (`0 < g`):
    `-g + g³ / s ≤ ∑ k i j, x k * x i * x j * M i j * ⟨V k i, V k j⟩ - ∑ i j, x i * x j * (d_M i - d_M j) * ⟨e0, V i j⟩`. -/
private lemma psd_gap_quad_lin_bound {n r : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (hpsd : (Matrix.diagonal (fun i => Real.sqrt (x i)) * M *
      Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef)
    (hg_pos : 0 < meanGapG M x)
    (e0 : Fin r → ℝ) (he0 : dotV e0 e0 = 1)
    (V : Fin n → Fin n → (Fin r → ℝ))
    (hV_skew : ∀ i j : Fin n, ∀ t : Fin r, V j i t = -V i j t) :
    let g := meanGapG M x
    let s := ∑ i : Fin n, x i * gapDegG M x i ^ 2;
    -g + g ^ 3 / s ≤
      (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * M i j * dotV (V k i) (V k j)) -
      (∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG M x i - gapDegG M x j) * dotV e0 (V i j)) := by
  intro g s
  set sx : Fin n → ℝ := fun i => Real.sqrt (x i)
  set MX : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal sx * M * Matrix.diagonal sx
  have hHerm : MX.IsHermitian := hpsd.isHermitian
  have hlam_nn : ∀ α : Fin n, 0 ≤ hHerm.eigenvalues α := hpsd.eigenvalues_nonneg
  let ψ : Fin n → Fin n → ℝ := fun α i => hHerm.eigenvectorBasis α i
  let lam : Fin n → ℝ := hHerm.eigenvalues
  have hspec : ∀ i j : Fin n, MX i j = ∑ α : Fin n, lam α * ψ α i * ψ α j := fun i j => by
    have hsp := hHerm.spectral_theorem
    have hent := congrArg (fun N : Matrix (Fin n) (Fin n) ℝ => N i j) hsp
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, RCLike.ofReal_real_eq_id,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hent
    convert hent using 1
    exact Finset.sum_congr rfl fun α _ => by
      dsimp only [lam, ψ, Function.comp_apply, id_eq]
      rw [Matrix.star_apply, star_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply]
      ring
  have hMX_ent : ∀ i j : Fin n, MX i j = sx i * M i j * sx j := fun i j => by
    simp [MX, Matrix.mul_apply, Matrix.diagonal_apply]
  have hparseval : ∀ v : Fin n → ℝ, ∑ k : Fin n, v k ^ 2 = ∑ α : Fin n, (∑ k : Fin n, ψ α k * v k) ^ 2 := by
    intro v
    let ve : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
    have hnorm := hHerm.eigenvectorBasis.sum_sq_inner_right ve
    calc ∑ k : Fin n, v k ^ 2
        = ‖ve‖ ^ 2 := by simp [ve, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ = ∑ α : Fin n, (inner ℝ (hHerm.eigenvectorBasis α) ve) ^ 2 := by
            simpa [real_inner_comm, Real.norm_eq_abs, sq_abs] using hnorm.symm
      _ = ∑ α : Fin n, (∑ k : Fin n, ψ α k * v k) ^ 2 :=
            Finset.sum_congr rfl fun α _ => by
              congr 1; simp [ve, ψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have horth_vec : ∀ u v : Fin n → ℝ,
      ∑ k : Fin n, u k * v k = ∑ α : Fin n, (∑ k : Fin n, ψ α k * u k) * (∑ k : Fin n, ψ α k * v k) := by
    intro u v
    have hp := hparseval (fun k => u k + v k)
    have hu := hparseval u
    have hv := hparseval v
    have hL : ∑ k, (u k + v k) ^ 2 = (∑ k, u k ^ 2) + (∑ k, v k ^ 2) + 2 * (∑ k, u k * v k) := by
      rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ α, (∑ k, ψ α k * (u k + v k)) ^ 2 =
        (∑ α, (∑ k, ψ α k * u k) ^ 2) + (∑ α, (∑ k, ψ α k * v k) ^ 2) +
        2 * (∑ α, (∑ k, ψ α k * u k) * (∑ k, ψ α k * v k)) := by
      rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => by
        have hadd : ∑ k, ψ α k * (u k + v k) = (∑ k, ψ α k * u k) + (∑ k, ψ α k * v k) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hadd]; ring
    linarith [hp, hu, hv, hL, hR]
  let c : Fin n → ℝ := fun α => ∑ i : Fin n, ψ α i * sx i
  let w : Fin n → ℝ := fun α => lam α * c α ^ 2
  have hsx_sq : ∀ i : Fin n, sx i * sx i = x i := fun i => Real.mul_self_sqrt (hx_nn i)
  have hc_sum : ∑ α : Fin n, c α ^ 2 = 1 := by
    rw [← hparseval sx]
    simpa [sq, hsx_sq] using hx_sum
  have hw_nn : ∀ α : Fin n, 0 ≤ w α := fun α => mul_nonneg (hlam_nn α) (sq_nonneg _)
  have hw_sum : ∑ α : Fin n, w α = g := by
    have h1 : g = ∑ i : Fin n, ∑ j : Fin n, sx i * MX i j * sx j := by
      dsimp only [g, meanGapG, gapDegG]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        rw [hMX_ent i j]
        calc x i * (M i j * x j) = (sx i * sx i) * M i j * (sx j * sx j) := by rw [hsx_sq, hsx_sq]; ring
          _ = sx i * (sx i * M i j * sx j) * sx j := by ring
    rw [h1]; simp_rw [hspec]
    have hswap : ∑ i, ∑ j, sx i * (∑ α, lam α * ψ α i * ψ α j) * sx j =
        ∑ α, ∑ i, ∑ j, lam α * (ψ α i * sx i) * (ψ α j * sx j) := by
      calc ∑ i, ∑ j, sx i * (∑ α, lam α * ψ α i * ψ α j) * sx j
          = ∑ i, ∑ j, ∑ α, lam α * (ψ α i * sx i) * (ψ α j * sx j) :=
              Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i, ∑ α, ∑ j, lam α * (ψ α i * sx i) * (ψ α j * sx j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hswap]
    exact Finset.sum_congr rfl fun α _ => by
      dsimp only [w, c]
      calc lam α * (∑ i, ψ α i * sx i) ^ 2
          = lam α * ((∑ i, ψ α i * sx i) * (∑ j, ψ α j * sx j)) := by ring
        _ = ∑ i, ∑ j, lam α * (ψ α i * sx i) * (ψ α j * sx j) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
  have hsd_eq : ∀ k : Fin n, sx k * gapDegG M x k = ∑ α : Fin n, lam α * c α * ψ α k := fun k => by
    have h1 : sx k * gapDegG M x k = ∑ j : Fin n, MX k j * sx j := by
      unfold gapDegG; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hMX_ent k j, ← hsx_sq j]; ring
    rw [h1]; simp_rw [hspec, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    dsimp only [c]; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hlamw_sum : ∑ α : Fin n, lam α * w α = s := by
    have h1 : s = ∑ k : Fin n, (sx k * gapDegG M x k) ^ 2 := by
      dsimp only [s]; exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hx_nn k)]
    rw [h1, hparseval (fun k => sx k * gapDegG M x k)]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hcoeff : ∑ k : Fin n, ψ α k * (sx k * gapDegG M x k) = lam α * c α := by
      simp_rw [hsd_eq, Finset.mul_sum]; rw [Finset.sum_comm]
      have horth : ∀ β : Fin n, ∑ k : Fin n, ψ α k * ψ β k = if α = β then 1 else 0 := fun β => by
        have := orthonormal_iff_ite.mp hHerm.eigenvectorBasis.orthonormal α β
        simpa [ψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using this
      calc ∑ β, ∑ k, ψ α k * (lam β * c β * ψ β k)
          = ∑ β, (lam β * c β) * ∑ k, ψ α k * ψ β k :=
              Finset.sum_congr rfl fun β _ => by
                conv_rhs => rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ β, (lam β * c β) * (if α = β then 1 else 0) :=
              Finset.sum_congr rfl fun β _ => by rw [horth β]
        _ = lam α * c α := by simp
    rw [hcoeff]; dsimp only [w]; ring
  have hs_pos : 0 < s := by
    have hcs : g ^ 2 ≤ s := by
      have hge := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun α => c α) (fun α => lam α * c α)
      have h1 : ∑ α, c α * (lam α * c α) = g := by
        rw [← hw_sum]; exact Finset.sum_congr rfl fun α _ => by dsimp only [w]; ring
      have h2 : ∑ α, c α ^ 2 = 1 := hc_sum
      have h3 : ∑ α, (lam α * c α) ^ 2 = s := by
        rw [← hlamw_sum]; exact Finset.sum_congr rfl fun α _ => by dsimp only [w]; ring
      rw [h1, h2, h3, one_mul] at hge; exact hge
    nlinarith [sq_pos_of_pos hg_pos, hcs]
  -- Transform `V` into the eigenbasis: `A α β t = ∑ k i, sx_k sx_i ψ_α(k) ψ_β(i) V_{ki}(t)`
  let A : Fin n → Fin n → Fin r → ℝ := fun α β t =>
    ∑ k : Fin n, ∑ i : Fin n, sx k * sx i * ψ α k * ψ β i * V k i t
  have hA_skew : ∀ α β : Fin n, ∀ t : Fin r, A β α t = -A α β t := fun α β t => by
    dsimp only [A]; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hV_skew k i t]; ring
  have hquad_eq : ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        x k * x i * x j * M i j * dotV (V k i) (V k j) =
      ∑ α : Fin n, ∑ β : Fin n, ((lam α + lam β) / 2) * dotV (A α β) (A α β) := by
    have hstep1 : ∑ k, ∑ i, ∑ j, x k * x i * x j * M i j * dotV (V k i) (V k j) =
        ∑ β : Fin n, lam β * ∑ t : Fin r, ∑ k : Fin n,
          (sx k * ∑ i : Fin n, sx i * ψ β i * V k i t) ^ 2 := by
      have hpt : ∀ k i j : Fin n,
          x k * x i * x j * M i j * dotV (V k i) (V k j) =
          ∑ β : Fin n, ∑ t : Fin r,
            lam β * (sx k * (sx i * ψ β i * V k i t)) * (sx k * (sx j * ψ β j * V k j t)) :=
        fun k i j => by
          have hMij : x i * x j * M i j = sx i * MX i j * sx j := by
            rw [hMX_ent i j, ← hsx_sq i, ← hsx_sq j]; ring
          calc x k * x i * x j * M i j * dotV (V k i) (V k j)
              = x k * (sx i * MX i j * sx j) * ∑ t, V k i t * V k j t := by
                  rw [← hMij]; dsimp only [dotV]; ring
            _ = ∑ t, ∑ β, lam β * (sx k * (sx i * ψ β i * V k i t)) *
                  (sx k * (sx j * ψ β j * V k j t)) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
                  rw [hspec i j, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
                  refine Finset.sum_congr rfl fun β _ => ?_
                  rw [← hsx_sq k]; ring
            _ = _ := Finset.sum_comm
      simp_rw [hpt]
      calc ∑ k, ∑ i, ∑ j, ∑ β, ∑ t,
              lam β * (sx k * (sx i * ψ β i * V k i t)) * (sx k * (sx j * ψ β j * V k j t))
          = ∑ β, ∑ t, ∑ k, ∑ i, ∑ j,
              lam β * (sx k * (sx i * ψ β i * V k i t)) * (sx k * (sx j * ψ β j * V k j t)) := by
              trans ∑ k, ∑ β, ∑ t, ∑ i, ∑ j,
                  lam β * (sx k * (sx i * ψ β i * V k i t)) * (sx k * (sx j * ψ β j * V k j t))
              · refine Finset.sum_congr rfl fun k _ => ?_
                trans ∑ i, ∑ β, ∑ t, ∑ j,
                    lam β * (sx k * (sx i * ψ β i * V k i t)) * (sx k * (sx j * ψ β j * V k j t))
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun β _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by
                  have hsq_exp : (sx k * ∑ i, sx i * ψ β i * V k i t) ^ 2 =
                      ∑ i, ∑ j, (sx k * (sx i * ψ β i * V k i t)) * (sx k * (sx j * ψ β j * V k j t)) := by
                    rw [Finset.mul_sum, sq, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
                  rw [hsq_exp, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hstep2 : ∀ β : Fin n, ∑ t : Fin r, ∑ k : Fin n,
          (sx k * ∑ i : Fin n, sx i * ψ β i * V k i t) ^ 2 =
        ∑ α : Fin n, dotV (A α β) (A α β) := fun β => by
      have hpars_t : ∀ t : Fin r, ∑ k, (sx k * ∑ i, sx i * ψ β i * V k i t) ^ 2 =
          ∑ α, A α β t ^ 2 := fun t => by
        rw [hparseval (fun k => sx k * ∑ i, sx i * ψ β i * V k i t)]
        exact Finset.sum_congr rfl fun α _ => by
          congr 1; dsimp only [A]
          exact Finset.sum_congr rfl fun k _ => by
            rw [← mul_assoc, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hpars_t]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => by dsimp only [dotV]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hstep1]; simp_rw [hstep2]
    have hsw : ∑ β, lam β * ∑ α, dotV (A α β) (A α β) =
        ∑ α, ∑ β, lam α * dotV (A α β) (A α β) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        have hsq_sym : dotV (A β α) (A β α) = dotV (A α β) (A α β) := by
          dsimp only [dotV]; exact Finset.sum_congr rfl fun t _ => by rw [hA_skew α β t]; ring
        rw [hsq_sym]
    have hL : ∑ β, lam β * ∑ α, dotV (A α β) (A α β) = ∑ α, ∑ β, lam β * dotV (A α β) (A α β) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have havg : 2 * ∑ α, ∑ β, ((lam α + lam β) / 2) * dotV (A α β) (A α β) =
        (∑ α, ∑ β, lam α * dotV (A α β) (A α β)) + (∑ α, ∑ β, lam β * dotV (A α β) (A α β)) := by
      rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hsw, hL, havg]
  have hlin_eq : -(∑ i : Fin n, ∑ j : Fin n, x i * x j * (gapDegG M x i - gapDegG M x j) * dotV e0 (V i j)) =
      -(∑ α : Fin n, ∑ β : Fin n, (lam α - lam β) * c α * c β * dotV e0 (A α β)) := by
    have h1 : ∑ i, ∑ j, x i * x j * (gapDegG M x i - gapDegG M x j) * dotV e0 (V i j) =
        2 * ∑ k, ∑ i, x k * x i * gapDegG M x k * dotV e0 (V k i) := by
      have hflip : ∑ k, ∑ i, x k * x i * gapDegG M x i * dotV e0 (V k i) =
          -(∑ k, ∑ i, x k * x i * gapDegG M x k * dotV e0 (V k i)) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by
            have hd : dotV e0 (V i k) = -dotV e0 (V k i) := by
              dsimp only [dotV]; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun t _ => by rw [hV_skew k i t]; ring
            rw [hd]; ring
      have hsub : ∑ i, ∑ j, x i * x j * (gapDegG M x i - gapDegG M x j) * dotV e0 (V i j) =
          (∑ k, ∑ i, x k * x i * gapDegG M x k * dotV e0 (V k i)) -
          (∑ k, ∑ i, x k * x i * gapDegG M x i * dotV e0 (V k i)) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hsub, hflip]; ring
    have h2 : ∑ k, ∑ i, x k * x i * gapDegG M x k * dotV e0 (V k i) =
        ∑ α, ∑ β, lam α * c α * c β * dotV e0 (A α β) := by
      have hdot_A : ∀ α β : Fin n, dotV e0 (A α β) =
          ∑ k, ∑ i, sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i) := fun α β => by
        dsimp only [dotV, A]
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hdot_A]
      have hR : ∑ α, ∑ β, lam α * c α * c β * ∑ k, ∑ i, sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i) =
          ∑ k, ∑ i, (∑ α, lam α * c α * ψ α k) * (∑ β, c β * ψ β i) * sx k * sx i * dotV e0 (V k i) := by
        simp_rw [Finset.mul_sum]
        calc ∑ α, ∑ β, ∑ k, ∑ i, lam α * c α * c β * (sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i))
            = ∑ k, ∑ i, ∑ α, ∑ β, lam α * c α * c β * (sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i)) := by
                trans ∑ α, ∑ k, ∑ i, ∑ β, lam α * c α * c β * (sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i))
                · refine Finset.sum_congr rfl fun α _ => by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
                have hfac : ∀ α : Fin n,
                    ∑ β, lam α * c α * c β * (sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i)) =
                    (lam α * c α * ψ α k) *
                      ((∑ β, c β * ψ β i) * (sx k * sx i * dotV e0 (V k i))) := fun α => by
                  have hinner : (∑ β, c β * ψ β i) * (sx k * sx i * dotV e0 (V k i)) =
                      ∑ β, c β * ψ β i * (sx k * sx i * dotV e0 (V k i)) :=
                    Finset.sum_mul Finset.univ (fun β => c β * ψ β i) _
                  rw [hinner]
                  rw [Finset.mul_sum Finset.univ
                    (fun β => c β * ψ β i * (sx k * sx i * dotV e0 (V k i)))
                    (lam α * c α * ψ α k)]
                  exact Finset.sum_congr rfl fun _ _ => by ring
                calc ∑ α, ∑ β, lam α * c α * c β * (sx k * sx i * ψ α k * ψ β i * dotV e0 (V k i))
                    = ∑ α, (lam α * c α * ψ α k) *
                        ((∑ β, c β * ψ β i) * (sx k * sx i * dotV e0 (V k i))) :=
                        Finset.sum_congr rfl fun α _ => hfac α
                  _ = (∑ α, lam α * c α * ψ α k) *
                        ((∑ β, c β * ψ β i) * (sx k * sx i * dotV e0 (V k i))) :=
                        (Finset.sum_mul Finset.univ (fun α => lam α * c α * ψ α k) _).symm
                  _ = ((∑ α, lam α * c α * ψ α k) * (∑ β, c β * ψ β i)) * sx k * sx i * dotV e0 (V k i) := by
                        ring
                  _ = (∑ β, (∑ α, lam α * c α * ψ α k) * (c β * ψ β i)) * sx k * sx i * dotV e0 (V k i) := by
                        rw [Finset.mul_sum Finset.univ (fun β => c β * ψ β i) (∑ α, lam α * c α * ψ α k)]
      rw [hR]; refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      have hsi : ∑ β, c β * ψ β i = sx i := by
        have h := horth_vec (fun j => if j = i then 1 else 0) sx
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
        rw [h]; refine Finset.sum_congr rfl fun β _ => by
          dsimp only [c]; simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [← hsd_eq k, hsi, ← hsx_sq k, ← hsx_sq i]; ring
    have hskew_term : ∑ α, ∑ β, lam β * c α * c β * dotV e0 (A α β) =
        -(∑ α, ∑ β, lam α * c α * c β * dotV e0 (A α β)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun α _ => by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun β _ => by
          have hd : dotV e0 (A β α) = -dotV e0 (A α β) := by
            dsimp only [dotV]; rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun t _ => by rw [hA_skew α β t]; ring
          rw [hd]; ring
    rw [h1, h2]
    have hsub : ∑ α, ∑ β, (lam α - lam β) * c α * c β * dotV e0 (A α β) =
        (∑ α, ∑ β, lam α * c α * c β * dotV e0 (A α β)) -
        (∑ α, ∑ β, lam β * c α * c β * dotV e0 (A α β)) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, hskew_term]; ring
  -- Pointwise completing the square on every `(α, β)`
  have hcomp_pt : ∀ α β : Fin n,
      (if lam α + lam β = 0 then (0 : ℝ) else
        -((lam α - lam β) ^ 2 * c α ^ 2 * c β ^ 2) / (2 * (lam α + lam β))) ≤
      ((lam α + lam β) / 2) * dotV (A α β) (A α β) - (lam α - lam β) * c α * c β * dotV e0 (A α β) := by
    intro α β
    by_cases h0 : lam α + lam β = 0
    · have ha : lam α = 0 := by linarith [hlam_nn α, hlam_nn β]
      have hb : lam β = 0 := by linarith [hlam_nn α, hlam_nn β]
      simp [ha, hb]
    · have hpos : 0 < lam α + lam β := lt_of_le_of_ne (add_nonneg (hlam_nn α) (hlam_nn β)) (Ne.symm h0)
      set μ : ℝ := (lam α - lam β) * c α * c β / (lam α + lam β)
      have hsq : 0 ≤ ∑ t : Fin r, (A α β t - μ * e0 t) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ t : Fin r, (A α β t - μ * e0 t) ^ 2 =
          dotV (A α β) (A α β) - 2 * μ * dotV e0 (A α β) + μ ^ 2 := by
        dsimp only [dotV]
        have : ∑ t, (A α β t - μ * e0 t) ^ 2 =
            (∑ t, A α β t * A α β t) - 2 * μ * (∑ t, e0 t * A α β t) + μ ^ 2 * (∑ t, e0 t * e0 t) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this, show (∑ t : Fin r, e0 t * e0 t) = 1 from he0, mul_one]
      have hmul := mul_nonneg (by linarith : 0 ≤ (lam α + lam β) / 2) (by linarith [hsq, hexp] :
        0 ≤ dotV (A α β) (A α β) - 2 * μ * dotV e0 (A α β) + μ ^ 2)
      have hsimp1 : ((lam α + lam β) / 2) * (2 * μ) = (lam α - lam β) * c α * c β := by
        dsimp only [μ]; field_simp [ne_of_gt hpos]
      have hsimp2 : ((lam α + lam β) / 2) * μ ^ 2 =
          (lam α - lam β) ^ 2 * c α ^ 2 * c β ^ 2 / (2 * (lam α + lam β)) := by
        dsimp only [μ]; field_simp [ne_of_gt hpos]
      have hmul' : 0 ≤ ((lam α + lam β) / 2) * dotV (A α β) (A α β) -
          (((lam α + lam β) / 2) * (2 * μ)) * dotV e0 (A α β) +
          ((lam α + lam β) / 2) * μ ^ 2 := by linarith [hmul]
      rw [hsimp1, hsimp2] at hmul'
      simp only [h0, ↓reduceIte]; rw [neg_div]; linarith [hmul']
  have hcomp_sum :
      -g + 2 * (∑ α : Fin n, ∑ β : Fin n,
        if lam α + lam β = 0 then (0 : ℝ) else w α * w β / (lam α + lam β)) ≤
      (∑ α, ∑ β, ((lam α + lam β) / 2) * dotV (A α β) (A α β)) -
      (∑ α, ∑ β, (lam α - lam β) * c α * c β * dotV e0 (A α β)) := by
    have hsum_le : ∑ α, ∑ β, (if lam α + lam β = 0 then (0 : ℝ) else
          -((lam α - lam β) ^ 2 * c α ^ 2 * c β ^ 2) / (2 * (lam α + lam β))) ≤
        (∑ α, ∑ β, ((lam α + lam β) / 2) * dotV (A α β) (A α β)) -
        (∑ α, ∑ β, (lam α - lam β) * c α * c β * dotV e0 (A α β)) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hcomp_pt α β
    have hrew : ∀ α β : Fin n,
        (if lam α + lam β = 0 then (0 : ℝ) else
          -((lam α - lam β) ^ 2 * c α ^ 2 * c β ^ 2) / (2 * (lam α + lam β))) =
        -((lam α + lam β) * c α ^ 2 * c β ^ 2) / 2 +
        2 * (if lam α + lam β = 0 then (0 : ℝ) else w α * w β / (lam α + lam β)) := by
      intro α β; by_cases h0 : lam α + lam β = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]; dsimp only [w]; field_simp [h0]; ring
    have hconst : ∑ α, ∑ β, -((lam α + lam β) * c α ^ 2 * c β ^ 2) / 2 = -g := by
      have h1 : ∑ α, ∑ β, (lam α * c α ^ 2) * c β ^ 2 = g := by
        calc _ = (∑ α, w α) * (∑ β, c β ^ 2) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
          _ = g := by rw [hw_sum, hc_sum, mul_one]
      have h2 : ∑ α, ∑ β, (lam β * c β ^ 2) * c α ^ 2 = g := by rw [Finset.sum_comm]; exact h1
      have hsplit : ∑ α, ∑ β, -((lam α + lam β) * c α ^ 2 * c β ^ 2) / 2 =
          -(1 / 2) * (∑ α, ∑ β, (lam α * c α ^ 2) * c β ^ 2) -
          (1 / 2) * (∑ α, ∑ β, (lam β * c β ^ 2) * c α ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun α _ => by
          rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit, h1, h2]; ring
    have hL_eq : ∑ α, ∑ β, (if lam α + lam β = 0 then (0 : ℝ) else
          -((lam α - lam β) ^ 2 * c α ^ 2 * c β ^ 2) / (2 * (lam α + lam β))) =
        -g + 2 * ∑ α, ∑ β, (if lam α + lam β = 0 then (0 : ℝ) else w α * w β / (lam α + lam β)) := by
      simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hconst]
    linarith [hsum_le, hL_eq]
  -- One-line Cauchy–Schwarz: `2 * ∑ w_α w_β / (λ_α + λ_β) ≥ g³ / s`
  have hcs : g ^ 3 / s ≤ 2 * ∑ α : Fin n, ∑ β : Fin n,
      (if lam α + lam β = 0 then (0 : ℝ) else w α * w β / (lam α + lam β)) := by
    let f1 : Fin n × Fin n → ℝ := fun p =>
      if lam p.1 + lam p.2 = 0 then 0 else Real.sqrt (w p.1 * w p.2 / (lam p.1 + lam p.2))
    let f2 : Fin n × Fin n → ℝ := fun p =>
      if lam p.1 + lam p.2 = 0 then 0 else Real.sqrt (w p.1 * w p.2 * (lam p.1 + lam p.2))
    have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n)) f1 f2
    have hnum : ∑ p : Fin n × Fin n, f1 p * f2 p = g ^ 2 := by
      have hpt : ∀ p : Fin n × Fin n, f1 p * f2 p = w p.1 * w p.2 := fun p => by
        dsimp only [f1, f2]; by_cases h0 : lam p.1 + lam p.2 = 0
        · have ha : lam p.1 = 0 := by linarith [hlam_nn p.1, hlam_nn p.2]
          simp [w, ha]
        · have hpos : 0 < lam p.1 + lam p.2 := lt_of_le_of_ne (add_nonneg (hlam_nn p.1) (hlam_nn p.2)) (Ne.symm h0)
          have hww : 0 ≤ w p.1 * w p.2 := mul_nonneg (hw_nn p.1) (hw_nn p.2)
          simp only [h0, ↓reduceIte]
          rw [← Real.sqrt_mul (div_nonneg hww (le_of_lt hpos))]
          rw [show (w p.1 * w p.2 / (lam p.1 + lam p.2)) * (w p.1 * w p.2 * (lam p.1 + lam p.2)) =
              (w p.1 * w p.2) ^ 2 by field_simp [ne_of_gt hpos]]
          exact Real.sqrt_sq hww
      simp_rw [hpt, Fintype.sum_prod_type]
      calc ∑ α, ∑ β, w α * w β = (∑ α, w α) * (∑ β, w β) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
        _ = g ^ 2 := by rw [hw_sum]; ring
    have hf1 : ∑ p : Fin n × Fin n, f1 p ^ 2 =
        ∑ α, ∑ β, (if lam α + lam β = 0 then (0 : ℝ) else w α * w β / (lam α + lam β)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      dsimp only [f1]; by_cases h0 : lam α + lam β = 0
      · simp [h0]
      · have hpos : 0 < lam α + lam β := lt_of_le_of_ne (add_nonneg (hlam_nn α) (hlam_nn β)) (Ne.symm h0)
        simp only [h0, ↓reduceIte]
        exact Real.sq_sqrt (div_nonneg (mul_nonneg (hw_nn α) (hw_nn β)) (le_of_lt hpos))
    have hf2 : ∑ p : Fin n × Fin n, f2 p ^ 2 = 2 * g * s := by
      rw [Fintype.sum_prod_type]
      have hpt : ∀ α β : Fin n, f2 (α, β) ^ 2 = (lam α * w α) * w β + w α * (lam β * w β) := by
        intro α β; dsimp only [f2]; by_cases h0 : lam α + lam β = 0
        · have ha : lam α = 0 := by linarith [hlam_nn α, hlam_nn β]
          have hb : lam β = 0 := by linarith [hlam_nn α, hlam_nn β]
          simp [w, ha, hb]
        · have hpos : 0 < lam α + lam β := lt_of_le_of_ne (add_nonneg (hlam_nn α) (hlam_nn β)) (Ne.symm h0)
          simp only [h0, ↓reduceIte]
          rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (hw_nn α) (hw_nn β)) (le_of_lt hpos))]; ring
      simp_rw [hpt, Finset.sum_add_distrib]
      have h1 : ∑ α, ∑ β, (lam α * w α) * w β = g * s := by
        calc _ = (∑ α, lam α * w α) * (∑ β, w β) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
          _ = g * s := by rw [hlamw_sum, hw_sum]; ring
      have h2 : ∑ α, ∑ β, w α * (lam β * w β) = g * s := by
        rw [Finset.sum_comm]
        calc _ = (∑ β, lam β * w β) * (∑ α, w α) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = g * s := by rw [hlamw_sum, hw_sum]; ring
      rw [h1, h2]; ring
    rw [hnum, hf1, hf2] at hcauchy
    rw [div_le_iff₀ hs_pos]
    have hmul : g * (g ^ 3) ≤ g * ((2 * ∑ α, ∑ β,
        if lam α + lam β = 0 then (0 : ℝ) else w α * w β / (lam α + lam β)) * s) := by
      linarith [hcauchy]
    exact le_of_mul_le_mul_left hmul hg_pos
  rw [hquad_eq]; linarith [hlin_eq, hcomp_sum, hcs]

/-- **Theorem 63 — Universal 4-Line PSD-Gap Closure (`Neon #1 R15 §4`):**
    For EVERY symmetric PSD gap kernel `IsGapKernel G x` with `G_X = diag(√x) G diag(√x) ⪰ 0`
    and `0 < g ≤ 5/12`, EVERY **unconstrained** skew vector 1-cochain `V` (zero norm bound,
    zero triangle cuts, zero wedge cuts!) satisfies:
    `0 < (5*(s - 6g²/5)² + (3/5)*g³*(5 - 12g)) / (3*s) ≤ (4/3) * phiUSCVec G x e0 V`,
    and hence `0 ≤ phiUSCVec G x e0 V`! -/
theorem phiUSCVec_nonneg_of_psd_gap {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x)
    (hpsd : (Matrix.diagonal (fun i => Real.sqrt (x i)) * G *
      Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef)
    (hg_pos : 0 < meanGapG G x) (hg_le : meanGapG G x ≤ 5 / 12)
    (e0 : Fin r → ℝ) (he0 : dotV e0 e0 = 1)
    (V : Fin n → Fin n → (Fin r → ℝ))
    (hV_skew : ∀ i j : Fin n, ∀ t : Fin r, V j i t = -V i j t) :
    let g := meanGapG G x
    let s := ∑ i : Fin n, x i * gapDegG G x i ^ 2
    (5 * (s - (6 / 5) * g ^ 2) ^ 2 + (3 / 5) * g ^ 3 * (5 - 12 * g)) / (3 * s) ≤
      (4 / 3) * phiUSCVec G x e0 V ∧
    0 ≤ phiUSCVec G x e0 V := by
  intro g s
  have hvar : gapVarG G x = s - g ^ 2 := by
    unfold gapVarG
    have hpt : ∀ i, x i * (gapDegG G x i - meanGapG G x) ^ 2 =
        x i * gapDegG G x i ^ 2 - 2 * meanGapG G x * (x i * gapDegG G x i) +
          meanGapG G x ^ 2 * x i := fun _ => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hm : ∑ i, x i * gapDegG G x i = g := rfl
    rw [hm, hG.x_sum]; dsimp only [s, g]; ring
  have hZ_le_s : gapTripleG G x ≤ s := by
    calc gapTripleG G x
        ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * G i j * G j k :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => by
              have hw : 0 ≤ x i * x j * x k * G i j * G j k :=
                mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hG.x_nonneg i) (hG.x_nonneg j))
                  (hG.x_nonneg k)) (hG.nonneg i j)) (hG.nonneg j k)
              nlinarith [hw, hG.le_one k i]
      _ = s := by
            dsimp only [s]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            unfold gapDegG
            calc ∑ i, ∑ k, x i * x j * x k * G i j * G j k
                = ∑ i, (x j * (G j i * x i)) * ∑ k, G j k * x k :=
                    Finset.sum_congr rfl fun i _ => by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by
                        rw [hG.symm i j]; ring
              _ = (x j * ∑ i, G j i * x i) * ∑ k, G j k * x k := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ = x j * (∑ k, G j k * x k) ^ 2 := by ring
  have hs_pos : 0 < s := by
    have hnn : 0 ≤ gapVarG G x := Finset.sum_nonneg fun i _ => mul_nonneg (hG.x_nonneg i) (sq_nonneg _)
    nlinarith [sq_pos_of_pos hg_pos, hvar, hnn]
  have hql := psd_gap_quad_lin_bound hG.x_nonneg hG.x_sum hpsd hg_pos e0 he0 V hV_skew
  dsimp only at hql
  have hsos_eq : (5 * (s - (6 / 5) * g ^ 2) ^ 2 + (3 / 5) * g ^ 3 * (5 - 12 * g)) / (3 * s) =
      (5 / 3) * s - 4 * g ^ 2 + g ^ 3 / s := by
    field_simp [ne_of_gt hs_pos]; ring
  have hlb : (5 * (s - (6 / 5) * g ^ 2) ^ 2 + (3 / 5) * g ^ 3 * (5 - 12 * g)) / (3 * s) ≤
      (4 / 3) * phiUSCVec G x e0 V := by
    unfold phiUSCVec
    have : (4 / 3 : ℝ) * ((3 / 4) * (g * (1 - 2 * g) + 2 * gapVarG G x - (1 / 3) * gapTripleG G x +
        (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV (V k i) (V k j)) -
        (∑ i, ∑ j, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j)))) =
        g * (1 - 2 * g) + 2 * gapVarG G x - (1 / 3) * gapTripleG G x +
        (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV (V k i) (V k j)) -
        (∑ i, ∑ j, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j)) := by ring
    change _ ≤ (4 / 3 : ℝ) * ((3 / 4) * _)
    rw [this, hsos_eq, hvar]; linarith [hql, hZ_le_s]
  have hsos_nn : 0 ≤ (5 * (s - (6 / 5) * g ^ 2) ^ 2 + (3 / 5) * g ^ 3 * (5 - 12 * g)) / (3 * s) :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hg_pos) 3)) (by linarith)))
      (by linarith)
  exact ⟨hlb, by linarith [hlb, hsos_nn]⟩

/-- **Theorem 64A — Universal Uniform Spectral-Shift Bound (`Neon #1 R16 §1.1`):**
    For ANY symmetric gap kernel `IsGapKernel G x` (`x > 0`, non-PSD allowed!), ANY `η ≥ 0`
    with `G_X + η I ⪰ 0` (`0 < g + η`), ANY unit `e0`, and ANY skew `V` with `‖V i j‖² ≤ Woff G i j`:
    `2 σ² - 2 g² - (1/3) Z - η (1 + w_mass) + (g + η)³ / ((g + η)² + σ²) + (1/3) (max 0 (3g - 1))² ≤ (4/3) * phiUSCVecPlus G x e0 V`. -/
theorem phiUSCVec_spectral_shift_bound {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (hx_pos : ∀ i : Fin n, 0 < x i)
    (η : ℝ) (hη_nn : 0 ≤ η) (hgη_pos : 0 < meanGapG G x + η)
    (hpsd : (Matrix.diagonal (fun i => Real.sqrt (x i)) * G *
      Matrix.diagonal (fun i => Real.sqrt (x i)) + η • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (e0 : Fin r → ℝ) (he0 : dotV e0 e0 = 1)
    (V : Fin n → Fin n → (Fin r → ℝ))
    (hV_skew : ∀ i j : Fin n, ∀ t : Fin r, V j i t = -V i j t)
    (hV_norm : ∀ i j : Fin n, dotV (V i j) (V i j) ≤ Woff G i j) :
    let g := meanGapG G x
    let var := gapVarG G x
    let wmass := ∑ k : Fin n, ∑ i : Fin n, x k * x i * Woff G k i
    2 * var - 2 * g ^ 2 - (1 / 3) * gapTripleG G x - η * (1 + wmass) +
      (g + η) ^ 3 / ((g + η) ^ 2 + var) + (1 / 3) * (max 0 (3 * g - 1)) ^ 2 ≤
    (4 / 3) * phiUSCVecPlus G x e0 V := by
  intro g var wmass
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => G i j + if i = j then η / x i else 0
  have hMX_eq : Matrix.diagonal (fun i => Real.sqrt (x i)) * M *
      Matrix.diagonal (fun i => Real.sqrt (x i)) =
      Matrix.diagonal (fun i => Real.sqrt (x i)) * G *
        Matrix.diagonal (fun i => Real.sqrt (x i)) + η • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, M, Matrix.of_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ite_mul, zero_mul]
    by_cases h : i = j
    · subst h; simp only [↓reduceIte, mul_one, Finset.sum_ite_eq, Finset.mem_univ]
      have hsq : Real.sqrt (x i) * Real.sqrt (x i) = x i := Real.mul_self_sqrt (hG.x_nonneg i)
      calc (Real.sqrt (x i) * (G i i + η / x i)) * Real.sqrt (x i)
          = (Real.sqrt (x i) * Real.sqrt (x i)) * (G i i + η / x i) := by ring
        _ = x i * G i i + x i * (η / x i) := by rw [hsq]; ring
        _ = x i * G i i + η := by rw [mul_div_cancel₀ _ (ne_of_gt (hx_pos i))]
        _ = (Real.sqrt (x i) * G i i) * Real.sqrt (x i) + η := by
              have hr : (Real.sqrt (x i) * G i i) * Real.sqrt (x i) + η = x i * G i i + η := by
                calc (Real.sqrt (x i) * G i i) * Real.sqrt (x i) + η
                    = (Real.sqrt (x i) * Real.sqrt (x i)) * G i i + η := by ring
                  _ = x i * G i i + η := by rw [hsq]
              exact hr.symm
    · simp [h]
  have hdM : ∀ i : Fin n, gapDegG M x i = gapDegG G x i + η := fun i => by
    unfold gapDegG; dsimp only [M, Matrix.of_apply]
    simp_rw [add_mul, Finset.sum_add_distrib]
    have hdiag : ∑ j : Fin n, (if i = j then η / x i else 0) * x j = η := by
      trans (∑ j : Fin n, if i = j then η / x i * x j else 0)
      · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      · simp [div_mul_cancel₀ _ (ne_of_gt (hx_pos i))]
    rw [hdiag]
  have hgM : meanGapG M x = g + η := by
    unfold meanGapG; simp_rw [hdM, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hG.x_sum, one_mul]; rfl
  have hsM : ∑ i : Fin n, x i * gapDegG M x i ^ 2 = (g + η) ^ 2 + var := by
    dsimp only [var]; unfold gapVarG
    have hpt : ∀ i, x i * gapDegG M x i ^ 2 =
        x i * (gapDegG G x i - g) ^ 2 + (2 * (g + η)) * (x i * gapDegG G x i) +
          (η ^ 2 - g ^ 2) * x i := fun i => by rw [hdM i]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hm : ∑ i, x i * gapDegG G x i = g := rfl
    rw [hm, hG.x_sum]; ring
  have hQdiff : (∑ k, ∑ i, ∑ j, x k * x i * x j * M i j * dotV (V k i) (V k j)) =
      (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV (V k i) (V k j)) +
      η * (∑ k, ∑ i, x k * x i * dotV (V k i) (V k i)) := by
    dsimp only [M, Matrix.of_apply]
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    trans (∑ j : Fin n, if i = j then x k * x i * x j * (η / x i) * dotV (V k i) (V k j) else 0)
    · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    · simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have : x i * (η / x i) = η := mul_div_cancel₀ _ (ne_of_gt (hx_pos i))
      calc x k * x i * x i * (η / x i) * dotV (V k i) (V k i)
          = x k * x i * (x i * (η / x i)) * dotV (V k i) (V k i) := by ring
        _ = η * (x k * x i * dotV (V k i) (V k i)) := by rw [this]; ring
  have hLdiff : ∑ i, ∑ j, x i * x j * (gapDegG M x i - gapDegG M x j) * dotV e0 (V i j) =
      ∑ i, ∑ j, x i * x j * (gapDegG G x i - gapDegG G x j) * dotV e0 (V i j) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hdM i, hdM j]; ring
  have hpsdM : (Matrix.diagonal (fun i => Real.sqrt (x i)) * M *
      Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef := by rwa [hMX_eq]
  have hql := psd_gap_quad_lin_bound hG.x_nonneg hG.x_sum hpsdM (by rwa [hgM]) e0 he0 V hV_skew
  dsimp only at hql
  rw [hgM, hsM, hQdiff, hLdiff] at hql
  have hV_le : ∑ k, ∑ i, x k * x i * dotV (V k i) (V k i) ≤ wmass :=
    Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hV_norm k i) (mul_nonneg (hG.x_nonneg k) (hG.x_nonneg i))
  unfold phiUSCVecPlus phiUSCVec
  linarith [hql, mul_le_mul_of_nonneg_left hV_le hη_nn]

/-- **Theorem 64C — Exact Curl-Interpolation Identity (`Neon #1 R16 §1.3`):**
    For EVERY pure-graph gap kernel `(G, x)`, EVERY scalar `c : ℝ`, and EVERY skew vector
    1-cochain `u` (`V i j = Woff G i j • u i j`):
    `Q_G(V) - c * (1/6) ∑ x_i x_j x_k Woff_ij Woff_jk Woff_ki (‖u_ij + u_jk + u_ki‖² - 3 ‖u_ij‖²) = Q_{G + c Woff}(V)`.
    *(When `‖u_ij‖² = 1` on every active edge, `‖du‖² - 3 ‖u_ij‖² = 2 * L_t(u) - 2`, giving
     `Q_G(V) - c * ∑ w_t * L_t(u) = Q_{G + c Woff}(V) - c * ∑ w_t` verbatim!)* -/
theorem curl_interpolation_exact_identity {n r : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (c : ℝ)
    (u : Fin n → Fin n → (Fin r → ℝ))
    (hu_skew : ∀ i j : Fin n, ∀ t : Fin r, u j i t = -u i j t) :
    let V (i j : Fin n) (t : Fin r) : ℝ := Woff G i j * u i j t;
    (∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, x k * x i * x j * G i j * dotV (V k i) (V k j)) -
    c * (1 / 6) * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      x i * x j * x k * Woff G i j * Woff G j k * Woff G k i *
        (dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t) -
         3 * dotV (u i j) (u i j))) =
    ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * (G i j + c * Woff G i j) * dotV (V k i) (V k j) := by
  intro V
  have hW_sym : ∀ i j : Fin n, Woff G j i = Woff G i j := fun i j => by
    dsimp only [Woff]; by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h, hG.symm i j]
  have hcurl_id : (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k,
        x i * x j * x k * Woff G i j * Woff G j k * Woff G k i *
          (dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t) -
           3 * dotV (u i j) (u i j))) =
      -(∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * dotV (V k i) (V k j)) := by
    let wt (i j k : Fin n) : ℝ := x i * x j * x k * Woff G i j * Woff G j k * Woff G k i
    have hcyc : ∀ i j k : Fin n, wt j k i = wt i j k := fun _ _ _ => by dsimp only [wt]; ring
    have hcoord : ∀ t : Fin r,
        (1 / 6 : ℝ) * (∑ i, ∑ j, ∑ k, wt i j k * ((u i j t + u j k t + u k i t) ^ 2 - 3 * u i j t ^ 2)) =
        -(∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * V k i t * V k j t) := fun t => by
      have hsq1 : ∑ i, ∑ j, ∑ k, wt i j k * u j k t ^ 2 = ∑ i, ∑ j, ∑ k, wt i j k * u i j t ^ 2 := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by rw [hcyc i j k]
      have hsq2 : ∑ i, ∑ j, ∑ k, wt i j k * u k i t ^ 2 = ∑ i, ∑ j, ∑ k, wt i j k * u i j t ^ 2 := by
        have h1 : ∑ i, ∑ j, ∑ k, wt i j k * u k i t ^ 2 = ∑ j, ∑ k, ∑ i, wt j k i * u k i t ^ 2 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun i _ => by rw [hcyc i j k]
        rw [h1]; exact hsq1
      have hcross : ∀ i j k : Fin n,
          wt i j k * (u i j t * u j k t) = -(x j * x i * x k * Woff G i k * V j i t * V j k t) :=
        fun i j k => by dsimp only [wt, V]; rw [hW_sym j i, hW_sym k i, hu_skew i j t]; ring
      have hcr1 : ∑ i, ∑ j, ∑ k, wt i j k * (u i j t * u j k t) =
          -(∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * V k i t * V k j t) := by
        simp_rw [hcross, Finset.sum_neg_distrib]; congr 1; rw [Finset.sum_comm]
      have hcr2 : ∑ i, ∑ j, ∑ k, wt i j k * (u j k t * u k i t) =
          ∑ i, ∑ j, ∑ k, wt i j k * (u i j t * u j k t) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by rw [hcyc i j k]
      have hcr3 : ∑ i, ∑ j, ∑ k, wt i j k * (u k i t * u i j t) =
          ∑ i, ∑ j, ∑ k, wt i j k * (u j k t * u k i t) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ =>
          Finset.sum_congr rfl fun i _ => by rw [hcyc i j k]
      have hexp : ∑ i, ∑ j, ∑ k, wt i j k * ((u i j t + u j k t + u k i t) ^ 2 - 3 * u i j t ^ 2) =
          (∑ i, ∑ j, ∑ k, wt i j k * u j k t ^ 2) + (∑ i, ∑ j, ∑ k, wt i j k * u k i t ^ 2) -
          2 * (∑ i, ∑ j, ∑ k, wt i j k * u i j t ^ 2) +
          2 * (∑ i, ∑ j, ∑ k, wt i j k * (u i j t * u j k t)) +
          2 * (∑ i, ∑ j, ∑ k, wt i j k * (u j k t * u k i t)) +
          2 * (∑ i, ∑ j, ∑ k, wt i j k * (u k i t * u i j t)) := by
        have h2 : ∀ f : Fin n → Fin n → Fin n → ℝ,
            2 * ∑ i, ∑ j, ∑ k, f i j k = ∑ i, ∑ j, ∑ k, 2 * f i j k := fun f => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        have hadd3 : ∀ f g : Fin n → Fin n → Fin n → ℝ,
            (∑ i, ∑ j, ∑ k, f i j k) + (∑ i, ∑ j, ∑ k, g i j k) =
            ∑ i, ∑ j, ∑ k, (f i j k + g i j k) := fun f g => by
          simp_rw [← Finset.sum_add_distrib]
        have hsub3 : ∀ f g : Fin n → Fin n → Fin n → ℝ,
            (∑ i, ∑ j, ∑ k, f i j k) - (∑ i, ∑ j, ∑ k, g i j k) =
            ∑ i, ∑ j, ∑ k, (f i j k - g i j k) := fun f g => by
          simp_rw [← Finset.sum_sub_distrib]
        rw [h2, h2, h2, h2, hadd3, hsub3, hadd3, hadd3, hadd3]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp, hsq1, hsq2, hcr3, hcr2, hcr1]; ring
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin r))) rfl fun t _ => hcoord t
    have hL : ∑ t : Fin r, (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k,
          wt i j k * ((u i j t + u j k t + u k i t) ^ 2 - 3 * u i j t ^ 2) =
        (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, wt i j k *
          (dotV (fun t => u i j t + u j k t + u k i t) (fun t => u i j t + u j k t + u k i t) -
           3 * dotV (u i j) (u i j)) := by
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [dotV]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hR : ∑ t : Fin r, -(∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * V k i t * V k j t) =
        -(∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * dotV (V k i) (V k j)) := by
      rw [Finset.sum_neg_distrib]; congr 1
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [dotV]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL, hR] at hsum; exact hsum
  have hRHS : ∑ k, ∑ i, ∑ j, x k * x i * x j * (G i j + c * Woff G i j) * dotV (V k i) (V k j) =
      (∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * dotV (V k i) (V k j)) +
      c * (∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G i j * dotV (V k i) (V k j)) := by
    rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hRHS]; have hcm := congrArg (c * ·) hcurl_id; linarith [hcm]

/-! ==========================================================================
    §5.7. Saturated-Prime-Minimal `CH(3)` Reduction, Astra #3 Bilateral Lock,
          and Neon #1 Signless-Laplacian Defect Identities
    ========================================================================== -/

/-! ### Part 1 — Saturated-Prime-Minimal `CH(3)` Counterexample Reduction -/

/-- Every non-adjacent pair `(i, k)` lies on a directed 2-path `i → j → k`
    (equivalently, on a directed 4-cycle since `i ≠ k` and non-adjacency are symmetric). -/
def IsSaturatedTF {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ i k : Fin n, i ≠ k → D.adj i k = false → D.adj k i = false → k ∈ D.secondOutNbrs i

/-- `D` has no nontrivial proper module `M` (`2 ≤ |M| < n`). -/
def IsPrimeDigraph {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ M : Finset (Fin n), 2 ≤ M.card → M.card < n →
    ∃ z ∉ M, ∃ u ∈ M, ∃ v ∈ M, D.adj z u ≠ D.adj z v ∨ D.adj u z ≠ D.adj v z

/-- Every nonempty proper vertex subset `S` has at least one outgoing arc. -/
def HasNoSinkCut {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S.card < n → ∃ u ∈ S, ∃ v ∉ S, D.adj u v = true

/-- A vertex-minimal, arc-saturated, prime, sink-cut-free weighted `CH(3)` counterexample. -/
def SaturatedPrimeMinimalCH3CE (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  MinimalWeightedCH3CE n D p ∧ IsSaturatedTF D ∧ IsPrimeDigraph D ∧ HasNoSinkCut D

/-- Total number of directed arcs in `D`. -/
def arcCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ i : Fin n, (D.outNbrs i).card

lemma arcCount_le_sq {n : ℕ} (D : OrientedDigraph n) : arcCount D ≤ n * n := by
  unfold arcCount
  calc ∑ i : Fin n, (D.outNbrs i).card
      ≤ ∑ _i : Fin n, n := Finset.sum_le_sum fun i _ =>
          (Finset.card_le_univ (D.outNbrs i)).trans (by simp)
    _ = n * n := by simp

/-- **Saturated-Prime-Minimal Reduction (`§5.7`):** Eliminating all
    `SaturatedPrimeMinimalCH3CE` implies unrestricted `LiteralCH3`. -/
theorem no_saturated_prime_minimal_CH3_CE_implies_literal_CH3
    (hnone : ∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ),
      ¬SaturatedPrimeMinimalCH3CE n D p) :
    LiteralCH3 := by
  classical
  refine no_minimal_weighted_CE_implies_literal_CH3 ?_
  intro n D0 p0 hmin0
  have hdef_ex : ∃ d : ℕ, ∃ (D : OrientedDigraph n) (p : Fin n → ℝ),
      WeightedCH3CE n D p ∧ n * n - arcCount D = d :=
    ⟨n * n - arcCount D0, D0, p0, hmin0.1, rfl⟩
  let d0 := Nat.find hdef_ex
  obtain ⟨D, p, hce, hdef⟩ := Nat.find_spec hdef_ex
  have hmax_arcs : ∀ (D' : OrientedDigraph n) (p' : Fin n → ℝ),
      WeightedCH3CE n D' p' → arcCount D' ≤ arcCount D := fun D' p' hce' => by
    have hge : d0 ≤ n * n - arcCount D' := Nat.find_min' hdef_ex ⟨D', p', hce', rfl⟩
    have hleD := arcCount_le_sq D
    have hleD' := arcCount_le_sq D'
    omega
  have hmin : MinimalWeightedCH3CE n D p := ⟨hce, hmin0.2⟩
  obtain ⟨hn, hnt, hp, hrow, hP_lt⟩ := hce
  -- (1) IsSaturatedTF: adding an arc k → i on an unsaturated gap preserves triangle-freeness
  have hsat : IsSaturatedTF D := by
    intro i k hik hnik hnk_i
    by_contra hnot_sec
    have hno_path : ∀ w : Fin n, D.adj i w = true → D.adj w k = true → False := fun w hiw hwk => by
      apply hnot_sec
      simp only [OrientedDigraph.secondOutNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, hnik, hnk_i, Bool.false_eq_true,
        not_false_eq_true, hik.symm, ne_eq]
      exact ⟨w, hiw, hwk⟩
    let D' : OrientedDigraph n :=
      { adj := fun u v => D.adj u v || (decide (u = k) && decide (v = i))
        irrefl := fun u => by
          rw [D.irrefl u, Bool.false_or]
          by_cases hu : u = k
          · subst hu; simp [hik.symm]
          · simp [hu]
        antisymm := fun u v huv => by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at huv
          simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          rcases huv with hD | ⟨rfl, rfl⟩
          · refine ⟨D.antisymm u v hD, ?_⟩
            by_cases hvk : v = k
            · subst hvk; right; intro hui; subst hui; rw [hnik] at hD; cases hD
            · left; exact hvk
          · exact ⟨hnik, Or.inl hik⟩ }
    have hnt' : ¬D'.hasDirectedTriangle := by
      rintro ⟨u, v, w, huv, hvw, hwu⟩
      have hsplit : ∀ a b : Fin n, D'.adj a b = true → D.adj a b = true ∨ (a = k ∧ b = i) :=
        fun a b h => by
          dsimp only [D'] at h
          simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h
      have hno_pair : ∀ c : Fin n, D'.adj i c = true → D'.adj c k = true → False :=
        fun c hic hck => by
          rcases hsplit i c hic with h1 | ⟨hki, _⟩
          · rcases hsplit c k hck with h2 | ⟨_, hik'⟩
            · exact hno_path c h1 h2
            · exact hik hik'.symm
          · exact hik hki
      rcases hsplit u v huv with h1 | ⟨rfl, rfl⟩
      · rcases hsplit v w hvw with h2 | ⟨rfl, rfl⟩
        · rcases hsplit w u hwu with h3 | ⟨rfl, rfl⟩
          · exact hnt ⟨u, v, w, h1, h2, h3⟩
          · exact hno_pair v (by dsimp only [D']; simp [h1]) (by dsimp only [D']; simp [h2])
        · exact hno_pair u hwu (by dsimp only [D']; simp [h1])
      · exact hno_pair w hvw hwu
    have hsub_out : ∀ u : Fin n, D.outNbrs u ⊆ D'.outNbrs u := fun u v hv => by
      simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      dsimp only [D']; simp [hv]
    have hrow' : ∀ u : Fin n, 1 ≤ p u + 3 * ∑ v ∈ D'.outNbrs u, p v := fun u => by
      have hle : ∑ v ∈ D.outNbrs u, p v ≤ ∑ v ∈ D'.outNbrs u, p v :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsub_out u) fun v _ _ => le_of_lt (hp v)
      linarith [hrow u]
    have hce' : WeightedCH3CE n D' p := ⟨hn, hnt', hp, hrow', hP_lt⟩
    have harc_lt : arcCount D < arcCount D' := by
      unfold arcCount
      refine Finset.sum_lt_sum (fun u _ => Finset.card_le_card (hsub_out u)) ⟨k, Finset.mem_univ k, ?_⟩
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_out k, fun heq => ?_⟩)
      have hin : i ∈ D'.outNbrs k := by
        simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        dsimp only [D']; simp
      rw [← heq] at hin
      simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, hnk_i,
        Bool.false_eq_true] at hin
    exact not_lt_of_ge (hmax_arcs D' p hce') harc_lt
  -- (2) HasNoSinkCut: restrict to any proper nonempty subset with no outgoing arcs
  have hno_sink : HasNoSinkCut D := by
    intro S hSne hSlt
    by_contra hnone_out
    push Not at hnone_out
    have hno_out : ∀ u ∈ S, ∀ v ∉ S, D.adj u v = false := fun u hu v hv => by
      cases h : D.adj u v
      · rfl
      · exact absurd h (hnone_out u hu v hv)
    let m := S.card
    have hm_pos : 0 < m := Finset.card_pos.mpr hSne
    let e : Fin m ≃ {x // x ∈ S} := S.equivFin.symm
    let D' : OrientedDigraph m :=
      { adj := fun u v => D.adj (e u).1 (e v).1
        irrefl := fun u => D.irrefl (e u).1
        antisymm := fun u v h => D.antisymm (e u).1 (e v).1 h }
    let q : Fin m → ℝ := fun u => p (e u).1
    have hnt' : ¬D'.hasDirectedTriangle := fun ⟨u, v, w, huv, hvw, hwu⟩ =>
      hnt ⟨(e u).1, (e v).1, (e w).1, huv, hvw, hwu⟩
    have hq_pos : ∀ u : Fin m, 0 < q u := fun u => hp (e u).1
    have hq_row : ∀ u : Fin m, 1 ≤ q u + 3 * ∑ v ∈ D'.outNbrs u, q v := fun u => by
      have hsum_eq : ∑ v ∈ D'.outNbrs u, q v = ∑ x ∈ D.outNbrs (e u).1, p x := by
        refine Finset.sum_bij (fun v _ => (e v).1) ?_ ?_ ?_ ?_
        · intro v hv
          simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          exact hv
        · intro v₁ _ v₂ _ h; exact e.injective (Subtype.ext h)
        · intro x hx
          simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          have hxS : x ∈ S := by
            by_contra hnot
            rw [hno_out (e u).1 (e u).2 x hnot] at hx; cases hx
          refine ⟨e.symm ⟨x, hxS⟩, ?_, by simp⟩
          simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          change D.adj (e u).1 (e (e.symm ⟨x, hxS⟩)).1 = true
          simpa using hx
        · intro _ _; rfl
      rw [hsum_eq]; exact hrow (e u).1
    have hq_sum : ∑ u : Fin m, q u < 1 := by
      have hsum_S : ∑ u : Fin m, q u = ∑ x ∈ S, p x := by
        refine Finset.sum_bij (fun u _ => (e u).1) (fun u _ => (e u).2)
          (fun u₁ _ u₂ _ h => e.injective (Subtype.ext h))
          (fun x hx => ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
          (fun _ _ => rfl)
      rw [hsum_S]
      exact lt_of_le_of_lt
        (Finset.sum_le_univ_sum_of_nonneg fun x => le_of_lt (hp x)) hP_lt
    exact hmin.2 m hSlt D' q ⟨hm_pos, hnt', hq_pos, hq_row, hq_sum⟩
  -- (3) IsPrimeDigraph: contract any nontrivial proper module M using minimality on D|_M
  have hprime : IsPrimeDigraph D := by
    intro M hM2 hMlt
    by_contra hmod
    push Not at hmod
    have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
    let pM : ℝ := ∑ u ∈ M, p u
    have hpM_pos : 0 < pM := Finset.sum_pos (fun u _ => hp u) hMne
    -- Step 3a: find u0 ∈ M with p u0 + 3 * p(O_M(u0)) ≤ pM
    have hex_u0 : ∃ u0 ∈ M, p u0 + 3 * ∑ v ∈ D.outNbrs u0 ∩ M, p v ≤ pM := by
      by_contra hall
      push Not at hall
      let eM : Fin M.card ≃ {x // x ∈ M} := M.equivFin.symm
      let DM : OrientedDigraph M.card :=
        { adj := fun u v => D.adj (eM u).1 (eM v).1
          irrefl := fun u => D.irrefl (eM u).1
          antisymm := fun u v h => D.antisymm (eM u).1 (eM v).1 h }
      have hmin_score_gt : ∃ c : ℝ, pM < c ∧
          ∀ u ∈ M, c ≤ p u + 3 * ∑ v ∈ D.outNbrs u ∩ M, p v := by
        obtain ⟨umin, humin, humin_le⟩ :=
          Finset.exists_min_image M (fun u => p u + 3 * ∑ v ∈ D.outNbrs u ∩ M, p v) hMne
        refine ⟨(pM + (p umin + 3 * ∑ v ∈ D.outNbrs umin ∩ M, p v)) / 2, ?_, fun u hu => ?_⟩
        · linarith [hall umin humin]
        · linarith [hall umin humin, humin_le u hu]
      obtain ⟨c, hpM_lt_c, hc_le⟩ := hmin_score_gt
      have hc_pos : 0 < c := lt_trans hpM_pos hpM_lt_c
      let q : Fin M.card → ℝ := fun u => p (eM u).1 / c
      have hntM : ¬DM.hasDirectedTriangle := fun ⟨u, v, w, huv, hvw, hwu⟩ =>
        hnt ⟨(eM u).1, (eM v).1, (eM w).1, huv, hvw, hwu⟩
      have hq_pos : ∀ u : Fin M.card, 0 < q u := fun u => div_pos (hp (eM u).1) hc_pos
      have hq_row : ∀ u : Fin M.card, 1 ≤ q u + 3 * ∑ v ∈ DM.outNbrs u, q v := fun u => by
        have hsum_eq : ∑ v ∈ DM.outNbrs u, q v = (∑ x ∈ D.outNbrs (eM u).1 ∩ M, p x) / c := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun v _ => (eM v).1) ?_ ?_ ?_ ?_
          · intro v hv
            simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact Finset.mem_inter.mpr ⟨by
              simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hv, (eM v).2⟩
          · intro v₁ _ v₂ _ h; exact eM.injective (Subtype.ext h)
          · intro x hx
            obtain ⟨hxO, hxM⟩ := Finset.mem_inter.mp hx
            simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hxO
            refine ⟨eM.symm ⟨x, hxM⟩, ?_, by simp⟩
            simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
            change D.adj (eM u).1 (eM (eM.symm ⟨x, hxM⟩)).1 = true
            simpa using hxO
          · intro _ _; rfl
        rw [hsum_eq]; dsimp only [q]
        rw [show p (eM u).1 / c + 3 * ((∑ x ∈ D.outNbrs (eM u).1 ∩ M, p x) / c) =
            (p (eM u).1 + 3 * ∑ x ∈ D.outNbrs (eM u).1 ∩ M, p x) / c by ring, one_le_div hc_pos]
        exact hc_le (eM u).1 (eM u).2
      have hq_sum : ∑ u : Fin M.card, q u < 1 := by
        have hsum_eq : ∑ u : Fin M.card, q u = pM / c := by
          dsimp only [q, pM]; rw [Finset.sum_div]
          refine Finset.sum_bij (fun u _ => (eM u).1) (fun u _ => (eM u).2)
            (fun u₁ _ u₂ _ h => eM.injective (Subtype.ext h))
            (fun x hx => ⟨eM.symm ⟨x, hx⟩, Finset.mem_univ _, by simp⟩)
            (fun _ _ => rfl)
        rw [hsum_eq, div_lt_one hc_pos]; exact hpM_lt_c
      exact hmin.2 M.card hMlt DM q ⟨by omega, hntM, hq_pos, hq_row, hq_sum⟩
    obtain ⟨u0, hu0M, hu0_le⟩ := hex_u0
    -- Step 3b: contract M to vertex 0 (represented by u0) with weight pM
    let R : Finset (Fin n) := Finset.univ \ M
    have hRcard : R.card + M.card = n := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
      simpa [R] using h
    let m : ℕ := R.card + 1
    have hm_pos : 0 < m := Nat.succ_pos _
    have hm_lt : m < n := by omega
    let eR : Fin R.card ≃ {x // x ∈ R} := R.equivFin.symm
    let rep : Fin m → Fin n := fun a =>
      if ha : a.val = 0 then u0 else (eR ⟨a.val - 1, by omega⟩).1
    let w : Fin m → ℝ := fun a =>
      if ha : a.val = 0 then pM else p (eR ⟨a.val - 1, by omega⟩).1
    let D' : OrientedDigraph m :=
      { adj := fun a b => D.adj (rep a) (rep b)
        irrefl := fun a => D.irrefl (rep a)
        antisymm := fun a b h => D.antisymm (rep a) (rep b) h }
    have hnt' : ¬D'.hasDirectedTriangle := fun ⟨a, b, c, hab, hbc, hca⟩ =>
      hnt ⟨rep a, rep b, rep c, hab, hbc, hca⟩
    have hw_pos : ∀ a : Fin m, 0 < w a := fun a => by
      dsimp only [w]; split_ifs with ha
      · exact hpM_pos
      · exact hp _
    have hrep_out_R : ∀ (a : Fin m) (ha : a.val ≠ 0), rep a ∈ R := fun a ha => by
      dsimp only [rep]; rw [dite_eq_right ha]; exact (eR ⟨a.val - 1, by omega⟩).2
    have hsum_R_eq : ∀ f : Fin n → ℝ,
        ∑ a : Fin m, (if a.val = 0 then (0 : ℝ) else f (rep a)) = ∑ z ∈ R, f z := fun f => by
      have h1 : ∑ a : Fin m, (if a.val = 0 then (0 : ℝ) else f (rep a)) =
          ∑ a ∈ Finset.univ.filter (fun a : Fin m => a.val ≠ 0), f (rep a) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun a _ => by by_cases ha : a.val = 0 <;> simp [ha]
      rw [h1]
      refine Finset.sum_bij (fun a _ => rep a) ?_ ?_ ?_ ?_
      · intro a ha
        exact hrep_out_R a (Finset.mem_filter.mp ha).2
      · intro a₁ ha₁ a₂ ha₂ heq
        have h1ne := (Finset.mem_filter.mp ha₁).2
        have h2ne := (Finset.mem_filter.mp ha₂).2
        dsimp only [rep] at heq
        rw [dite_eq_right h1ne, dite_eq_right h2ne] at heq
        have hidx := eR.injective (Subtype.ext heq)
        have hval := congrArg Fin.val hidx
        dsimp only at hval
        exact Fin.ext (by omega)
      · intro z hz
        let k := eR.symm ⟨z, hz⟩
        refine ⟨⟨k.val + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · dsimp only [rep]; simp [k]
      · intro _ _; rfl
    have hsplit_univ : ∀ f : Fin n → ℝ, ∑ v : Fin n, f v = (∑ u ∈ M, f u) + (∑ z ∈ R, f z) :=
      fun f => by
        rw [← Finset.sum_union (by simp [R, Finset.disjoint_sdiff])]
        congr 1; ext v; simp [R]
    have hw_sum : ∑ a : Fin m, w a < 1 := by
      have hsum_eq : ∑ a : Fin m, w a = pM + ∑ z ∈ R, p z := by
        have hpt : ∀ a : Fin m, w a = (if a.val = 0 then pM else 0) +
            (if a.val = 0 then 0 else p (rep a)) := fun a => by
          dsimp only [w, rep]; split_ifs <;> ring
        simp_rw [hpt, Finset.sum_add_distrib, hsum_R_eq]
        congr 1
        simp
      rw [hsum_eq]; dsimp only [pM]; rw [← hsplit_univ p]; exact hP_lt
    have hw_row : ∀ a : Fin m, 1 ≤ w a + 3 * ∑ b ∈ D'.outNbrs a, w b := fun a => by
      have hsum_out : ∑ b ∈ D'.outNbrs a, w b =
          (if D.adj (rep a) u0 = true then pM else 0) +
          ∑ z ∈ R, (if D.adj (rep a) z = true then p z else 0) := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        have hpt : ∀ b : Fin m, (if D'.adj a b = true then w b else 0) =
            (if b.val = 0 then (if D.adj (rep a) u0 = true then pM else 0) else 0) +
            (if b.val = 0 then 0 else (if D.adj (rep a) (rep b) = true then p (rep b) else 0)) :=
          fun b => by
            dsimp only [D', w, rep]
            by_cases hb : b.val = 0 <;> simp [hb]
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        · simp
        · exact hsum_R_eq (fun z => if D.adj (rep a) z = true then p z else 0)
      have hD_out : ∑ v ∈ D.outNbrs (rep a), p v =
          (∑ u ∈ M, (if D.adj (rep a) u = true then p u else 0)) +
          (∑ z ∈ R, (if D.adj (rep a) z = true then p z else 0)) := by
        rw [OrientedDigraph.outNbrs, Finset.sum_filter]
        exact hsplit_univ (fun v => if D.adj (rep a) v = true then p v else 0)
      by_cases ha : a.val = 0
      · have hrep0 : rep a = u0 := by dsimp only [rep]; rw [dite_eq_left ha]
        have hw0 : w a = pM := by dsimp only [w]; rw [dite_eq_left ha]
        rw [hsum_out, hrep0, hw0, D.irrefl u0]; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        have hM_eq : ∑ u ∈ M, (if D.adj u0 u = true then p u else 0) =
            ∑ v ∈ D.outNbrs u0 ∩ M, p v := by
          rw [← Finset.sum_filter]
          congr 1; ext u; simp [OrientedDigraph.outNbrs, and_comm]
        have hrow0 := hrow u0
        rw [← hrep0, hD_out, hrep0, hM_eq] at hrow0
        linarith [hu0_le, hrow0]
      · have hza : rep a ∈ R := hrep_out_R a ha
        have hza_notM : rep a ∉ M := (Finset.mem_sdiff.mp hza).2
        have hwa : w a = p (rep a) := by dsimp only [w, rep]; simp only [ha, ↓reduceDIte]
        have hM_same : ∑ u ∈ M, (if D.adj (rep a) u = true then p u else 0) =
            if D.adj (rep a) u0 = true then pM else 0 := by
          have hall_eq : ∀ u ∈ M, D.adj (rep a) u = D.adj (rep a) u0 := fun u hu =>
            (hmod (rep a) hza_notM u hu u0 hu0M).1
          by_cases hzu0 : D.adj (rep a) u0 = true
          · simp only [hzu0]; dsimp only [pM]
            exact Finset.sum_congr rfl fun u hu => by rw [hall_eq u hu, hzu0]; simp
          · simp only [hzu0]
            exact Finset.sum_eq_zero fun u hu => by rw [hall_eq u hu]; simp [hzu0]
        rw [hsum_out, hwa, ← hM_same, ← hD_out]
        exact hrow (rep a)
    exact hmin.2 m hm_lt D' w ⟨hm_pos, hnt', hw_pos, hw_row, hw_sum⟩
  exact hnone n D p ⟨hmin, hsat, hprime, hno_sink⟩

/-- **Strict Weighted Irregularity at Every `MinimalWeightedCH3CE` (`§5.7`):**
    Combines the `OAI`-powered weighted triangle-free row bound with minimality to prove
    that no `MinimalWeightedCH3CE` can be weighted-Eulerian (`p(O_i) = p(I_i)`). -/
theorem minimal_weighted_CE_strict_irregularity
    {n : ℕ} {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hmin : MinimalWeightedCH3CE n D p) :
    (∃ i : Fin n, ∑ j ∈ D.inNbrs i, p j < ∑ j ∈ D.outNbrs i, p j) ∧
    (∃ j : Fin n, ∑ k ∈ D.outNbrs j, p k < ∑ k ∈ D.inNbrs j, p k) := by
  have ⟨_, hEightNinths⟩ := minimal_weighted_CE_second_nbr_and_eight_ninths hmin
  have hP_pos : 0 < ∑ i : Fin n, p i := by linarith
  have hp := hmin.1.2.2.1
  have hrow := hmin.1.2.2.2.1
  have hP_lt := hmin.1.2.2.2.2
  have hex_gt : ∃ i : Fin n, ∑ j ∈ D.inNbrs i, p j < ∑ j ∈ D.outNbrs i, p j := by
    obtain ⟨i, hi⟩ := weighted_oai_triangle_free_row_le_one hmin.1.1 D hmin.1.2.1
      (fun j => p j / ∑ k, p k)
      (fun j => div_nonneg (le_of_lt (hp j)) (le_of_lt hP_pos))
      (by rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)])
    refine ⟨i, ?_⟩
    simp_rw [← Finset.sum_div] at hi
    have hmul := mul_le_mul_of_nonneg_right hi (le_of_lt hP_pos)
    have hpne := ne_of_gt hP_pos
    field_simp [hpne] at hmul
    linarith [hmul, hrow i, hP_lt]
  have hex_lt : ∃ j : Fin n, ∑ k ∈ D.outNbrs j, p k < ∑ k ∈ D.inNbrs j, p k := by
    by_contra hall
    push Not at hall
    have hbal : ∑ j : Fin n, p j * (∑ k ∈ D.outNbrs j, p k) =
        ∑ j : Fin n, p j * (∑ k ∈ D.inNbrs j, p k) := by
      have hL : ∑ j : Fin n, p j * (∑ k ∈ D.outNbrs j, p k) =
          ∑ j : Fin n, ∑ k : Fin n, if D.adj j k = true then p j * p k else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      have hR : ∑ j : Fin n, p j * (∑ k ∈ D.inNbrs j, p k) =
          ∑ j : Fin n, ∑ k : Fin n, if D.adj k j = true then p j * p k else 0 :=
        Finset.sum_congr rfl fun j _ => by
          rw [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [hL, hR, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        split_ifs <;> ring
    have hdiff_zero : ∑ j : Fin n, p j * ((∑ k ∈ D.outNbrs j, p k) - (∑ k ∈ D.inNbrs j, p k)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith [hbal]
    have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ p j * ((∑ k ∈ D.outNbrs j, p k) - (∑ k ∈ D.inNbrs j, p k)) :=
      fun j _ => mul_nonneg (le_of_lt (hp j)) (sub_nonneg.mpr (hall j))
    obtain ⟨i, hi⟩ := hex_gt
    have hpos_i : 0 < p i * ((∑ k ∈ D.outNbrs i, p k) - (∑ k ∈ D.inNbrs i, p k)) :=
      mul_pos (hp i) (sub_pos.mpr hi)
    have hsum_pos : 0 < ∑ j : Fin n, p j * ((∑ k ∈ D.outNbrs j, p k) - (∑ k ∈ D.inNbrs j, p k)) :=
      lt_of_lt_of_le hpos_i (Finset.single_le_sum hterm_nn (Finset.mem_univ i))
    linarith [hdiff_zero, hsum_pos]
  exact ⟨hex_gt, hex_lt⟩

/-! ### Part 2 — Astra #3 §3 Exact Bilateral Lock & Bilinear Directed Cubic Identities -/

/-- **Astra #3 §3 Exact Bilateral Lock Identity:**
    Under the `C_t` equalizer system `C_t x = lam • 1`, `C_tᵀ p = lam • 1`
    with `G = J - I - A - Aᵀ`, `U = A - Aᵀ`, `d = p - x`, `s = pᵀ U x`:
    `pᵀ A x - (1/2) (pᵀ G p + xᵀ G x) = (lam - 1) + (1 - t) s / 3 + (∑ d_i²) / 6`. -/
theorem astra3_bilateral_lock_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i : Fin n, A i i = 0)
    (t lam : ℝ) (x p : Fin n → ℝ)
    (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n, ∑ j : Fin n, ctOp A t i j * x j = lam)
    (heq_p : ∀ i : Fin n, ∑ j : Fin n, ctOp A t j i * p j = lam) :
    let G (i j : Fin n) : ℝ := if i = j then 0 else 1 - A i j - A j i
    let d (i : Fin n) : ℝ := p i - x i
    let s : ℝ := ∑ i : Fin n, ∑ j : Fin n, p i * (A i j - A j i) * x j
    (∑ i : Fin n, ∑ j : Fin n, p i * A i j * x j) -
      (1 / 2) * ((∑ i : Fin n, ∑ j : Fin n, p i * G i j * p j) +
                 (∑ i : Fin n, ∑ j : Fin n, x i * G i j * x j)) =
      (lam - 1) + (1 - t) * s / 3 + (∑ i : Fin n, d i ^ 2) / 6 := by
  intro G d s
  have hAT_eq : ∀ u v : Fin n → ℝ,
      ∑ i, ∑ j, u i * A j i * v j = ∑ i, ∑ j, v i * A i j * u j := fun u v => by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring
  have hct_bilin : ∀ u v : Fin n → ℝ,
      ∑ i, ∑ j, u i * ctOp A t i j * v j =
      (∑ i, u i * v i) + (2 + t) * (∑ i, ∑ j, u i * A i j * v j) +
        (1 - t) * (∑ i, ∑ j, u i * A j i * v j) := fun u v => by
    have h1 : ∑ i, ∑ j, u i * (if i = j then (1 : ℝ) else 0) * v j = ∑ i, u i * v i :=
      Finset.sum_congr rfl fun i _ => by simp
    dsimp only [ctOp, Matrix.of_apply]
    have hexp : ∑ i, ∑ j, u i * ((if i = j then 1 else 0) + (2 + t) * A i j + (1 - t) * A j i) * v j =
        (∑ i, ∑ j, u i * (if i = j then (1 : ℝ) else 0) * v j) +
        (2 + t) * (∑ i, ∑ j, u i * A i j * v j) +
        (1 - t) * (∑ i, ∑ j, u i * A j i * v j) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hexp, h1]
  have hpCtx : ∑ i, ∑ j, p i * ctOp A t i j * x j = lam := by
    trans ∑ i, p i * (∑ j, ctOp A t i j * x j)
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · simp_rw [heq_x, ← Finset.sum_mul, hp, one_mul]
  have hxCtx : ∑ i, ∑ j, x i * ctOp A t i j * x j = lam := by
    trans ∑ i, x i * (∑ j, ctOp A t i j * x j)
    · exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    · simp_rw [heq_x, ← Finset.sum_mul, hx, one_mul]
  have hpCtp : ∑ i, ∑ j, p i * ctOp A t i j * p j = lam := by
    rw [show ∑ i, ∑ j, p i * ctOp A t i j * p j = ∑ j, p j * (∑ i, ctOp A t i j * p i) by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
    simp_rw [heq_p, ← Finset.sum_mul, hp, one_mul]
  have hs_eq : s = (∑ i, ∑ j, p i * A i j * x j) - (∑ i, ∑ j, p i * A j i * x j) := by
    dsimp only [s]; simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hpAx : 3 * (∑ i, ∑ j, p i * A i j * x j) = lam - (∑ i, p i * x i) + (1 - t) * s := by
    have hcb := hct_bilin p x
    rw [hpCtx] at hcb
    rw [hs_eq]
    have halg : (2 + t) * (∑ i, ∑ j, p i * A i j * x j) + (1 - t) * (∑ i, ∑ j, p i * A j i * x j) =
        3 * (∑ i, ∑ j, p i * A i j * x j) -
          (1 - t) * ((∑ i, ∑ j, p i * A i j * x j) - (∑ i, ∑ j, p i * A j i * x j)) := by ring
    linarith [hcb, halg]
  have hG_quad : ∀ u : Fin n → ℝ, ∑ i, u i = 1 →
      ∑ i, ∑ j, u i * G i j * u j = 1 - (∑ i, u i * u i) - 2 * (∑ i, ∑ j, u i * A i j * u j) :=
    fun u hu => by
      have hG_ent : ∀ i j : Fin n, G i j = 1 - (if i = j then 1 else 0) - A i j - A j i :=
        fun i j => by
          dsimp only [G]; by_cases h : i = j
          · subst h; simp [hdiag i]
          · simp [h]
      simp_rw [hG_ent]
      have h1 : ∑ i, ∑ j, u i * (1 : ℝ) * u j = 1 := by
        calc ∑ i, ∑ j, u i * (1 : ℝ) * u j
            = ∑ i, u i * (∑ j, u j) := Finset.sum_congr rfl fun i _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ i, u i) * (∑ j, u j) := (Finset.sum_mul Finset.univ u _).symm
          _ = 1 := by rw [hu, mul_one]
      have h2 : ∑ i, ∑ j, u i * (if i = j then (1 : ℝ) else 0) * u j = ∑ i, u i * u i :=
        Finset.sum_congr rfl fun i _ => by simp
      have hexp : ∑ i, ∑ j, u i * (1 - (if i = j then 1 else 0) - A i j - A j i) * u j =
          (∑ i, ∑ j, u i * (1 : ℝ) * u j) -
          (∑ i, ∑ j, u i * (if i = j then (1 : ℝ) else 0) * u j) -
          (∑ i, ∑ j, u i * A i j * u j) -
          (∑ i, ∑ j, u i * A j i * u j) := by
        simp_rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp, h1, h2, hAT_eq u u]; ring
  have hxxA : 3 * (∑ i, ∑ j, x i * A i j * x j) = lam - ∑ i, x i * x i := by
    have hcb := hct_bilin x x
    rw [hxCtx, hAT_eq x x] at hcb
    have halg : (2 + t) * (∑ i, ∑ j, x i * A i j * x j) + (1 - t) * (∑ i, ∑ j, x i * A i j * x j) =
        3 * (∑ i, ∑ j, x i * A i j * x j) := by ring
    linarith [hcb, halg]
  have hppA : 3 * (∑ i, ∑ j, p i * A i j * p j) = lam - ∑ i, p i * p i := by
    have hcb := hct_bilin p p
    rw [hpCtp, hAT_eq p p] at hcb
    have halg : (2 + t) * (∑ i, ∑ j, p i * A i j * p j) + (1 - t) * (∑ i, ∑ j, p i * A i j * p j) =
        3 * (∑ i, ∑ j, p i * A i j * p j) := by ring
    linarith [hcb, halg]
  have hd_sq : ∑ i, d i ^ 2 = (∑ i, p i * p i) + (∑ i, x i * x i) - 2 * (∑ i, p i * x i) := by
    dsimp only [d]; rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [hpAx, hG_quad p hp, hG_quad x hx, hxxA, hppA, hd_sq]

/-- **Astra #3 §3 Exact Bilinear Directed Cubic Identity:**
    Under `C_t x = lam • 1`, `C_tᵀ p = lam • 1` with `1 + 2t ≠ 0`, `m = (x + p) / 2`,
    `d = p - x`, `c_i = m_i + ((1 - t) / 2) (U d)_i`,
    `f_i = d_i / 2 - ((1 - t) / (2 (1 + 2t))) ((I + 3G) d)_i`, and `μ = ∑ m_i c_i`:
    `9 ∑ p_i A_ij m_j A_jk x_k + ∑ m_i f_i² - ∑ m_i (c_i - μ)² = (lam - μ)²`. -/
theorem astra3_bilinear_directed_cubic_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i : Fin n, A i i = 0)
    (t lam : ℝ) (ht : 1 + 2 * t ≠ 0)
    (x p : Fin n → ℝ) (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1)
    (heq_x : ∀ i : Fin n, ∑ j : Fin n, ctOp A t i j * x j = lam)
    (heq_p : ∀ i : Fin n, ∑ j : Fin n, ctOp A t j i * p j = lam) :
    let m (i : Fin n) : ℝ := (x i + p i) / 2
    let d (i : Fin n) : ℝ := p i - x i
    let c (i : Fin n) : ℝ := m i + ((1 - t) / 2) * ∑ j : Fin n, (A i j - A j i) * d j
    let f (i : Fin n) : ℝ := d i / 2 - ((1 - t) / (2 * (1 + 2 * t))) *
      ∑ j : Fin n, onePlus3G A i j * d j
    let μ : ℝ := ∑ i : Fin n, m i * c i
    9 * (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, p i * A i j * m j * A j k * x k) +
      (∑ i : Fin n, m i * f i ^ 2) - (∑ i : Fin n, m i * (c i - μ) ^ 2) =
      (lam - μ) ^ 2 := by
  intro m d c f μ
  have ⟨_, hEq2, _, _, _, _⟩ :=
    neon_thm61_equalizer_split_and_lifted_energy A hdiag t lam ht x p hx hp heq_x heq_p
  dsimp only at hEq2
  have hhm : ∑ i : Fin n, m i = 1 := by
    dsimp only [m]
    rw [show ∑ i, (x i + p i) / 2 = ((∑ i, x i) + (∑ i, p i)) / 2 by
      rw [← Finset.sum_add_distrib, ← Finset.sum_div]]
    rw [hx, hp]; norm_num
  have hUm_eq : ∀ j : Fin n,
      (1 - t) * (∑ k : Fin n, (A j k - A k j) * m k) =
        -((1 - t) / (2 * (1 + 2 * t))) * (∑ k : Fin n, onePlus3G A j k * d k) := fun j => by
    have h := hEq2 j
    have : (∑ k : Fin n, (A j k - A k j) * m k) =
        -(1 / (2 * (1 + 2 * t))) * (∑ k : Fin n, onePlus3G A j k * d k) := by
      have hmul : (1 + 2 * t) * (∑ k, (A j k - A k j) * m k) =
          -(1 / 2) * ∑ k, onePlus3G A j k * d k := h
      field_simp [ht] at hmul ⊢; linarith
    rw [this]; ring
  have hAx_eq : ∀ j : Fin n, 3 * (∑ k : Fin n, A j k * x k) = (lam - c j) + f j := fun j => by
    have hrow := heq_x j
    have hpt : ∀ k : Fin n, ctOp A t j k * x k =
        (if j = k then x k else 0) + 3 * (A j k * x k) - (1 - t) * ((A j k - A k j) * x k) :=
      fun k => by dsimp only [ctOp, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hrow
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrow
    have hxU : (1 - t) * (∑ k, (A j k - A k j) * x k) =
        (1 - t) * (∑ k, (A j k - A k j) * m k) -
          ((1 - t) / 2) * (∑ k, (A j k - A k j) * d k) := by
      have hsub : ∑ k, (A j k - A k j) * x k =
          (∑ k, (A j k - A k j) * m k) - (1 / 2) * (∑ k, (A j k - A k j) * d k) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by dsimp only [m, d]; ring
      rw [hsub]; ring
    have hxf : x j = m j - d j / 2 := by dsimp only [m, d]; ring
    dsimp only [c, f]; linarith [hrow, hxU, hxf, hUm_eq j]
  have hATp_eq : ∀ j : Fin n, 3 * (∑ i : Fin n, p i * A i j) = (lam - c j) - f j := fun j => by
    have hrow := heq_p j
    have hpt : ∀ i : Fin n, ctOp A t i j * p i =
        (if i = j then p i else 0) + 3 * (p i * A i j) + (1 - t) * ((A j i - A i j) * p i) :=
      fun i => by dsimp only [ctOp, Matrix.of_apply]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum] at hrow
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hrow
    have hpU : (1 - t) * (∑ i, (A j i - A i j) * p i) =
        (1 - t) * (∑ i, (A j i - A i j) * m i) +
          ((1 - t) / 2) * (∑ i, (A j i - A i j) * d i) := by
      have hadd : ∑ i, (A j i - A i j) * p i =
          (∑ i, (A j i - A i j) * m i) + (1 / 2) * (∑ i, (A j i - A i j) * d i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by dsimp only [m, d]; ring
      rw [hadd]; ring
    have hpf : p j = m j + d j / 2 := by dsimp only [m, d]; ring
    dsimp only [c, f]; linarith [hrow, hpU, hpf, hUm_eq j]
  have hcubic : 9 * (∑ i, ∑ j, ∑ k, p i * A i j * m j * A j k * x k) =
      ∑ j, m j * ((3 * ∑ i, p i * A i j) * (3 * ∑ k, A j k * x k)) := by
    have hswap : ∑ i, ∑ j, ∑ k, p i * A i j * m j * A j k * x k =
        ∑ j, m j * ((∑ i, p i * A i j) * (∑ k, A j k * x k)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hswap, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcubic]
  simp_rw [hATp_eq, hAx_eq]
  have hvar : ∑ j, m j * (c j - μ) ^ 2 = (∑ j, m j * (lam - c j) ^ 2) - (lam - μ) ^ 2 := by
    have hpt : ∀ j, m j * (lam - c j) ^ 2 - m j * (c j - μ) ^ 2 =
        (lam - μ) ^ 2 * m j - 2 * (lam - μ) * (m j * (c j - μ)) := fun j => by ring
    have hdiff : (∑ j, m j * (lam - c j) ^ 2) - (∑ j, m j * (c j - μ) ^ 2) =
        (lam - μ) ^ 2 * (∑ j, m j) - 2 * (lam - μ) * (∑ j, m j * (c j - μ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => hpt j
    have hcent : ∑ j, m j * (c j - μ) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hhm, one_mul]; dsimp only [μ]; ring
    rw [hhm, hcent] at hdiff; linarith
  have hsq : ∑ j, m j * (((lam - c j) - f j) * ((lam - c j) + f j)) =
      (∑ j, m j * (lam - c j) ^ 2) - (∑ j, m j * f j ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith [hsq, hvar]

/-! ### Part 3 — Neon #1 Thm 68A & Thm 72A Signless-Laplacian Defect Identities -/

/-- **Exact Signless-Laplacian Residual Identity (`Neon #1 Thm 68A`):**
    For every binary symmetric zero-diagonal gap kernel `(G, x)` (`G i j ∈ {0, 1}`),
    the linkwise Signless-Laplacian trace `τ_SL = ∑ k i j, x_k x_i x_j Woff_ki Woff_kj G_ij`
    equals `g - 2 (g² + σ²) + Z`. -/
theorem signless_laplacian_exact_residual {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hG : IsGapKernel G x) (hbin : ∀ i j : Fin n, G i j = 0 ∨ G i j = 1) :
    ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      x k * x i * x j * Woff G k i * Woff G k j * G i j =
      meanGapG G x - 2 * (meanGapG G x ^ 2 + gapVarG G x) + gapTripleG G x := by
  have hpt : ∀ k i j : Fin n,
      Woff G k i * Woff G k j * G i j = (1 - G k i) * (1 - G k j) * G i j := fun k i j => by
    unfold Woff
    by_cases hki : k = i
    · subst hki; rw [hG.diag_zero k]
      rcases hbin k j with h0 | h1
      · simp [h0]
      · simp [h1]
    · by_cases hkj : k = j
      · subst hkj; rw [hG.diag_zero k]
        rcases hbin i k with h0 | h1
        · simp [hki, h0]
        · rw [hG.symm i k, h1]; simp [hki]
      · simp [hki, hkj]
  have heq : ∑ k, ∑ i, ∑ j, x k * x i * x j * Woff G k i * Woff G k j * G i j =
      ∑ k, ∑ i, ∑ j, x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by
        have h := hpt k i j
        calc x k * x i * x j * Woff G k i * Woff G k j * G i j
            = x k * x i * x j * (Woff G k i * Woff G k j * G i j) := by ring
          _ = x k * x i * x j * ((1 - G k i) * (1 - G k j) * G i j) := by rw [h]
          _ = x k * x i * x j * G i j * (1 - G k i) * (1 - G k j) := by ring
  rw [heq, trWWG_eq hG]; ring

/-- **Universal `2 / 3` Weighted Signless-Laplacian Defect Bound (`Neon #1 Thm 72A`):**
    For every symmetric weighted graph `(H, x)` with `0 ≤ H i j ≤ 1`, `H i i = 0`, `x ≥ 0`,
    `∑_j H v j * x j ≤ d_max` (`0 < d_max`), and any unit vectors `u : Fin n → Fin r → ℝ`:
    `(2 / (3 * d_max)) * ∑ x_i x_j x_k H_ij H_jk H_ki ≤ ∑_{i < j} x_i x_j H_ij ‖u_i + u_j‖²`. -/
theorem sl_defect_two_thirds_bound {n r : ℕ}
    (H : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (dmax : ℝ)
    (hH_sym : ∀ i j : Fin n, H j i = H i j)
    (hH_nn : ∀ i j : Fin n, 0 ≤ H i j)
    (hH_le_one : ∀ i j : Fin n, H i j ≤ 1)
    (hH_diag : ∀ i : Fin n, H i i = 0)
    (hx_nn : ∀ i : Fin n, 0 ≤ x i)
    (hd_le : ∀ v : Fin n, ∑ j : Fin n, H v j * x j ≤ dmax)
    (hdmax_pos : 0 < dmax)
    (u : Fin n → (Fin r → ℝ))
    (hu_unit : ∀ i : Fin n, dotV (u i) (u i) = 1) :
    (2 / (3 * dmax)) *
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * H i j * H j k * H k i) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j then x i * x j * H i j * dotV (fun t => u i t + u j t) (fun t => u i t + u j t)
        else 0 := by
  let dv (v : Fin n) : ℝ := ∑ i : Fin n, H v i * x i
  let Zv (v : Fin n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, x i * x j * H v i * H v j * H i j
  let normAdd (i j : Fin n) : ℝ := dotV (fun t => u i t + u j t) (fun t => u i t + u j t)
  have hnormAdd_eq : ∀ i j : Fin n, normAdd i j = 2 + 2 * dotV (u i) (u j) := fun i j => by
    dsimp only [normAdd, dotV]
    have hexp : ∑ t : Fin r, (u i t + u j t) * (u i t + u j t) =
        (∑ t, u i t * u i t) + (∑ t, u j t * u j t) + 2 * (∑ t, u i t * u j t) := by
      rw [Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hi := hu_unit i; have hj := hu_unit j; dsimp only [dotV] at hi hj
    linarith [hexp, hi, hj]
  have hnormAdd_le : ∀ i j : Fin n, normAdd i j ≤ 4 := fun i j => by
    have hdiff_nn : 0 ≤ dotV (fun t => u i t - u j t) (fun t => u i t - u j t) :=
      Finset.sum_nonneg fun t _ => mul_self_nonneg _
    have hpar : normAdd i j + dotV (fun t => u i t - u j t) (fun t => u i t - u j t) = 4 := by
      dsimp only [normAdd, dotV]
      have hexp : ∑ t : Fin r, (u i t + u j t) * (u i t + u j t) +
          ∑ t : Fin r, (u i t - u j t) * (u i t - u j t) =
          2 * (∑ t, u i t * u i t) + 2 * (∑ t, u j t * u j t) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hi := hu_unit i; have hj := hu_unit j; dsimp only [dotV] at hi hj
      linarith [hexp, hi, hj]
    linarith
  have hv_ineq : ∀ v : Fin n,
      4 * Zv v ≤
        2 * dv v * (∑ i : Fin n, x i * H v i * normAdd v i) +
        (∑ i : Fin n, ∑ j : Fin n, x i * x j * H v i * H v j * H i j * normAdd i j) := fun v => by
    have hsq_nn : 0 ≤ 2 * dotV
        (fun t => ∑ i : Fin n, x i * H v i * (u v t + u i t))
        (fun t => ∑ i : Fin n, x i * H v i * (u v t + u i t)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hdot_expand : dotV
        (fun t => ∑ i : Fin n, x i * H v i * (u v t + u i t))
        (fun t => ∑ i : Fin n, x i * H v i * (u v t + u i t)) =
        ∑ i, ∑ j, x i * x j * H v i * H v j * dotV (fun t => u v t + u i t) (fun t => u v t + u j t) := by
      dsimp only [dotV]
      have h1 : ∀ t : Fin r,
          (∑ i, x i * H v i * (u v t + u i t)) * (∑ j, x j * H v j * (u v t + u j t)) =
          ∑ i, ∑ j, x i * x j * H v i * H v j * ((u v t + u i t) * (u v t + u j t)) := fun t => by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    have hpair : ∀ i j : Fin n,
        2 * dotV (fun t => u v t + u i t) (fun t => u v t + u j t) =
        normAdd v i + normAdd v j + normAdd i j - 4 := fun i j => by
      have hdot : dotV (fun t => u v t + u i t) (fun t => u v t + u j t) =
          dotV (u v) (u v) + dotV (u v) (u i) + dotV (u v) (u j) + dotV (u i) (u j) := by
        dsimp only [dotV]; simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdot, hu_unit v, hnormAdd_eq v i, hnormAdd_eq v j, hnormAdd_eq i j]; ring
    have hexp : 2 * dotV
        (fun t => ∑ i : Fin n, x i * H v i * (u v t + u i t))
        (fun t => ∑ i : Fin n, x i * H v i * (u v t + u i t)) =
        2 * dv v * (∑ i, x i * H v i * normAdd v i) +
        (∑ i, ∑ j, x i * x j * H v i * H v j * normAdd i j) -
        4 * dv v ^ 2 := by
      rw [hdot_expand, Finset.mul_sum]
      have hpt : ∑ i, 2 * ∑ j, x i * x j * H v i * H v j *
            dotV (fun t => u v t + u i t) (fun t => u v t + u j t) =
          ∑ i, ∑ j, x i * x j * H v i * H v j * (normAdd v i + normAdd v j + normAdd i j - 4) :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
            calc 2 * (x i * x j * H v i * H v j *
                    dotV (fun t => u v t + u i t) (fun t => u v t + u j t))
                = x i * x j * H v i * H v j *
                    (2 * dotV (fun t => u v t + u i t) (fun t => u v t + u j t)) := by ring
              _ = x i * x j * H v i * H v j * (normAdd v i + normAdd v j + normAdd i j - 4) := by
                    rw [hpair i j]
      rw [hpt]
      have hsum_d : ∑ i, x i * H v i = dv v := by
        dsimp only [dv]; exact Finset.sum_congr rfl fun _ _ => by ring
      have ht1 : ∑ i, ∑ j, x i * x j * H v i * H v j * normAdd v i =
          dv v * ∑ i, x i * H v i * normAdd v i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by
          rw [← hsum_d, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      have ht2 : ∑ i, ∑ j, x i * x j * H v i * H v j * normAdd v j =
          dv v * ∑ i, x i * H v i * normAdd v i := by
        rw [Finset.sum_comm, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
          rw [← hsum_d, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      have ht4 : ∑ i, ∑ j, x i * x j * H v i * H v j * 4 = 4 * dv v ^ 2 := by
        have hsqd : ∑ i, ∑ j, x i * x j * H v i * H v j = dv v ^ 2 := by
          rw [← hsum_d, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [← hsqd, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hsplit : ∑ i, ∑ j, x i * x j * H v i * H v j *
            (normAdd v i + normAdd v j + normAdd i j - 4) =
          (∑ i, ∑ j, x i * x j * H v i * H v j * normAdd v i) +
          (∑ i, ∑ j, x i * x j * H v i * H v j * normAdd v j) +
          (∑ i, ∑ j, x i * x j * H v i * H v j * normAdd i j) -
          (∑ i, ∑ j, x i * x j * H v i * H v j * 4) := by
        simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hsplit, ht1, ht2, ht4]; ring
    have hcomp : ∑ i, ∑ j, x i * x j * H v i * H v j * normAdd i j ≤
        (∑ i, ∑ j, x i * x j * H v i * H v j * H i j * normAdd i j) + 4 * (dv v ^ 2 - Zv v) := by
      have hnon : ∑ i, ∑ j, x i * x j * H v i * H v j * (1 - H i j) * normAdd i j ≤
          ∑ i, ∑ j, x i * x j * H v i * H v j * (1 - H i j) * 4 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hnormAdd_le i j)
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hx_nn i) (hx_nn j)) (hH_nn v i)) (hH_nn v j))
              (sub_nonneg.mpr (hH_le_one i j)))
      have hL : ∑ i, ∑ j, x i * x j * H v i * H v j * normAdd i j =
          (∑ i, ∑ j, x i * x j * H v i * H v j * H i j * normAdd i j) +
          (∑ i, ∑ j, x i * x j * H v i * H v j * (1 - H i j) * normAdd i j) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hR : ∑ i, ∑ j, x i * x j * H v i * H v j * (1 - H i j) * 4 = 4 * (dv v ^ 2 - Zv v) := by
        have hsqd : ∑ i, ∑ j, x i * x j * H v i * H v j = dv v ^ 2 := by
          have hsum_d : ∑ i, x i * H v i = dv v := Finset.sum_congr rfl fun _ _ => by ring
          rw [← hsum_d, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        have hsub : ∑ i, ∑ j, x i * x j * H v i * H v j * (1 - H i j) * 4 =
            4 * ((∑ i, ∑ j, x i * x j * H v i * H v j) - Zv v) := by
          dsimp only [Zv]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hsub, hsqd]
      linarith [hnon, hL, hR]
    linarith [hsq_nn, hexp, hcomp]
  have hsum_v : 4 * (∑ i, ∑ j, ∑ k, x i * x j * x k * H i j * H j k * H k i) ≤
      (3 * dmax) * (∑ i, ∑ j, x i * x j * H i j * normAdd i j) := by
    have hZ_eq : ∑ v, x v * Zv v =
        ∑ i, ∑ j, ∑ k, x i * x j * x k * H i j * H j k * H k i := by
      dsimp only [Zv]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by
        rw [hH_sym j v]; ring
    have h1 : ∑ v, x v * (2 * dv v * (∑ i, x i * H v i * normAdd v i)) ≤
        (2 * dmax) * (∑ i, ∑ j, x i * x j * H i j * normAdd i j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ => ?_
      have hnn : 0 ≤ x v * ∑ i, x i * H v i * normAdd v i :=
        mul_nonneg (hx_nn v) (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (hx_nn i) (hH_nn v i))
            (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
      have hle : dv v ≤ dmax := hd_le v
      calc x v * (2 * dv v * ∑ i, x i * H v i * normAdd v i)
          = (2 * dv v) * (x v * ∑ i, x i * H v i * normAdd v i) := by ring
        _ ≤ (2 * dmax) * (x v * ∑ i, x i * H v i * normAdd v i) :=
              mul_le_mul_of_nonneg_right (by linarith) hnn
        _ = 2 * dmax * ∑ i, x v * x i * H v i * normAdd v i := by
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∑ v, x v * (∑ i, ∑ j, x i * x j * H v i * H v j * H i j * normAdd i j) ≤
        dmax * (∑ i, ∑ j, x i * x j * H i j * normAdd i j) := by
      have hswap : ∑ v, x v * (∑ i, ∑ j, x i * x j * H v i * H v j * H i j * normAdd i j) =
          ∑ i, ∑ j, x i * x j * H i j * normAdd i j * (∑ v, x v * H v i * H v j) := by
        calc ∑ v, x v * (∑ i, ∑ j, x i * x j * H v i * H v j * H i j * normAdd i j)
            = ∑ v, ∑ i, ∑ j, x v * (x i * x j * H v i * H v j * H i j * normAdd i j) :=
                Finset.sum_congr rfl fun v _ => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
          _ = ∑ i, ∑ j, ∑ v, x v * (x i * x j * H v i * H v j * H i j * normAdd i j) := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hq_le : ∑ v, x v * H v i * H v j ≤ dmax :=
        calc ∑ v, x v * H v i * H v j
            ≤ ∑ v, H i v * x v := Finset.sum_le_sum fun v _ =>
                calc x v * H v i * H v j
                    ≤ x v * H v i * 1 :=
                        mul_le_mul_of_nonneg_left (hH_le_one v j) (mul_nonneg (hx_nn v) (hH_nn v i))
                  _ = H i v * x v := by rw [hH_sym i v]; ring
          _ ≤ dmax := hd_le i
      have hnn : 0 ≤ x i * x j * H i j * normAdd i j :=
        mul_nonneg (mul_nonneg (mul_nonneg (hx_nn i) (hx_nn j)) (hH_nn i j))
          (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      calc x i * x j * H i j * normAdd i j * (∑ v, x v * H v i * H v j)
          ≤ x i * x j * H i j * normAdd i j * dmax := mul_le_mul_of_nonneg_left hq_le hnn
        _ = dmax * (x i * x j * H i j * normAdd i j) := by ring
    have hsv := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hv_ineq v) (hx_nn v)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsv
    have hL : ∑ v, x v * (4 * Zv v) = 4 * ∑ v, x v * Zv v := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hsv, hL, hZ_eq, h1, h2]
  have hhalf : ∑ i, ∑ j, x i * x j * H i j * normAdd i j =
      2 * ∑ i, ∑ j, if i < j then x i * x j * H i j * normAdd i j else 0 := by
    have hsym_term : ∀ i j : Fin n,
        x j * x i * H j i * normAdd j i = x i * x j * H i j * normAdd i j := fun i j => by
      have hna : normAdd j i = normAdd i j := by
        dsimp only [normAdd, dotV]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hH_sym i j, hna]; ring
    have hgt : ∑ i, ∑ j, (if j < i then x i * x j * H i j * normAdd i j else 0) =
        ∑ i, ∑ j, if i < j then x i * x j * H i j * normAdd i j else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : i < j <;> simp [h, hsym_term]
    have hpart : ∑ i, ∑ j, x i * x j * H i j * normAdd i j =
        (∑ i, ∑ j, if i < j then x i * x j * H i j * normAdd i j else 0) +
        (∑ i, ∑ j, if j < i then x i * x j * H i j * normAdd i j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rcases lt_trichotomy i j with h | h | h
        · simp [h, not_lt.mpr (le_of_lt h)]
        · subst h; simp [hH_diag i]
        · simp [h, not_lt.mpr (le_of_lt h)]
    linarith [hpart, hgt]
  rw [hhalf] at hsum_v
  have hmul_div : (2 / (3 * dmax)) *
      (∑ i, ∑ j, ∑ k, x i * x j * x k * H i j * H j k * H k i) =
      (4 * ∑ i, ∑ j, ∑ k, x i * x j * x k * H i j * H j k * H k i) / (6 * dmax) := by
    field_simp [ne_of_gt hdmax_pos]; ring
  rw [hmul_div, div_le_iff₀ (by positivity)]
  linarith [hsum_v]

/-! ==========================================================================
    §5.8. Saturated Gap-Product Identity, Mod-3 Non-Singularity, Sharp Coupling
          Margin, Pruning-Slack Lock, Regular-Core Region, & KL Closure
    ========================================================================== -/

/-! ### Part 1 — Exact Saturated Gap-Product Identity & Goal-2 Reduction (`astra_geom` §8.1) -/

/-- Gap neighborhood `G_i` of vertex `i`: all vertices `j ≠ i` with no arc in either direction. -/
def OrientedDigraph.gapNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j => j ≠ i ∧ D.adj i j = false ∧ D.adj j i = false

/-- Exact vertex-partition sum `p_i + p(O_i) + p(I_i) + p(G_i) = ∑_k p_k`. -/
lemma gapNbrs_partition_sum {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ) (i : Fin n) :
    p i + (∑ j ∈ D.outNbrs i, p j) + (∑ j ∈ D.inNbrs i, p j) + (∑ j ∈ D.gapNbrs i, p j) =
    ∑ k : Fin n, p k := by
  have hOI : Disjoint (D.outNbrs i) (D.inNbrs i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2
      rw [D.antisymm i j h1] at h2; exact Bool.false_ne_true h2
  have hOG : Disjoint (D.outNbrs i) (D.gapNbrs i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2.2.1
      rw [h1] at h2; cases h2
  have hIG : Disjoint (D.inNbrs i) (D.gapNbrs i) :=
    Finset.disjoint_left.mpr fun j hj1 hj2 => by
      have h1 := (Finset.mem_filter.mp hj1).2
      have h2 := (Finset.mem_filter.mp hj2).2.2.2
      rw [h1] at h2; cases h2
  have hi_not : i ∉ D.outNbrs i ∪ D.inNbrs i ∪ D.gapNbrs i := by
    intro hi
    simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
      OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rcases hi with (h1 | h2) | h3
    · rw [D.irrefl i] at h1; exact Bool.false_ne_true h1
    · rw [D.irrefl i] at h2; exact Bool.false_ne_true h2
    · exact h3.1 rfl
  have huniv : insert i (D.outNbrs i ∪ D.inNbrs i ∪ D.gapNbrs i) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_union, OrientedDigraph.outNbrs,
      OrientedDigraph.inNbrs, OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    by_cases hji : j = i
    · exact Or.inl hji
    · right
      by_cases hij : D.adj i j = true
      · exact Or.inl (Or.inl hij)
      · by_cases hji_a : D.adj j i = true
        · exact Or.inl (Or.inr hji_a)
        · exact Or.inr ⟨hji, Bool.eq_false_iff.mpr hij, Bool.eq_false_iff.mpr hji_a⟩
  calc p i + (∑ j ∈ D.outNbrs i, p j) + (∑ j ∈ D.inNbrs i, p j) + (∑ j ∈ D.gapNbrs i, p j)
      = ∑ j ∈ insert i (D.outNbrs i ∪ D.inNbrs i ∪ D.gapNbrs i), p j := by
          rw [Finset.sum_insert hi_not,
              Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hOG, hIG⟩),
              Finset.sum_union hOI]
          ring
    _ = ∑ k : Fin n, p k := by rw [huniv]

/-- **Exact Gap-Product Identity (`astra_geom` §8.1 Eq. (6)):**
    For every oriented digraph `D`, arbitrary weight vector `p`, and vertex `i`,
    with `K_i = 3 d_i + p_i - ∑ p`:
    `K_i = 2 d_i - l_i - g_i` and `4 (d_i² - l_i g_i) = K_i (2 d_i + l_i + g_i) + (l_i - g_i)²`. -/
theorem gap_product_exact_identity {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ) (i : Fin n) :
    let d := ∑ j ∈ D.outNbrs i, p j
    let l := ∑ j ∈ D.inNbrs i, p j
    let g := ∑ j ∈ D.gapNbrs i, p j
    let P := ∑ k : Fin n, p k
    let K := 3 * d + p i - P
    K = 2 * d - l - g ∧
    4 * (d ^ 2 - l * g) = K * (2 * d + l + g) + (l - g) ^ 2 := by
  intro d l g P K
  have hpart : p i + d + l + g = P := gapNbrs_partition_sum D p i
  have hK : K = 2 * d - l - g := by dsimp only [K]; linarith
  exact ⟨hK, by rw [hK]; ring⟩

/-- **Saturation Set Equality (`astra_geom` §8.1):**
    At triangle-free saturation (`IsSaturatedTF D`), the strict second out-neighborhood
    equals the full gap neighborhood: `S_i = G_i` for every vertex `i`. -/
theorem isSaturatedTF_secondOutNbrs_eq_gapNbrs {n : ℕ} {D : OrientedDigraph n}
    (_hfree : ¬D.hasDirectedTriangle) (hSat : IsSaturatedTF D) (i : Fin n) :
    D.secondOutNbrs i = D.gapNbrs i := by
  ext k
  constructor
  · intro hk
    simp only [OrientedDigraph.secondOutNbrs, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
      Finset.mem_filter, Finset.mem_univ, true_and] at hk
    simp only [OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hk.1, Bool.eq_false_iff.mpr hk.2.1, Bool.eq_false_iff.mpr hk.2.2.1⟩
  · intro hk
    simp only [OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact hSat i k hk.1.symm hk.2.1 hk.2.2

/-- A vertex with `d_i² ≤ l_i g_i` under nonnegative weights necessarily obeys `3 d_i + p_i ≤ ∑ p`. -/
theorem gap_product_le_implies_row_le {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ)
    (hp_nn : ∀ k : Fin n, 0 ≤ p k) (i : Fin n)
    (hgp : (∑ j ∈ D.outNbrs i, p j) ^ 2 ≤
      (∑ j ∈ D.inNbrs i, p j) * (∑ j ∈ D.gapNbrs i, p j)) :
    3 * (∑ j ∈ D.outNbrs i, p j) + p i ≤ ∑ k : Fin n, p k := by
  obtain ⟨hK, hid⟩ := gap_product_exact_identity D p i
  set d := ∑ j ∈ D.outNbrs i, p j
  set l := ∑ j ∈ D.inNbrs i, p j
  set g := ∑ j ∈ D.gapNbrs i, p j
  set P := ∑ k : Fin n, p k
  set K := 3 * d + p i - P
  have hd_nn : 0 ≤ d := Finset.sum_nonneg fun j _ => hp_nn j
  have hl_nn : 0 ≤ l := Finset.sum_nonneg fun j _ => hp_nn j
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun j _ => hp_nn j
  have hK_le : K ≤ 0 := by
    by_cases hsum0 : 2 * d + l + g = 0
    · linarith
    · have hpos : 0 < 2 * d + l + g := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
      have hmul : K * (2 * d + l + g) ≤ 0 := by nlinarith [hid, hgp, sq_nonneg (l - g)]
      nlinarith
  linarith

/-- **Saturated Gap-Product Goal-2 Reduction (`astra_geom` §8.1):**
    Proving `∃ i, d_i² ≤ l_i g_i` on every `SaturatedPrimeMinimalCH3CE` implies `LiteralCH3`. -/
theorem saturated_gap_product_implies_literal_CH3
    (hgp : ∀ (n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ),
      SaturatedPrimeMinimalCH3CE n D p →
      ∃ i : Fin n,
        (∑ j ∈ D.outNbrs i, p j) ^ 2 ≤
          (∑ j ∈ D.inNbrs i, p j) * (∑ j ∈ D.gapNbrs i, p j)) :
    LiteralCH3 := by
  refine no_saturated_prime_minimal_CH3_CE_implies_literal_CH3 ?_
  intro n D p hsp
  obtain ⟨i, hi⟩ := hgp n D p hsp
  have hle := gap_product_le_implies_row_le D p (fun k => le_of_lt (hsp.1.1.2.2.1 k)) i hi
  have hrow := hsp.1.1.2.2.2.1 i
  have hP_lt := hsp.1.1.2.2.2.2
  linarith

/-- **Strict Gap-Product Failure on Every Vertex of a `SaturatedPrimeMinimalCH3CE`:**
    Every vertex `i` satisfies `l_i g_i < d_i²` and
    `4 (d_i² - l_i g_i) = K_i (2 d_i + l_i + g_i) + (l_i - g_i)² > 0`. -/
theorem saturated_prime_minimal_CE_strict_gap_product {n : ℕ}
    {D : OrientedDigraph n} {p : Fin n → ℝ}
    (hMin : MinimalWeightedCH3CE n D p) (_hSat : IsSaturatedTF D) :
    ∀ i : Fin n,
      let d := ∑ j ∈ D.outNbrs i, p j
      let l := ∑ j ∈ D.inNbrs i, p j
      let g := ∑ j ∈ D.gapNbrs i, p j
      let P := ∑ k : Fin n, p k
      let K := 3 * d + p i - P
      l * g < d ^ 2 ∧
      4 * (d ^ 2 - l * g) = K * (2 * d + l + g) + (l - g) ^ 2 ∧
      0 < 4 * (d ^ 2 - l * g) := by
  intro i d l g P K
  obtain ⟨_, _, hp, hrow, hP_lt⟩ := hMin.1
  obtain ⟨_, hid⟩ := gap_product_exact_identity D p i
  have hK_pos : 0 < K := by dsimp only [K]; linarith [hrow i, hP_lt]
  have hpi_le_P : p i ≤ P :=
    Finset.single_le_sum (fun k _ => le_of_lt (hp k)) (Finset.mem_univ i)
  have hd_pos : 0 < d := by linarith [hrow i, hpi_le_P, hP_lt]
  have hl_nn : 0 ≤ l := Finset.sum_nonneg fun j _ => le_of_lt (hp j)
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun j _ => le_of_lt (hp j)
  have hpos : 0 < 4 * (d ^ 2 - l * g) := by nlinarith [hid, hK_pos, hd_pos, hl_nn, hg_nn, sq_nonneg (l - g)]
  exact ⟨by linarith, hid, hpos⟩

/-- **Tight-Row Gap-Product Identity (`astra_geom` §8.1):**
    At any tight row `3 d_i + p_i = ∑ p` (`K_i = 0`),
    `4 (d_i² - l_i g_i) = (l_i - g_i)²`, `l_i - g_i = 2 (l_i - d_i)`,
    and `d_i² - l_i g_i = (l_i - d_i)² ≥ 0` with equality iff `l_i = d_i`. -/
theorem tight_row_gap_product_eq_sq_imbal {n : ℕ} (D : OrientedDigraph n) (p : Fin n → ℝ)
    (i : Fin n) (hK : 3 * (∑ j ∈ D.outNbrs i, p j) + p i = ∑ k : Fin n, p k) :
    let d := ∑ j ∈ D.outNbrs i, p j
    let l := ∑ j ∈ D.inNbrs i, p j
    let g := ∑ j ∈ D.gapNbrs i, p j
    4 * (d ^ 2 - l * g) = (l - g) ^ 2 ∧
    l - g = 2 * (l - d) ∧
    d ^ 2 - l * g = (l - d) ^ 2 ∧
    0 ≤ d ^ 2 - l * g ∧
    (d ^ 2 - l * g = 0 ↔ l = d) := by
  intro d l g
  obtain ⟨hKeq, hid⟩ := gap_product_exact_identity D p i
  have hK0 : 3 * d + p i - ∑ k : Fin n, p k = 0 := sub_eq_zero.mpr hK
  have h1 : 4 * (d ^ 2 - l * g) = (l - g) ^ 2 := by rw [hK0] at hid; linarith
  have h2 : l - g = 2 * (l - d) := by linarith
  have h3 : d ^ 2 - l * g = (l - d) ^ 2 := by
    have : 4 * (d ^ 2 - l * g) = 4 * (l - d) ^ 2 := by rw [h1, h2]; ring
    linarith
  have h4 : 0 ≤ d ^ 2 - l * g := by rw [h3]; exact sq_nonneg (l - d)
  have h5 : d ^ 2 - l * g = 0 ↔ l = d := by rw [h3, sq_eq_zero_iff, sub_eq_zero]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Part 2 — Mod-3 Non-Singularity of `I + 3 A` (`astra_skew_oai` §7 & `astra_geom` §8.1) -/

/-- For every integer matrix `M`, `det(I + 3 M) ≡ 1 (mod 3)`. -/
theorem det_one_add_three_smul_int_mod_three {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (1 + (3 : ℤ) • M).det % 3 = 1 := by
  let f : ℤ →+* ZMod 3 := Int.castRingHom (ZMod 3)
  have hmap : f.mapMatrix (1 + (3 : ℤ) • M) = (1 : Matrix (Fin n) (Fin n) (ZMod 3)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
    have h3 : f 3 = 0 := by show ((3 : ℤ) : ZMod 3) = 0; decide
    rw [h3, zero_mul, add_zero]
    split_ifs <;> simp
  have hdet : (((1 + (3 : ℤ) • M).det : ℤ) : ZMod 3) = 1 := by
    have h := f.map_det (1 + (3 : ℤ) • M)
    rw [hmap, Matrix.det_one] at h
    simpa [f] using h
  have hdvd : ((3 : ℕ) : ℤ) ∣ (1 + (3 : ℤ) • M).det - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hdet, sub_self]
  obtain ⟨q, hq⟩ := hdvd
  omega

/-- For every integer matrix `M`, `I + 3 M` has nonzero real determinant (universally invertible). -/
theorem det_one_add_three_smul_real_ne_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hmap : f.mapMatrix (1 + (3 : ℤ) • M) =
      (1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul, map_ofNat]
    split_ifs <;> simp [f]
  have hdet : ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • M.map (Int.cast : ℤ → ℝ)).det =
      ((1 + (3 : ℤ) • M).det : ℝ) := by
    rw [← hmap]
    exact (f.map_det (1 + (3 : ℤ) • M)).symm
  rw [hdet]
  intro h0
  have h0_int : (1 + (3 : ℤ) • M).det = 0 := Int.cast_eq_zero.mp h0
  have hmod := det_one_add_three_smul_int_mod_three M
  rw [h0_int] at hmod
  norm_num at hmod

/-- For every finite oriented digraph `D`, `I + 3 A` has nonzero real determinant. -/
theorem det_one_add_three_adjMat_ne_zero {n : ℕ} (D : OrientedDigraph n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • D.adjMat).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if D.adj i j = true then 1 else 0
  have hEq : D.adjMat = M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [OrientedDigraph.adjMat, M, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [hEq]
  exact det_one_add_three_smul_real_ne_zero M

/-! ### Part 3 — Exact Coupling Matrix Identities, Trace Margin Bound (`neon_ch3_proof` Thm 2),
          and Pruning-Slack Lock (`neon_ch3_proof` Thm 1) -/

/-- **Exact Coupling-Matrix Trace Identity (`neon_ch3_proof` Thm 2(3)):**
    If `(C_t - J) Π = (lam - 1) I` with row/column sums `Π 1 = x`, `∑ x = 1`, then
    `(2 + t) ∑_{i,j} A_{ij} Π_{ji} + (1 - t) ∑_{i,j} A_{ji} Π_{ji} + tr(Π) = 1 + n (lam - 1)`. -/
theorem coupling_matrix_trace_identity {n : ℕ} (D : OrientedDigraph n)
    (t lam : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hinv : (ctOp D.adjMat t - Matrix.of fun _ _ => (1 : ℝ)) * P =
      (lam - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (2 + t) * (∑ i : Fin n, ∑ j : Fin n, D.adjMat i j * P j i) +
      (1 - t) * (∑ i : Fin n, ∑ j : Fin n, D.adjMat j i * P j i) + P.trace =
    1 + (n : ℝ) * (lam - 1) := by
  have htr := congrArg Matrix.trace hinv
  have hrhs : ((lam - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) * (lam - 1) := by
    simp [Matrix.trace, Matrix.diag]; ring
  rw [hrhs] at htr
  have hsum_swap : ∑ i : Fin n, ∑ j : Fin n, P j i = 1 := by
    rw [Finset.sum_comm]; exact hsum
  have hdiag_sum : ∑ i : Fin n, ∑ j : Fin n,
      (if i = j then (1 : ℝ) else 0) * P j i = ∑ i : Fin n, P i i :=
    Finset.sum_congr rfl fun i _ => by simp
  have hlhs : ((ctOp D.adjMat t - Matrix.of fun _ _ => (1 : ℝ)) * P).trace =
      P.trace + (2 + t) * (∑ i : Fin n, ∑ j : Fin n, D.adjMat i j * P j i) +
      (1 - t) * (∑ i : Fin n, ∑ j : Fin n, D.adjMat j i * P j i) -
      ∑ i : Fin n, ∑ j : Fin n, P j i := by
    dsimp only [Matrix.trace, Matrix.diag]
    simp only [Matrix.mul_apply, Matrix.sub_apply, ctOp, Matrix.of_apply]
    rw [← hdiag_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hsum_swap] at htr
  linarith

/-- **Sharp Finite-Order Coupling Margin Bound (`neon_ch3_proof` Thm 2(3)):**
    For any `n > 0`, `t ≥ -1 / 2`, nonnegative coupling matrix `P ≥ 0` with `∑_{i,j} P_{ij} = 1`,
    and `(C_t - J) P = (lam - 1) I`:
    `lam ≤ 1 + (1 + t) * (1 - tr P) / n ≤ 1 + (1 + t) / n`. -/
theorem coupling_matrix_lambda_bound {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (t lam : ℝ) (ht : -1 / 2 ≤ t) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hinv : (ctOp D.adjMat t - Matrix.of fun _ _ => (1 : ℝ)) * P =
      (lam - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    lam ≤ 1 + (1 + t) * (1 - P.trace) / (n : ℝ) ∧
    1 + (1 + t) * (1 - P.trace) / (n : ℝ) ≤ 1 + (1 + t) / (n : ℝ) := by
  have htr_id := coupling_matrix_trace_identity D t lam P hsum hinv
  have hsum_swap : ∑ i : Fin n, ∑ j : Fin n, P j i = 1 := by
    rw [Finset.sum_comm]; exact hsum
  have hoff_sum : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * P j i =
      1 - P.trace := by
    have hsplit : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else 1) * P j i +
        P.trace = ∑ i : Fin n, ∑ j : Fin n, P j i := by
      have hdiag : P.trace = ∑ i : Fin n, ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * P j i :=
        (Finset.sum_congr rfl fun i _ => by simp [Matrix.diag]).symm
      rw [hdiag]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        split_ifs <;> ring
    linarith [hsplit, hsum_swap]
  have hbound : (2 + t) * (∑ i : Fin n, ∑ j : Fin n, D.adjMat i j * P j i) +
      (1 - t) * (∑ i : Fin n, ∑ j : Fin n, D.adjMat j i * P j i) ≤
      (2 + t) * (1 - P.trace) := by
    rw [← hoff_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcoeff : (2 + t) * D.adjMat i j + (1 - t) * D.adjMat j i ≤
        (2 + t) * (if i = j then (0 : ℝ) else 1) := by
      by_cases hij : i = j
      · subst hij; simp [D.adjMat_diag i]
      · simp only [hij, ↓reduceIte, mul_one]
        have h1 := D.adjMat_nonneg i j
        have h2 := D.adjMat_nonneg j i
        have hpair := D.adjMat_pair_le_one i j
        nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (hP_nn j i)
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : lam ≤ 1 + (1 + t) * (1 - P.trace) / (n : ℝ) := by
    have hstep : (n : ℝ) * (lam - 1) ≤ (1 + t) * (1 - P.trace) := by linarith [htr_id, hbound]
    have hdiv : lam - 1 ≤ (1 + t) * (1 - P.trace) / (n : ℝ) :=
      (le_div_iff₀ hn_pos).mpr (by linarith)
    linarith
  have htr_nn : 0 ≤ P.trace := Finset.sum_nonneg fun i _ => hP_nn i i
  have h2 : 1 + (1 + t) * (1 - P.trace) / (n : ℝ) ≤ 1 + (1 + t) / (n : ℝ) := by
    have hnum : (1 + t) * (1 - P.trace) ≤ 1 + t := by nlinarith
    have hdiv : (1 + t) * (1 - P.trace) / (n : ℝ) ≤ (1 + t) / (n : ℝ) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hn_pos)
    linarith
  exact ⟨h1, h2⟩

/-- **Sharp `t = 1` Coupling Margin Bound (`neon_ch3_proof` Thm 2(3)):**
    `λ(1) ≤ 1 + 2 (1 - tr P) / n ≤ 1 + 2 / n` (sharpening the classical `9 / 8` ceiling). -/
theorem coupling_matrix_lambda_bound_one {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (lam : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hinv : (ctOp D.adjMat 1 - Matrix.of fun _ _ => (1 : ℝ)) * P =
      (lam - 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    lam ≤ 1 + 2 * (1 - P.trace) / (n : ℝ) ∧ lam ≤ 1 + 2 / (n : ℝ) := by
  have ⟨h1, h2⟩ := coupling_matrix_lambda_bound hn D 1 lam (by norm_num) P hP_nn hsum hinv
  norm_num at h1 h2
  exact ⟨h1, by linarith⟩

/-- **Exact `t`-Independent Symmetric & Skew Coupling Congruences (`neon_ch3_proof` Thm 2(2)):**
    `Pᵀ (I + 3 G) P = p pᵀ - δ (P + Pᵀ)` and `(1 + 2 t) Pᵀ (A - Aᵀ) P = δ (Pᵀ - P)`. -/
theorem coupling_matrix_congruences {n : ℕ} (D : OrientedDigraph n)
    (t δ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (p : Fin n → ℝ) (hp : ∀ i : Fin n, p i = ∑ k : Fin n, P k i)
    (hinv : (ctOp D.adjMat t - Matrix.of fun _ _ => (1 : ℝ)) * P =
      δ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let G : Matrix (Fin n) (Fin n) ℝ :=
      Matrix.of (fun i j => if i = j then 0 else 1 - D.adjMat i j - D.adjMat j i);
    let U : Matrix (Fin n) (Fin n) ℝ := D.adjMat - D.adjMat.transpose;
    P.transpose * ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • G) * P =
      Matrix.vecMulVec p p - δ • (P + P.transpose) ∧
    (1 + 2 * t) • (P.transpose * U * P) = δ • (P.transpose - P) := by
  intro G U
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let K : Matrix (Fin n) (Fin n) ℝ := ctOp D.adjMat t - J
  have hK_add : K + K.transpose = J - ((1 : Matrix (Fin n) (Fin n) ℝ) + (3 : ℝ) • G) := by
    ext i j
    simp only [K, J, G, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ctOp, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [D.adjMat_diag i]
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  have hK_sub : K - K.transpose = (1 + 2 * t) • U := by
    ext i j
    simp only [K, J, U, Matrix.sub_apply, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, ctOp, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [D.adjMat_diag i]
    · simp only [hij, Ne.symm hij, ↓reduceIte]; ring
  have hPJP : P.transpose * J * P = Matrix.vecMulVec p p := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, J, Matrix.of_apply, mul_one,
      Matrix.vecMulVec_apply, hp i, hp j]
    rw [← Finset.mul_sum]
  have hPTKP : P.transpose * K * P = δ • P.transpose := by
    rw [Matrix.mul_assoc, show K * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ) from hinv,
      Matrix.mul_smul, Matrix.mul_one]
  have hPTKTP : P.transpose * K.transpose * P = δ • P := by
    have ht := congrArg Matrix.transpose hPTKP
    simpa [Matrix.mul_assoc, Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.transpose_transpose] using ht
  constructor
  · have hcong : P.transpose * (K + K.transpose) * P = δ • (P.transpose + P) := by
      rw [Matrix.mul_add, Matrix.add_mul, hPTKP, hPTKTP, smul_add]
    rw [hK_add, Matrix.mul_sub, Matrix.sub_mul, hPJP] at hcong
    ext i j
    have h := congrFun (congrFun hcong i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h ⊢
    linarith
  · have hcong : P.transpose * (K - K.transpose) * P = δ • (P.transpose - P) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPTKP, hPTKTP, smul_sub]
    rw [hK_sub, Matrix.mul_smul, Matrix.smul_mul] at hcong
    exact hcong

/-- **Exact Pruning-Slack Decomposition & Bilateral Lock (`neon_ch3_proof` Thm 1):**
    With `Δ_fwd = R_fwd - pᵀ(Ax - Gp)`, `Δ_rev = R_rev - xᵀ(Aᵀp - Gx)`,
    and `Δ_self = R_self - zᵀ(Ax - Gx)`, we have
    `(R_fwd + R_rev)/2 - B = (lam - 1) + (Δ_fwd + Δ_rev)/2`,
    `R_self + t zᵀ U x = (lam - 1) + Δ_self`, and single-vertex floor
    `max (t (Ux)_i) (lam - 1) ≤ a_i + t (Ux)_i`. -/
theorem pruning_slack_bilateral_lock_and_floor {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hdiag : ∀ i : Fin n, A i i = 0)
    (t lam : ℝ) (x p z : Fin n → ℝ)
    (hx : ∑ i : Fin n, x i = 1) (hp : ∑ i : Fin n, p i = 1) (hz : ∑ i : Fin n, z i = 1)
    (heq_x : ∀ i : Fin n, ∑ j : Fin n, ctOp A t i j * x j = lam)
    (heq_p : ∀ i : Fin n, ∑ j : Fin n, ctOp A t j i * p j = lam)
    (R_fwd R_rev R_self : ℝ) :
    let G (i j : Fin n) : ℝ := if i = j then 0 else 1 - A i j - A j i
    let d (i : Fin n) : ℝ := p i - x i
    let s : ℝ := ∑ i : Fin n, ∑ j : Fin n, p i * (A i j - A j i) * x j
    let B : ℝ := (1 - t) * s / 3 + (∑ i : Fin n, d i ^ 2) / 6
    let Δ_fwd : ℝ := R_fwd - (∑ i : Fin n, ∑ j : Fin n, p i * A i j * x j -
      ∑ i : Fin n, ∑ j : Fin n, p i * G i j * p j)
    let Δ_rev : ℝ := R_rev - (∑ i : Fin n, ∑ j : Fin n, x i * A j i * p j -
      ∑ i : Fin n, ∑ j : Fin n, x i * G i j * x j)
    let Δ_self : ℝ := R_self - (∑ i : Fin n, ∑ j : Fin n, z i * A i j * x j -
      ∑ i : Fin n, ∑ j : Fin n, z i * G i j * x j)
    (1 / 2) * (R_fwd + R_rev) - B = (lam - 1) + (1 / 2) * (Δ_fwd + Δ_rev) ∧
    R_self + t * (∑ i : Fin n, ∑ j : Fin n, z i * (A i j - A j i) * x j) = (lam - 1) + Δ_self ∧
    (∀ (i : Fin n) (a_i : ℝ), 0 ≤ a_i →
      (∑ j : Fin n, A i j * x j) - (∑ j : Fin n, G i j * x j) ≤ a_i →
      max (t * ∑ j : Fin n, (A i j - A j i) * x j) (lam - 1) ≤
        a_i + t * ∑ j : Fin n, (A i j - A j i) * x j) := by
  intro G d s B Δ_fwd Δ_rev Δ_self
  have hlock := astra3_bilateral_lock_identity A hdiag t lam x p hx hp heq_x heq_p
  have hswap : ∑ i : Fin n, ∑ j : Fin n, x i * A j i * p j =
      ∑ i : Fin n, ∑ j : Fin n, p i * A i j * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hrow_id : ∀ i : Fin n,
      (∑ j : Fin n, A i j * x j) - (∑ j : Fin n, G i j * x j) +
      t * (∑ j : Fin n, (A i j - A j i) * x j) = lam - 1 := fun i => by
    have hct_eq := heq_x i
    have hct_exp : ∑ j : Fin n, ctOp A t i j * x j =
        x i + (2 + t) * (∑ j : Fin n, A i j * x j) + (1 - t) * (∑ j : Fin n, A j i * x j) := by
      dsimp only [ctOp, Matrix.of_apply]
      rw [Finset.mul_sum, Finset.mul_sum]
      have h1 : x i = ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j := by simp
      rw [h1]
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hG_exp : ∑ j : Fin n, G i j * x j =
        1 - x i - (∑ j : Fin n, A i j * x j) - (∑ j : Fin n, A j i * x j) := by
      have hG_ent : ∀ j : Fin n, G i j = 1 - (if i = j then (1 : ℝ) else 0) - A i j - A j i :=
        fun j => by
          dsimp only [G]
          by_cases hij : i = j
          · subst hij; simp [hdiag i]
          · simp [hij]
      have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * x j = x i := by simp
      rw [← hx, ← h1]
      simp_rw [hG_ent, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hU_exp : ∑ j : Fin n, (A i j - A j i) * x j =
        (∑ j : Fin n, A i j * x j) - (∑ j : Fin n, A j i * x j) := by
      simp_rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hct_exp] at hct_eq
    have halg : (2 + t) * (∑ j : Fin n, A i j * x j) + (1 - t) * (∑ j : Fin n, A j i * x j) =
        2 * (∑ j : Fin n, A i j * x j) + (∑ j : Fin n, A j i * x j) +
        t * ((∑ j : Fin n, A i j * x j) - (∑ j : Fin n, A j i * x j)) := by ring
    rw [hG_exp, hU_exp]
    linarith [hct_eq, halg]
  refine ⟨by dsimp only [Δ_fwd, Δ_rev, B, s, d, G] at hlock ⊢; linarith [hlock, hswap], ?_, ?_⟩
  · have hz_avg : ∑ i : Fin n, z i *
        ((∑ j : Fin n, A i j * x j) - (∑ j : Fin n, G i j * x j) +
         t * (∑ j : Fin n, (A i j - A j i) * x j)) = lam - 1 := by
      simp_rw [hrow_id, ← Finset.sum_mul, hz, one_mul]
    have hlin : ∑ i : Fin n, z i *
        ((∑ j : Fin n, A i j * x j) - (∑ j : Fin n, G i j * x j) +
         t * (∑ j : Fin n, (A i j - A j i) * x j)) =
        (∑ i : Fin n, ∑ j : Fin n, z i * A i j * x j -
         ∑ i : Fin n, ∑ j : Fin n, z i * G i j * x j) +
        t * (∑ i : Fin n, ∑ j : Fin n, z i * (A i j - A j i) * x j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hL : z i * ((∑ j : Fin n, A i j * x j) - (∑ j : Fin n, G i j * x j) +
          t * (∑ j : Fin n, (A i j - A j i) * x j)) =
          ∑ j : Fin n, (z i * A i j * x j - z i * G i j * x j + t * (z i * (A i j - A j i) * x j)) := by
        rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum,
          show z i * (t * ∑ j : Fin n, (A i j - A j i) * x j) =
            t * (z i * ∑ j : Fin n, (A i j - A j i) * x j) by ring,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have hR : (∑ j : Fin n, z i * A i j * x j) - (∑ j : Fin n, z i * G i j * x j) +
          t * (∑ j : Fin n, z i * (A i j - A j i) * x j) =
          ∑ j : Fin n, (z i * A i j * x j - z i * G i j * x j + t * (z i * (A i j - A j i) * x j)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rw [hL, hR]
    dsimp only [Δ_self]; linarith [hz_avg, hlin]
  · intro i a_i ha0 hale
    exact max_le (by linarith) (by linarith [hrow_id i])

/-- Exact split-mass positive-part identity used in `neon_ch3_proof` Thm 1(1). -/
lemma pruning_slack_split_sum_identity {n : ℕ} (D : OrientedDigraph n)
    (x y : Fin n → ℝ) (k : Fin n) (ℓ : Fin n → ℝ)
    (hsplit : ∑ j ∈ D.outNbrs k, ℓ j = ∑ i ∈ D.gapNbrs k, y i) :
    (∑ j ∈ D.outNbrs k, max 0 (x j - ℓ j)) - (∑ j ∈ D.outNbrs k, max 0 (ℓ j - x j)) =
      (∑ j ∈ D.outNbrs k, x j) - (∑ i ∈ D.gapNbrs k, y i) := by
  rw [← hsplit, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : x j ≥ ℓ j
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]; ring
  · push Not at h
    rw [max_eq_left (sub_nonpos.mpr (le_of_lt h)), max_eq_right (sub_nonneg.mpr (le_of_lt h))]; ring

/-! ### Part 4 — Explicit Regular-Core Weighted `CH(3)` Region (`astra_geom` §8.2) -/

/-- `J` is `k`-vertex-strongly-connected in `D`: deleting any `R ⊆ J` with `|R| < k`
    leaves every nonempty proper subset of `J \ R` with at least one outgoing arc in `J \ R`. -/
def IsKStronglyConnectedOn {n : ℕ} (D : OrientedDigraph n) (J : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ R : Finset (Fin n), R ⊆ J → R.card < k →
    ∀ S : Finset (Fin n), S.Nonempty → S ⊂ J \ R →
      ∃ u ∈ S, ∃ v ∈ (J \ R) \ S, D.adj u v = true

/-- **Explicit Regular-Core Weighted `CH(3)` Region (`astra_geom` §8.2):**
    For any `k`-regular `k`-SC induced core `J` of order `m = 3k + 1` (`k ≥ 1`) inside a
    triangle-free oriented digraph `D`, with nonnegative weights `x` of core mass `1`,
    exterior mass `ε`, and core deviation `θ ≥ 0` (`∀ i ∈ J, |x_i - 1/m| ≤ θ`):
    if `k (1 / m + θ) + ε ≤ 1 / 3`, then some vertex satisfies `3 d_i + x_i ≤ 1 + ε`. -/
theorem regular_core_weighted_CH3_region {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedTriangle)
    (J : Finset (Fin n)) (hJ_card : J.card = 3 * k + 1)
    (_hJ_out : ∀ i ∈ J, (D.outNbrs i ∩ J).card = k)
    (hJ_in : ∀ i ∈ J, (D.inNbrs i ∩ J).card = k)
    (hJ_ksc : IsKStronglyConnectedOn D J k)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i)
    (hJ_mass : ∑ i ∈ J, x i = 1)
    (θ : ℝ) (hθ_nn : 0 ≤ θ)
    (hdev : ∀ i ∈ J, |x i - 1 / ((3 * k + 1 : ℕ) : ℝ)| ≤ θ)
    (hreg : (k : ℝ) * (1 / ((3 * k + 1 : ℕ) : ℝ) + θ) + (∑ v ∈ Jᶜ, x v) ≤ 1 / 3) :
    ∃ i : Fin n, 3 * (∑ j ∈ D.outNbrs i, x j) + x i ≤ 1 + ∑ v ∈ Jᶜ, x v := by
  set m : ℕ := 3 * k + 1
  set ε : ℝ := ∑ v ∈ Jᶜ, x v
  have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun v _ => hx_nn v
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  by_contra hall
  push Not at hall
  -- Step 1: Every exterior vertex `v ∈ Jᶜ` has at most `k` in-neighbors in `J`.
  have hext_in : ∀ v ∈ Jᶜ, (D.inNbrs v ∩ J).card ≤ k := by
    intro v hv
    set P : Finset (Fin n) := D.outNbrs v ∩ J
    set Q : Finset (Fin n) := D.inNbrs v ∩ J
    have hxv_le : x v ≤ ε := Finset.single_le_sum (fun u _ => hx_nn u) hv
    have hdv_gt : 1 / 3 < ∑ j ∈ D.outNbrs v, x j := by linarith [hall v, hxv_le]
    have hdv_le : ∑ j ∈ D.outNbrs v, x j ≤
        (P.card : ℝ) * (1 / (m : ℝ) + θ) + ε := by
      have hpart : ∑ j ∈ D.outNbrs v, x j =
          (∑ j ∈ P, x j) + (∑ j ∈ D.outNbrs v ∩ Jᶜ, x j) := by
        have hdisj : Disjoint P (D.outNbrs v ∩ Jᶜ) :=
          Finset.disjoint_left.mpr fun j hj1 hj2 =>
            (Finset.mem_compl.mp (Finset.mem_inter.mp hj2).2) (Finset.mem_inter.mp hj1).2
        rw [← Finset.sum_union hdisj]
        congr 1; ext j
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl, P]
        tauto
      have hP_le : ∑ j ∈ P, x j ≤ (P.card : ℝ) * (1 / (m : ℝ) + θ) := by
        calc ∑ j ∈ P, x j
            ≤ ∑ _j ∈ P, (1 / (m : ℝ) + θ) := Finset.sum_le_sum fun j hj => by
                have hd := (abs_le.mp (hdev j (Finset.mem_inter.mp hj).2)).2
                linarith
          _ = (P.card : ℝ) * (1 / (m : ℝ) + θ) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hE_le : ∑ j ∈ D.outNbrs v ∩ Jᶜ, x j ≤ ε :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun u _ _ => hx_nn u
      linarith [hpart, hP_le, hE_le]
    have hP_ge : k + 1 ≤ P.card := by
      by_contra hlt
      push Not at hlt
      have hP_le_k : (P.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hlt
      have hbase_nn : 0 ≤ 1 / (m : ℝ) + θ := by positivity
      have hmul := mul_le_mul_of_nonneg_right hP_le_k hbase_nn
      linarith [hdv_gt, hdv_le, hmul, hreg]
    by_cases hQ : Q.Nonempty
    · have hPQ_disj : Disjoint P Q :=
        Finset.disjoint_left.mpr fun j hj1 hj2 => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj1).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj2).1).2
          rw [D.antisymm v j h1] at h2; exact Bool.false_ne_true h2
      have hPQ_sub : P ∪ Q ⊆ J := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
      set R : Finset (Fin n) := J \ (P ∪ Q)
      have hR_ge : k ≤ R.card := by
        by_contra hR_lt
        push Not at hR_lt
        have hJR : J \ R = P ∪ Q := by
          ext u
          simp only [R, Finset.mem_sdiff]
          constructor
          · rintro ⟨huJ, hnot⟩
            by_contra hnotPQ; exact hnot ⟨huJ, hnotPQ⟩
          · intro huPQ; exact ⟨hPQ_sub huPQ, fun h => h.2 huPQ⟩
        have hP_ssub : P ⊂ J \ R := by
          rw [hJR]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
          intro heq
          obtain ⟨q, hq⟩ := hQ
          have hqP : q ∈ P := heq ▸ Finset.mem_union_right P hq
          exact Finset.disjoint_left.mp hPQ_disj hqP hq
        have hP_ne : P.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, hu, w, hw, huw⟩ := hJ_ksc R Finset.sdiff_subset hR_lt P hP_ne hP_ssub
        rw [hJR] at hw
        have hwQ : w ∈ Q := by
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1 with hP | hQ'
          · exact absurd hP (Finset.mem_sdiff.mp hw).2
          · exact hQ'
        have hvu : D.adj v u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2
        have hwv : D.adj w v = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hwQ).1).2
        exact hfree ⟨v, u, w, hvu, huw, hwv⟩
      have hcard_split : R.card + (P ∪ Q).card = J.card :=
        Finset.card_sdiff_add_card_eq_card hPQ_sub
      rw [Finset.card_union_of_disjoint hPQ_disj, hJ_card] at hcard_split
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.card_empty]; exact Nat.zero_le k
  -- Step 2: Sum `3 d_i + x_i` over the core `J` and double-count arcs.
  have hJ_ne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_gt : (m : ℝ) * (1 + ε) < ∑ i ∈ J, (3 * (∑ j ∈ D.outNbrs i, x j) + x i) := by
    calc (m : ℝ) * (1 + ε)
        = ∑ _i ∈ J, (1 + ε) := by rw [Finset.sum_const, hJ_card, nsmul_eq_mul]
      _ < ∑ i ∈ J, (3 * (∑ j ∈ D.outNbrs i, x j) + x i) :=
          Finset.sum_lt_sum_of_nonempty hJ_ne fun i _ => hall i
  have hswap_count : ∀ T : Finset (Fin n),
      ∑ i ∈ J, ∑ j ∈ D.outNbrs i ∩ T, x j =
      ∑ j ∈ T, x j * ((D.inNbrs j ∩ J).card : ℝ) := fun T => by
    have hL : ∑ i ∈ J, ∑ j ∈ D.outNbrs i ∩ T, x j =
        ∑ i ∈ J, ∑ j ∈ T, if D.adj i j = true then x j else 0 :=
      Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_filter]
        congr 1; ext j
        simp only [Finset.mem_inter, Finset.mem_filter, OrientedDigraph.outNbrs, Finset.mem_univ,
          true_and, and_comm]
    have hR : ∑ j ∈ T, x j * ((D.inNbrs j ∩ J).card : ℝ) =
        ∑ j ∈ T, ∑ i ∈ J, if D.adj i j = true then x j else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hEq : D.inNbrs j ∩ J = J.filter (fun i => D.adj i j = true) := by
          ext i
          simp only [Finset.mem_inter, Finset.mem_filter, OrientedDigraph.inNbrs, Finset.mem_univ,
            true_and, and_comm]
        rw [hEq]
    rw [hL, Finset.sum_comm, ← hR]
  have hcore_sum : ∑ i ∈ J, ∑ j ∈ D.outNbrs i, x j =
      (∑ i ∈ J, ∑ j ∈ D.outNbrs i ∩ J, x j) + (∑ i ∈ J, ∑ j ∈ D.outNbrs i ∩ Jᶜ, x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdisj : Disjoint (D.outNbrs i ∩ J) (D.outNbrs i ∩ Jᶜ) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 =>
        (Finset.mem_compl.mp (Finset.mem_inter.mp hj2).2) (Finset.mem_inter.mp hj1).2
    rw [← Finset.sum_union hdisj]
    congr 1; ext j
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
    tauto
  have hJJ : ∑ i ∈ J, ∑ j ∈ D.outNbrs i ∩ J, x j = (k : ℝ) := by
    rw [hswap_count J]
    calc ∑ j ∈ J, x j * ((D.inNbrs j ∩ J).card : ℝ)
        = ∑ j ∈ J, x j * (k : ℝ) := Finset.sum_congr rfl fun j hj => by rw [hJ_in j hj]
      _ = (∑ j ∈ J, x j) * (k : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = (k : ℝ) := by rw [hJ_mass, one_mul]
  have hJE : ∑ i ∈ J, ∑ j ∈ D.outNbrs i ∩ Jᶜ, x j ≤ (k : ℝ) * ε := by
    rw [hswap_count Jᶜ]
    calc ∑ v ∈ Jᶜ, x v * ((D.inNbrs v ∩ J).card : ℝ)
        ≤ ∑ v ∈ Jᶜ, x v * (k : ℝ) := Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left (by exact_mod_cast hext_in v hv) (hx_nn v)
      _ = (k : ℝ) * ε := by rw [← Finset.sum_mul, mul_comm]
  have hsum_le : ∑ i ∈ J, (3 * (∑ j ∈ D.outNbrs i, x j) + x i) ≤
      (m : ℝ) + 3 * (k : ℝ) * ε := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hJ_mass, hcore_sum, hJJ]
    have hm_eq : (m : ℝ) = 3 * (k : ℝ) + 1 := by exact_mod_cast rfl
    linarith [hJE, hm_eq]
  have hm_eq : (m : ℝ) = 3 * (k : ℝ) + 1 := by exact_mod_cast rfl
  nlinarith [hsum_gt, hsum_le, hε_nn, hm_eq]

/-! ### Part 5 — Transitive-Triple-Free Global KL / Entropy Closure (`astra_skew_oai` §9) -/

/-- Seymour strict second out-neighborhood `S_i = {k ≠ i | ¬(i → k) ∧ ∃ j, i → j → k}`
    (allowing `k → i` when directed triangles are present; equals `D.secondOutNbrs i`
    whenever `¬D.hasDirectedTriangle`). -/
def OrientedDigraph.strictSecondOutNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ D.adj i k = false ∧ ∃ j : Fin n, D.adj i j = true ∧ D.adj j k = true

lemma strictSecondOutNbrs_eq_secondOutNbrs {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (i : Fin n) :
    D.strictSecondOutNbrs i = D.secondOutNbrs i := by
  ext k
  simp only [OrientedDigraph.strictSecondOutNbrs, OrientedDigraph.secondOutNbrs,
    OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne, hno, j, hij, hjk⟩
    refine ⟨hne, by simp [hno], ?_, j, hij, hjk⟩
    intro hki; exact hfree ⟨i, j, k, hij, hjk, hki⟩
  · rintro ⟨hne, hno, _, j, hij, hjk⟩
    exact ⟨hne, Bool.eq_false_iff.mpr hno, j, hij, hjk⟩

/-- Existence of a stationary probability distribution for any row-stochastic matrix
    on a nonempty finite state space (compactness + Cesàro averages). -/
lemma exists_stationary_dist_of_stochastic {n : ℕ} (hn : 0 < n)
    (P : Fin n → Fin n → ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hP_row : ∀ i : Fin n, ∑ j : Fin n, P i j = 1) :
    ∃ π : Fin n → ℝ, (∀ i : Fin n, 0 ≤ π i) ∧ (∑ i : Fin n, π i = 1) ∧
      (∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j) := by
  let T : (Fin n → ℝ) → (Fin n → ℝ) := fun ν j => ∑ i : Fin n, ν i * P i j
  let μ0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
  have hiter : ∀ k : ℕ, (∀ i : Fin n, 0 ≤ T^[k] μ0 i) ∧ ∑ i : Fin n, T^[k] μ0 i = 1 := by
    intro k
    induction k with
    | zero =>
        refine ⟨fun i => ?_, ?_⟩
        · simp only [Function.iterate_zero, id_eq, μ0, Pi.single_apply]
          split_ifs <;> norm_num
        · simp [μ0]
    | succ k ih =>
        refine ⟨fun j => ?_, ?_⟩
        · rw [Function.iterate_succ_apply']
          exact Finset.sum_nonneg fun i _ => mul_nonneg (ih.1 i) (hP_nn i j)
        · rw [Function.iterate_succ_apply']
          dsimp only [T]
          rw [Finset.sum_comm]
          calc ∑ i : Fin n, ∑ j : Fin n, T^[k] μ0 i * P i j
              = ∑ i : Fin n, T^[k] μ0 i * (∑ j : Fin n, P i j) :=
                  Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
            _ = ∑ i : Fin n, T^[k] μ0 i := by simp_rw [hP_row, mul_one]
            _ = 1 := ih.2
  let c : ℕ → Fin n → ℝ := fun N j => (∑ k ∈ Finset.range (N + 1), T^[k] μ0 j) / ((N + 1 : ℕ) : ℝ)
  have hc_mem : ∀ N : ℕ, c N ∈ Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1 := by
    intro N j _
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun k _ => (hiter k).1 j) (le_of_lt hpos)
    · rw [div_le_one hpos]
      calc ∑ k ∈ Finset.range (N + 1), T^[k] μ0 j
          ≤ ∑ k ∈ Finset.range (N + 1), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              have hle : T^[k] μ0 j ≤ ∑ i : Fin n, T^[k] μ0 i :=
                Finset.single_le_sum (fun i _ => (hiter k).1 i) (Finset.mem_univ j)
              linarith [(hiter k).2]
        _ = ((N + 1 : ℕ) : ℝ) := by simp
  have hc_sum : ∀ N : ℕ, ∑ j : Fin n, c N j = 1 := fun N => by
    dsimp only [c]
    rw [← Finset.sum_div, Finset.sum_comm]
    simp_rw [(hiter _).2]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact div_self (by positivity)
  have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨π, hπ_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hc_mem
  have hπ_nn : ∀ i : Fin n, 0 ≤ π i := fun i => (hπ_mem i (Set.mem_univ i)).1
  have hcoord : ∀ j : Fin n, Filter.Tendsto (fun m => c (φ m) j) Filter.atTop (nhds (π j)) :=
    fun j => (tendsto_pi_nhds.mp hφ_lim) j
  have hπ_sum : ∑ i : Fin n, π i = 1 := by
    have h1 : Filter.Tendsto (fun m => ∑ i : Fin n, c (φ m) i) Filter.atTop (nhds (∑ i : Fin n, π i)) :=
      tendsto_finsetSum Finset.univ fun i _ => hcoord i
    have h2 : Filter.Tendsto (fun m => ∑ i : Fin n, c (φ m) i) Filter.atTop (nhds 1) := by
      simp_rw [hc_sum]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hstat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j := fun j => by
    have hT_lim : Filter.Tendsto (fun m => T (c (φ m)) j - c (φ m) j) Filter.atTop
        (nhds (T π j - π j)) :=
      (tendsto_finsetSum Finset.univ fun i _ => (hcoord i).mul_const (P i j)).sub (hcoord j)
    have hdiff_eq : ∀ N : ℕ, T (c N) j - c N j =
        (T^[N + 1] μ0 j - μ0 j) / ((N + 1 : ℕ) : ℝ) := fun N => by
      have hTc : T (c N) j =
          (∑ k ∈ Finset.range (N + 1), T^[k + 1] μ0 j) / ((N + 1 : ℕ) : ℝ) := by
        dsimp only [T, c]
        calc ∑ i : Fin n, ((∑ k ∈ Finset.range (N + 1), T^[k] μ0 i) / ((N + 1 : ℕ) : ℝ)) * P i j
            = (∑ i : Fin n, ∑ k ∈ Finset.range (N + 1), T^[k] μ0 i * P i j) / ((N + 1 : ℕ) : ℝ) := by
                rw [Finset.sum_div]
                exact Finset.sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div, Finset.sum_mul]
          _ = (∑ k ∈ Finset.range (N + 1), ∑ i : Fin n, T^[k] μ0 i * P i j) / ((N + 1 : ℕ) : ℝ) := by
                rw [Finset.sum_comm]
          _ = (∑ k ∈ Finset.range (N + 1), T^[k + 1] μ0 j) / ((N + 1 : ℕ) : ℝ) := by
                congr 1; exact Finset.sum_congr rfl fun k _ => by
                  rw [Function.iterate_succ_apply']
      rw [hTc]
      dsimp only [c]
      rw [← sub_div, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => T^[k] μ0 j) (N + 1)]
      rfl
    have hzero_lim : Filter.Tendsto (fun m => T (c (φ m)) j - c (φ m) j) Filter.atTop (nhds 0) := by
      have hbd : ∀ m : ℕ, |T (c (φ m)) j - c (φ m) j| ≤ 1 / ((φ m + 1 : ℕ) : ℝ) := fun m => by
        rw [hdiff_eq (φ m), abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((φ m + 1 : ℕ) : ℝ))]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h1_nn : 0 ≤ T^[φ m + 1] μ0 j := (hiter (φ m + 1)).1 j
        have h1_le : T^[φ m + 1] μ0 j ≤ 1 := by
          have := Finset.single_le_sum (fun i _ => (hiter (φ m + 1)).1 i) (Finset.mem_univ j)
          linarith [(hiter (φ m + 1)).2]
        have h0_nn : 0 ≤ μ0 j := (hiter 0).1 j
        have h0_le : μ0 j ≤ 1 := by
          have h := Finset.single_le_sum (fun i _ => (hiter 0).1 i) (Finset.mem_univ j)
          rw [Function.iterate_zero, id_eq] at h
          have hs := (hiter 0).2; rw [Function.iterate_zero, id_eq] at hs
          linarith
        rw [abs_le]; constructor <;> linarith
      have hinv0 : Filter.Tendsto (fun m => 1 / ((φ m + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun m => ((φ m + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
          have h1 : Filter.Tendsto (fun m => (φ m : ℝ) + 1) Filter.atTop Filter.atTop :=
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
          exact h1.congr fun m => by push_cast; rfl
        exact tendsto_const_nhds.div_atTop hnat
      exact squeeze_zero_norm hbd hinv0
    have heq := tendsto_nhds_unique hT_lim hzero_lim
    linarith
  exact ⟨π, hπ_nn, hπ_sum, hstat⟩

/-- On a strongly connected (`HasNoSinkCut`) oriented digraph, every stationary distribution
    of a strictly-positive-on-arcs random walk is strictly positive everywhere. -/
lemma stationary_dist_pos_of_noSinkCut {n : ℕ} (D : OrientedDigraph n)
    (hSC : HasNoSinkCut D) (P : Fin n → Fin n → ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hP_pos : ∀ i j : Fin n, D.adj i j = true → 0 < P i j)
    (π : Fin n → ℝ) (hπ_nn : ∀ i : Fin n, 0 ≤ π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : ∀ j : Fin n, ∑ i : Fin n, π i * P i j = π j) :
    ∀ i : Fin n, 0 < π i := by
  let supp : Finset (Fin n) := Finset.univ.filter fun i => 0 < π i
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hall0 : ∀ i : Fin n, π i = 0 := fun i => by
      by_contra hne
      have hpos : 0 < π i := lt_of_le_of_ne (hπ_nn i) (Ne.symm hne)
      have : i ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
      rw [hempty] at this; simp at this
    simp_rw [hall0, Finset.sum_const_zero] at hπ_sum; norm_num at hπ_sum
  have hsupp_full : supp.card = n := by
    by_contra hne
    have hlt : supp.card < n := lt_of_le_of_ne ((Finset.card_le_univ supp).trans (by simp)) hne
    obtain ⟨u, hu, v, hv, huv⟩ := hSC supp hsupp_ne hlt
    have hu_pos : 0 < π u := (Finset.mem_filter.mp hu).2
    have hv_zero : π v = 0 := by
      have hnot : ¬(0 < π v) := fun hp => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
      exact le_antisymm (not_lt.mp hnot) (hπ_nn v)
    have hge : π u * P u v ≤ ∑ i : Fin n, π i * P i v :=
      Finset.single_le_sum (fun i _ => mul_nonneg (hπ_nn i) (hP_nn i v)) (Finset.mem_univ u)
    rw [hstat v, hv_zero] at hge
    linarith [mul_pos hu_pos (hP_pos u v huv)]
  have huniv : supp = Finset.univ := Finset.eq_univ_of_card supp (by simpa using hsupp_full)
  intro i
  have hi : i ∈ supp := by rw [huniv]; exact Finset.mem_univ i
  exact (Finset.mem_filter.mp hi).2

/-- **KL Entropy Inequality (`astra_skew_oai` §9 Eq. (15), part 1):**
    For any positive law `x`, positive out/in sums `d, l`, and positive stationary law `π`
    of `P_{ij} = A_{ij} x_j / d_i`, we have `0 ≤ ∑_i π_i log(l_i / d_i)`. -/
theorem kl_entropy_in_over_out_nonneg {n : ℕ} (D : OrientedDigraph n)
    (x : Fin n → ℝ) (hx_pos : ∀ i : Fin n, 0 < x i)
    (hd_pos : ∀ i : Fin n, 0 < ∑ j ∈ D.outNbrs i, x j)
    (hl_pos : ∀ i : Fin n, 0 < ∑ j ∈ D.inNbrs i, x j)
    (π : Fin n → ℝ) (hπ_pos : ∀ i : Fin n, 0 < π i)
    (hstat : ∀ j : Fin n,
      ∑ i ∈ D.inNbrs j, π i * (x j / ∑ k ∈ D.outNbrs i, x k) = π j) :
    0 ≤ ∑ i : Fin n, π i * Real.log
      ((∑ j ∈ D.inNbrs i, x j) / (∑ j ∈ D.outNbrs i, x j)) := by
  let d (i : Fin n) : ℝ := ∑ j ∈ D.outNbrs i, x j
  let l (i : Fin n) : ℝ := ∑ j ∈ D.inNbrs i, x j
  let P (i j : Fin n) : ℝ := x j / d i
  let R (j i : Fin n) : ℝ := π i * P i j / π j
  let Q (j i : Fin n) : ℝ := x i / l j
  have hsum_R : ∀ j : Fin n, ∑ i ∈ D.inNbrs j, R j i = 1 := fun j => by
    dsimp only [R, P, d]
    rw [← Finset.sum_div, hstat j, div_self (ne_of_gt (hπ_pos j))]
  have hsum_Q : ∀ j : Fin n, ∑ i ∈ D.inNbrs j, Q j i = 1 := fun j => by
    dsimp only [Q, l]
    rw [← Finset.sum_div, div_self (ne_of_gt (hl_pos j))]
  have hsum_P : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, P i j = 1 := fun i => by
    dsimp only [P, d]
    rw [← Finset.sum_div, div_self (ne_of_gt (hd_pos i))]
  have hD_nn : ∀ j : Fin n, 0 ≤ ∑ i ∈ D.inNbrs j, R j i * Real.log (R j i / Q j i) := fun j => by
    have hpt : ∀ i ∈ D.inNbrs j, R j i - Q j i ≤ R j i * Real.log (R j i / Q j i) := fun i _ => by
      have hR_pos : 0 < R j i := div_pos (mul_pos (hπ_pos i) (div_pos (hx_pos j) (hd_pos i))) (hπ_pos j)
      have hQ_pos : 0 < Q j i := div_pos (hx_pos i) (hl_pos j)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hQ_pos hR_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hR_pos)
      have hinv : Real.log (Q j i / R j i) = -Real.log (R j i / Q j i) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hmul
      have hsimp : R j i * (Q j i / R j i - 1) = Q j i - R j i := by
        field_simp [ne_of_gt hR_pos]
      linarith
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, hsum_R j, hsum_Q j, sub_self] at hsum
    exact hsum
  have htot_nn : 0 ≤ ∑ j : Fin n, π j * ∑ i ∈ D.inNbrs j, R j i * Real.log (R j i / Q j i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hπ_pos j)) (hD_nn j)
  have hswap : ∀ f : Fin n → Fin n → ℝ,
      ∑ j : Fin n, ∑ i ∈ D.inNbrs j, f i j = ∑ i : Fin n, ∑ j ∈ D.outNbrs i, f i j := fun f => by
    have h1 : ∑ j : Fin n, ∑ i ∈ D.inNbrs j, f i j =
        ∑ j : Fin n, ∑ i : Fin n, if D.adj i j = true then f i j else 0 :=
      Finset.sum_congr rfl fun j _ => by
        rw [← Finset.sum_filter]; rfl
    have h2 : ∑ i : Fin n, ∑ j ∈ D.outNbrs i, f i j =
        ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then f i j else 0 :=
      Finset.sum_congr rfl fun i _ => by
        rw [← Finset.sum_filter]; rfl
    rw [h1, Finset.sum_comm, ← h2]
  have htot_eq :
      ∑ j : Fin n, π j * ∑ i ∈ D.inNbrs j, R j i * Real.log (R j i / Q j i) =
      ∑ i : Fin n, π i * Real.log (l i / d i) := by
    have hstep1 : ∑ j : Fin n, π j * ∑ i ∈ D.inNbrs j, R j i * Real.log (R j i / Q j i) =
        ∑ j : Fin n, ∑ i ∈ D.inNbrs j, (π i * P i j) *
          ((Real.log (π i / x i) - Real.log (d i)) + (Real.log (l j) - Real.log (π j / x j))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hπR : π j * R j i = π i * P i j := by
        dsimp only [R]; field_simp [ne_of_gt (hπ_pos j)]
      have hRQ_eq : R j i / Q j i = ((π i / x i) / d i) * (l j / (π j / x j)) := by
        dsimp only [R, P, Q]
        field_simp [ne_of_gt (hx_pos i), ne_of_gt (hx_pos j),
          ne_of_gt (hπ_pos j), ne_of_gt (hd_pos i), ne_of_gt (hl_pos j)]
      have hlog_eq : Real.log (R j i / Q j i) =
          (Real.log (π i / x i) - Real.log (d i)) + (Real.log (l j) - Real.log (π j / x j)) := by
        rw [hRQ_eq,
          Real.log_mul (ne_of_gt (div_pos (div_pos (hπ_pos i) (hx_pos i)) (hd_pos i)))
                       (ne_of_gt (div_pos (hl_pos j) (div_pos (hπ_pos j) (hx_pos j)))),
          Real.log_div (ne_of_gt (div_pos (hπ_pos i) (hx_pos i))) (ne_of_gt (hd_pos i)),
          Real.log_div (ne_of_gt (hl_pos j)) (ne_of_gt (div_pos (hπ_pos j) (hx_pos j)))]
      rw [← mul_assoc, hπR, hlog_eq]
    have hA : ∑ j : Fin n, ∑ i ∈ D.inNbrs j,
        (π i * P i j) * (Real.log (π i / x i) - Real.log (d i)) =
        ∑ i : Fin n, π i * (Real.log (π i / x i) - Real.log (d i)) := by
      rw [hswap (fun i j => (π i * P i j) * (Real.log (π i / x i) - Real.log (d i)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_P i, mul_one]
    have hB : ∑ j : Fin n, ∑ i ∈ D.inNbrs j,
        (π i * P i j) * (Real.log (l j) - Real.log (π j / x j)) =
        ∑ j : Fin n, π j * (Real.log (l j) - Real.log (π j / x j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
      dsimp only [P, d]; rw [hstat j]
    rw [hstep1]
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (ne_of_gt (hl_pos i)) (ne_of_gt (hd_pos i))]
    ring
  rw [htot_eq] at htot_nn
  exact htot_nn

/-- **Second-Neighborhood Entropy Inequality (`astra_skew_oai` §9 Eq. (15), part 2):**
    For any transitive-triple-free oriented digraph `D`, positive law `x`, positive out-sums `d`,
    and stationary law `π` of `P_{ij} = A_{ij} x_j / d_i`,
    `0 ≤ ∑_i π_i log(s_i / d_i)` where `s_i = x(strictSecondOutNbrs i)`. -/
theorem kl_entropy_second_over_out_nonneg {n : ℕ} (D : OrientedDigraph n)
    (htf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_pos : ∀ i : Fin n, 0 < x i)
    (hd_pos : ∀ i : Fin n, 0 < ∑ j ∈ D.outNbrs i, x j)
    (π : Fin n → ℝ) (hπ_nn : ∀ i : Fin n, 0 ≤ π i)
    (hstat : ∀ j : Fin n,
      ∑ i ∈ D.inNbrs j, π i * (x j / ∑ k ∈ D.outNbrs i, x k) = π j) :
    0 ≤ ∑ i : Fin n, π i * Real.log
      ((∑ j ∈ D.strictSecondOutNbrs i, x j) / (∑ j ∈ D.outNbrs i, x j)) := by
  let d (i : Fin n) : ℝ := ∑ j ∈ D.outNbrs i, x j
  let s (i : Fin n) : ℝ := ∑ j ∈ D.strictSecondOutNbrs i, x j
  let P (i j : Fin n) : ℝ := x j / d i
  have hsub : ∀ i j : Fin n, D.adj i j = true → D.outNbrs j ⊆ D.strictSecondOutNbrs i := by
    intro i j hij k hk
    have hjk : D.adj j k = true := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, htf i j k hij hjk, j, hij, hjk⟩
    intro hki; rw [hki] at hjk; rw [D.antisymm i j hij] at hjk; cases hjk
  have hd_le_s : ∀ i : Fin n, ∀ j ∈ D.outNbrs i, d j ≤ s i := fun i j hj =>
    Finset.sum_le_sum_of_subset_of_nonneg (hsub i j (Finset.mem_filter.mp hj).2)
      fun k _ _ => le_of_lt (hx_pos k)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i => by
    have hne : (D.outNbrs i).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hd_pos i; rw [h, Finset.sum_empty] at this; linarith
    obtain ⟨j, hj⟩ := hne
    exact lt_of_lt_of_le (hd_pos j) (hd_le_s i j hj)
  have hsum_P : ∀ i : Fin n, ∑ j ∈ D.outNbrs i, P i j = 1 := fun i => by
    dsimp only [P, d]; rw [← Finset.sum_div, div_self (ne_of_gt (hd_pos i))]
  have hswap : ∀ f : Fin n → Fin n → ℝ,
      ∑ i : Fin n, ∑ j ∈ D.outNbrs i, f i j = ∑ j : Fin n, ∑ i ∈ D.inNbrs j, f i j := fun f => by
    have h1 : ∑ i : Fin n, ∑ j ∈ D.outNbrs i, f i j =
        ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then f i j else 0 :=
      Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_filter]; rfl
    have h2 : ∑ j : Fin n, ∑ i ∈ D.inNbrs j, f i j =
        ∑ j : Fin n, ∑ i : Fin n, if D.adj i j = true then f i j else 0 :=
      Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]; rfl
    rw [h1, Finset.sum_comm, ← h2]
  have hineq : ∑ i : Fin n, ∑ j ∈ D.outNbrs i, (π i * P i j) * Real.log (d j) ≤
      ∑ i : Fin n, ∑ j ∈ D.outNbrs i, (π i * P i j) * Real.log (s i) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (Real.log_le_log (hd_pos j) (hd_le_s i j hj))
        (mul_nonneg (hπ_nn i) (div_nonneg (le_of_lt (hx_pos j)) (le_of_lt (hd_pos i))))
  have hlhs : ∑ i : Fin n, ∑ j ∈ D.outNbrs i, (π i * P i j) * Real.log (d j) =
      ∑ j : Fin n, π j * Real.log (d j) := by
    rw [hswap (fun i j => (π i * P i j) * Real.log (d j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]; dsimp only [P, d]; rw [hstat j]
  have hrhs : ∑ i : Fin n, ∑ j ∈ D.outNbrs i, (π i * P i j) * Real.log (s i) =
      ∑ i : Fin n, π i * Real.log (s i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_P i, mul_one]
  rw [hlhs, hrhs] at hineq
  have heq : ∑ i : Fin n, π i * Real.log (s i / d i) =
      (∑ i : Fin n, π i * Real.log (s i)) - (∑ i : Fin n, π i * Real.log (d i)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Real.log_div (ne_of_gt (hs_pos i)) (ne_of_gt (hd_pos i))]; ring
  linarith [hineq, heq]

/-- **KL Product Inequality Given a Positive Stationary Law (`astra_skew_oai` §9):**
    For every real `t ≥ 0`, `∃ i, d_i ^ (1 + t) ≤ l_i ^ t * s_i`. -/
theorem no_transitive_triple_kl_product_of_stat {n : ℕ} (D : OrientedDigraph n)
    (htf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_pos : ∀ i : Fin n, 0 < x i)
    (hd_pos : ∀ i : Fin n, 0 < ∑ j ∈ D.outNbrs i, x j)
    (hl_pos : ∀ i : Fin n, 0 < ∑ j ∈ D.inNbrs i, x j)
    (π : Fin n → ℝ) (hπ_pos : ∀ i : Fin n, 0 < π i) (hπ_sum : ∑ i : Fin n, π i = 1)
    (hstat : ∀ j : Fin n,
      ∑ i ∈ D.inNbrs j, π i * (x j / ∑ k ∈ D.outNbrs i, x k) = π j)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ i : Fin n,
      (∑ j ∈ D.outNbrs i, x j) ^ (1 + t) ≤
        (∑ j ∈ D.inNbrs i, x j) ^ t * (∑ j ∈ D.strictSecondOutNbrs i, x j) := by
  let d (i : Fin n) : ℝ := ∑ j ∈ D.outNbrs i, x j
  let l (i : Fin n) : ℝ := ∑ j ∈ D.inNbrs i, x j
  let s (i : Fin n) : ℝ := ∑ j ∈ D.strictSecondOutNbrs i, x j
  have hkl1 := kl_entropy_in_over_out_nonneg D x hx_pos hd_pos hl_pos π hπ_pos hstat
  have hkl2 := kl_entropy_second_over_out_nonneg D htf x hx_pos hd_pos π
    (fun i => le_of_lt (hπ_pos i)) hstat
  have hcomb : 0 ≤ ∑ i : Fin n, π i * (t * Real.log (l i / d i) + Real.log (s i / d i)) := by
    have heq : ∑ i : Fin n, π i * (t * Real.log (l i / d i) + Real.log (s i / d i)) =
        t * (∑ i : Fin n, π i * Real.log (l i / d i)) +
        (∑ i : Fin n, π i * Real.log (s i / d i)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [heq]; nlinarith [hkl1, hkl2, ht]
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i => by
    have hne : (D.outNbrs i).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hd_pos i; rw [h, Finset.sum_empty] at this; linarith
    obtain ⟨j, hj⟩ := hne
    have hsub : D.outNbrs j ⊆ D.strictSecondOutNbrs i := fun k hk => by
      have hij : D.adj i j = true := (Finset.mem_filter.mp hj).2
      have hjk : D.adj j k = true := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_, htf i j k hij hjk, j, hij, hjk⟩
      intro hki; rw [hki] at hjk; rw [D.antisymm i j hij] at hjk; cases hjk
    exact lt_of_lt_of_le (hd_pos j)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => le_of_lt (hx_pos k))
  have hne_univ : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hπ_sum; norm_num at hπ_sum
  have hex : ∃ i : Fin n, 0 ≤ t * Real.log (l i / d i) + Real.log (s i / d i) := by
    by_contra hall; push Not at hall
    have hneg : ∑ i : Fin n, π i * (t * Real.log (l i / d i) + Real.log (s i / d i)) <
        ∑ _i : Fin n, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hne_univ fun i _ => mul_neg_of_pos_of_neg (hπ_pos i) (hall i)
    simp only [Finset.sum_const_zero] at hneg
    linarith
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, ?_⟩
  have hl_log := Real.log_rpow (div_pos (hl_pos i) (hd_pos i)) t
  have hsum_log : Real.log (((l i / d i) ^ t) * (s i / d i)) =
      t * Real.log (l i / d i) + Real.log (s i / d i) := by
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (div_pos (hl_pos i) (hd_pos i)) t))
                     (ne_of_gt (div_pos (hs_pos i) (hd_pos i))), hl_log]
  have hge1 : 1 ≤ ((l i / d i) ^ t) * (s i / d i) := by
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (t * Real.log (l i / d i) + Real.log (s i / d i)) := Real.exp_le_exp.mpr hi
      _ = Real.exp (Real.log (((l i / d i) ^ t) * (s i / d i))) := by rw [hsum_log]
      _ = ((l i / d i) ^ t) * (s i / d i) :=
          Real.exp_log (mul_pos (Real.rpow_pos_of_pos (div_pos (hl_pos i) (hd_pos i)) t)
            (div_pos (hs_pos i) (hd_pos i)))
  have hrpow_div : (l i / d i) ^ t * (s i / d i) = (l i ^ t * s i) / d i ^ (1 + t) := by
    rw [Real.div_rpow (le_of_lt (hl_pos i)) (le_of_lt (hd_pos i)),
      Real.rpow_add (hd_pos i) 1 t, Real.rpow_one]
    dsimp only [d, l]
    field_simp [ne_of_gt (hd_pos i), ne_of_gt (Real.rpow_pos_of_pos (hd_pos i) t)]
  rw [hrpow_div, one_le_div (Real.rpow_pos_of_pos (hd_pos i) (1 + t))] at hge1
  exact hge1

/-- **Unconditional Transitive-Triple-Free Weighted `Skew-OAI` Theorem (`astra_skew_oai` §9):**
    For every transitive-triple-free oriented digraph `D` (directed triangles allowed!),
    every probability law `x ∈ Δ_n`, and every real `t ≥ 0`, some vertex `i` in the support
    of `x` satisfies `d_i ^ (1 + t) ≤ l_i ^ t * s_i` (with `s_i = x(strictSecondOutNbrs i)`),
    and hence `(1 + t) d_i ≤ t l_i + s_i`. -/
theorem no_transitive_triple_weighted_skew_oai {n : ℕ}
    (D : OrientedDigraph n)
    (htf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1)
    (t : ℝ) (ht : 0 ≤ t) :
    ∃ i : Fin n, 0 < x i ∧
      (∑ j ∈ D.outNbrs i, x j) ^ (1 + t) ≤
        (∑ j ∈ D.inNbrs i, x j) ^ t * (∑ j ∈ D.strictSecondOutNbrs i, x j) ∧
      (1 + t) * (∑ j ∈ D.outNbrs i, x j) ≤
        t * (∑ j ∈ D.inNbrs i, x j) + (∑ j ∈ D.strictSecondOutNbrs i, x j) := by
  let supp : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
  have hsupp_ne : supp.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall0 : ∀ i : Fin n, x i = 0 := fun i => by
      by_contra hne
      have : i ∈ supp := Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, lt_of_le_of_ne (hx_nn i) (Ne.symm hne)⟩
      rw [h] at this; simp at this
    simp_rw [hall0, Finset.sum_const_zero] at hx_sum; norm_num at hx_sum
  let IsClosedInSupp (S : Finset (Fin n)) : Prop :=
    S ⊆ supp ∧ S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ supp, D.adj u v = true → v ∈ S
  have hclosed_ex : ∃ k : ℕ, ∃ S : Finset (Fin n), IsClosedInSupp S ∧ S.card = k :=
    ⟨supp.card, supp, ⟨Subset.rfl, hsupp_ne, fun _ _ _ hv _ => hv⟩, rfl⟩
  let k0 := Nat.find hclosed_ex
  obtain ⟨S, ⟨hS_sub, hS_ne, hS_closed⟩, hS_card⟩ := Nat.find_spec hclosed_ex
  change S.card = k0 at hS_card
  have hk0_pos : 0 < k0 := by rw [← hS_card]; exact Finset.card_pos.mpr hS_ne
  by_cases h1 : k0 = 1
  · rw [h1] at hS_card
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hS_card
    have hu_pos : 0 < x u := (Finset.mem_filter.mp (hS_sub (Finset.mem_singleton_self u))).2
    have hdu_zero : ∑ j ∈ D.outNbrs u, x j = 0 :=
      Finset.sum_eq_zero fun j hj => by
        by_contra hne
        have hj_supp : j ∈ supp := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hx_nn j) (Ne.symm hne)⟩
        have hj_in : j ∈ ({u} : Finset (Fin n)) :=
          hS_closed u (Finset.mem_singleton_self u) j hj_supp (Finset.mem_filter.mp hj).2
        rw [Finset.mem_singleton.mp hj_in] at hj
        have hself := (Finset.mem_filter.mp hj).2
        rw [D.irrefl u] at hself; exact Bool.false_ne_true hself
    refine ⟨u, hu_pos, ?_, ?_⟩
    · rw [hdu_zero, Real.zero_rpow (by linarith : 1 + t ≠ 0)]
      exact mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => hx_nn j) t)
        (Finset.sum_nonneg fun j _ => hx_nn j)
    · rw [hdu_zero, mul_zero]
      exact add_nonneg (mul_nonneg ht (Finset.sum_nonneg fun j _ => hx_nn j))
        (Finset.sum_nonneg fun j _ => hx_nn j)
  · have hk0_ge2 : 2 ≤ k0 := by omega
    let e : S ≃ Fin k0 := S.equivFin.trans (finCongr hS_card)
    let DS : OrientedDigraph k0 :=
      { adj := fun a b => D.adj (e.symm a).1 (e.symm b).1
        irrefl := fun a => D.irrefl (e.symm a).1
        antisymm := fun a b h => D.antisymm (e.symm a).1 (e.symm b).1 h }
    have hDS_tf : ∀ a b c : Fin k0, DS.adj a b = true → DS.adj b c = true → DS.adj a c = false :=
      fun a b c hab hbc => htf _ _ _ hab hbc
    have hDS_sc : HasNoSinkCut DS := by
      intro T hT_ne hT_lt
      by_contra hno_out
      push Not at hno_out
      let S' : Finset (Fin n) := T.image fun a => (e.symm a).1
      have hS'_card : S'.card = T.card := by
        refine Finset.card_image_of_injective T fun a b hab => ?_
        have hsub_eq : e.symm a = e.symm b := Subtype.ext hab
        exact e.symm.injective hsub_eq
      have hS'_closed : IsClosedInSupp S' := by
        refine ⟨?_, hT_ne.image _, ?_⟩
        · intro u hu
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hu
          exact hS_sub (e.symm a).2
        · intro u hu v hv huv
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
          have hvS : v ∈ S := hS_closed (e.symm a).1 (e.symm a).2 v hv huv
          let b : Fin k0 := e ⟨v, hvS⟩
          have hb_eq : (e.symm b).1 = v := by simp [b]
          by_cases hbT : b ∈ T
          · exact Finset.mem_image.mpr ⟨b, hbT, hb_eq⟩
          · have hf := hno_out a ha b hbT
            dsimp only [DS] at hf
            rw [hb_eq, huv] at hf; exact absurd hf (by decide)
      exact Nat.find_min hclosed_ex (hS'_card ▸ hT_lt) ⟨S', hS'_closed, rfl⟩
    let M : ℝ := ∑ u ∈ S, x u
    have hM_pos : 0 < M := Finset.sum_pos (fun u hu => (Finset.mem_filter.mp (hS_sub hu)).2) hS_ne
    let y : Fin k0 → ℝ := fun a => x (e.symm a).1 / M
    have hy_pos : ∀ a : Fin k0, 0 < y a := fun a =>
      div_pos (Finset.mem_filter.mp (hS_sub (e.symm a).2)).2 hM_pos
    have hdy_pos : ∀ a : Fin k0, 0 < ∑ b ∈ DS.outNbrs a, y b := fun a => by
      have hlt : ({a} : Finset (Fin k0)).card < k0 := by simp; omega
      obtain ⟨u, hu, b, _, hub⟩ := hDS_sc {a} (Finset.singleton_nonempty a) hlt
      rw [Finset.mem_singleton.mp hu] at hub
      exact lt_of_lt_of_le (hy_pos b)
        (Finset.single_le_sum (fun c _ => le_of_lt (hy_pos c))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hub⟩))
    have hly_pos : ∀ a : Fin k0, 0 < ∑ b ∈ DS.inNbrs a, y b := fun a => by
      have hne_c : ({a}ᶜ : Finset (Fin k0)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
      have hlt_c : ({a}ᶜ : Finset (Fin k0)).card < k0 := by
        rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; omega
      obtain ⟨b, _, v, hv, hbv⟩ := hDS_sc {a}ᶜ hne_c hlt_c
      have hva : v = a := by simpa using hv
      rw [hva] at hbv
      exact lt_of_lt_of_le (hy_pos b)
        (Finset.single_le_sum (fun c _ => le_of_lt (hy_pos c))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbv⟩))
    let P : Fin k0 → Fin k0 → ℝ := fun a b =>
      if DS.adj a b = true then y b / (∑ c ∈ DS.outNbrs a, y c) else 0
    have hP_nn : ∀ a b : Fin k0, 0 ≤ P a b := fun a b => by
      dsimp only [P]; split_ifs
      · exact div_nonneg (le_of_lt (hy_pos b)) (le_of_lt (hdy_pos a))
      · norm_num
    have hP_row : ∀ a : Fin k0, ∑ b : Fin k0, P a b = 1 := fun a => by
      dsimp only [P]
      rw [← Finset.sum_filter, ← Finset.sum_div]
      exact div_self (ne_of_gt (hdy_pos a))
    obtain ⟨π, hπ_nn, hπ_sum, hstat⟩ := exists_stationary_dist_of_stochastic hk0_pos P hP_nn hP_row
    have hπ_pos : ∀ a : Fin k0, 0 < π a :=
      stationary_dist_pos_of_noSinkCut DS hDS_sc P hP_nn
        (fun a b hab => by dsimp only [P]; rw [ite_eq_left hab]; exact div_pos (hy_pos b) (hdy_pos a))
        π hπ_nn hπ_sum hstat
    have hstat' : ∀ b : Fin k0,
        ∑ a ∈ DS.inNbrs b, π a * (y b / ∑ c ∈ DS.outNbrs a, y c) = π b := fun b => by
      rw [← hstat b]
      dsimp only [P]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]; rfl
    obtain ⟨a, ha⟩ := no_transitive_triple_kl_product_of_stat DS hDS_tf y hy_pos hdy_pos hly_pos
      π hπ_pos hπ_sum hstat' t ht
    let u : Fin n := (e.symm a).1
    have hu_pos : 0 < x u := (Finset.mem_filter.mp (hS_sub (e.symm a).2)).2
    have hdy_eq : ∑ b ∈ DS.outNbrs a, y b = (∑ j ∈ D.outNbrs u, x j) / M := by
      dsimp only [y]; rw [← Finset.sum_div]; congr 1
      have h1 : ∑ b ∈ DS.outNbrs a, x (e.symm b).1 = ∑ j ∈ D.outNbrs u ∩ S, x j :=
        Finset.sum_bij (fun b _ => (e.symm b).1)
          (fun b hb => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, (e.symm b).2⟩)
          (fun b₁ _ b₂ _ h => e.symm.injective (Subtype.ext h))
          (fun j hj => ⟨e ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              show D.adj u (e.symm (e ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      refine Finset.sum_subset Finset.inter_subset_left fun j hj hnot => ?_
      by_contra hne
      have hj_supp : j ∈ supp := Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, lt_of_le_of_ne (hx_nn j) (Ne.symm hne)⟩
      exact hnot (Finset.mem_inter.mpr ⟨hj, hS_closed u (e.symm a).2 j hj_supp (Finset.mem_filter.mp hj).2⟩)
    have hly_le : ∑ b ∈ DS.inNbrs a, y b ≤ (∑ j ∈ D.inNbrs u, x j) / M := by
      dsimp only [y]; rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
      have h1 : ∑ b ∈ DS.inNbrs a, x (e.symm b).1 = ∑ j ∈ D.inNbrs u ∩ S, x j :=
        Finset.sum_bij (fun b _ => (e.symm b).1)
          (fun b hb => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, (e.symm b).2⟩)
          (fun b₁ _ b₂ _ h => e.symm.injective (Subtype.ext h))
          (fun j hj => ⟨e ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              show D.adj (e.symm (e ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 u = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun j _ _ => hx_nn j
    have hsy_le : ∑ b ∈ DS.strictSecondOutNbrs a, y b ≤ (∑ j ∈ D.strictSecondOutNbrs u, x j) / M := by
      dsimp only [y]; rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_pos)
      have h1 : ∑ b ∈ DS.strictSecondOutNbrs a, x (e.symm b).1 =
          ∑ j ∈ (DS.strictSecondOutNbrs a).image (fun b => (e.symm b).1), x j :=
        (Finset.sum_image fun b₁ _ b₂ _ h => e.symm.injective (Subtype.ext h)).symm
      rw [h1]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hx_nn j
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hne, hno, c, hac, hcb⟩ := (Finset.mem_filter.mp hb).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hno, (e.symm c).1, hac, hcb⟩
      intro heq; exact hne (e.symm.injective (Subtype.ext heq))
    have hprod_div : ((∑ j ∈ D.outNbrs u, x j) / M) ^ (1 + t) ≤
        ((∑ j ∈ D.inNbrs u, x j) / M) ^ t * ((∑ j ∈ D.strictSecondOutNbrs u, x j) / M) := by
      have h1 : (∑ b ∈ DS.outNbrs a, y b) ^ (1 + t) ≤
          ((∑ j ∈ D.inNbrs u, x j) / M) ^ t * ((∑ j ∈ D.strictSecondOutNbrs u, x j) / M) :=
        le_trans ha (mul_le_mul
          (Real.rpow_le_rpow (Finset.sum_nonneg fun b _ => le_of_lt (hy_pos b)) hly_le ht)
          hsy_le
          (Finset.sum_nonneg fun b _ => le_of_lt (hy_pos b))
          (Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => hx_nn j) (le_of_lt hM_pos)) t))
      rwa [hdy_eq] at h1
    have hdu_pos : 0 < ∑ j ∈ D.outNbrs u, x j := by
      have := hdy_pos a; rw [hdy_eq, div_pos_iff_of_pos_right hM_pos] at this; exact this
    have hlu_pos : 0 < ∑ j ∈ D.inNbrs u, x j := by
      have := lt_of_lt_of_le (hly_pos a) hly_le; rw [div_pos_iff_of_pos_right hM_pos] at this; exact this
    have hsu_pos : 0 < ∑ j ∈ D.strictSecondOutNbrs u, x j := by
      have hsy_pos : 0 < ∑ b ∈ DS.strictSecondOutNbrs a, y b := by
        have hpos_rhs : 0 < (∑ b ∈ DS.outNbrs a, y b) ^ (1 + t) :=
          Real.rpow_pos_of_pos (hdy_pos a) (1 + t)
        have hlt_mul := lt_of_lt_of_le hpos_rhs ha
        by_contra hle; push Not at hle
        have h0 : ∑ b ∈ DS.strictSecondOutNbrs a, y b = 0 :=
          le_antisymm hle (Finset.sum_nonneg fun b _ => le_of_lt (hy_pos b))
        rw [h0, mul_zero] at hlt_mul; linarith
      have := lt_of_lt_of_le hsy_pos hsy_le; rw [div_pos_iff_of_pos_right hM_pos] at this; exact this
    have hgeom : (∑ j ∈ D.outNbrs u, x j) ^ (1 + t) ≤
        (∑ j ∈ D.inNbrs u, x j) ^ t * (∑ j ∈ D.strictSecondOutNbrs u, x j) := by
      have hMpow_pos : 0 < M ^ (1 + t) := Real.rpow_pos_of_pos hM_pos (1 + t)
      rw [Real.div_rpow (le_of_lt hdu_pos) (le_of_lt hM_pos),
        Real.div_rpow (le_of_lt hlu_pos) (le_of_lt hM_pos)] at hprod_div
      have hmul := mul_le_mul_of_nonneg_right hprod_div (le_of_lt hMpow_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hMpow_pos)] at hmul
      have hrhs_simp : (∑ j ∈ D.inNbrs u, x j) ^ t / M ^ t *
          ((∑ j ∈ D.strictSecondOutNbrs u, x j) / M) * M ^ (1 + t) =
          (∑ j ∈ D.inNbrs u, x j) ^ t * (∑ j ∈ D.strictSecondOutNbrs u, x j) := by
        rw [Real.rpow_add hM_pos 1 t, Real.rpow_one]
        field_simp [ne_of_gt hM_pos, ne_of_gt (Real.rpow_pos_of_pos hM_pos t)]
      rwa [hrhs_simp] at hmul
    -- Weighted AM-GM via `log(z) ≤ z - 1`
    have harith : (1 + t) * (∑ j ∈ D.outNbrs u, x j) ≤
        t * (∑ j ∈ D.inNbrs u, x j) + (∑ j ∈ D.strictSecondOutNbrs u, x j) := by
      set du := ∑ j ∈ D.outNbrs u, x j
      set lu := ∑ j ∈ D.inNbrs u, x j
      set su := ∑ j ∈ D.strictSecondOutNbrs u, x j
      have h1 : Real.log (lu / du) ≤ lu / du - 1 := Real.log_le_sub_one_of_pos (div_pos hlu_pos hdu_pos)
      have h2 : Real.log (su / du) ≤ su / du - 1 := Real.log_le_sub_one_of_pos (div_pos hsu_pos hdu_pos)
      have hlog_ge : 0 ≤ t * Real.log (lu / du) + Real.log (su / du) := by
        have hratio : 1 ≤ (lu / du) ^ t * (su / du) := by
          rw [Real.div_rpow (le_of_lt hlu_pos) (le_of_lt hdu_pos)]
          have hEq : lu ^ t / du ^ t * (su / du) = (lu ^ t * su) / du ^ (1 + t) := by
            rw [Real.rpow_add hdu_pos 1 t, Real.rpow_one]
            field_simp [ne_of_gt hdu_pos, ne_of_gt (Real.rpow_pos_of_pos hdu_pos t)]
          rw [hEq, one_le_div (Real.rpow_pos_of_pos hdu_pos (1 + t))]; exact hgeom
        have hlog := Real.log_le_log one_pos hratio
        rw [Real.log_one,
          Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (div_pos hlu_pos hdu_pos) t))
                       (ne_of_gt (div_pos hsu_pos hdu_pos)),
          Real.log_rpow (div_pos hlu_pos hdu_pos) t] at hlog
        exact hlog
      have hbound : 0 ≤ t * (lu / du - 1) + (su / du - 1) := by nlinarith [hlog_ge, h1, h2, ht]
      have hmul := mul_le_mul_of_nonneg_right hbound (le_of_lt hdu_pos)
      have hsimp : (t * (lu / du - 1) + (su / du - 1)) * du = t * lu + su - (1 + t) * du := by
        field_simp [ne_of_gt hdu_pos]; ring
      linarith [hmul, hsimp]
    exact ⟨u, hu_pos, hgeom, harith⟩

/-- **Weighted `CH(3)` Closed Unconditionally on Transitive-Triple-Free Digraphs (`astra_skew_oai` §9):**
    Every triangle-free, transitive-triple-free oriented digraph `D` and every `x ∈ Δ_n`
    admits a vertex `i` with `x_i > 0` and `x_i + 3 x(O_i) ≤ 1`. -/
theorem no_transitive_triple_TF_weighted_CH3 {n : ℕ}
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedTriangle)
    (htf : ∀ a b c : Fin n, D.adj a b = true → D.adj b c = true → D.adj a c = false)
    (x : Fin n → ℝ) (hx_nn : ∀ i : Fin n, 0 ≤ x i) (hx_sum : ∑ i : Fin n, x i = 1) :
    ∃ i : Fin n, 0 < x i ∧ x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1 := by
  obtain ⟨i, hi_pos, _, harith⟩ := no_transitive_triple_weighted_skew_oai D htf x hx_nn hx_sum 1 zero_le_one
  have hSeq := strictSecondOutNbrs_eq_secondOutNbrs D hfree i
  rw [hSeq] at harith
  have hs_le_g : ∑ j ∈ D.secondOutNbrs i, x j ≤ ∑ j ∈ D.gapNbrs i, x j :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => by
        simp only [OrientedDigraph.secondOutNbrs, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [OrientedDigraph.gapNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hk.1, Bool.eq_false_iff.mpr hk.2.1, Bool.eq_false_iff.mpr hk.2.2.1⟩)
      fun j _ _ => hx_nn j
  have hpart := gapNbrs_partition_sum D x i
  exact ⟨i, hi_pos, by linarith [harith, hs_le_g, hpart, hx_sum]⟩


end DATG.Capstone

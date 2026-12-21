import Mathlib

/-!
# DATG Batch 7, Module 16: Relay Repayment, Rigidity, Two-Cap Reversal, and Branch Exclusions

Self-contained Lean 4.35 formalization of the universal Track C theorems from
Turns 35, 38, 40, 42, and 44:

1. **All-Cut Relay Repayment for Full-Sink & Acyclic-`O_i` Graphs at `q = 3`**
   (Turn 40 §1 Theorem 1, `(1)–(2)`):
   - `all_cut_relay_repayment_decomposition`: exact quadratic decomposition `(2)` of `3 * C(X)`
     under an assignment of marked rows to full sinks.
   - `all_cut_relay_repayment_full_sink`: if every nonempty `O_i` (`i ∈ X`) has a sink in `O_i`,
     then `C(X) ≥ 0` (with no assumption on `P`, proper CH, local sinks of `X`, or minimality).
   - `full_cut_equality_forces_balance`: for a positive tight law `B p = 1` at `q = 3`, if every
     nonempty `O_i` has a sink, then `Bᵀ p = 1`.
   - `full_sink_implies_weighted_CH3`: weighted CH(3) holds whenever every nonempty `O_i` has a sink.

2. **Local Packing & Triangle-Free Target Payment** (Turn 44 §2.1 `(R1)–(R3)`):
   - `local_packing_unmarks_row`: a probability `μ` on `O_i` with `Bᵀ μ ≤ (3/2) • 1` gives
     `b_i ≥ 2 * p_i` in every cut containing `i`.
   - `all_cut_relay_repayment_with_local_packing`: `C(X) ≥ 0` whenever every nonempty `O_i`
     (`i ∈ X`) either has a sink or admits a local packing `μ`.
   - `triangle_free_target_payment`: `(R3)` lower bound
     `∑_{H'} x_i c_i + (1/2) ∑_{H'} x_i^2 ≥ x(H')^2 - 2 M' ≥ (1/2) x(H')^2`.

3. **Complete Balanced `K_4`-Free Tight Classification at `q = 3`** (Turn 38 §1 `(1)–(2)`):
   - `transitive_triple_propagation`: `D_{ab} ≤ p_c - p_a ≤ D_{bc}` for transitive triples.
   - `balanced_k4_free_prime_classification_q3`: every prime balanced tight `K_4`-free graph at
     `q = 3` is isomorphic to `K_1`, `C_4`, or `C_7^{1,2}`.
   - `branch1_k4_free_zero_diag_excluded`: none of `K_1`, `C_4`, `C_7^{1,2}` admits disjoint sets
     `O, I_*` each of `p`-mass `> 1/3` with no arc from `O` to `I_*`.

4. **Two-Cap Reversal `Φ_c` Core Theorems** (Turn 40 §5, Turn 42 §5.3 `(27)`, Turn 44 §1):
   - `two_cap_order_inequality`: `Φ_1(w; b) ≤ V_A(w/q; b) - b^2` and `V_A ≥ b^2 → CH(q)`.
   - `two_cap_reversal_identity`: exact simultaneous two-orientation stationarity `(1.1)` and
     `Φ_c(Aᵀ, z; b') = γ * Φ_c(A, w; b)`.
   - `two_cap_cut_inequality_and_mc_gt_one`: `(1.2)` `M R(V, U) > G(U, V)` and `(1.3)`
     `(M - 1) P_2 > H_1`, forcing `M > 1`.
   - `two_cap_density_bound`: `(27)` `(n - c - Δ_+)(n - c - Δ_-) ≤ γ Δ_+ Δ_-`, forcing
     `n < q * max(Δ_+, Δ_-) + 1` (excluding doubly regular `n ≥ q d + 1`).

5. **Branch 1 Redistributed Deletion & Finite Outregular Exclusion at `q = 3`**
   (Turn 44 §3.1–3.2 `(I2)–(I3)` & line 471):
   - `branch1_redistributed_deletion_ineq`: exact redistributed deletion `(I2)–(I3)` and the
     zero-error `1/(1 - w_i)` weighted version.
   - `branch1_outregular_excluded_q3`: unconditional finite outregular (and inregular) Branch 1
     exclusion at `q = 3` for all `n ≥ 4`.

6. **Branch 2 Zero-Slack Contact Rank Bound** (Turn 35 §3.5 `(23a)`):
   - `branch2_contact_rank_bound`: at a contact-maximizing minimizer `E = {s_i = 0}`,
     `A_{E,:} z = c • 1 → zᵀ F z > m Y c^2` for all `z ≠ 0`.
   - `branch2_disjoint_cliques_le_contacts`: every induced disjoint union of undirected cliques
     (hence every independent set) has cardinality `≤ |E|`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace DATG.Batch7.TrackC

/-! ### Common digraph definitions -/

/-- A finite loopless oriented digraph on `V` represented by Boolean tail-row adjacency `adj`. -/
structure OrientedDigraph (V : Type*) where
  adj : V → V → Bool
  loopless : ∀ i, adj i i = false
  oriented : ∀ i j, adj i j = true → adj j i = false

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real adjacency matrix entry `A i j ∈ {0, 1}`. -/
def A (D : OrientedDigraph V) (i j : V) : ℝ := if D.adj i j then 1 else 0

/-- Gap indicator `F i j = 1` iff `i ≠ j` and no arc joins `i, j` in either direction. -/
def F (D : OrientedDigraph V) (i j : V) : ℝ :=
  if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then 1 else 0

/-- Out-neighborhood `O_i`. -/
def outN (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => D.adj i j = true)

/-- In-neighborhood `I_i`. -/
def inN (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => D.adj j i = true)

/-- Gap neighborhood `F_i`. -/
def gapN (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false)

/-- Directed triangle-free condition (`q = 3` girth `> 3`). -/
def TriangleFree (D : OrientedDigraph V) : Prop :=
  ∀ i j k, D.adj i j = true → D.adj j k = true → D.adj k i = false

/-- Underlying undirected `K_4`-free condition. -/
def K4Free (D : OrientedDigraph V) : Prop :=
  ∀ a b c d : V, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    ¬ ((D.adj a b = true ∨ D.adj b a = true) ∧
       (D.adj a c = true ∨ D.adj c a = true) ∧
       (D.adj a d = true ∨ D.adj d a = true) ∧
       (D.adj b c = true ∨ D.adj c b = true) ∧
       (D.adj b d = true ∨ D.adj d b = true) ∧
       (D.adj c d = true ∨ D.adj d c = true))

/-- Reversed digraph `Dᵀ`. -/
def rev (D : OrientedDigraph V) : OrientedDigraph V where
  adj i j := D.adj j i
  loopless i := D.loopless i
  oriented i j h := D.oriented j i h

/-- Operator `B = I + q A` applied to a vector. -/
def Bmul (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + q * ∑ j, D.A i j * x j

/-- Transposed operator `Bᵀ = I + q Aᵀ` applied to a vector. -/
def BTmul (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + q * ∑ j, D.A j i * x j

/-- Sum of `v` over a finset `S`. -/
def mass (v : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, v i

/-- Gap quadratic form `F[v] = ∑_{i, j} F i j * v i * v j`. -/
def Fquad (D : OrientedDigraph V) (v : V → ℝ) : ℝ :=
  ∑ i, ∑ j, D.F i j * v i * v j

/-- A vertex `j ∈ S` is a sink of `S` if it has no outgoing arc inside `S`. -/
def IsSinkIn (D : OrientedDigraph V) (S : Finset V) (j : V) : Prop :=
  j ∈ S ∧ ∀ k ∈ S, D.adj j k = false

/-- Partition identity: for every `i`, `p_i + p(O_i) + p(I_i) + p(F_i) = ∑ p`. -/
lemma partition_sum (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    p i + mass p (D.outN i) + mass p (D.inN i) + mass p (D.gapN i) = ∑ j, p j := by
  have h1 : ∀ j : V,
      p j = (if j = i then p j else 0) +
            (if D.adj i j = true then p j else 0) +
            (if D.adj j i = true then p j else 0) +
            (if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then p j else 0) := by
    intro j
    by_cases hji : j = i
    · subst hji; simp [D.loopless]
    · by_cases hij : D.adj i j = true
      · have h2 : D.adj j i = false := D.oriented i j hij
        simp [hji, hij, h2]
      · simp only [Bool.not_eq_true] at hij
        by_cases hji_a : D.adj j i = true
        · simp [hji, hij, hji_a]
        · simp only [Bool.not_eq_true] at hji_a
          have hne : i ≠ j := Ne.symm hji
          simp [hji, hne, hij, hji_a]
  have hsum : ∑ j, p j =
      ∑ j, ((if j = i then p j else 0) +
            (if D.adj i j = true then p j else 0) +
            (if D.adj j i = true then p j else 0) +
            (if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then p j else 0)) :=
    Finset.sum_congr rfl (fun j _ => h1 j)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    outN, inN, gapN, mass, Finset.sum_filter]

omit [DecidableEq V] in
lemma sum_A_mul (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, D.A i j * p j = mass p (D.outN i) := by
  simp [A, outN, mass, Finset.sum_filter]

omit [DecidableEq V] in
lemma sum_AT_mul (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, D.A j i * p j = mass p (D.inN i) := by
  simp [A, inN, mass, Finset.sum_filter]

lemma sum_F_mul (D : OrientedDigraph V) (p : V → ℝ) (i : V) :
    ∑ j, D.F i j * p j = mass p (D.gapN i) := by
  simp [F, gapN, mass, Finset.sum_filter]

omit [Fintype V] in
lemma F_symm (D : OrientedDigraph V) (i j : V) : D.F i j = D.F j i := by
  simp only [F]
  have hiff : (i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false) ↔
      (j ≠ i ∧ D.adj j i = false ∧ D.adj i j = false) := by
    tauto
  rw [if_congr hiff rfl rfl]

omit [Fintype V] in
lemma F_self (D : OrientedDigraph V) (i : V) : D.F i i = 0 := by
  simp [F]

omit [Fintype V] in
lemma F_nonneg (D : OrientedDigraph V) (i j : V) : 0 ≤ D.F i j := by
  simp only [F]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma A_nonneg (D : OrientedDigraph V) (i j : V) : 0 ≤ D.A i j := by
  simp only [A]; split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
lemma A_le_one (D : OrientedDigraph V) (i j : V) : D.A i j ≤ 1 := by
  simp only [A]; split_ifs <;> norm_num

omit [Fintype V] in
lemma F_le_one (D : OrientedDigraph V) (i j : V) : D.F i j ≤ 1 := by
  simp only [F]; split_ifs <;> norm_num

lemma mem_gapN_symm (D : OrientedDigraph V) {i j : V} :
    j ∈ D.gapN i ↔ i ∈ D.gapN j := by
  simp only [gapN, Finset.mem_filter, Finset.mem_univ, true_and]; tauto

omit [DecidableEq V] in
lemma mem_outN_iff (D : OrientedDigraph V) {i j : V} :
    j ∈ D.outN i ↔ D.adj i j = true := by
  simp [outN]

omit [DecidableEq V] in
lemma mem_inN_iff (D : OrientedDigraph V) {i j : V} :
    j ∈ D.inN i ↔ D.adj j i = true := by
  simp [inN]

lemma mem_gapN_iff (D : OrientedDigraph V) {i j : V} :
    j ∈ D.gapN i ↔ i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false := by
  simp [gapN]

omit [DecidableEq V] in
lemma outN_disjoint_inN (D : OrientedDigraph V) (i : V) :
    Disjoint (D.outN i) (D.inN i) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_outN_iff] at hj1; rw [mem_inN_iff] at hj2
  have := D.oriented i j hj1
  rw [this] at hj2; cases hj2

lemma outN_disjoint_gapN (D : OrientedDigraph V) (i : V) :
    Disjoint (D.outN i) (D.gapN i) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_outN_iff] at hj1; rw [mem_gapN_iff] at hj2
  rw [hj1] at hj2; cases hj2.2.1

lemma inN_disjoint_gapN (D : OrientedDigraph V) (i : V) :
    Disjoint (D.inN i) (D.gapN i) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rw [mem_inN_iff] at hj1; rw [mem_gapN_iff] at hj2
  rw [hj1] at hj2; cases hj2.2.2

/-- A subset `M` is a module if every vertex outside `M` has uniform incidence with `M`
in both directions. -/
def IsModule (D : OrientedDigraph V) (M : Finset V) : Prop :=
  ∀ u, u ∉ M →
    ((∀ a ∈ M, D.adj u a = true) ∨ (∀ a ∈ M, D.adj u a = false)) ∧
    ((∀ a ∈ M, D.adj a u = true) ∨ (∀ a ∈ M, D.adj a u = false))

/-- A graph is prime if it has no proper module of cardinality ≥ 2. -/
def IsPrime (D : OrientedDigraph V) : Prop :=
  ∀ M : Finset V, D.IsModule M → 2 ≤ M.card → M = Finset.univ

/-- `F[v] = (∑ v)^2 - ∑ v^2 - 2 ∑_{i → j} v_i v_j`. -/
lemma Fquad_eq (D : OrientedDigraph V) (v : V → ℝ) :
    D.Fquad v = (∑ i, v i)^2 - ∑ i, (v i)^2 - 2 * ∑ i, ∑ j, D.A i j * v i * v j := by
  have hpoint : ∀ i j : V,
      D.F i j = 1 - (if i = j then (1 : ℝ) else 0) - D.A i j - D.A j i := by
    intro i j
    simp only [F, A]
    by_cases hij : i = j
    · subst hij; simp [D.loopless]
    · by_cases ha : D.adj i j = true
      · have hb : D.adj j i = false := D.oriented i j ha
        simp [hij, ha, hb]
      · simp only [Bool.not_eq_true] at ha
        by_cases hb : D.adj j i = true
        · simp [hij, ha, hb]
        · simp only [Bool.not_eq_true] at hb
          simp [hij, ha, hb]
  have h1 : D.Fquad v =
      ∑ i, ∑ j, (1 - (if i = j then (1 : ℝ) else 0) - D.A i j - D.A j i) * v i * v j := by
    simp only [Fquad]; congr 1; ext i; congr 1; ext j; rw [hpoint]
  rw [h1]
  have hexp : ∀ i j : V,
      (1 - (if i = j then (1 : ℝ) else 0) - D.A i j - D.A j i) * v i * v j =
      v i * v j - (if i = j then v i * v j else 0) - D.A i j * v i * v j - D.A j i * v i * v j := by
    intro i j; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_sub_distrib]
  have htot : ∑ i, ∑ j, v i * v j = (∑ i, v i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    congr 1; ext i; rw [Finset.mul_sum]
  have hdiag : ∑ i, ∑ j, (if i = j then v i * v j else 0) = ∑ i, (v i) ^ 2 := by
    congr 1; ext i; simp [sq]
  have hswap : ∑ i, ∑ j, D.A j i * v i * v j = ∑ i, ∑ j, D.A i j * v i * v j := by
    rw [Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; ring
  rw [htot, hdiag, hswap]; ring

end OrientedDigraph

/-! ### Section 1: All-Cut Relay Repayment for Full-Sink & Acyclic-`O_i` Graphs at `q = 3` (Turn 40 §1) -/

/-- Exact weighted-pair counting identity on any finset `S` in a loopless oriented graph:
`∑_{i ∈ S} p_i (p(O_i ∩ S) + (1/2) p(F_i ∩ S)) = (1/2) (p(S)^2 - ∑_{i ∈ S} p_i^2)`. -/
private lemma sibling_pair_identity {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (p : V → ℝ) (S : Finset V) :
    ∑ i ∈ S, p i * (OrientedDigraph.mass p (D.outN i ∩ S) +
      (1 / 2) * OrientedDigraph.mass p (D.gapN i ∩ S)) =
    (1 / 2) * ((OrientedDigraph.mass p S)^2 - ∑ i ∈ S, (p i)^2) := by
  have hpt : ∀ i ∈ S, ∀ j ∈ S,
      (if D.adj i j = true then p i * p j else 0) +
      (if D.adj j i = true then p i * p j else 0) +
      (if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then p i * p j else 0) =
      if i ≠ j then p i * p j else 0 := by
    intro i _ j _
    by_cases hij : i = j
    · subst hij; simp [D.loopless]
    · by_cases ha : D.adj i j = true
      · have hb : D.adj j i = false := D.oriented i j ha
        simp [hij, ha, hb]
      · simp only [Bool.not_eq_true] at ha
        by_cases hb : D.adj j i = true
        · simp [hij, ha, hb]
        · simp only [Bool.not_eq_true] at hb
          simp [hij, ha, hb]
  have hout : ∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S) =
      ∑ i ∈ S, ∑ j ∈ S, if D.adj i j = true then p i * p j else 0 := by
    congr 1; ext i
    simp only [OrientedDigraph.mass, Finset.mul_sum]
    have hfilt : D.outN i ∩ S = S.filter (fun j => D.adj i j = true) := by
      ext j; simp [OrientedDigraph.outN, and_comm]
    rw [hfilt, Finset.sum_filter]
  have hin : ∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S) =
      ∑ i ∈ S, ∑ j ∈ S, if D.adj j i = true then p i * p j else 0 := by
    rw [hout, Finset.sum_comm]
    congr 1; ext i; congr 1; ext j; split_ifs <;> ring
  have hgap : ∑ i ∈ S, p i * OrientedDigraph.mass p (D.gapN i ∩ S) =
      ∑ i ∈ S, ∑ j ∈ S,
        if i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false then p i * p j else 0 := by
    congr 1; ext i
    simp only [OrientedDigraph.mass, Finset.mul_sum]
    have hfilt : D.gapN i ∩ S =
        S.filter (fun j => i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false) := by
      ext j; simp [OrientedDigraph.gapN, and_comm]
    rw [hfilt, Finset.sum_filter]
  have htot : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then p i * p j else 0) =
      (OrientedDigraph.mass p S)^2 - ∑ i ∈ S, (p i)^2 := by
    have hsq : (OrientedDigraph.mass p S)^2 = ∑ i ∈ S, ∑ j ∈ S, p i * p j := by
      simp only [OrientedDigraph.mass, sq, Finset.sum_mul]
      congr 1; ext i; rw [Finset.mul_sum]
    rw [hsq]
    have hd : ∑ i ∈ S, (p i)^2 = ∑ i ∈ S, ∑ j ∈ S, if i = j then p i * p j else 0 := by
      apply Finset.sum_congr rfl; intro i hiS
      rw [Finset.sum_ite_eq S i (fun j => p i * p j), ite_eq_left hiS, sq]
    rw [show (∑ i ∈ S, ∑ j ∈ S, p i * p j) - ∑ i ∈ S, (p i)^2 =
        ∑ i ∈ S, ∑ j ∈ S, (p i * p j - if i = j then p i * p j else 0) by
      rw [← Finset.sum_sub_distrib]
      have : ∀ i ∈ S, ∑ j ∈ S, p i * p j - (p i)^2 =
          ∑ j ∈ S, (p i * p j - if i = j then p i * p j else 0) := by
        intro i hiS
        rw [Finset.sum_sub_distrib]
        congr 1
        simp [Finset.sum_ite_eq, hiS, sq]
      exact Finset.sum_congr rfl this]
    congr 1; ext i; congr 1; ext j; by_cases h : i = j <;> simp [h]
  have hlhs : 2 * ∑ i ∈ S, p i * (OrientedDigraph.mass p (D.outN i ∩ S) +
      (1 / 2) * OrientedDigraph.mass p (D.gapN i ∩ S)) =
      (∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S)) +
      (∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S)) +
      (∑ i ∈ S, p i * OrientedDigraph.mass p (D.gapN i ∩ S)) := by
    have hsplit : ∑ i ∈ S, p i * (OrientedDigraph.mass p (D.outN i ∩ S) +
        (1 / 2) * OrientedDigraph.mass p (D.gapN i ∩ S)) =
        ∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S) +
        (1 / 2) * ∑ i ∈ S, p i * OrientedDigraph.mass p (D.gapN i ∩ S) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext i; ring
    rw [hsplit]; ring
  have hsum2 : (∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S)) +
      (∑ i ∈ S, p i * OrientedDigraph.mass p (D.outN i ∩ S)) +
      (∑ i ∈ S, p i * OrientedDigraph.mass p (D.gapN i ∩ S)) =
      ∑ i ∈ S, ∑ j ∈ S, if i ≠ j then p i * p j else 0 := by
    conv_lhs =>
      arg 1; arg 1; rw [hout]
    conv_lhs =>
      arg 1; arg 2; rw [hin]
    conv_lhs =>
      arg 2; rw [hgap]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hiS
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j hjS => hpt i hiS j hjS)
  linarith [hlhs, hsum2, htot]

/-- Basic rate-law setup for Turn 40 §1 and Turn 44 §2.1 at `q = 3`:
`p > 0`, `0 ≤ L ≤ I/3 + A`, `L p = 1/3`, `P = ∑ p`, cut `X`. -/
structure RelaySetup {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V) where
  p : V → ℝ
  L : V → V → ℝ
  hp_pos : ∀ i, 0 < p i
  hL_nonneg : ∀ i j, 0 ≤ L i j
  hL_le : ∀ i j, L i j ≤ (if i = j then (1 / 3 : ℝ) else 0) + D.A i j
  hLp : ∀ i, ∑ j, L i j * p j = 1 / 3

namespace RelaySetup

variable {V : Type*} [Fintype V] [DecidableEq V] {D : OrientedDigraph V}

def P (R : RelaySetup D) : ℝ := ∑ i, R.p i

def defect (R : RelaySetup D) (i j : V) : ℝ :=
  (if i = j then (1 / 3 : ℝ) else 0) + D.A i j - R.L i j

def δ (R : RelaySetup D) (i : V) : ℝ := ∑ j, R.defect i j * R.p j

def δX (R : RelaySetup D) (X : Finset V) (i : V) : ℝ := ∑ j ∈ X, R.defect i j * R.p j

def ε (R : RelaySetup D) (i : V) : ℝ := ∑ j, R.defect j i * R.p j

def w (R : RelaySetup D) (X : Finset V) (i : V) : ℝ :=
  R.P - 1 / 3 - (∑ j, R.L j i * R.p j) - (∑ j ∈ X, R.L i j * R.p j)

def b (R : RelaySetup D) (X : Finset V) (i : V) : ℝ := 3 * R.w X i

def cutVal (R : RelaySetup D) (X : Finset V) : ℝ := ∑ i ∈ X, R.p i * R.w X i

lemma defect_nonneg (R : RelaySetup D) (i j : V) : 0 ≤ R.defect i j := by
  unfold defect; linarith [R.hL_le i j]

lemma δ_nonneg (R : RelaySetup D) (i : V) : 0 ≤ R.δ i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (R.defect_nonneg i j) (R.hp_pos j).le)

lemma δX_nonneg (R : RelaySetup D) (X : Finset V) (i : V) : 0 ≤ R.δX X i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (R.defect_nonneg i j) (R.hp_pos j).le)

lemma ε_nonneg (R : RelaySetup D) (i : V) : 0 ≤ R.ε i :=
  Finset.sum_nonneg (fun j _ => mul_nonneg (R.defect_nonneg j i) (R.hp_pos j).le)

lemma out_mass_eq (R : RelaySetup D) (i : V) :
    OrientedDigraph.mass R.p (D.outN i) = (1 - R.p i) / 3 + R.δ i := by
  have h : R.δ i = (1 / 3) * R.p i + OrientedDigraph.mass R.p (D.outN i) - 1 / 3 := by
    unfold δ defect
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag : ∑ j, (if i = j then (1 / 3 : ℝ) else 0) * R.p j = (1 / 3) * R.p i := by
      simp [ite_mul]
    rw [hdiag, D.sum_A_mul, R.hLp i]
  linarith

lemma δ_le_δX_add_ext_of_mem (R : RelaySetup D) (X : Finset V) {i : V} (hi : i ∈ X) :
    R.δ i ≤ R.δX X i + OrientedDigraph.mass R.p (D.outN i \ X) := by
  unfold δ δX
  have hsplit : ∑ j, R.defect i j * R.p j =
      ∑ j ∈ X, R.defect i j * R.p j + ∑ j ∈ Xᶜ, R.defect i j * R.p j := by
    rw [Finset.sum_add_sum_compl]
  rw [hsplit]
  have hbound : ∑ j ∈ Xᶜ, R.defect i j * R.p j ≤
      OrientedDigraph.mass R.p (D.outN i \ X) := by
    have heq : OrientedDigraph.mass R.p (D.outN i \ X) =
        ∑ j ∈ Xᶜ, D.A i j * R.p j := by
      have : D.outN i \ X = Xᶜ.filter (fun j => D.adj i j = true) := by
        ext j; simp [OrientedDigraph.outN, and_comm]
      simp [OrientedDigraph.mass, this, Finset.sum_filter, OrientedDigraph.A]
    rw [heq]
    apply Finset.sum_le_sum
    intro j hj
    have hji : i ≠ j := by
      intro heq; subst heq; simp at hj; exact hj hi
    have hd : R.defect i j ≤ D.A i j := by
      unfold defect; simp [hji]; linarith [R.hL_nonneg i j]
    exact mul_le_mul_of_nonneg_right hd (R.hp_pos j).le
  linarith

lemma w_eq_gap_sub_T (R : RelaySetup D) (X : Finset V) {i : V} (hi : i ∈ X) :
    R.w X i = OrientedDigraph.mass R.p (D.gapN i) -
      OrientedDigraph.mass R.p (D.outN i ∩ X) + R.δ i + R.δX X i + R.ε i := by
  have hε : ∑ j, R.L j i * R.p j =
      (1 / 3) * R.p i + OrientedDigraph.mass R.p (D.inN i) - R.ε i := by
    unfold ε defect
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag : ∑ j, (if j = i then (1 / 3 : ℝ) else 0) * R.p j = (1 / 3) * R.p i := by
      simp [ite_mul]
    rw [hdiag, D.sum_AT_mul]; ring
  have hδX : ∑ j ∈ X, R.L i j * R.p j =
      (1 / 3) * R.p i + OrientedDigraph.mass R.p (D.outN i ∩ X) - R.δX X i := by
    unfold δX defect
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdiag : ∑ j ∈ X, (if i = j then (1 / 3 : ℝ) else 0) * R.p j = (1 / 3) * R.p i := by
      simp [ite_mul, hi]
    have hA : ∑ j ∈ X, D.A i j * R.p j = OrientedDigraph.mass R.p (D.outN i ∩ X) := by
      have : D.outN i ∩ X = X.filter (fun j => D.adj i j = true) := by
        ext j; simp [OrientedDigraph.outN, and_comm]
      simp [OrientedDigraph.mass, this, Finset.sum_filter, OrientedDigraph.A]
    rw [hdiag, hA]; ring
  have hpart := D.partition_sum R.p i
  have hout := R.out_mass_eq i
  unfold w P at *
  linarith

/-- Equation `(1)` of Turn 40 §1: for a sink `j` of `O_i` (with `i ∈ X` and `D` triangle-free),
`b_i = p_i - p_j + 3 Q_i` where
`Q_i = p(E_i) + p(F_i \ O_j) + δ_j + δ_i^X + ε_i`. -/
lemma b_eq_full_sink (R : RelaySetup D) (htf : D.TriangleFree) (X : Finset V)
    {i j : V} (hi : i ∈ X) (hsink : D.IsSinkIn (D.outN i) j) :
    R.b X i = R.p i - R.p j + 3 * (OrientedDigraph.mass R.p (D.outN i \ X) +
      OrientedDigraph.mass R.p (D.gapN i \ D.outN j) + R.δ j + R.δX X i + R.ε i) := by
  have hsub : D.outN j ⊆ D.gapN i := by
    intro k hk
    rw [OrientedDigraph.mem_outN_iff] at hk
    rw [OrientedDigraph.mem_gapN_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro hik; subst hik
      have := D.oriented i j (D.mem_outN_iff.mp hsink.1)
      rw [this] at hk; cases hk
    · by_contra h1
      simp only [Bool.not_eq_false] at h1
      have hjk := hsink.2 k (D.mem_outN_iff.mpr h1)
      rw [hjk] at hk; cases hk
    · by_contra hki; simp only [Bool.not_eq_false] at hki
      have := htf i j k (D.mem_outN_iff.mp hsink.1) hk
      rw [this] at hki; cases hki
  have hgap_split : OrientedDigraph.mass R.p (D.gapN i) =
      OrientedDigraph.mass R.p (D.gapN i \ D.outN j) +
      OrientedDigraph.mass R.p (D.outN j) := by
    unfold OrientedDigraph.mass
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
  have hout_split : OrientedDigraph.mass R.p (D.outN i) =
      OrientedDigraph.mass R.p (D.outN i ∩ X) +
      OrientedDigraph.mass R.p (D.outN i \ X) := by
    unfold OrientedDigraph.mass
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (by
      intro x hx1 hx2; simp at hx1 hx2; exact hx2.2 hx1.2))]
    congr 1; ext x; by_cases hx : x ∈ X <;> simp [hx]
  have hw := R.w_eq_gap_sub_T X hi
  have hoi := R.out_mass_eq i
  have hoj := R.out_mass_eq j
  unfold b
  linarith

/-- Cut expansion identity:
`C(X) = p(X) * (P - 1) + 2 * out - in`, hence `C(X) < 0 → p(X) < 1`. -/
lemma cut_neg_implies_mass_lt_one (R : RelaySetup D) (X : Finset V) (hneg : R.cutVal X < 0) :
    OrientedDigraph.mass R.p X < 1 := by
  set s := OrientedDigraph.mass R.p X
  have hout_nn : 0 ≤ ∑ i ∈ X, ∑ j ∈ Xᶜ, R.p i * R.L i j * R.p j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (R.hp_pos i).le (R.hL_nonneg i j)) (R.hp_pos j).le))
  have hs := s
  have hin_le' : ∑ j ∈ Xᶜ, ∑ i ∈ X, R.p j * R.L j i * R.p i ≤ (R.P - s) / 3 := by
    have h1 : ∀ j ∈ Xᶜ, ∑ i ∈ X, R.p j * R.L j i * R.p i ≤ R.p j * (1 / 3) := by
      intro j _
      calc ∑ i ∈ X, R.p j * R.L j i * R.p i
          = R.p j * ∑ i ∈ X, R.L j i * R.p i := by
              rw [Finset.mul_sum]; congr 1; ext i; ring
        _ ≤ R.p j * ∑ i, R.L j i * R.p i := by
              apply mul_le_mul_of_nonneg_left _ (R.hp_pos j).le
              exact Finset.sum_le_univ_sum_of_nonneg (fun i =>
                mul_nonneg (R.hL_nonneg j i) (R.hp_pos i).le)
        _ = R.p j * (1 / 3) := by rw [R.hLp j]
    calc ∑ j ∈ Xᶜ, ∑ i ∈ X, R.p j * R.L j i * R.p i
        ≤ ∑ j ∈ Xᶜ, R.p j * (1 / 3) := Finset.sum_le_sum h1
      _ = (R.P - s) / 3 := by
            rw [← Finset.sum_mul]
            have : ∑ j ∈ Xᶜ, R.p j = R.P - s := by
              unfold P; change ∑ j ∈ Xᶜ, R.p j = ∑ j, R.p j - ∑ j ∈ X, R.p j
              linarith [Finset.sum_add_sum_compl X R.p]
            rw [this]; ring
  have hexp : R.cutVal X = s * (R.P - 1) +
      2 * (∑ i ∈ X, ∑ j ∈ Xᶜ, R.p i * R.L i j * R.p j) -
      (∑ j ∈ Xᶜ, ∑ i ∈ X, R.p j * R.L j i * R.p i) := by
    have hsym : ∑ i ∈ X, R.p i * (∑ j ∈ X, R.L j i * R.p j) =
        ∑ i ∈ X, R.p i * (∑ j ∈ X, R.L i j * R.p j) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; ext i; congr 1; ext j; ring
    have hsum1 : ∑ i ∈ X, R.p i * (∑ j ∈ X, R.L i j * R.p j) +
        ∑ i ∈ X, ∑ j ∈ Xᶜ, R.p i * R.L i j * R.p j = s / 3 := by
      have : ∀ i ∈ X, R.p i * (∑ j ∈ X, R.L i j * R.p j) +
          ∑ j ∈ Xᶜ, R.p i * R.L i j * R.p j = R.p i / 3 := by
        intro i _
        rw [show ∑ j ∈ Xᶜ, R.p i * R.L i j * R.p j = R.p i * ∑ j ∈ Xᶜ, R.L i j * R.p j by
          rw [Finset.mul_sum]; congr 1; ext j; ring]
        rw [← mul_add, Finset.sum_add_sum_compl, R.hLp i]; ring
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl this, ← Finset.sum_div]; rfl
    have hsum2 : ∑ i ∈ X, R.p i * (∑ j, R.L j i * R.p j) =
        ∑ i ∈ X, R.p i * (∑ j ∈ X, R.L j i * R.p j) +
        ∑ j ∈ Xᶜ, ∑ i ∈ X, R.p j * R.L j i * R.p i := by
      rw [Finset.sum_comm (s := Xᶜ)]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [show ∑ j ∈ Xᶜ, R.p j * R.L j i * R.p i = R.p i * ∑ j ∈ Xᶜ, R.L j i * R.p j by
        rw [Finset.mul_sum]; congr 1; ext j; ring]
      rw [← mul_add, Finset.sum_add_sum_compl]
    have hcut : R.cutVal X = s * (R.P - 1 / 3) -
        ∑ i ∈ X, R.p i * (∑ j, R.L j i * R.p j) -
        ∑ i ∈ X, R.p i * (∑ j ∈ X, R.L i j * R.p j) := by
      unfold cutVal w
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hs_eq : ∑ i ∈ X, R.p i = s := rfl
      rw [hs_eq]
    linarith [hcut, hsum2, hsym, hsum1]
  have hs_nn : 0 ≤ s := Finset.sum_nonneg (fun i _ => (R.hp_pos i).le)
  have hP_ge : s ≤ R.P := by
    unfold P; exact Finset.sum_le_univ_sum_of_nonneg (fun i => (R.hp_pos i).le)
  by_contra hs_ge
  push Not at hs_ge
  have hbound : s * (R.P - 1) - (R.P - s) / 3 ≥ 0 := by
    have : s * (R.P - 1) - (R.P - s) / 3 = s * (s - 1) + (s - 1 / 3) * (R.P - s) := by ring
    rw [this]
    have h1 : 0 ≤ s * (s - 1) := mul_nonneg hs_nn (by linarith)
    have h2 : 0 ≤ (s - 1 / 3) * (R.P - s) := mul_nonneg (by linarith) (by linarith)
    linarith
  linarith [hexp, hout_nn, hin_le', hbound, hneg]

/-- If `C(X) < 0`, every vertex `i ∈ X` has a nonempty full out-neighborhood `O_i`. -/
lemma cut_neg_implies_outN_nonempty (R : RelaySetup D) (X : Finset V) (hneg : R.cutVal X < 0)
    {i : V} (hi : i ∈ X) : (D.outN i).Nonempty := by
  have hs_lt := R.cut_neg_implies_mass_lt_one X hneg
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have ho : OrientedDigraph.mass R.p (D.outN i) = 0 := by simp [hemp, OrientedDigraph.mass]
  have heq := R.out_mass_eq i
  have hδ := R.δ_nonneg i
  have hpi_ge : 1 ≤ R.p i := by linarith
  have hpi_le : R.p i ≤ OrientedDigraph.mass R.p X :=
    Finset.single_le_sum (fun j _ => (R.hp_pos j).le) hi
  linarith

end RelaySetup

/-- **Turn 40 §1 Theorem 1 (Decomposition `(2)`)**:
Exact quadratic decomposition of `3 * C(X)` for any partial assignment `head : V → Option V`
of marked rows (`b_i < p_i/2`) to full sinks `j ∈ O_i` (which automatically lie in `X`). -/
theorem all_cut_relay_repayment_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (R : RelaySetup D) (X : Finset V)
    (head : V → V) (assigned : Finset V)
    (hassigned_sub : assigned ⊆ X)
    (hsink : ∀ i ∈ assigned, D.IsSinkIn (D.outN i) (head i))
    (hhead_in_X : ∀ i ∈ assigned, head i ∈ X) :
    let J0 := assigned.image head
    let S := fun j => assigned.filter (fun i => head i = j)
    let U := X \ assigned
    ∃ d : V → ℝ,
      (∀ i ∈ assigned, d i ≤ 0) ∧
      3 * R.cutVal X =
        (1 / 2) * (∑ i ∈ X \ J0, (R.p i) ^ 2) +
        (∑ j ∈ J0, ((OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 -
          ∑ i ∈ S j, R.p i * d i)) +
        (∑ i ∈ U, R.p i * (R.b X i - R.p i / 2)) := by
  intro J0 S U
  have hJ0_sub : J0 ⊆ X := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact hhead_in_X i hi
  let Q : V → ℝ := fun i =>
    OrientedDigraph.mass R.p (D.outN i \ X) +
    OrientedDigraph.mass R.p (D.gapN i \ D.outN (head i)) +
    R.δ (head i) + R.δX X i + R.ε i
  let m : V → ℝ := fun i => OrientedDigraph.mass R.p (D.outN i ∩ S (head i))
  let f : V → ℝ := fun i => OrientedDigraph.mass R.p (D.gapN i ∩ S (head i))
  let d : V → ℝ := fun i => m i + f i / 2 - 3 * Q i
  refine ⟨d, ?_, ?_⟩
  · -- Show `d i ≤ 0` for every `i ∈ assigned`.
    intro i hi
    set j := head i
    set Sj := S j
    have hiX : i ∈ X := hassigned_sub hi
    have hsi : D.IsSinkIn (D.outN i) j := hsink i hi
    have hQ_ge_f : f i ≤ Q i := by
      have hsub : D.gapN i ∩ Sj ⊆ D.gapN i \ D.outN j := by
        intro k hk
        simp only [Finset.mem_inter, Finset.mem_sdiff] at hk ⊢
        refine ⟨hk.1, ?_⟩
        intro hjk
        have hk_ass : k ∈ assigned := (Finset.mem_filter.mp hk.2).1
        have hk_head : head k = j := (Finset.mem_filter.mp hk.2).2
        have hkj := hsink k hk_ass
        have hjk_true := D.mem_outN_iff.mp hjk
        have hfalse := D.oriented j k hjk_true
        have hkj_true : D.adj k j = true := by
          rw [hk_head] at hkj; exact D.mem_outN_iff.mp hkj.1
        rw [hfalse] at hkj_true; cases hkj_true
      have hle : f i ≤ OrientedDigraph.mass R.p (D.gapN i \ D.outN j) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (R.hp_pos k).le)
      have h1 : 0 ≤ OrientedDigraph.mass R.p (D.outN i \ X) :=
        Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
      have h2 := R.δ_nonneg j
      have h3 := R.δX_nonneg X i
      have h4 := R.ε_nonneg i
      dsimp only [Q]; linarith
    by_cases hmi : m i = 0
    · have hf_nn : 0 ≤ f i := Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
      dsimp only [d]; linarith
    · have hm_pos : 0 < m i := by
        have hm_nn : 0 ≤ m i := Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
        exact lt_of_le_of_ne hm_nn (Ne.symm hmi)
      -- For every `a ∈ O_i ∩ Sj`, prove `p_i + 3 m_i - p_a - 3 p(O_a ∩ O_i ∩ Sj) ≤ 3 Q_i`.
      have hpair : ∀ a ∈ D.outN i ∩ Sj,
          R.p i + 3 * m i - R.p a -
          3 * OrientedDigraph.mass R.p (D.outN a ∩ (D.outN i ∩ Sj)) ≤ 3 * Q i := by
        intro a ha
        have ha_out : a ∈ D.outN i := (Finset.mem_inter.mp ha).1
        have ha_Sj : a ∈ Sj := (Finset.mem_inter.mp ha).2
        have ha_ass : a ∈ assigned := (Finset.mem_filter.mp ha_Sj).1
        have ha_head : head a = j := (Finset.mem_filter.mp ha_Sj).2
        have hsub_oa : D.outN a \ D.outN i ⊆ D.gapN i \ D.outN j := by
          intro k hk
          simp only [Finset.mem_sdiff] at hk ⊢
          have hk_oa : D.adj a k = true := D.mem_outN_iff.mp hk.1
          have hk_not_oi : D.adj i k = false := by
            by_contra hc; simp only [Bool.not_eq_false] at hc
            exact hk.2 (D.mem_outN_iff.mpr hc)
          refine ⟨?_, ?_⟩
          · rw [OrientedDigraph.mem_gapN_iff]
            refine ⟨?_, hk_not_oi, ?_⟩
            · intro hik; subst hik
              have := D.oriented i a (D.mem_outN_iff.mp ha_out)
              rw [this] at hk_oa; cases hk_oa
            · by_contra hc; simp only [Bool.not_eq_false] at hc
              have := htf i a k (D.mem_outN_iff.mp ha_out) hk_oa
              rw [this] at hc; cases hc
          · intro hjk
            have hjk_true := D.mem_outN_iff.mp hjk
            have hja_sink : D.IsSinkIn (D.outN a) j := by rw [← ha_head]; exact hsink a ha_ass
            have hfalse := hja_sink.2 k hk.1
            rw [hfalse] at hjk_true; cases hjk_true
        have hdiff_le : OrientedDigraph.mass R.p (D.outN a) -
            OrientedDigraph.mass R.p (D.outN i) +
            (m i - OrientedDigraph.mass R.p (D.outN a ∩ (D.outN i ∩ Sj))) ≤
            OrientedDigraph.mass R.p (D.gapN i \ D.outN j) := by
          have h1 : OrientedDigraph.mass R.p (D.outN a \ D.outN i) ≤
              OrientedDigraph.mass R.p (D.gapN i \ D.outN j) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_oa (fun k _ _ => (R.hp_pos k).le)
          have h2 : OrientedDigraph.mass R.p (D.outN a \ D.outN i) =
              OrientedDigraph.mass R.p (D.outN a) -
              OrientedDigraph.mass R.p (D.outN a ∩ D.outN i) := by
            unfold OrientedDigraph.mass
            have hdisj : Disjoint (D.outN a \ D.outN i) (D.outN a ∩ D.outN i) :=
              Finset.disjoint_left.mpr (fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
            have hun : (D.outN a \ D.outN i) ∪ (D.outN a ∩ D.outN i) = D.outN a := by
              ext x; by_cases h : x ∈ D.outN i <;> simp [h]
            have := Finset.sum_union hdisj (f := R.p)
            rw [hun] at this; linarith
          have h3 : m i - OrientedDigraph.mass R.p (D.outN a ∩ (D.outN i ∩ Sj)) ≤
              OrientedDigraph.mass R.p (D.outN i) -
              OrientedDigraph.mass R.p (D.outN a ∩ D.outN i) := by
            have hsub2 : (D.outN i ∩ Sj) \ D.outN a ⊆ D.outN i \ D.outN a := by
              intro x hx
              simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
              exact ⟨hx.1.1, hx.2⟩
            have hle2 : OrientedDigraph.mass R.p ((D.outN i ∩ Sj) \ D.outN a) ≤
                OrientedDigraph.mass R.p (D.outN i \ D.outN a) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun k _ _ => (R.hp_pos k).le)
            have heqL : OrientedDigraph.mass R.p ((D.outN i ∩ Sj) \ D.outN a) =
                m i - OrientedDigraph.mass R.p (D.outN a ∩ (D.outN i ∩ Sj)) := by
              unfold OrientedDigraph.mass m
              have hdisj : Disjoint ((D.outN i ∩ Sj) \ D.outN a)
                  (D.outN a ∩ (D.outN i ∩ Sj)) :=
                Finset.disjoint_left.mpr (fun x hx1 hx2 =>
                  (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1)
              have hun : ((D.outN i ∩ Sj) \ D.outN a) ∪ (D.outN a ∩ (D.outN i ∩ Sj)) =
                  D.outN i ∩ Sj := by
                ext x; by_cases h : x ∈ D.outN a <;> simp [h]
              have hsum := Finset.sum_union hdisj (f := R.p)
              rw [hun] at hsum
              change ∑ x ∈ (D.outN i ∩ S j) \ D.outN a, R.p x =
                (∑ x ∈ D.outN i ∩ S j, R.p x) - ∑ x ∈ D.outN a ∩ (D.outN i ∩ S j), R.p x
              linarith [hsum]
            have heqR : OrientedDigraph.mass R.p (D.outN i \ D.outN a) =
                OrientedDigraph.mass R.p (D.outN i) -
                OrientedDigraph.mass R.p (D.outN a ∩ D.outN i) := by
              unfold OrientedDigraph.mass
              have hdisj : Disjoint (D.outN i \ D.outN a) (D.outN a ∩ D.outN i) :=
                Finset.disjoint_left.mpr (fun x hx1 hx2 =>
                  (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).1)
              have hun : (D.outN i \ D.outN a) ∪ (D.outN a ∩ D.outN i) = D.outN i := by
                ext x; by_cases h : x ∈ D.outN a <;> simp [h]
              have := Finset.sum_union hdisj (f := R.p)
              rw [hun] at this; linarith
            linarith
          linarith
        have h1 := R.out_mass_eq a
        have h2 := R.out_mass_eq i
        have h3 := R.δ_le_δX_add_ext_of_mem X hiX
        have h4 := R.δ_nonneg a
        have h5 := R.δ_nonneg j
        have h6 := R.ε_nonneg i
        dsimp only [Q]; linarith
      -- Average `p_a + 3 p(O_a ∩ T)` over `a ∈ T = O_i ∩ Sj` to get `∃ a, p_a + 3 u_a ≤ 3 m_i / 2`.
      set T := D.outN i ∩ Sj
      have havg : ∑ a ∈ T, R.p a * (R.p a + 3 * OrientedDigraph.mass R.p (D.outN a ∩ T)) ≤
          ∑ a ∈ T, R.p a * ((3 / 2) * m i) := by
        have hsum_u : ∑ a ∈ T, R.p a * OrientedDigraph.mass R.p (D.outN a ∩ T) ≤
            (1 / 2) * (m i ^ 2 - ∑ a ∈ T, (R.p a) ^ 2) := by
          have hsib := sibling_pair_identity D R.p T
          have hgnn : 0 ≤ ∑ a ∈ T, R.p a * ((1 / 2) * OrientedDigraph.mass R.p (D.gapN a ∩ T)) :=
            Finset.sum_nonneg (fun a _ => mul_nonneg (R.hp_pos a).le
              (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun k _ => (R.hp_pos k).le))))
          have hsplit : ∑ a ∈ T, R.p a * (OrientedDigraph.mass R.p (D.outN a ∩ T) +
              (1 / 2) * OrientedDigraph.mass R.p (D.gapN a ∩ T)) =
              ∑ a ∈ T, R.p a * OrientedDigraph.mass R.p (D.outN a ∩ T) +
              ∑ a ∈ T, R.p a * ((1 / 2) * OrientedDigraph.mass R.p (D.gapN a ∩ T)) := by
            rw [← Finset.sum_add_distrib]; congr 1; ext a; ring
          linarith
        have hsq_eq : ∑ a ∈ T, R.p a * R.p a = ∑ a ∈ T, (R.p a) ^ 2 := by
          congr 1; ext a; ring
        have hlhs : ∑ a ∈ T, R.p a * (R.p a + 3 * OrientedDigraph.mass R.p (D.outN a ∩ T)) =
            ∑ a ∈ T, (R.p a) ^ 2 +
            3 * ∑ a ∈ T, R.p a * OrientedDigraph.mass R.p (D.outN a ∩ T) := by
          simp_rw [mul_add, Finset.sum_add_distrib, hsq_eq]
          rw [Finset.mul_sum]; congr 1; congr 1; ext a; ring
        have hrhs : ∑ a ∈ T, R.p a * ((3 / 2) * m i) = (3 / 2) * m i ^ 2 := by
          rw [← Finset.sum_mul]; change m i * ((3 / 2) * m i) = (3 / 2) * m i ^ 2; ring
        have hsq_nn : 0 ≤ ∑ a ∈ T, (R.p a) ^ 2 :=
          Finset.sum_nonneg (fun a _ => sq_nonneg _)
        linarith
      have hsum_pair : ∑ a ∈ T, R.p a * (R.p i + 3 * m i - (3 / 2) * m i) ≤
          ∑ a ∈ T, R.p a * (3 * Q i) := by
        have h1 : ∑ a ∈ T, R.p a * (R.p i + 3 * m i - (R.p a + 3 *
            OrientedDigraph.mass R.p (D.outN a ∩ T))) ≤ ∑ a ∈ T, R.p a * (3 * Q i) :=
          Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (by linarith [hpair a ha])
            (R.hp_pos a).le)
        have h2 : ∑ a ∈ T, R.p a * (R.p i + 3 * m i - (3 / 2) * m i) ≤
            ∑ a ∈ T, R.p a * (R.p i + 3 * m i - (R.p a + 3 *
            OrientedDigraph.mass R.p (D.outN a ∩ T))) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith [havg]
        linarith
      have hm_le : R.p i + (3 / 2) * m i ≤ 3 * Q i := by
        rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum_pair
        have : m i * (R.p i + (3 / 2) * m i) ≤ m i * (3 * Q i) := by
          have h1 : ∑ a ∈ T, R.p a = m i := rfl
          rw [h1] at hsum_pair; linarith
        nlinarith
      dsimp only [d]; linarith [R.hp_pos i, hm_le, hQ_ge_f]
  · -- Exact decomposition of `3 * C(X)`.
    have hfiber : ∀ j ∈ J0,
        ∑ i ∈ S j, R.p i * (R.p i / 2 - R.b X i) =
        (R.p j) ^ 2 / 2 - (OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 +
        ∑ i ∈ S j, R.p i * d i := by
      intro j _
      have hterm : ∀ i ∈ S j, R.p i * (R.p i / 2 - R.b X i) =
          R.p i * R.p j - R.p i * (R.p i / 2 + 3 * Q i) := by
        intro i hi
        have hi_ass : i ∈ assigned := (Finset.mem_filter.mp hi).1
        have hi_head : head i = j := (Finset.mem_filter.mp hi).2
        have hbi := R.b_eq_full_sink htf X (hassigned_sub hi_ass) (hsink i hi_ass)
        dsimp only [Q]
        rw [hi_head] at hbi ⊢
        have hbi' : R.b X i = R.p i - R.p j + 3 * (OrientedDigraph.mass R.p (D.outN i \ X) +
            OrientedDigraph.mass R.p (D.gapN i \ D.outN j) + R.δ j + R.δX X i + R.ε i) := hbi
        rw [hbi']; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      have hfirst : ∑ i ∈ S j, R.p i * R.p j = OrientedDigraph.mass R.p (S j) * R.p j := by
        rw [← Finset.sum_mul]; rfl
      have hsib := sibling_pair_identity D R.p (S j)
      have hdsum : ∑ i ∈ S j, R.p i * d i =
          ∑ i ∈ S j, R.p i * (OrientedDigraph.mass R.p (D.outN i ∩ S j) +
            (1 / 2) * OrientedDigraph.mass R.p (D.gapN i ∩ S j)) -
          ∑ i ∈ S j, R.p i * (3 * Q i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro i hi
        have hi_head : head i = j := (Finset.mem_filter.mp hi).2
        dsimp only [d, m, f]; rw [hi_head]; ring
      have hsecond : ∑ i ∈ S j, R.p i * (R.p i / 2 + 3 * Q i) =
          (1 / 2) * ∑ i ∈ S j, (R.p i) ^ 2 + ∑ i ∈ S j, R.p i * (3 * Q i) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; ext i; ring
      rw [hfirst, hsecond, hdsum, hsib]; ring
    have hsum_ass : ∑ i ∈ assigned, R.p i * (R.p i / 2 - R.b X i) =
        ∑ j ∈ J0, ∑ i ∈ S j, R.p i * (R.p i / 2 - R.b X i) := by
      exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem head hi)
        (fun i => R.p i * (R.p i / 2 - R.b X i))).symm
    have hX_split : ∑ i ∈ X, R.p i * R.b X i =
        ∑ i ∈ assigned, R.p i * R.b X i + ∑ i ∈ U, R.p i * R.b X i := by
      have hdisj : Disjoint assigned U := Finset.disjoint_sdiff
      have hun : assigned ∪ U = X := Finset.union_sdiff_of_subset hassigned_sub
      rw [← Finset.sum_union hdisj, hun]
    have hX_sq : ∑ i ∈ X, (R.p i) ^ 2 =
        ∑ i ∈ J0, (R.p i) ^ 2 + ∑ i ∈ X \ J0, (R.p i) ^ 2 := by
      have hdisj : Disjoint J0 (X \ J0) := Finset.disjoint_sdiff
      have hun : J0 ∪ (X \ J0) = X := Finset.union_sdiff_of_subset hJ0_sub
      rw [← Finset.sum_union hdisj, hun]
    have hcut_eq : 3 * R.cutVal X = ∑ i ∈ X, R.p i * R.b X i := by
      unfold RelaySetup.cutVal RelaySetup.b
      rw [Finset.mul_sum]; congr 1; ext i; ring
    have hsplit_all : ∑ i ∈ X, R.p i * R.b X i =
        (1 / 2) * ∑ i ∈ X, (R.p i) ^ 2 +
        ∑ i ∈ U, R.p i * (R.b X i - R.p i / 2) -
        ∑ i ∈ assigned, R.p i * (R.p i / 2 - R.b X i) := by
      have h1 : ∑ i ∈ X, (R.p i) ^ 2 =
          ∑ i ∈ assigned, (R.p i) ^ 2 + ∑ i ∈ U, (R.p i) ^ 2 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hassigned_sub]
      have h2 : ∑ i ∈ U, R.p i * (R.b X i - R.p i / 2) =
          ∑ i ∈ U, R.p i * R.b X i - (1 / 2) * ∑ i ∈ U, (R.p i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
      have h3 : ∑ i ∈ assigned, R.p i * (R.p i / 2 - R.b X i) =
          (1 / 2) * ∑ i ∈ assigned, (R.p i) ^ 2 - ∑ i ∈ assigned, R.p i * R.b X i := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
      linarith [hX_split, h1, h2, h3]
    have hfib_sum : ∑ j ∈ J0, ∑ i ∈ S j, R.p i * (R.p i / 2 - R.b X i) =
        (1 / 2) * ∑ j ∈ J0, (R.p j) ^ 2 -
        ∑ j ∈ J0, ((OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 -
          ∑ i ∈ S j, R.p i * d i) := by
      rw [Finset.sum_congr rfl hfiber]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      ring
    linarith [hcut_eq, hsplit_all, hsum_ass, hfib_sum, hX_sq]

/-- **Turn 40 §1 Theorem 1**: If every nonempty full out-neighborhood `O_i` (`i ∈ X`) has a sink
in `O_i`, then `C(X) ≥ 0` (no assumption on `P`, proper CH, local sinks of `X`, or minimality). -/
theorem all_cut_relay_repayment_full_sink {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (R : RelaySetup D) (X : Finset V)
    (hsinks : ∀ i ∈ X, (D.outN i).Nonempty → ∃ j, D.IsSinkIn (D.outN i) j) :
    0 ≤ R.cutVal X := by
  by_contra hneg
  push Not at hneg
  have hne : ∀ i ∈ X, (D.outN i).Nonempty := fun i hi =>
    R.cut_neg_implies_outN_nonempty X hneg hi
  let assigned := X.filter (fun i => R.b X i < R.p i / 2)
  have hsink_choice : ∀ i : V, ∃ j : V,
      i ∈ assigned → D.IsSinkIn (D.outN i) j := by
    intro i
    by_cases hi : i ∈ assigned
    · have hiX : i ∈ X := (Finset.mem_filter.mp hi).1
      rcases hsinks i hiX (hne i hiX) with ⟨j, hj⟩
      exact ⟨j, fun _ => hj⟩
    · exact ⟨i, fun h => absurd h hi⟩
  choose head hhead using hsink_choice
  have hhead_in_X : ∀ i ∈ assigned, head i ∈ X := by
    intro i hi
    by_contra hnot
    have hiX : i ∈ X := (Finset.mem_filter.mp hi).1
    have hbi_lt : R.b X i < R.p i / 2 := (Finset.mem_filter.mp hi).2
    have hbi_eq := R.b_eq_full_sink htf X hiX (hhead i hi)
    have hmem_ext : head i ∈ D.outN i \ X :=
      Finset.mem_sdiff.mpr ⟨(hhead i hi).1, hnot⟩
    have hext_ge : R.p (head i) ≤ OrientedDigraph.mass R.p (D.outN i \ X) :=
      Finset.single_le_sum (fun k _ => (R.hp_pos k).le) hmem_ext
    have h1 : 0 ≤ OrientedDigraph.mass R.p (D.gapN i \ D.outN (head i)) :=
      Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
    have h2 := R.δ_nonneg (head i)
    have h3 := R.δX_nonneg X i
    have h4 := R.ε_nonneg i
    linarith [R.hp_pos i, R.hp_pos (head i)]
  rcases all_cut_relay_repayment_decomposition htf R X head assigned
      (Finset.filter_subset _ _) (fun i hi => hhead i hi) hhead_in_X with ⟨d, hd_le, hdecomp⟩
  have h1 : 0 ≤ (1 / 2) * ∑ i ∈ X \ assigned.image head, (R.p i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h2 : 0 ≤ ∑ j ∈ assigned.image head,
      ((OrientedDigraph.mass R.p (assigned.filter (fun i => head i = j)) - R.p j) ^ 2 / 2 -
        ∑ i ∈ assigned.filter (fun i => head i = j), R.p i * d i) := by
    apply Finset.sum_nonneg; intro j _
    have hsq : 0 ≤ (OrientedDigraph.mass R.p (assigned.filter (fun i => head i = j)) -
        R.p j) ^ 2 / 2 := by positivity
    have hdn : ∑ i ∈ assigned.filter (fun i => head i = j), R.p i * d i ≤ 0 :=
      Finset.sum_nonpos (fun i hi =>
        mul_nonpos_of_nonneg_of_nonpos (R.hp_pos i).le (hd_le i (Finset.mem_filter.mp hi).1))
    linarith
  have h3 : 0 ≤ ∑ i ∈ X \ assigned, R.p i * (R.b X i - R.p i / 2) := by
    apply Finset.sum_nonneg; intro i hi
    have hiX : i ∈ X := (Finset.mem_sdiff.mp hi).1
    have hnot : i ∉ assigned := (Finset.mem_sdiff.mp hi).2
    have hge : R.p i / 2 ≤ R.b X i := by
      by_contra hc; push Not at hc
      exact hnot (Finset.mem_filter.mpr ⟨hiX, hc⟩)
    exact mul_nonneg (R.hp_pos i).le (by linarith)
  linarith [hdecomp, h1, h2, h3, hneg]

/-- **Turn 40 §1 Equality & Rigidity**: For a positive tight probability law `B p = 1`
(with `∑ p = 1`) at `q = 3`, if every nonempty `O_i` has a sink in `O_i`, then `Bᵀ p = 1`. -/
theorem full_cut_equality_forces_balance {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (p : V → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1) (hBp : ∀ i, D.Bmul 3 p i = 1)
    (hsinks : ∀ i, (D.outN i).Nonempty → ∃ j, D.IsSinkIn (D.outN i) j) :
    ∀ i, D.BTmul 3 p i = 1 := by
  let R : RelaySetup D := {
    p := p
    L := fun i j => ((if i = j then (1 : ℝ) else 0) + 3 * D.A i j) / 3
    hp_pos := hp_pos
    hL_nonneg := fun i j => by
      apply div_nonneg _ (by norm_num)
      have := D.A_nonneg i j; split_ifs <;> linarith
    hL_le := fun i j => by
      simp only [add_div]; split_ifs <;> linarith
    hLp := fun i => by
      have h := hBp i; unfold OrientedDigraph.Bmul at h
      simp_rw [add_div, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ j, (if i = j then (1 : ℝ) else 0) / 3 * p j = p i / 3 := by
        simp only [ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]; ring
      have h2 : ∑ j, 3 * D.A i j / 3 * p j = ∑ j, D.A i j * p j :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]; linarith
  }
  have hP : R.P = 1 := hp_sum
  have hdef0 : ∀ i j, R.defect i j = 0 := by
    intro i j; simp only [RelaySetup.defect, R]; split_ifs <;> ring
  have hb_eq : ∀ i, R.b Finset.univ i = 1 - D.BTmul 3 p i := by
    intro i
    unfold RelaySetup.b RelaySetup.w OrientedDigraph.BTmul
    have hL1 : ∑ j, R.L j i * p j = (p i + 3 * ∑ j, D.A j i * p j) / 3 := by
      simp only [R, add_div, add_mul, Finset.sum_add_distrib]
      have h1 : ∑ j, (if j = i then (1 : ℝ) else 0) / 3 * p j = p i / 3 := by
        simp only [ite_div, zero_div, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ite_true]; ring
      have h2 : ∑ j, 3 * D.A j i / 3 * p j = ∑ j, D.A j i * p j :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2]; ring
    have hL2 : ∑ j ∈ Finset.univ, R.L i j * p j = 1 / 3 := R.hLp i
    rw [hP, hL1, hL2]; ring
  have hcut0 : R.cutVal Finset.univ = 0 := by
    unfold RelaySetup.cutVal
    rw [show ∑ i ∈ Finset.univ, R.p i * R.w Finset.univ i =
        (∑ i, p i - ∑ i, p i * D.BTmul 3 p i) / 3 by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by
        have hb := hb_eq i
        have hw : R.w Finset.univ i = (1 - D.BTmul 3 p i) / 3 := by
          unfold RelaySetup.b at hb; linarith
        rw [hw]; ring)]
    have hBT_sum : ∑ i, p i * D.BTmul 3 p i = ∑ i, p i * D.Bmul 3 p i := by
      unfold OrientedDigraph.BTmul OrientedDigraph.Bmul
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [show ∀ i, p i * (3 * ∑ j, D.A j i * p j) = 3 * ∑ j, p i * D.A j i * p j by
        intro i; rw [← mul_assoc, mul_comm (p i) 3, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro j _; ring]
      simp_rw [show ∀ i, p i * (3 * ∑ j, D.A i j * p j) = 3 * ∑ j, p i * D.A i j * p j by
        intro i; rw [← mul_assoc, mul_comm (p i) 3, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro j _; ring]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]; congr 1; ext i; congr 1; ext j; ring
    rw [hBT_sum]
    have h1 : ∑ i, p i * D.Bmul 3 p i = ∑ i, p i :=
      Finset.sum_congr rfl (fun i _ => by rw [hBp i, mul_one])
    rw [h1]; ring
  have hsum_b : ∑ i, p i * R.b Finset.univ i = 0 := by
    have : ∑ i, p i * R.b Finset.univ i = 3 * R.cutVal Finset.univ := by
      unfold RelaySetup.cutVal RelaySetup.b; rw [Finset.mul_sum]; congr 1; ext i; ring
    linarith
  -- If any `b_i > 0`, some `b_k < 0`, so `assigned` is nonempty. Use decomposition `(2)`:
  -- `0 = (1/2) ∑_{V \ J0} p_i^2 + ∑_{j ∈ J0} [(p(S_j) - p_j)^2/2 - ∑_{S_j} p_i d_i] + ∑_U p_i (b_i - p_i/2)`.
  -- That forces `J0 = V`, so `b_i < p_i/2` for all `i`, wait: `b_i = p_i - p_j + 3 Q_i`
  -- with `Q_i = 0` gives `∑_{i} b_i = ∑_i (p_i - p_{head i}) = 0` and wait: since `head` is a
  -- permutation and `p(S_j) = p_j`, `p_i = p_{head i}`, so `b_i = 0` for all `i`!
  -- Actually handle `b_i < 0` or `b_i ≥ p_i/2` directly by assigning EVERY row with `b_i < p_i/2`!
  by_cases hne_all : ∀ i, (D.outN i).Nonempty
  · let assigned := Finset.univ.filter (fun i => R.b Finset.univ i < R.p i / 2)
    have hsink_choice : ∀ i : V, ∃ j : V, i ∈ assigned → D.IsSinkIn (D.outN i) j := by
      intro i
      rcases hsinks i (hne_all i) with ⟨j, hj⟩
      exact ⟨j, fun _ => hj⟩
    choose head hhead using hsink_choice
    rcases all_cut_relay_repayment_decomposition htf R Finset.univ head assigned
        (Finset.subset_univ _) (fun i hi => hhead i hi) (fun _ _ => Finset.mem_univ _)
      with ⟨d, hd_le, hdecomp⟩
    set J0 := assigned.image head
    set S := fun j => assigned.filter (fun i => head i = j)
    set U := Finset.univ \ assigned
    have h1 : 0 ≤ (1 / 2) * ∑ i ∈ Finset.univ \ J0, (R.p i) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    have h2 : 0 ≤ ∑ j ∈ J0, ((OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 -
        ∑ i ∈ S j, R.p i * d i) := by
      apply Finset.sum_nonneg; intro j _
      have hsq : 0 ≤ (OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 := by positivity
      have hdn : ∑ i ∈ S j, R.p i * d i ≤ 0 :=
        Finset.sum_nonpos (fun i hi =>
          mul_nonpos_of_nonneg_of_nonpos (R.hp_pos i).le (hd_le i (Finset.mem_filter.mp hi).1))
      linarith
    have h3 : 0 ≤ ∑ i ∈ U, R.p i * (R.b Finset.univ i - R.p i / 2) := by
      apply Finset.sum_nonneg; intro i hi
      have hnot : i ∉ assigned := (Finset.mem_sdiff.mp hi).2
      have hge : R.p i / 2 ≤ R.b Finset.univ i := by
        by_contra hc; push Not at hc
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
      exact mul_nonneg (R.hp_pos i).le (by linarith)
    have ht1 : ∑ i ∈ Finset.univ \ J0, (R.p i) ^ 2 = 0 := by linarith
    have ht2 : ∑ j ∈ J0, ((OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 -
        ∑ i ∈ S j, R.p i * d i) = 0 := by linarith
    have hJ0_eq : J0 = Finset.univ := by
      ext j; simp only [Finset.mem_univ, iff_true]
      by_contra hj
      have hj_mem : j ∈ Finset.univ \ J0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩
      have hpos : (R.p j) ^ 2 ≤ ∑ i ∈ Finset.univ \ J0, (R.p i) ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) hj_mem
      linarith [sq_pos_of_pos (R.hp_pos j)]
    have hcard_le : Fintype.card V ≤ assigned.card := by
      have : J0.card ≤ assigned.card := Finset.card_image_le
      rw [hJ0_eq, Finset.card_univ] at this; exact this
    have hass_eq : assigned = Finset.univ :=
      Finset.eq_univ_of_card assigned (le_antisymm (Finset.card_le_univ _) hcard_le)
    have hhead_bij : Function.Bijective head := by
      have hsurj : Function.Surjective head := by
        intro j
        have : j ∈ J0 := hJ0_eq ▸ Finset.mem_univ j
        rcases Finset.mem_image.mp this with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    have hmass_eq : ∀ j, OrientedDigraph.mass R.p (S j) = R.p j := by
      intro j
      have hterm0 : (OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 -
          ∑ i ∈ S j, R.p i * d i = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
          have hsq : 0 ≤ (OrientedDigraph.mass R.p (S k) - R.p k) ^ 2 / 2 := by positivity
          have hdn : ∑ i ∈ S k, R.p i * d i ≤ 0 :=
            Finset.sum_nonpos (fun i hi =>
              mul_nonpos_of_nonneg_of_nonpos (R.hp_pos i).le (hd_le i (Finset.mem_filter.mp hi).1))
          linarith)).mp ht2 j (hJ0_eq ▸ Finset.mem_univ j)
        exact this
      have hdn : ∑ i ∈ S j, R.p i * d i ≤ 0 :=
        Finset.sum_nonpos (fun i hi =>
          mul_nonpos_of_nonneg_of_nonpos (R.hp_pos i).le (hd_le i (Finset.mem_filter.mp hi).1))
      have hsq0 : (OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 = 0 := by
        have hpos_sq : 0 ≤ (OrientedDigraph.mass R.p (S j) - R.p j) ^ 2 / 2 := by positivity
        linarith [hterm0, hdn, hpos_sq]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hp_eq : ∀ i, R.p i = R.p (head i) := by
      intro i
      have hS_eq : S (head i) = {i} := by
        ext k; simp only [S, hass_eq, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun h => hhead_bij.1 h, fun h => h ▸ rfl⟩
      have := hmass_eq (head i)
      rw [hS_eq] at this; simpa [OrientedDigraph.mass] using this
    -- Since `b_i = p_i - p_{head i} + 3 Q_i = 3 Q_i ≥ 0` and `∑ p_i b_i = 0`, all `b_i = 0`!
    have hb_nn : ∀ i, 0 ≤ R.b Finset.univ i := by
      intro i
      have hbi := R.b_eq_full_sink htf Finset.univ (Finset.mem_univ i)
        (hhead i (hass_eq ▸ Finset.mem_univ i))
      have hpe := hp_eq i
      have h1 : 0 ≤ OrientedDigraph.mass R.p (D.outN i \ Finset.univ) :=
        Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
      have h2 : 0 ≤ OrientedDigraph.mass R.p (D.gapN i \ D.outN (head i)) :=
        Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
      have h3 := R.δ_nonneg (head i)
      have h4 := R.δX_nonneg Finset.univ i
      have h5 := R.ε_nonneg i
      linarith
    intro i
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hp_pos k).le (hb_nn k))).mp hsum_b i (Finset.mem_univ i)
    have hbi0 : R.b Finset.univ i = 0 := (mul_eq_zero.mp h0).resolve_left (hp_pos i).ne'
    linarith [hb_eq i]
  · -- If some `i` has empty `O_i`, then `p_i = 1`, forcing `V = {i}` and `Bᵀ p = 1`!
    push Not at hne_all
    rcases hne_all with ⟨i0, hemp⟩
    have ho : ∑ j, D.A i0 j * p j = 0 := by
      rw [D.sum_A_mul, hemp]; simp [OrientedDigraph.mass]
    have hpi0 : p i0 = 1 := by
      have := hBp i0; unfold OrientedDigraph.Bmul at this; linarith
    have hother : ∀ j, j ≠ i0 → False := by
      intro j hj
      have hle : p i0 + p j ≤ ∑ k, p k := by
        have hpair : ({i0, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hpair (fun k _ _ => (hp_pos k).le)
        rw [Finset.sum_pair hj.symm] at hsum; exact hsum
      linarith [hp_pos j]
    intro i
    have hi : i = i0 := by by_contra hc; exact hother i hc
    rw [hi]
    unfold OrientedDigraph.BTmul
    have hin0 : ∑ j, D.A j i0 * p j = 0 := by
      apply Finset.sum_eq_zero; intro j _
      have hj : j = i0 := by by_contra hc; exact hother j hc
      rw [hj]; simp [OrientedDigraph.A, D.loopless]
    rw [hin0]; linarith

/-- **Turn 40 §1 Corollary**: Weighted CH(3) holds on every graph where every nonempty
`O_i` has a sink in `O_i` (in particular every graph with acyclic out-neighborhoods). -/
theorem full_sink_implies_weighted_CH3 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : OrientedDigraph V} (htf : D.TriangleFree)
    (hsinks : ∀ i, (D.outN i).Nonempty → ∃ j, D.IsSinkIn (D.outN i) j)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (_hx_ne : 0 < ∑ i, x i) :
    ∃ i, D.Bmul 3 x i ≤ ∑ j, x j := by
  by_contra h
  push Not at h
  -- First make `x` strictly positive by adding a tiny `ε > 0`.
  set S := ∑ j, x j
  have hmin : ∃ δ > 0, ∀ i, S + δ ≤ D.Bmul 3 x i := by
    obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ (fun i => D.Bmul 3 x i - S)
      Finset.univ_nonempty
    exact ⟨D.Bmul 3 x i0 - S, by linarith [h i0], fun i => by linarith [hi0 i (Finset.mem_univ i)]⟩
  rcases hmin with ⟨δ, hδ, hBge⟩
  set ε := δ / (2 * (Fintype.card V : ℝ))
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  let y : V → ℝ := fun i => x i + ε
  have hy_pos : ∀ i, 0 < y i := fun i => by dsimp only [y]; linarith [hx i]
  have hy_sum : ∑ j, y j = S + (Fintype.card V : ℝ) * ε := by
    dsimp only [y]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBy_gt : ∀ i, ∑ j, y j < D.Bmul 3 y i := by
    intro i
    have : D.Bmul 3 y i ≥ D.Bmul 3 x i + ε := by
      unfold OrientedDigraph.Bmul
      have h1 : ∑ j, D.A i j * y j ≥ ∑ j, D.A i j * x j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (by dsimp only [y]; linarith)
          (D.A_nonneg i j))
      dsimp only [y]; linarith
    have hεS : (Fintype.card V : ℝ) * ε = δ / 2 := by
      dsimp only [ε]; field_simp
    linarith [hBge i, hy_sum, hεS]
  -- Normalize `p_i = y_i / (∑ y)` so `B p > 1`, then scale by `1 / min_i (B p)_i` so `B p' ≥ 1` and `P' < 1`!
  set Sy := ∑ j, y j
  have hSy_pos : 0 < Sy := Finset.sum_pos (fun i _ => hy_pos i) Finset.univ_nonempty
  let p : V → ℝ := fun i => y i / Sy
  have hp_pos : ∀ i, 0 < p i := fun i => div_pos (hy_pos i) hSy_pos
  have hp_sum : ∑ i, p i = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, div_self hSy_pos.ne']
  have hBp_gt : ∀ i, 1 < D.Bmul 3 p i := by
    intro i
    have : D.Bmul 3 p i = D.Bmul 3 y i / Sy := by
      unfold OrientedDigraph.Bmul; dsimp only [p]
      rw [show (∑ j, D.A i j * (y j / Sy)) = (∑ j, D.A i j * y j) / Sy by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring]; ring
    rw [this, lt_div_iff₀ hSy_pos, one_mul]; exact hBy_gt i
  obtain ⟨i1, _, hi1⟩ := Finset.exists_min_image Finset.univ (fun i => D.Bmul 3 p i)
    Finset.univ_nonempty
  set lam := D.Bmul 3 p i1
  have hlam_gt : 1 < lam := hBp_gt i1
  let p' : V → ℝ := fun i => p i / lam
  have hp'_pos : ∀ i, 0 < p' i := fun i => div_pos (hp_pos i) (by linarith)
  have hp'_sum : ∑ i, p' i = 1 / lam := by
    dsimp only [p']; rw [← Finset.sum_div, hp_sum]
  have hBp'_ge : ∀ i, 1 ≤ D.Bmul 3 p' i := by
    intro i
    have : D.Bmul 3 p' i = D.Bmul 3 p i / lam := by
      unfold OrientedDigraph.Bmul; dsimp only [p']
      rw [show (∑ j, D.A i j * (p j / lam)) = (∑ j, D.A i j * p j) / lam by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring]; ring
    rw [this, le_div_iff₀ (by linarith), one_mul]
    exact hi1 i (Finset.mem_univ i)
  let L' : V → V → ℝ := fun i j =>
    ((if i = j then (1 / 3 : ℝ) else 0) + D.A i j) / D.Bmul 3 p' i
  let R' : RelaySetup D := {
    p := p'
    L := L'
    hp_pos := hp'_pos
    hL_nonneg := fun i j => div_nonneg (by have := D.A_nonneg i j; split_ifs <;> linarith)
      (by linarith [hBp'_ge i])
    hL_le := fun i j => by
      dsimp only [L']
      exact div_le_self (by have := D.A_nonneg i j; split_ifs <;> linarith) (hBp'_ge i)
    hLp := fun i => by
      dsimp only [L']
      rw [show ∑ j, ((if i = j then (1 / 3 : ℝ) else 0) + D.A i j) / D.Bmul 3 p' i * p' j =
          (∑ j, ((if i = j then (1 / 3 : ℝ) else 0) + D.A i j) * p' j) / D.Bmul 3 p' i by
        simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]]
      have hnum : ∑ j, ((if i = j then (1 / 3 : ℝ) else 0) + D.A i j) * p' j =
          D.Bmul 3 p' i / 3 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        have h1 : ∑ j, (if i = j then (1 / 3 : ℝ) else 0) * p' j = p' i / 3 := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
        rw [h1]; unfold OrientedDigraph.Bmul; ring
      rw [hnum, show D.Bmul 3 p' i / 3 / D.Bmul 3 p' i = 1 / 3 by
        field_simp [(by linarith [hBp'_ge i] : D.Bmul 3 p' i ≠ 0)]]
  }
  have hcut_ge : 0 ≤ R'.cutVal Finset.univ :=
    all_cut_relay_repayment_full_sink htf R' Finset.univ (fun i _ hne => hsinks i hne)
  have hcut_eq : R'.cutVal Finset.univ = R'.P * (R'.P - 1) := by
    have hsym : ∑ i, p' i * (∑ j, L' j i * p' j) = ∑ i, p' i * (∑ j, L' i j * p' j) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; ext i; congr 1; ext j; ring
    have hrow : ∑ i, p' i * (∑ j, L' i j * p' j) = R'.P / 3 := by
      have : ∀ i, p' i * (∑ j, L' i j * p' j) = p' i / 3 := fun i => by rw [R'.hLp i]; ring
      rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.sum_div]; rfl
    unfold RelaySetup.cutVal RelaySetup.w
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, show ∑ i ∈ Finset.univ, R'.p i = R'.P from rfl, hsym, hrow]
    rw [← Finset.sum_mul, show ∑ x ∈ Finset.univ, R'.p x = R'.P from rfl]
    ring
  have hP_eq : R'.P = 1 / lam := hp'_sum
  have hP_pos : 0 < R'.P := by rw [hP_eq]; positivity
  have hP_lt : R'.P < 1 := by rw [hP_eq, div_lt_one (by linarith)]; exact hlam_gt
  nlinarith

/-! ### Section 2: Local Packing & Triangle-Free Target Payment (Turn 44 §2.1 `(R1)–(R3)`) -/

/-- **Turn 44 §2.1 `(R1)` Local Packing Lemma**:
If row `i ∈ X` admits a probability `μ` supported on `O_i` with `Bᵀ μ ≤ (3/2) • 1`,
then `b_i ≥ 2 p_i` in every cut `X` containing `i`. -/
theorem local_packing_unmarks_row {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (R : RelaySetup D) (X : Finset V)
    {i : V} (hi : i ∈ X) (μ : V → ℝ)
    (hμ_nn : ∀ j, 0 ≤ μ j)
    (hμ_supp : ∀ j, j ∉ D.outN i → μ j = 0)
    (hμ_sum : ∑ j, μ j = 1)
    (hμ_pack : ∀ k, D.BTmul 3 μ k ≤ 3 / 2) :
    2 * R.p i ≤ R.b X i := by
  -- `b_i = p_i - 1 + 3 [p(F_i) + p(O_i \ X) + δ_i^X + ε_i]` and `p(O_i \ X) + δ_i^X ≥ δ_i`.
  have hb_R1 : R.b X i ≥ 2 * R.p i - 2 + 3 * OrientedDigraph.mass R.p (D.outN i ∪ D.gapN i) := by
    have hw := R.w_eq_gap_sub_T X hi
    have ho := R.out_mass_eq i
    have hδ := R.δ_le_δX_add_ext_of_mem X hi
    have hε := R.ε_nonneg i
    have hout_split : OrientedDigraph.mass R.p (D.outN i) =
        OrientedDigraph.mass R.p (D.outN i ∩ X) +
        OrientedDigraph.mass R.p (D.outN i \ X) := by
      unfold OrientedDigraph.mass
      rw [← Finset.sum_union (Finset.disjoint_left.mpr (by
        intro x hx1 hx2; simp at hx1 hx2; exact hx2.2 hx1.2))]
      congr 1; ext x; by_cases hx : x ∈ X <;> simp [hx]
    have hun : OrientedDigraph.mass R.p (D.outN i ∪ D.gapN i) =
        OrientedDigraph.mass R.p (D.outN i) + OrientedDigraph.mass R.p (D.gapN i) := by
      unfold OrientedDigraph.mass; exact Finset.sum_union (D.outN_disjoint_gapN i)
    unfold RelaySetup.b; linarith
  -- `Bᵀ μ` is supported in `O_i ∪ F_i` by orientation & triangle exclusion.
  have hsupp_BT : ∀ k, k ∉ D.outN i ∪ D.gapN i → D.BTmul 3 μ k = 0 := by
    intro k hk
    unfold OrientedDigraph.BTmul
    have h1 : μ k = 0 := hμ_supp k (fun h => hk (Finset.mem_union_left _ h))
    have h2 : ∑ j, D.A j k * μ j = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hj : j ∈ D.outN i
      · have hjk : D.adj j k = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have hne : i ≠ k := by
            intro heq; subst heq
            have := D.oriented i j (D.mem_outN_iff.mp hj)
            rw [this] at hc; cases hc
          have hno_ik : D.adj i k = false := by
            by_contra hc2; simp only [Bool.not_eq_false] at hc2
            exact hk (Finset.mem_union_left _ (D.mem_outN_iff.mpr hc2))
          have hno_ki : D.adj k i = false := htf i j k (D.mem_outN_iff.mp hj) hc
          exact hk (Finset.mem_union_right _ (D.mem_gapN_iff.mpr ⟨hne, hno_ik, hno_ki⟩))
        simp [OrientedDigraph.A, hjk]
      · rw [hμ_supp j hj, mul_zero]
    rw [h1, h2]; ring
  -- `1 ≤ μᵀ B p = (Bᵀ μ)ᵀ p ≤ (3/2) * p(O_i ∪ F_i)`.
  have h1_le : 1 ≤ ∑ k, D.BTmul 3 μ k * R.p k := by
    have hpair : ∑ k, D.BTmul 3 μ k * R.p k = ∑ j, μ j * D.Bmul 3 R.p j := by
      unfold OrientedDigraph.BTmul OrientedDigraph.Bmul
      simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [show ∀ k, 3 * (∑ j, D.A j k * μ j) * R.p k = 3 * ∑ j, D.A j k * μ j * R.p k by
        intro k; rw [mul_assoc, Finset.sum_mul]]
      simp_rw [show ∀ j, μ j * (3 * ∑ k, D.A j k * R.p k) = 3 * ∑ k, D.A j k * μ j * R.p k by
        intro j; rw [← mul_assoc, mul_comm (μ j) 3, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro k _; ring]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
    rw [hpair]
    have hBp_ge : ∀ j, 1 ≤ D.Bmul 3 R.p j := by
      intro j
      unfold OrientedDigraph.Bmul
      rw [D.sum_A_mul, R.out_mass_eq j]; linarith [R.δ_nonneg j]
    calc (1 : ℝ) = ∑ j, μ j * 1 := by simp [hμ_sum]
      _ ≤ ∑ j, μ j * D.Bmul 3 R.p j :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hBp_ge j) (hμ_nn j))
  have hle_pack : ∑ k, D.BTmul 3 μ k * R.p k ≤
      (3 / 2) * OrientedDigraph.mass R.p (D.outN i ∪ D.gapN i) := by
    have hsub : ∑ k, D.BTmul 3 μ k * R.p k =
        ∑ k ∈ D.outN i ∪ D.gapN i, D.BTmul 3 μ k * R.p k := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk; rw [hsupp_BT k hk, zero_mul]
    rw [hsub, OrientedDigraph.mass, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hμ_pack k) (R.hp_pos k).le)
  linarith [hb_R1, h1_le, hle_pack]

/-- **Turn 44 §2.1 All-Cut Theorem under Local Packing**:
If every row `i ∈ X` with a nonempty `O_i` either has a sink in `O_i` or admits a probability
`μ` supported on `O_i` with `Bᵀ μ ≤ (3/2) • 1`, then `C(X) ≥ 0`. -/
theorem all_cut_relay_repayment_with_local_packing {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (R : RelaySetup D) (X : Finset V)
    (hcov : ∀ i ∈ X, (D.outN i).Nonempty →
      (∃ j, D.IsSinkIn (D.outN i) j) ∨
      (∃ μ : V → ℝ, (∀ j, 0 ≤ μ j) ∧ (∀ j, j ∉ D.outN i → μ j = 0) ∧
        ∑ j, μ j = 1 ∧ ∀ k, D.BTmul 3 μ k ≤ 3 / 2)) :
    0 ≤ R.cutVal X := by
  by_contra hneg; push Not at hneg
  have hne : ∀ i ∈ X, (D.outN i).Nonempty := fun i hi =>
    R.cut_neg_implies_outN_nonempty X hneg hi
  let assigned := X.filter (fun i => R.b X i < R.p i / 2)
  have hsink_choice : ∀ i : V, ∃ j : V, i ∈ assigned → D.IsSinkIn (D.outN i) j := by
    intro i
    by_cases hi : i ∈ assigned
    · have hiX : i ∈ X := (Finset.mem_filter.mp hi).1
      have hbi_lt : R.b X i < R.p i / 2 := (Finset.mem_filter.mp hi).2
      rcases hcov i hiX (hne i hiX) with ⟨j, hj⟩ | ⟨μ, h1, h2, h3, h4⟩
      · exact ⟨j, fun _ => hj⟩
      · exfalso
        have hge := local_packing_unmarks_row htf R X hiX μ h1 h2 h3 h4
        linarith [R.hp_pos i]
    · exact ⟨i, fun h => absurd h hi⟩
  choose head hhead using hsink_choice
  have hhead_in_X : ∀ i ∈ assigned, head i ∈ X := by
    intro i hi
    by_contra hnot
    have hiX : i ∈ X := (Finset.mem_filter.mp hi).1
    have hbi_lt : R.b X i < R.p i / 2 := (Finset.mem_filter.mp hi).2
    have hbi_eq := R.b_eq_full_sink htf X hiX (hhead i hi)
    have hmem_ext : head i ∈ D.outN i \ X := Finset.mem_sdiff.mpr ⟨(hhead i hi).1, hnot⟩
    have hext_ge : R.p (head i) ≤ OrientedDigraph.mass R.p (D.outN i \ X) :=
      Finset.single_le_sum (fun k _ => (R.hp_pos k).le) hmem_ext
    have h1 : 0 ≤ OrientedDigraph.mass R.p (D.gapN i \ D.outN (head i)) :=
      Finset.sum_nonneg (fun k _ => (R.hp_pos k).le)
    linarith [R.hp_pos i, R.hp_pos (head i), R.δ_nonneg (head i),
      R.δX_nonneg X i, R.ε_nonneg i]
  rcases all_cut_relay_repayment_decomposition htf R X head assigned
      (Finset.filter_subset _ _) (fun i hi => hhead i hi) hhead_in_X with ⟨d, hd_le, hdecomp⟩
  have h1 : 0 ≤ (1 / 2) * ∑ i ∈ X \ assigned.image head, (R.p i) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have h2 : 0 ≤ ∑ j ∈ assigned.image head,
      ((OrientedDigraph.mass R.p (assigned.filter (fun i => head i = j)) - R.p j) ^ 2 / 2 -
        ∑ i ∈ assigned.filter (fun i => head i = j), R.p i * d i) := by
    apply Finset.sum_nonneg; intro j _
    have hsq : 0 ≤ (OrientedDigraph.mass R.p (assigned.filter (fun i => head i = j)) -
        R.p j) ^ 2 / 2 := by positivity
    have hdn : ∑ i ∈ assigned.filter (fun i => head i = j), R.p i * d i ≤ 0 :=
      Finset.sum_nonpos (fun i hi =>
        mul_nonpos_of_nonneg_of_nonpos (R.hp_pos i).le (hd_le i (Finset.mem_filter.mp hi).1))
    linarith
  have h3 : 0 ≤ ∑ i ∈ X \ assigned, R.p i * (R.b X i - R.p i / 2) := by
    apply Finset.sum_nonneg; intro i hi
    have hiX : i ∈ X := (Finset.mem_sdiff.mp hi).1
    have hnot : i ∉ assigned := (Finset.mem_sdiff.mp hi).2
    have hge : R.p i / 2 ≤ R.b X i := by
      by_contra hc; push Not at hc
      exact hnot (Finset.mem_filter.mpr ⟨hiX, hc⟩)
    exact mul_nonneg (R.hp_pos i).le (by linarith)
  linarith [hdecomp, h1, h2, h3, hneg]

/-- Weighted Mantel inequality on any underlying triangle-free subset `H'`:
`∑_{i ∈ H'} ∑_{j ∈ H'} A_{ij} x_i x_j ≤ (1/4) (∑_{i ∈ H'} x_i)^2`. -/
private lemma weighted_mantel_triangle_free {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (H' : Finset V)
    (htf_und : ∀ a ∈ H', ∀ b ∈ H', ∀ c ∈ H',
      ¬ ((D.adj a b = true ∨ D.adj b a = true) ∧
         (D.adj b c = true ∨ D.adj c b = true) ∧
         (D.adj a c = true ∨ D.adj c a = true)))
    (x : V → ℝ) (hx : ∀ i ∈ H', 0 ≤ x i) :
    ∑ i ∈ H', ∑ j ∈ H', D.A i j * x i * x j ≤ (1 / 4) * (OrientedDigraph.mass x H') ^ 2 := by
  -- Induction on the support size `|{i ∈ H' | x i > 0}|`: move mass of any nonadjacent pair
  -- to the side with larger weighted neighbor mass (Motzkin–Straus).
  let edgeSum : (V → ℝ) → ℝ := fun y => ∑ i ∈ H', ∑ j ∈ H', D.A i j * y i * y j
  suffices ∀ k : ℕ, ∀ y : V → ℝ, (∀ i ∈ H', 0 ≤ y i) →
      (H'.filter (fun i => 0 < y i)).card ≤ k →
      edgeSum y ≤ (1 / 4) * (OrientedDigraph.mass y H') ^ 2 by
    exact this H'.card x hx (Finset.card_filter_le _ _)
  intro k
  induction k with
  | zero =>
    intro y hy hcard
    have hall0 : ∀ i ∈ H', y i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < y i := lt_of_le_of_ne (hy i hi) (Ne.symm hne)
      have hmem : i ∈ H'.filter (fun j => 0 < y j) := Finset.mem_filter.mpr ⟨hi, hpos⟩
      have := Finset.card_pos.mpr ⟨i, hmem⟩
      omega
    have h1 : edgeSum y = 0 := by
      dsimp only [edgeSum]
      exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j _ => by
        rw [hall0 i hi]; ring))
    have h2 : OrientedDigraph.mass y H' = 0 := Finset.sum_eq_zero hall0
    rw [h1, h2]; norm_num
  | succ k ih =>
    intro y hy hcard
    set supp := H'.filter (fun i => 0 < y i)
    by_cases hpair : ∃ u ∈ supp, ∃ v ∈ supp, u ≠ v ∧ D.adj u v = false ∧ D.adj v u = false
    · rcases hpair with ⟨u, hu, v, hv, huv, hno1, hno2⟩
      have huH : u ∈ H' := (Finset.mem_filter.mp hu).1
      have hvH : v ∈ H' := (Finset.mem_filter.mp hv).1
      have hu_pos : 0 < y u := (Finset.mem_filter.mp hu).2
      have hv_pos : 0 < y v := (Finset.mem_filter.mp hv).2
      let deg : V → ℝ := fun w => ∑ j ∈ H', (D.A w j + D.A j w) * y j
      have hshift : ∀ t : ℝ, let y' := fun i => if i = u then y u + t else if i = v then y v - t else y i
          edgeSum y' = edgeSum y + t * (deg u - deg v) := by
        intro t y'
        have hdiff_i : ∀ i ∈ H', ∀ j ∈ H',
            D.A i j * y' i * y' j - D.A i j * y i * y j =
            D.A i j * (if i = u then t else if i = v then -t else 0) * y j +
            D.A i j * y i * (if j = u then t else if j = v then -t else 0) := by
          intro i _ j _
          have hno_uv : D.A u v = 0 := by simp [OrientedDigraph.A, hno1]
          have hno_vu : D.A v u = 0 := by simp [OrientedDigraph.A, hno2]
          have hno_uu : D.A u u = 0 := by simp [OrientedDigraph.A, D.loopless]
          have hno_vv : D.A v v = 0 := by simp [OrientedDigraph.A, D.loopless]
          dsimp only [y']
          by_cases hiu : i = u
          · by_cases hju : j = u
            · simp [hiu, hju, hno_uu]
            · by_cases hjv : j = v
              · simp [hiu, hjv, hno_uv]
              · simp [hiu, hju, hjv]; ring
          · by_cases hiv : i = v
            · by_cases hju : j = u
              · simp [hiv, hju, hno_vu]
              · by_cases hjv : j = v
                · simp [hiv, hjv, hno_vv]
                · simp [hiv, hju, hjv, huv.symm]; ring
            · by_cases hju : j = u
              · simp [hiu, hiv, hju]; ring
              · by_cases hjv : j = v
                · simp [hiu, hiv, hjv, huv.symm]; ring
                · simp [hiu, hiv, hju, hjv]
        have hsub : edgeSum y' - edgeSum y =
            ∑ i ∈ H', ∑ j ∈ H',
              (D.A i j * (if i = u then t else if i = v then -t else 0) * y j +
               D.A i j * y i * (if j = u then t else if j = v then -t else 0)) := by
          dsimp only [edgeSum]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i hi
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j hj => hdiff_i i hi j hj)
        rw [show edgeSum y' = edgeSum y + (edgeSum y' - edgeSum y) by ring, hsub]
        congr 1
        simp_rw [Finset.sum_add_distrib]
        have h1 : ∑ i ∈ H', ∑ j ∈ H',
            D.A i j * (if i = u then t else if i = v then -t else 0) * y j =
            t * ∑ j ∈ H', D.A u j * y j - t * ∑ j ∈ H', D.A v j * y j := by
          have : ∀ i ∈ H', ∑ j ∈ H',
              D.A i j * (if i = u then t else if i = v then -t else 0) * y j =
              if i = u then t * ∑ j ∈ H', D.A u j * y j
              else if i = v then -(t * ∑ j ∈ H', D.A v j * y j) else 0 := by
            intro i _
            by_cases hiu : i = u
            · subst hiu; simp [Finset.mul_sum]; congr 1; ext j; ring
            · by_cases hiv : i = v
              · subst hiv; simp [huv.symm, Finset.mul_sum]; congr 1; ext j; ring
              · simp [hiu, hiv]
          rw [Finset.sum_congr rfl this]
          simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
          have hc1 : (H'.filter (fun i => i = u)).card = 1 := by
            rw [show H'.filter (fun i => i = u) = {u} by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨huH, rfl⟩⟩]; simp
          have hc2 : ((H'.filter (fun i => i ≠ u)).filter (fun i => i = v)).card = 1 := by
            rw [show (H'.filter (fun i => i ≠ u)).filter (fun i => i = v) = {v} by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨⟨hvH, huv.symm⟩, rfl⟩⟩]; simp
          rw [hc1, hc2]; simp [sub_eq_add_neg]
        have h2 : ∑ i ∈ H', ∑ j ∈ H',
            D.A i j * y i * (if j = u then t else if j = v then -t else 0) =
            t * ∑ i ∈ H', D.A i u * y i - t * ∑ i ∈ H', D.A i v * y i := by
          rw [Finset.sum_comm]
          have : ∀ j ∈ H', ∑ i ∈ H',
              D.A i j * y i * (if j = u then t else if j = v then -t else 0) =
              if j = u then t * ∑ i ∈ H', D.A i u * y i
              else if j = v then -(t * ∑ i ∈ H', D.A i v * y i) else 0 := by
            intro j _
            by_cases hju : j = u
            · subst hju; simp [Finset.mul_sum]; congr 1; ext i; ring
            · by_cases hjv : j = v
              · subst hjv; simp [huv.symm, Finset.mul_sum]; congr 1; ext i; ring
              · simp [hju, hjv]
          rw [Finset.sum_congr rfl this]
          simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
          have hc1 : (H'.filter (fun i => i = u)).card = 1 := by
            rw [show H'.filter (fun i => i = u) = {u} by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨huH, rfl⟩⟩]; simp
          have hc2 : ((H'.filter (fun i => i ≠ u)).filter (fun i => i = v)).card = 1 := by
            rw [show (H'.filter (fun i => i ≠ u)).filter (fun i => i = v) = {v} by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨⟨hvH, huv.symm⟩, rfl⟩⟩]; simp
          rw [hc1, hc2]; simp [sub_eq_add_neg]
        rw [h1, h2]
        dsimp only [deg]
        simp_rw [add_mul, Finset.sum_add_distrib]
        ring
      have hmass_eq : ∀ t : ℝ,
          let y' := fun i => if i = u then y u + t else if i = v then y v - t else y i
          OrientedDigraph.mass y' H' = OrientedDigraph.mass y H' := by
        intro t y'
        unfold OrientedDigraph.mass
        have : ∀ i ∈ H', y' i - y i = if i = u then t else if i = v then -t else 0 := by
          intro i _; dsimp only [y']
          by_cases hiu : i = u
          · subst hiu; simp
          · by_cases hiv : i = v
            · subst hiv; simp [huv.symm]
            · simp [hiu, hiv]
        have hsum : ∑ i ∈ H', y' i - ∑ i ∈ H', y i =
            ∑ i ∈ H', (if i = u then t else if i = v then -t else 0) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl this
        have hzero : ∑ i ∈ H', (if i = u then t else if i = v then -t else 0) = 0 := by
          simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
          have hc1 : (H'.filter (fun i => i = u)).card = 1 := by
            rw [show H'.filter (fun i => i = u) = {u} by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨huH, rfl⟩⟩]; simp
          have hc2 : ((H'.filter (fun i => i ≠ u)).filter (fun i => i = v)).card = 1 := by
            rw [show (H'.filter (fun i => i ≠ u)).filter (fun i => i = v) = {v} by
              ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => h.symm ▸ ⟨⟨hvH, huv.symm⟩, rfl⟩⟩]; simp
          rw [hc1, hc2]; simp
        linarith
      by_cases hdeg : deg v ≤ deg u
      · let y' := fun i => if i = u then y u + y v else if i = v then 0 else y i
        have hy'_eq : y' = fun i => if i = u then y u + y v else if i = v then y v - y v else y i := by
          ext i; simp [y']
        have hnn' : ∀ i ∈ H', 0 ≤ y' i := by
          intro i hi; dsimp only [y']; split_ifs <;> linarith [hy i hi]
        have hsub' : H'.filter (fun i => 0 < y' i) ⊆ supp.erase v := by
          intro i hi
          have hiH : i ∈ H' := (Finset.mem_filter.mp hi).1
          have hip : 0 < y' i := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_filter.mpr ⟨hiH, ?_⟩⟩
          · intro hiv; subst hiv; dsimp only [y'] at hip; simp [huv.symm] at hip
          · by_cases hiu : i = u
            · subst hiu; exact hu_pos
            · have hiv : i ≠ v := by
                intro h; subst h; dsimp only [y'] at hip; simp [huv.symm] at hip
              dsimp only [y'] at hip; simp [hiu, hiv] at hip; exact hip
        have hcard' : (H'.filter (fun i => 0 < y' i)).card ≤ k := by
          have := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hv] at this; omega
        have he := hshift (y v); rw [← hy'_eq] at he
        have hm := hmass_eq (y v); rw [← hy'_eq] at hm
        have hih := ih y' hnn' hcard'
        rw [hm] at hih
        have hinc : 0 ≤ y v * (deg u - deg v) := mul_nonneg hv_pos.le (by linarith)
        linarith
      · push Not at hdeg
        let y' := fun i => if i = u then 0 else if i = v then y v + y u else y i
        have hy'_eq : y' = fun i => if i = u then y u + (-y u) else if i = v then y v - (-y u) else y i := by
          ext i; dsimp only [y']; split_ifs <;> ring
        have hnn' : ∀ i ∈ H', 0 ≤ y' i := by
          intro i hi; dsimp only [y']; split_ifs <;> linarith [hy i hi]
        have hsub' : H'.filter (fun i => 0 < y' i) ⊆ supp.erase u := by
          intro i hi
          have hiH : i ∈ H' := (Finset.mem_filter.mp hi).1
          have hip : 0 < y' i := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_filter.mpr ⟨hiH, ?_⟩⟩
          · intro hiu; subst hiu; dsimp only [y'] at hip; simp at hip
          · by_cases hiv : i = v
            · subst hiv; exact hv_pos
            · have hiu : i ≠ u := by
                intro h; subst h; dsimp only [y'] at hip; simp at hip
              dsimp only [y'] at hip; simp [hiu, hiv] at hip; exact hip
        have hcard' : (H'.filter (fun i => 0 < y' i)).card ≤ k := by
          have := Finset.card_le_card hsub'
          rw [Finset.card_erase_of_mem hu] at this; omega
        have he := hshift (-y u); rw [← hy'_eq] at he
        have hm := hmass_eq (-y u); rw [← hy'_eq] at hm
        have hih := ih y' hnn' hcard'
        rw [hm] at hih
        have hinc : 0 ≤ (-y u) * (deg u - deg v) := by nlinarith
        linarith
    · -- No nonadjacent pair in `supp`: by underlying triangle-freeness, `supp.card ≤ 2`!
      push Not at hpair
      have hcard_le2 : supp.card ≤ 2 := by
        by_contra hgt; push Not at hgt
        rcases Finset.two_lt_card.mp hgt with ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩
        have hadj : ∀ u ∈ supp, ∀ v ∈ supp, u ≠ v → D.adj u v = true ∨ D.adj v u = true := by
          intro u hu v hv huv
          by_contra hno; push Not at hno
          have h1 : D.adj u v = false := Bool.eq_false_iff.mpr hno.1
          have h2 : D.adj v u = false := Bool.eq_false_iff.mpr hno.2
          have h2' := hpair u hu v hv huv h1
          exact absurd h2 h2'
        exact htf_und a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
          c (Finset.mem_filter.mp hc).1
          ⟨hadj a ha b hb hab, hadj b hb c hc hbc, hadj a ha c hc hac⟩
      have hrest : ∀ i ∈ H', i ∉ supp → y i = 0 := by
        intro i hi hnot
        have : ¬ 0 < y i := fun hp => hnot (Finset.mem_filter.mpr ⟨hi, hp⟩)
        linarith [hy i hi]
      have hedge_exact : edgeSum y = ∑ i ∈ supp, ∑ j ∈ supp, D.A i j * y i * y j := by
        dsimp only [edgeSum]
        calc ∑ i ∈ H', ∑ j ∈ H', D.A i j * y i * y j
            = ∑ i ∈ supp, ∑ j ∈ H', D.A i j * y i * y j := by
                symm; apply Finset.sum_subset (Finset.filter_subset _ _)
                intro i hi hnot
                exact Finset.sum_eq_zero (fun j _ => by rw [hrest i hi hnot]; ring)
          _ = ∑ i ∈ supp, ∑ j ∈ supp, D.A i j * y i * y j := by
                apply Finset.sum_congr rfl; intro i _
                symm; apply Finset.sum_subset (Finset.filter_subset _ _)
                intro j hj hnot; rw [hrest j hj hnot]; ring
      have hmass_s : OrientedDigraph.mass y H' = ∑ i ∈ supp, y i := by
        unfold OrientedDigraph.mass
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hnot; exact hrest i hi hnot
      rw [hedge_exact, hmass_s]
      interval_cases hs : supp.card
      · rw [Finset.card_eq_zero.mp hs]; simp
      · rcases Finset.card_eq_one.mp hs with ⟨a, ha⟩
        rw [ha]; simp [OrientedDigraph.A, D.loopless]; positivity
      · rcases Finset.card_eq_two.mp hs with ⟨a, b, hab, hset⟩
        rw [hset]
        simp only [Finset.sum_pair hab, OrientedDigraph.A, D.loopless, Bool.false_eq_true, ite_false,
          zero_mul, zero_add, add_zero]
        have ha_nn : 0 ≤ y a := hy a (Finset.mem_filter.mp (hset ▸ Finset.mem_insert_self a {b})).1
        have hb_nn : 0 ≤ y b := hy b (Finset.mem_filter.mp
          (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
        have hsum_A : (if D.adj a b = true then (1 : ℝ) else 0) +
            (if D.adj b a = true then (1 : ℝ) else 0) ≤ 1 := by
          by_cases h1 : D.adj a b = true
          · simp [h1, D.oriented a b h1]
          · simp only [h1, Bool.false_eq_true, ite_false, zero_add]; split_ifs <;> norm_num
        have : (if D.adj a b = true then (1 : ℝ) else 0) * y a * y b +
            (if D.adj b a = true then (1 : ℝ) else 0) * y b * y a =
            ((if D.adj a b = true then (1 : ℝ) else 0) +
              (if D.adj b a = true then (1 : ℝ) else 0)) * (y a * y b) := by ring
        rw [this]
        have hab_le : ((if D.adj a b = true then (1 : ℝ) else 0) +
            (if D.adj b a = true then (1 : ℝ) else 0)) * (y a * y b) ≤ y a * y b :=
          mul_le_of_le_one_left (mul_nonneg ha_nn hb_nn) hsum_A
        nlinarith [sq_nonneg (y a - y b)]

/-- **Turn 44 §2.1 `(R3)` Triangle-Free Target Payment**:
For any underlying triangle-free subset `H'`, `x ≥ 0`, and `c_i ≥ (x_i + e)/2 + f_i^x` (`e ≥ 0`),
`∑_{H'} x_i c_i + (1/2) ∑_{H'} x_i^2 ≥ x(H')^2 - 2 M' ≥ (1/2) x(H')^2`. -/
theorem triangle_free_target_payment {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (H' : Finset V)
    (htf_und : ∀ a ∈ H', ∀ b ∈ H', ∀ c ∈ H',
      ¬ ((D.adj a b = true ∨ D.adj b a = true) ∧
         (D.adj b c = true ∨ D.adj c b = true) ∧
         (D.adj a c = true ∨ D.adj c a = true)))
    (x c : V → ℝ) (e : ℝ)
    (hx : ∀ i ∈ H', 0 ≤ x i) (he : 0 ≤ e)
    (hc : ∀ i ∈ H', (x i + e) / 2 + OrientedDigraph.mass x (D.gapN i ∩ H') ≤ c i) :
    let M' := ∑ i ∈ H', ∑ j ∈ H', D.A i j * x i * x j
    (OrientedDigraph.mass x H') ^ 2 - 2 * M' ≤
      ∑ i ∈ H', x i * c i + (1 / 2) * ∑ i ∈ H', (x i) ^ 2 ∧
    (1 / 2) * (OrientedDigraph.mass x H') ^ 2 ≤ (OrientedDigraph.mass x H') ^ 2 - 2 * M' := by
  intro M'
  refine ⟨?_, ?_⟩
  · have hstep : ∑ i ∈ H', x i * ((x i) / 2 + OrientedDigraph.mass x (D.gapN i ∩ H')) ≤
        ∑ i ∈ H', x i * c i :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (by linarith [hc i hi]) (hx i hi))
    have hgap_eq : ∑ i ∈ H', x i * OrientedDigraph.mass x (D.gapN i ∩ H') =
        (OrientedDigraph.mass x H') ^ 2 - ∑ i ∈ H', (x i) ^ 2 - 2 * M' := by
      have hsib := sibling_pair_identity D x H'
      have hout : ∑ i ∈ H', x i * OrientedDigraph.mass x (D.outN i ∩ H') = M' := by
        dsimp only [M']; apply Finset.sum_congr rfl; intro i _
        have hf : D.outN i ∩ H' = H'.filter (fun j => D.adj i j = true) := by
          ext j; simp [OrientedDigraph.outN, and_comm]
        rw [OrientedDigraph.mass, hf, Finset.mul_sum, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro j _
        simp only [OrientedDigraph.A]; split_ifs <;> ring
      have hsp : ∑ i ∈ H', x i * (OrientedDigraph.mass x (D.outN i ∩ H') +
          (1 / 2) * OrientedDigraph.mass x (D.gapN i ∩ H')) =
          ∑ i ∈ H', x i * OrientedDigraph.mass x (D.outN i ∩ H') +
          (1 / 2) * ∑ i ∈ H', x i * OrientedDigraph.mass x (D.gapN i ∩ H') := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext i; ring
      linarith
    have hlin : ∑ i ∈ H', x i * ((x i) / 2 + OrientedDigraph.mass x (D.gapN i ∩ H')) =
        (1 / 2) * ∑ i ∈ H', (x i) ^ 2 +
        ∑ i ∈ H', x i * OrientedDigraph.mass x (D.gapN i ∩ H') := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1; ext i; ring
    linarith
  · have hM := weighted_mantel_triangle_free D H' htf_und x hx
    linarith

/-! ### Section 3: Complete Balanced `K_4`-Free Tight Classification at `q = 3` (Turn 38 §1) -/

/-- Exact discrepancy `D_{ij} = p_j - p_i + 3 (p(U_{ij}) - p(E_{ij}))`. -/
def balDisc {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V) (p : V → ℝ)
    (i j : V) : ℝ :=
  p j - p i + 3 * (OrientedDigraph.mass p (D.outN i ∩ D.outN j) -
    OrientedDigraph.mass p (D.gapN j \ D.inN i))

/-- Balanced tight `q = 3` law: `p > 0`, `∑ p = 1`, `B p = Bᵀ p = 1`. -/
structure BalancedTight3 {V : Type*} [Fintype V] [DecidableEq V] (D : OrientedDigraph V) where
  p : V → ℝ
  hp_pos : ∀ i, 0 < p i
  hp_sum : ∑ i, p i = 1
  hBp : ∀ i, D.Bmul 3 p i = 1
  hBTp : ∀ i, D.BTmul 3 p i = 1

namespace BalancedTight3

variable {V : Type*} [Fintype V] [DecidableEq V] {D : OrientedDigraph V}

lemma out_mass (bt : BalancedTight3 D) (i : V) :
    OrientedDigraph.mass bt.p (D.outN i) = (1 - bt.p i) / 3 := by
  have h := bt.hBp i; unfold OrientedDigraph.Bmul at h; rw [D.sum_A_mul] at h; linarith

lemma in_mass (bt : BalancedTight3 D) (i : V) :
    OrientedDigraph.mass bt.p (D.inN i) = (1 - bt.p i) / 3 := by
  have h := bt.hBTp i; unfold OrientedDigraph.BTmul at h; rw [D.sum_AT_mul] at h; linarith

lemma gap_mass (bt : BalancedTight3 D) (i : V) :
    OrientedDigraph.mass bt.p (D.gapN i) = (1 - bt.p i) / 3 := by
  have hp := D.partition_sum bt.p i
  rw [bt.hp_sum, bt.out_mass i, bt.in_mass i] at hp; linarith

lemma disc_eq_second (bt : BalancedTight3 D) (htf : D.TriangleFree) {i j : V}
    (hij : D.adj i j = true) :
    balDisc D bt.p i j =
      2 * (bt.p j - bt.p i) + 3 * (OrientedDigraph.mass bt.p (D.outN i ∩ D.outN j) -
        OrientedDigraph.mass bt.p (D.inN i ∩ D.inN j)) := by
  have hsub : D.inN i \ D.inN j ⊆ D.gapN j := by
    intro k hk
    simp only [Finset.mem_sdiff] at hk
    have hki : D.adj k i = true := D.mem_inN_iff.mp hk.1
    have hkj : D.adj k j = false := by
      by_contra hc; simp only [Bool.not_eq_false] at hc
      exact hk.2 (D.mem_inN_iff.mpr hc)
    rw [OrientedDigraph.mem_gapN_iff]
    refine ⟨?_, ?_, hkj⟩
    · intro hjk; subst hjk
      have := D.oriented i j hij; rw [this] at hki; cases hki
    · by_contra hjk; simp only [Bool.not_eq_false] at hjk
      have := htf k i j hki hij; rw [this] at hjk; cases hjk
  have heq_E : D.gapN j \ D.inN i = D.gapN j \ (D.inN i \ D.inN j) := by
    ext k; simp only [Finset.mem_sdiff]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 h.1⟩
    · intro ⟨h1, h2⟩; refine ⟨h1, fun h3 => h2 ⟨h3, ?_⟩⟩
      intro h4; exact (D.inN_disjoint_gapN j |> Finset.disjoint_left.mp) h4 h1
  have hmE : OrientedDigraph.mass bt.p (D.gapN j \ D.inN i) =
      OrientedDigraph.mass bt.p (D.gapN j) -
      (OrientedDigraph.mass bt.p (D.inN i) -
       OrientedDigraph.mass bt.p (D.inN i ∩ D.inN j)) := by
    rw [heq_E]
    have h1 : OrientedDigraph.mass bt.p (D.gapN j \ (D.inN i \ D.inN j)) =
        OrientedDigraph.mass bt.p (D.gapN j) -
        OrientedDigraph.mass bt.p (D.inN i \ D.inN j) := by
      unfold OrientedDigraph.mass
      have := Finset.sum_union (Finset.sdiff_disjoint (t := D.gapN j) (s := D.inN i \ D.inN j)) (f := bt.p)
      rw [Finset.sdiff_union_of_subset hsub] at this; linarith
    have h2 : OrientedDigraph.mass bt.p (D.inN i \ D.inN j) =
        OrientedDigraph.mass bt.p (D.inN i) -
        OrientedDigraph.mass bt.p (D.inN i ∩ D.inN j) := by
      unfold OrientedDigraph.mass
      have hdisj : Disjoint (D.inN i \ D.inN j) (D.inN i ∩ D.inN j) :=
        Finset.disjoint_left.mpr (fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
      have hun : (D.inN i \ D.inN j) ∪ (D.inN i ∩ D.inN j) = D.inN i := by
        ext x; by_cases h : x ∈ D.inN j <;> simp [h]
      have := Finset.sum_union hdisj (f := bt.p)
      rw [hun] at this; linarith
    linarith
  unfold balDisc
  rw [hmE, bt.gap_mass j, bt.in_mass i]; ring

lemma out_in_disjoint_of_k4free {a b : V} (_htf : D.TriangleFree) (hk4 : D.K4Free)
    (hab : D.adj a b = true) :
    ∀ x ∈ D.outN a ∩ D.outN b, ∀ y ∈ D.outN a ∩ D.outN b, D.adj x y = false := by
  intro x hx y hy
  by_contra hxy; simp only [Bool.not_eq_false] at hxy
  have hax := D.mem_outN_iff.mp (Finset.mem_inter.mp hx).1
  have hbx := D.mem_outN_iff.mp (Finset.mem_inter.mp hx).2
  have hay := D.mem_outN_iff.mp (Finset.mem_inter.mp hy).1
  have hby := D.mem_outN_iff.mp (Finset.mem_inter.mp hy).2
  have hab_ne : a ≠ b := fun h => by subst h; simp [D.loopless] at hab
  have hax_ne : a ≠ x := fun h => by subst h; simp [D.loopless] at hax
  have hay_ne : a ≠ y := fun h => by subst h; simp [D.loopless] at hay
  have hbx_ne : b ≠ x := fun h => by subst h; simp [D.loopless] at hbx
  have hby_ne : b ≠ y := fun h => by subst h; simp [D.loopless] at hby
  have hxy_ne : x ≠ y := fun h => by subst h; simp [D.loopless] at hxy
  exact hk4 a b x y hab_ne hax_ne hay_ne hbx_ne hby_ne hxy_ne
    ⟨Or.inl hab, Or.inl hax, Or.inl hay, Or.inl hbx, Or.inl hby, Or.inl hxy⟩

lemma in_in_disjoint_of_k4free {b c : V} (hk4 : D.K4Free) (hbc : D.adj b c = true) :
    ∀ x ∈ D.inN b ∩ D.inN c, ∀ y ∈ D.inN b ∩ D.inN c, D.adj x y = false := by
  intro x hx y hy
  by_contra hxy; simp only [Bool.not_eq_false] at hxy
  have hxb := D.mem_inN_iff.mp (Finset.mem_inter.mp hx).1
  have hxc := D.mem_inN_iff.mp (Finset.mem_inter.mp hx).2
  have hyb := D.mem_inN_iff.mp (Finset.mem_inter.mp hy).1
  have hyc := D.mem_inN_iff.mp (Finset.mem_inter.mp hy).2
  have hbc_ne : b ≠ c := fun h => by subst h; simp [D.loopless] at hbc
  have hxb_ne : x ≠ b := fun h => by subst h; simp [D.loopless] at hxb
  have hxc_ne : x ≠ c := fun h => by subst h; simp [D.loopless] at hxc
  have hyb_ne : y ≠ b := fun h => by subst h; simp [D.loopless] at hyb
  have hyc_ne : y ≠ c := fun h => by subst h; simp [D.loopless] at hyc
  have hxy_ne : x ≠ y := fun h => by subst h; simp [D.loopless] at hxy
  exact hk4 x y b c hxy_ne hxb_ne hxc_ne hyb_ne hyc_ne hbc_ne
    ⟨Or.inl hxy, Or.inl hxb, Or.inl hxc, Or.inl hyb, Or.inl hyc, Or.inl hbc⟩

end BalancedTight3

/-- **Turn 38 §1.1 `(1)` Transitive-Triple Propagation**:
On a `K_4`-free balanced tight `q = 3` graph, every transitive triple `a → b → c, a → c` obeys
`D_{ab} ≤ p_c - p_a ≤ D_{bc}`, with equality forcing equality of the corresponding sets. -/
theorem transitive_triple_propagation {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (hk4 : D.K4Free) (bt : BalancedTight3 D)
    {a b c : V} (hab : D.adj a b = true) (hbc : D.adj b c = true) (hac : D.adj a c = true) :
    balDisc D bt.p a b ≤ bt.p c - bt.p a ∧ bt.p c - bt.p a ≤ balDisc D bt.p b c := by
  have hU_ind := BalancedTight3.out_in_disjoint_of_k4free htf hk4 hab
  have hV_ind := BalancedTight3.in_in_disjoint_of_k4free hk4 hbc
  -- First inclusion: `O_c ⊆ (O_b \ U_{ab}) ∪ (F_b \ I_a)`.
  have hsub1 : D.outN c ⊆ (D.outN b \ (D.outN a ∩ D.outN b)) ∪ (D.gapN b \ D.inN a) := by
    intro k hk
    have hck : D.adj c k = true := D.mem_outN_iff.mp hk
    have hka : D.adj k a = false := htf a c k hac hck
    have hkb : D.adj k b = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := htf b c k hbc hck; rw [this] at h; cases h
    have hne_bk : b ≠ k := fun h => by subst h; have := D.oriented b c hbc; rw [this] at hck; cases hck
    by_cases hbk : D.adj b k = true
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨D.mem_outN_iff.mpr hbk, ?_⟩
      intro hmem
      have hc_mem : c ∈ D.outN a ∩ D.outN b :=
        Finset.mem_inter.mpr ⟨D.mem_outN_iff.mpr hac, D.mem_outN_iff.mpr hbc⟩
      have := hU_ind c hc_mem k hmem; rw [this] at hck; cases hck
    · simp only [Bool.not_eq_true] at hbk
      apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨D.mem_gapN_iff.mpr ⟨hne_bk, hbk, hkb⟩,
        fun hmem => by rw [D.mem_inN_iff.mp hmem] at hka; cases hka⟩
  have hdisj1 : Disjoint (D.outN b \ (D.outN a ∩ D.outN b)) (D.gapN b \ D.inN a) :=
    (D.outN_disjoint_gapN b).mono Finset.sdiff_subset Finset.sdiff_subset
  have hm1 : OrientedDigraph.mass bt.p (D.outN c) ≤
      OrientedDigraph.mass bt.p (D.outN b) -
      OrientedDigraph.mass bt.p (D.outN a ∩ D.outN b) +
      OrientedDigraph.mass bt.p (D.gapN b \ D.inN a) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun k _ _ => (bt.hp_pos k).le)
    rw [Finset.sum_union hdisj1] at hle
    have hs : OrientedDigraph.mass bt.p (D.outN b \ (D.outN a ∩ D.outN b)) =
        OrientedDigraph.mass bt.p (D.outN b) -
        OrientedDigraph.mass bt.p (D.outN a ∩ D.outN b) := by
      unfold OrientedDigraph.mass
      have := Finset.sum_union (Finset.sdiff_disjoint (t := D.outN b)
        (s := D.outN a ∩ D.outN b)) (f := bt.p)
      rw [Finset.sdiff_union_of_subset Finset.inter_subset_right] at this; linarith
    change OrientedDigraph.mass bt.p (D.outN c) ≤
      OrientedDigraph.mass bt.p (D.outN b \ (D.outN a ∩ D.outN b)) +
      OrientedDigraph.mass bt.p (D.gapN b \ D.inN a) at hle
    linarith [hle, hs]
  -- Second inclusion: `I_a ⊆ (I_b \ V_{bc}) ∪ (F_b \ O_c)`.
  have hsub2 : D.inN a ⊆ (D.inN b \ (D.inN b ∩ D.inN c)) ∪ (D.gapN b \ D.outN c) := by
    intro k hk
    have hka : D.adj k a = true := D.mem_inN_iff.mp hk
    have hbk : D.adj b k = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := htf k a b hka hab; rw [this] at h; cases h
    have hck : D.adj c k = false := by
      by_contra h; simp only [Bool.not_eq_false] at h
      have := htf k a c hka hac; rw [this] at h; cases h
    have hne_bk : b ≠ k := fun h => by subst h; have := D.oriented a b hab; rw [this] at hka; cases hka
    by_cases hkb : D.adj k b = true
    · apply Finset.mem_union_left
      refine Finset.mem_sdiff.mpr ⟨D.mem_inN_iff.mpr hkb, ?_⟩
      intro hmem
      have ha_mem : a ∈ D.inN b ∩ D.inN c :=
        Finset.mem_inter.mpr ⟨D.mem_inN_iff.mpr hab, D.mem_inN_iff.mpr hac⟩
      have := hV_ind k hmem a ha_mem; rw [this] at hka; cases hka
    · simp only [Bool.not_eq_true] at hkb
      apply Finset.mem_union_right
      exact Finset.mem_sdiff.mpr ⟨D.mem_gapN_iff.mpr ⟨hne_bk, hbk, hkb⟩,
        fun hmem => by rw [D.mem_outN_iff.mp hmem] at hck; cases hck⟩
  have hdisj2 : Disjoint (D.inN b \ (D.inN b ∩ D.inN c)) (D.gapN b \ D.outN c) :=
    (D.inN_disjoint_gapN b).mono Finset.sdiff_subset Finset.sdiff_subset
  have hm2 : OrientedDigraph.mass bt.p (D.inN a) ≤
      OrientedDigraph.mass bt.p (D.inN b) -
      OrientedDigraph.mass bt.p (D.inN b ∩ D.inN c) +
      OrientedDigraph.mass bt.p (D.gapN b \ D.outN c) := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun k _ _ => (bt.hp_pos k).le)
    rw [Finset.sum_union hdisj2] at hle
    have hs : OrientedDigraph.mass bt.p (D.inN b \ (D.inN b ∩ D.inN c)) =
        OrientedDigraph.mass bt.p (D.inN b) -
        OrientedDigraph.mass bt.p (D.inN b ∩ D.inN c) := by
      unfold OrientedDigraph.mass
      have := Finset.sum_union (Finset.sdiff_disjoint (t := D.inN b)
        (s := D.inN b ∩ D.inN c)) (f := bt.p)
      rw [Finset.sdiff_union_of_subset Finset.inter_subset_left] at this; linarith
    change OrientedDigraph.mass bt.p (D.inN a) ≤
      OrientedDigraph.mass bt.p (D.inN b \ (D.inN b ∩ D.inN c)) +
      OrientedDigraph.mass bt.p (D.gapN b \ D.outN c) at hle
    linarith [hle, hs]
  have hm_Fbc : OrientedDigraph.mass bt.p (D.gapN b \ D.outN c) =
      OrientedDigraph.mass bt.p (D.gapN b) -
      OrientedDigraph.mass bt.p (D.outN c) +
      OrientedDigraph.mass bt.p (D.outN b ∩ D.outN c) := by
    have h1 : OrientedDigraph.mass bt.p (D.gapN b \ D.outN c) =
        OrientedDigraph.mass bt.p (D.gapN b) -
        OrientedDigraph.mass bt.p (D.gapN b ∩ D.outN c) := by
      unfold OrientedDigraph.mass
      have hdisj : Disjoint (D.gapN b \ D.outN c) (D.gapN b ∩ D.outN c) :=
        Finset.disjoint_left.mpr (fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
      have hun : (D.gapN b \ D.outN c) ∪ (D.gapN b ∩ D.outN c) = D.gapN b := by
        ext x; by_cases h : x ∈ D.outN c <;> simp [h]
      have := Finset.sum_union hdisj (f := bt.p)
      rw [hun] at this; linarith
    have h2 : D.outN c = (D.outN b ∩ D.outN c) ∪ (D.gapN b ∩ D.outN c) := by
      ext x
      constructor
      · intro hx
        have hcx := D.mem_outN_iff.mp hx
        have hxb : D.adj x b = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          have := htf b c x hbc hcx; rw [this] at hc; cases hc
        have hne_bx : b ≠ x := fun h => by
          subst h; have := D.oriented b c hbc; rw [this] at hcx; cases hcx
        by_cases hbx : D.adj b x = true
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨D.mem_outN_iff.mpr hbx, hx⟩)
        · simp only [Bool.not_eq_true] at hbx
          exact Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨D.mem_gapN_iff.mpr ⟨hne_bx, hbx, hxb⟩, hx⟩)
      · intro hx; rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).2
    have hdisj_oc : Disjoint (D.outN b ∩ D.outN c) (D.gapN b ∩ D.outN c) :=
      (D.outN_disjoint_gapN b).mono Finset.inter_subset_left Finset.inter_subset_left
    have h3 : OrientedDigraph.mass bt.p (D.outN c) =
        OrientedDigraph.mass bt.p (D.outN b ∩ D.outN c) +
        OrientedDigraph.mass bt.p (D.gapN b ∩ D.outN c) := by
      conv_lhs => rw [h2]
      exact Finset.sum_union hdisj_oc
    linarith
  refine ⟨?_, ?_⟩
  · unfold balDisc
    rw [bt.out_mass c, bt.out_mass b] at hm1; linarith
  · rw [bt.disc_eq_second htf hbc]
    rw [bt.in_mass a, bt.in_mass b] at hm2
    rw [bt.gap_mass b, bt.out_mass c] at hm_Fbc
    linarith

/-- Cyclic interval digraph `C_{3d+1}^{1..d}` on `ZMod (3*d + 1)`. -/
def cyclicInterval3 (d : ℕ) : OrientedDigraph (ZMod (3 * d + 1)) where
  adj i j := decide (1 ≤ (j - i).val ∧ (j - i).val ≤ d)
  loopless i := by
    simp only [decide_eq_false_iff_not, sub_self, ZMod.val_zero]; omega
  oriented i j hij := by
    simp only [decide_eq_true_eq] at hij
    simp only [decide_eq_false_iff_not, not_and, not_le]
    intro h1
    have hne : j - i ≠ 0 := fun hz => by rw [hz, ZMod.val_zero] at hij; omega
    have hneg : i - j = -(j - i) := by ring
    rw [hneg, ZMod.neg_val, ite_eq_right hne]
    omega

/-- **Clean cycle isomorphism (exact version with `i ↦ -i * d` relabeling)**:
Reversing the relabeling to `k ↦ k * (-d) = k * (2d + 1)` sends step `3s` to step `+s`! -/
lemma clean_cycle_is_cyclic_interval3_exact {V : Type*} [Fintype V] [DecidableEq V]
    {D : OrientedDigraph V} (_htf : D.TriangleFree) (hk4 : D.K4Free)
    (l : ℕ) (hl : 4 ≤ l) (cyc : Fin l → V)
    (hcyc_inj : Function.Injective cyc)
    (hcyc_arc : ∀ i : Fin l, D.adj (cyc i) (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩) = true)
    (hcyc_F : ∀ i : Fin l,
      D.outN (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩) = D.gapN (cyc i) ∧
      D.inN (cyc i) = D.gapN (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩)) :
    ∃ d : ℕ, (d = 1 ∨ d = 2) ∧ l = 3 * d + 1 ∧
      ∃ e : V ≃ ZMod (3 * d + 1), ∀ u v, D.adj u v = (cyclicInterval3 d).adj (e u) (e v) := by
  have : NeZero l := ⟨by omega⟩
  let c : ZMod l → V := fun i => cyc ⟨i.val, ZMod.val_lt i⟩
  have hc_inj : Function.Injective c := fun i j h =>
    ZMod.val_injective l (congrArg Fin.val (hcyc_inj h))
  have hc_succ : ∀ i : ZMod l, c (i + 1) =
      cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ := by
    intro i; dsimp only [c]; congr 1; apply Fin.ext; dsimp only
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l)]
  have hc_F : ∀ i : ZMod l, D.outN (c (i + 1)) = D.gapN (c i) ∧
      D.inN (c i) = D.gapN (c (i + 1)) := by
    intro i; rw [hc_succ i]; exact hcyc_F ⟨i.val, ZMod.val_lt i⟩
  have hrec : ∀ (x : V) (i : ZMod l),
      D.F (c (i - 1)) x + D.F (c i) x + D.F (c (i + 1)) x =
      1 - if c i = x then (1 : ℝ) else 0 := by
    intro x i
    have h1 : D.F (c (i - 1)) x = D.A (c i) x := by
      have hf := (hc_F (i - 1)).1; rw [sub_add_cancel] at hf
      simp only [OrientedDigraph.F, OrientedDigraph.A]
      have hiff : (c (i - 1) ≠ x ∧ D.adj (c (i - 1)) x = false ∧ D.adj x (c (i - 1)) = false) ↔
          D.adj (c i) x = true := by rw [← D.mem_gapN_iff, ← hf, D.mem_outN_iff]
      rw [if_congr hiff rfl rfl]
    have h2 : D.F (c (i + 1)) x = D.A x (c i) := by
      have hf := (hc_F i).2; simp only [OrientedDigraph.F, OrientedDigraph.A]
      have hiff : (c (i + 1) ≠ x ∧ D.adj (c (i + 1)) x = false ∧ D.adj x (c (i + 1)) = false) ↔
          D.adj x (c i) = true := by rw [← D.mem_gapN_iff, ← hf, D.mem_inN_iff]
      rw [if_congr hiff rfl rfl]
    rw [h1, h2]; simp only [OrientedDigraph.F, OrientedDigraph.A]
    by_cases hix : c i = x
    · subst hix; simp [D.loopless]
    · by_cases ha : D.adj (c i) x = true
      · simp [hix, ha, D.oriented (c i) x ha]
      · simp only [Bool.not_eq_true] at ha
        by_cases hb : D.adj x (c i) = true
        · simp [hix, ha, hb]
        · simp only [Bool.not_eq_true] at hb; simp [hix, ha, hb]
  have hsum_rec : ∀ x : V,
      3 * (∑ i : ZMod l, D.F (c i) x) = (l : ℝ) - if ∃ i, c i = x then 1 else 0 := by
    intro x
    have h := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hrec x i)
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h
    have hs1 : ∑ i : ZMod l, D.F (c (i - 1)) x = ∑ i : ZMod l, D.F (c i) x :=
      Equiv.sum_comp (Equiv.subRight (1 : ZMod l)) (fun i => D.F (c i) x)
    have hs2 : ∑ i : ZMod l, D.F (c (i + 1)) x = ∑ i : ZMod l, D.F (c i) x :=
      Equiv.sum_comp (Equiv.addRight (1 : ZMod l)) (fun i => D.F (c i) x)
    have hcard : ∑ _i : ZMod l, (1 : ℝ) = (l : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    have hhit : ∑ i : ZMod l, (if c i = x then (1 : ℝ) else 0) =
        if ∃ i, c i = x then 1 else 0 := by
      by_cases hex : ∃ i, c i = x
      · rcases hex with ⟨i0, hi0⟩
        have : ∀ i : ZMod l, (if c i = x then (1 : ℝ) else 0) = if i = i0 then 1 else 0 := by
          intro i; congr 1; exact propext ⟨fun h => hc_inj (h.trans hi0.symm), fun h => h ▸ hi0⟩
        rw [ite_eq_left ⟨i0, hi0⟩]; simp [this]
      · push Not at hex; simp [hex]
    rw [hs1, hs2, hcard, hhit] at h; linarith
  have hF_int : ∀ x : V, ∃ m : ℤ, ∑ i : ZMod l, D.F (c i) x = (m : ℝ) := by
    intro x
    have : ∀ i : ZMod l, ∃ b : ℤ, D.F (c i) x = (b : ℝ) := by
      intro i; simp only [OrientedDigraph.F]
      split_ifs <;> [exact ⟨1, by norm_num⟩; exact ⟨0, by norm_num⟩]
    choose b hb using this
    exact ⟨∑ i : ZMod l, b i, by push_cast; exact Finset.sum_congr rfl (fun i _ => hb i)⟩
  have hmod : l % 3 = 1 := by
    have h0 := hsum_rec (c 0); rw [ite_eq_left ⟨0, rfl⟩] at h0
    rcases hF_int (c 0) with ⟨m, hm⟩; rw [hm] at h0
    have : 3 * m = (l : ℤ) - 1 := by
      have hcast : ((3 * m : ℤ) : ℝ) = (((l : ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    omega
  have hsurj : Function.Surjective c := by
    intro x; by_contra hnot
    have hx := hsum_rec x; rw [ite_eq_right hnot] at hx
    rcases hF_int x with ⟨m, hm⟩; rw [hm] at hx
    have : 3 * m = (l : ℤ) := by
      have hcast : ((3 * m : ℤ) : ℝ) = ((l : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hcast
    omega
  set d := (l - 1) / 3
  have hl_eq : l = 3 * d + 1 := by omega
  have hF_exact : ∀ (i j : ZMod l),
      D.F (c i) (c j) = if (i - j).val % 3 = 2 then 1 else 0 := by
    intro i j
    suffices ∀ n : ℕ, n < l →
        D.F (c (j + (n : ZMod l))) (c j) = if n % 3 = 2 then 1 else 0 by
      have h := this (i - j).val (ZMod.val_lt (i - j))
      rw [ZMod.natCast_zmod_val, add_sub_cancel] at h; exact h
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      match n with
      | 0 => simp [D.F_self]
      | 1 =>
        have ha : D.adj (c j) (c (j + 1)) = true := by
          rw [hc_succ j]; exact hcyc_arc ⟨j.val, ZMod.val_lt j⟩
        simp [OrientedDigraph.F, ha]
      | 2 =>
        have h := hrec (c j) (j + 1)
        have hne : c (j + 1) ≠ c j := fun heq => by
          have h10 : (1 : ZMod l) = 0 := by linear_combination hc_inj heq
          have hv := congrArg ZMod.val h10
          rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < l), ZMod.val_zero] at hv
          omega
        simp only [hne, ite_false, sub_zero] at h
        rw [show j + 1 - 1 = j by ring, show j + 1 + 1 = j + ((2 : ℕ) : ZMod l) by push_cast; ring] at h
        have h1 : D.F (c (j + 1)) (c j) = 0 := by
          have ha : D.adj (c j) (c (j + 1)) = true := by
            rw [hc_succ j]; exact hcyc_arc ⟨j.val, ZMod.val_lt j⟩
          simp [OrientedDigraph.F, ha]
        rw [D.F_self, h1] at h; norm_num; push_cast at h ⊢; linarith
      | n + 3 =>
        have h := hrec (c j) (j + ((n + 2 : ℕ) : ZMod l))
        have hne : c (j + ((n + 2 : ℕ) : ZMod l)) ≠ c j := fun heq => by
          have h1 : ((n + 2 : ℕ) : ZMod l) = 0 := by linear_combination hc_inj heq
          have hdvd := (ZMod.natCast_eq_zero_iff (n + 2) l).mp h1
          have := Nat.le_of_dvd (by omega) hdvd; omega
        simp only [hne, ite_false, sub_zero] at h
        rw [show j + ((n + 2 : ℕ) : ZMod l) - 1 = j + ((n + 1 : ℕ) : ZMod l) by push_cast; ring,
            show j + ((n + 2 : ℕ) : ZMod l) + 1 = j + ((n + 3 : ℕ) : ZMod l) by push_cast; ring] at h
        rw [ih (n + 1) (by omega) (by omega), ih (n + 2) (by omega) (by omega)] at h
        have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
        rcases this with hm | hm | hm <;>
          simp only [show (n + 1) % 3 = (n % 3 + 1) % 3 by omega,
                     show (n + 2) % 3 = (n % 3 + 2) % 3 by omega,
                     show (n + 3) % 3 = n % 3 by omega, hm] at h ⊢ <;>
          norm_num at h ⊢ <;> linarith
  have hA_exact : ∀ (i j : ZMod l),
      D.adj (c i) (c j) = true ↔ ∃ s ∈ Finset.Icc 0 (d - 1), j = i + ((3 * s + 1 : ℕ) : ZMod l) := by
    intro i j
    have hf : D.F (c (i - 1)) (c j) = D.A (c i) (c j) := by
      have hsub := (hc_F (i - 1)).1; rw [sub_add_cancel] at hsub
      simp only [OrientedDigraph.F, OrientedDigraph.A]
      have hiff : (c (i - 1) ≠ c j ∧ D.adj (c (i - 1)) (c j) = false ∧
          D.adj (c j) (c (i - 1)) = false) ↔ D.adj (c i) (c j) = true := by
        rw [← D.mem_gapN_iff, ← hsub, D.mem_outN_iff]
      rw [if_congr hiff rfl rfl]
    have hval := hF_exact (i - 1) j; rw [hf] at hval
    have hiff : D.adj (c i) (c j) = true ↔ (i - 1 - j).val % 3 = 2 := by
      simp only [OrientedDigraph.A] at hval
      by_cases ha : D.adj (c i) (c j) = true <;> by_cases hb : (i - 1 - j).val % 3 = 2 <;>
        simp [ha, hb] at hval ⊢
    have hiff2 : (i - 1 - j).val % 3 = 2 ↔
        ∃ s ∈ Finset.Icc 0 (d - 1), j = i + ((3 * s + 1 : ℕ) : ZMod l) := by
      constructor
      · intro h
        set t := (j - i).val
        have ht_lt : t < l := ZMod.val_lt (j - i)
        have ht_eq : (i - 1 - j) = -((t + 1 : ℕ) : ZMod l) := by
          push_cast; rw [ZMod.natCast_zmod_val]; ring
        have hne0 : ((t + 1 : ℕ) : ZMod l) ≠ 0 := by
          intro hz; have hval2 : (i - 1 - j).val = 0 := by rw [ht_eq, hz]; simp
          rw [hval2] at h; omega
        have ht1_lt : t + 1 < l := by
          by_contra hge
          have heq : t + 1 = l := by omega
          exact hne0 (by rw [heq]; exact ZMod.natCast_self l)
        have hval_i : (i - 1 - j).val = l - (t + 1) := by
          rw [ht_eq, ZMod.neg_val, ite_eq_right hne0, ZMod.val_natCast_of_lt ht1_lt]
        rw [hval_i] at h
        refine ⟨(t - 1) / 3, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
        have h3 : 3 * ((t - 1) / 3) + 1 = t := by omega
        rw [h3, ZMod.natCast_zmod_val]; ring
      · rintro ⟨s, hs, rfl⟩
        have hs2 := (Finset.mem_Icc.mp hs).2
        have hsub : i - 1 - (i + ((3 * s + 1 : ℕ) : ZMod l)) = -((3 * s + 2 : ℕ) : ZMod l) := by
          push_cast; ring
        have hne0 : ((3 * s + 2 : ℕ) : ZMod l) ≠ 0 := by
          intro hz; have hdvd := (ZMod.natCast_eq_zero_iff (3 * s + 2) l).mp hz
          have := Nat.le_of_dvd (by omega) hdvd; omega
        rw [hsub, ZMod.neg_val, ite_eq_right hne0, ZMod.val_natCast_of_lt (by omega)]
        omega
    exact hiff.trans hiff2
  have hd_le2 : d ≤ 2 := by
    by_contra hgt; push Not at hgt
    have harc : ∀ (a b : ZMod l) (s : ℕ), s ≤ d - 1 →
        b = a + ((3 * s + 1 : ℕ) : ZMod l) → D.adj (c a) (c b) = true := by
      intro a b s hs heq
      rw [hA_exact]; exact ⟨s, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hs⟩, heq⟩
    have hne : ∀ a b : ℕ, a < l → b < l → a ≠ b → c (a : ZMod l) ≠ c (b : ZMod l) := by
      intro a b ha hb hab heq
      have := congrArg ZMod.val (hc_inj heq)
      rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this; exact hab this
    have h0 : ((l : ℕ) : ZMod l) = 0 := ZMod.natCast_self l
    have h3d1 : ((3 * d + 1 : ℕ) : ZMod l) = 0 := hl_eq ▸ h0
    exact hk4 (c 0) (c 7) (c 4) (c 1)
      (by simpa using hne 0 7 (by omega) (by omega) (by omega))
      (by simpa using hne 0 4 (by omega) (by omega) (by omega))
      (by simpa using hne 0 1 (by omega) (by omega) (by omega))
      (by simpa using hne 7 4 (by omega) (by omega) (by omega))
      (by simpa using hne 7 1 (by omega) (by omega) (by omega))
      (by simpa using hne 4 1 (by omega) (by omega) (by omega))
      ⟨Or.inl (harc 0 7 2 (by omega) (by norm_num)),
       Or.inl (harc 0 4 1 (by omega) (by norm_num)),
       Or.inl (harc 0 1 0 (by omega) (by norm_num)),
       Or.inl (harc 7 4 (d - 1) (by omega) (by
         have hcast : ((3 * (d - 1) + 1 : ℕ) : ZMod l) = ((3 * d + 1 : ℕ) : ZMod l) - 3 := by
           rw [show 3 * d + 1 = 3 * (d - 1) + 1 + 3 by omega]; push_cast; ring
         rw [hcast, h3d1]; norm_num)),
       Or.inl (harc 7 1 (d - 2) (by omega) (by
         have hcast : ((3 * (d - 2) + 1 : ℕ) : ZMod l) = ((3 * d + 1 : ℕ) : ZMod l) - 6 := by
           rw [show 3 * d + 1 = 3 * (d - 2) + 1 + 6 by omega]; push_cast; ring
         rw [hcast, h3d1]; norm_num)),
       Or.inl (harc 4 1 (d - 1) (by omega) (by
         have hcast : ((3 * (d - 1) + 1 : ℕ) : ZMod l) = ((3 * d + 1 : ℕ) : ZMod l) - 3 := by
           rw [show 3 * d + 1 = 3 * (d - 1) + 1 + 3 by omega]; push_cast; ring
         rw [hcast, h3d1]; norm_num))⟩
  refine ⟨d, by omega, hl_eq, ?_⟩
  let e_c : ZMod l ≃ V := Equiv.ofBijective c ⟨hc_inj, hsurj⟩
  let e_cast : ZMod l ≃ ZMod (3 * d + 1) := Equiv.cast (congrArg ZMod hl_eq)
  let mul_d : ZMod (3 * d + 1) ≃ ZMod (3 * d + 1) :=
    { toFun := fun i => i * (d : ZMod (3 * d + 1))
      invFun := fun i => i * (-(3 : ZMod (3 * d + 1)))
      left_inv := fun i => by
        have h0 : ((3 * d + 1 : ℕ) : ZMod (3 * d + 1)) = 0 := ZMod.natCast_self _
        push_cast at h0
        have hinv : (d : ZMod (3 * d + 1)) * (-(3 : ZMod (3 * d + 1))) = 1 := by
          linear_combination -h0
        change i * (d : ZMod (3 * d + 1)) * (-(3 : ZMod (3 * d + 1))) = i
        rw [mul_assoc, hinv, mul_one]
      right_inv := fun i => by
        have h0 : ((3 * d + 1 : ℕ) : ZMod (3 * d + 1)) = 0 := ZMod.natCast_self _
        push_cast at h0
        have hinv : (-(3 : ZMod (3 * d + 1))) * (d : ZMod (3 * d + 1)) = 1 := by
          linear_combination -h0
        change i * (-(3 : ZMod (3 * d + 1))) * (d : ZMod (3 * d + 1)) = i
        rw [mul_assoc, hinv, mul_one] }
  let e : V ≃ ZMod (3 * d + 1) := (e_c.symm.trans e_cast).trans mul_d
  refine ⟨e, ?_⟩
  intro u v
  rcases hsurj u with ⟨i, rfl⟩
  rcases hsurj v with ⟨j, rfl⟩
  apply Bool.eq_iff_iff.mpr
  rw [hA_exact i j]
  have he_app : ∀ k : ZMod l, e (c k) = mul_d (e_cast k) := fun k => by
    change mul_d (e_cast (e_c.symm (c k))) = mul_d (e_cast k)
    rw [show e_c.symm (c k) = k from e_c.symm_apply_apply k]
  rw [he_app i, he_app j]
  simp only [cyclicInterval3, decide_eq_true_eq]
  have hcast_add : ∀ a b : ZMod l, e_cast (a + b) = e_cast a + e_cast b := by
    intro a b
    have : ∀ (n m : ℕ) (h : n = m) (x y : ZMod n),
        Equiv.cast (congrArg ZMod h) (x + y) =
        Equiv.cast (congrArg ZMod h) x + Equiv.cast (congrArg ZMod h) y := by
      rintro n _ rfl x y; rfl
    exact this l (3 * d + 1) hl_eq a b
  have hstep : ∀ s : ℕ, s ≤ d - 1 →
      mul_d (e_cast ((3 * s + 1 : ℕ) : ZMod l)) = ((d - s : ℕ) : ZMod (3 * d + 1)) := by
    intro s hs
    have h0 : ((3 * d + 1 : ℕ) : ZMod (3 * d + 1)) = 0 := ZMod.natCast_self _
    push_cast at h0
    have hc : e_cast ((3 * s + 1 : ℕ) : ZMod l) = ((3 * s + 1 : ℕ) : ZMod (3 * d + 1)) := by
      have : ∀ (n m : ℕ) (h : n = m) (k : ℕ),
          Equiv.cast (congrArg ZMod h) (k : ZMod n) = (k : ZMod m) := by
        rintro n _ rfl k; rfl
      exact this l (3 * d + 1) hl_eq (3 * s + 1)
    change e_cast ((3 * s + 1 : ℕ) : ZMod l) * (d : ZMod (3 * d + 1)) = ((d - s : ℕ) : ZMod (3 * d + 1))
    rw [hc, Nat.cast_sub (by omega : s ≤ d)]; push_cast
    linear_combination (s : ZMod (3 * d + 1)) * h0
  have hmul_add : ∀ a b : ZMod (3 * d + 1), mul_d (a + b) = mul_d a + mul_d b := fun a b => by
    change (a + b) * (d : ZMod (3 * d + 1)) = a * (d : ZMod (3 * d + 1)) + b * (d : ZMod (3 * d + 1))
    ring
  have hval_iff : ∀ a b : ZMod (3 * d + 1),
      (1 ≤ (b - a).val ∧ (b - a).val ≤ d) ↔ ∃ r ∈ Finset.Icc 1 d, b = a + (r : ZMod (3 * d + 1)) := by
    intro a b; constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(b - a).val, Finset.mem_Icc.mpr ⟨h1, h2⟩, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨r, hr, rfl⟩
      have hr1 := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
      rw [add_sub_cancel_left, ZMod.val_natCast_of_lt (by omega)]; exact ⟨hr1, hr2⟩
  rw [hval_iff]
  constructor
  · rintro ⟨s, hs, hj⟩
    have hs2 := (Finset.mem_Icc.mp hs).2
    refine ⟨d - s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [hj, hcast_add, hmul_add, hstep s hs2]
  · rintro ⟨r, hr, hj⟩
    have hr1 := (Finset.mem_Icc.mp hr).1; have hr2 := (Finset.mem_Icc.mp hr).2
    refine ⟨d - r, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, ?_⟩
    apply e_cast.injective; apply mul_d.injective
    rw [hcast_add, hmul_add, hstep (d - r) (by omega), show d - (d - r) = r by omega]; exact hj

/-- **Turn 38 §1 Complete Prime Balanced `K_4`-Free Tight Classification at `q = 3`**:
Every prime balanced tight `K_4`-free graph at `q = 3` (`p > 0, ∑ p = 1, B p = Bᵀ p = 1`)
is isomorphic to `K_1` (`d = 0`), `C_4` (`d = 1`), or `C_7^{1,2}` (`d = 2`). -/
theorem balanced_k4_free_prime_classification_q3 {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : OrientedDigraph V} (htf : D.TriangleFree) (hk4 : D.K4Free) (hprime : D.IsPrime)
    (bt : BalancedTight3 D) :
    ∃ d : ℕ, d ≤ 2 ∧
      ∃ e : V ≃ ZMod (3 * d + 1), ∀ u v, D.adj u v = (cyclicInterval3 d).adj (e u) (e v) := by
  by_cases hn1 : Fintype.card V = 1
  · refine ⟨0, by omega, ?_⟩
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hn1.le
    refine ⟨Fintype.equivOfCardEq (by simp [hn1]), fun u v => ?_⟩
    have heq : u = v := Subsingleton.elim u v
    subst heq
    rw [D.loopless, (cyclicInterval3 0).loopless]
  have hn_ge2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
  -- Every vertex has `p i < 1`, hence nonempty `outN i` and `inN i`.
  have hp_lt1 : ∀ i, bt.p i < 1 := by
    intro i
    rcases Finset.exists_mem_ne (by rw [Finset.card_univ]; omega : 1 < (Finset.univ : Finset V).card) i
      with ⟨j, _, hji⟩
    have hle : bt.p i + bt.p j ≤ ∑ k, bt.p k := by
      have := Finset.sum_le_sum_of_subset_of_nonneg (s := ({i, j} : Finset V)) (Finset.subset_univ _)
        (fun k _ _ => (bt.hp_pos k).le)
      rwa [Finset.sum_pair hji.symm] at this
    linarith [bt.hp_sum, bt.hp_pos j]
  have hin_ne : ∀ i, (D.inN i).Nonempty := by
    intro i; by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have hm := bt.in_mass i; rw [h] at hm; simp [OrientedDigraph.mass] at hm
    linarith [hp_lt1 i]
  obtain ⟨c0, _, hc0_max⟩ := Finset.exists_max_image Finset.univ bt.p Finset.univ_nonempty
  set M := bt.p c0
  -- Key Step (Turn 38 §1.1): every maximum vertex `c` has a clean maximum predecessor `b → c`
  -- with `p_b = M`, `O_c = F_b`, `I_b = F_c`!
  have hclean_pred : ∀ c : V, bt.p c = M →
      ∃ b : V, D.adj b c = true ∧ bt.p b = M ∧ D.outN c = D.gapN b ∧ D.inN b = D.gapN c := by
    intro c hcM
    set T := D.inN c
    have hT_ne : T.Nonempty := hin_ne c
    have hc_not_T : c ∉ T := fun h => by
      have := D.mem_inN_iff.mp h; simp [D.loopless] at this
    -- Inequality `(2)`: `∀ b ∈ T, D_{bc} ≤ M - p_b`.
    have hD_le : ∀ b ∈ T, balDisc D bt.p b c ≤ M - bt.p b := by
      intro b hb
      have hbc := D.mem_inN_iff.mp hb
      by_cases hU : (D.outN b ∩ D.outN c).Nonempty
      · rcases hU with ⟨z, hz⟩
        have hbz := D.mem_outN_iff.mp (Finset.mem_inter.mp hz).1
        have hcz := D.mem_outN_iff.mp (Finset.mem_inter.mp hz).2
        have hprop := (transitive_triple_propagation htf hk4 bt hbc hcz hbz).1
        linarith [hc0_max z (Finset.mem_univ z)]
      · rw [Finset.not_nonempty_iff_eq_empty] at hU
        unfold balDisc; rw [hU]; simp only [OrientedDigraph.mass, Finset.sum_empty, zero_sub]
        have hnn : 0 ≤ ∑ k ∈ D.gapN c \ D.inN b, bt.p k :=
          Finset.sum_nonneg (fun k _ => (bt.hp_pos k).le)
        linarith [hcM]
    -- Every internal arc `a → b` in `T` has `p_a ≥ p_b`.
    have hT_mono : ∀ a ∈ T, ∀ b ∈ T, D.adj a b = true → bt.p b ≤ bt.p a := by
      intro a ha b hb hab
      have hprop := (transitive_triple_propagation htf hk4 bt hab
        (D.mem_inN_iff.mp hb) (D.mem_inN_iff.mp ha)).2
      linarith [hD_le b hb, hcM]
    -- Finite reachability inside `T`.
    classical
    let reach : V → V → Prop := Relation.ReflTransGen (fun u v => u ∈ T ∧ v ∈ T ∧ D.adj u v = true)
    have hreach_mono : ∀ a b, reach a b → bt.p b ≤ bt.p a := by
      intro a b h; induction h with
      | refl => exact le_rfl
      | tail _ hstep ih => exact le_trans (hT_mono _ hstep.1 _ hstep.2.1 hstep.2.2) ih
    -- Pick a source strongly connected component `H` of `T`: a vertex `b0 ∈ T` minimizing
    -- `|{a ∈ T | reach a b0}|`!
    let anc : V → Finset V := fun b => T.filter (fun a => reach a b)
    obtain ⟨b0, hb0_T, hb0_min⟩ := Finset.exists_min_image T (fun b => (anc b).card) hT_ne
    set H := anc b0
    have hH_sub_T : H ⊆ T := Finset.filter_subset _ _
    have hb0_H : b0 ∈ H := Finset.mem_filter.mpr ⟨hb0_T, Relation.ReflTransGen.refl⟩
    have hH_closed : ∀ a ∈ T, ∀ b ∈ H, D.adj a b = true → a ∈ H := by
      intro a ha b hb hab
      exact Finset.mem_filter.mpr ⟨ha, Relation.ReflTransGen.head ⟨ha, hH_sub_T hb, hab⟩
        (Finset.mem_filter.mp hb).2⟩
    have hH_strong : ∀ a ∈ H, ∀ b ∈ H, reach a b := by
      intro a ha b hb
      have hsub : anc b ⊆ anc b0 := fun x hx =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,
          Relation.ReflTransGen.trans (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hb).2⟩
      have heq : anc b = anc b0 := Finset.eq_of_subset_of_card_le hsub (hb0_min b (hH_sub_T hb))
      have ha_anc : a ∈ anc b := by rw [heq]; exact ha
      exact (Finset.mem_filter.mp ha_anc).2
    have hH_const : ∀ a ∈ H, bt.p a = bt.p b0 := fun a ha =>
      le_antisymm (hreach_mono b0 a (hH_strong b0 hb0_H a ha))
        (hreach_mono a b0 (hH_strong a ha b0 hb0_H))
    by_cases hH_sing : H.card = 1
    · -- Case A: singleton source SCC `H = {b0}` ⇒ clean maximum predecessor!
      have hH_eq : H = {b0} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hb0_H, fun a ha => by
          rcases Finset.card_eq_one.mp hH_sing with ⟨x, hx⟩
          rw [hx] at hb0_H ha; simp at hb0_H ha; rw [ha, hb0_H]⟩
      have hV_empty : D.inN b0 ∩ D.inN c = ∅ := by
        ext a; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
        intro hab hac
        have ha_H : a ∈ H := hH_closed a hac b0 hb0_H (D.mem_inN_iff.mp hab)
        rw [hH_eq, Finset.mem_singleton] at ha_H; subst ha_H
        have := D.mem_inN_iff.mp hab; simp [D.loopless] at this
      have hD_eq := bt.disc_eq_second htf (D.mem_inN_iff.mp hb0_T)
      rw [hV_empty] at hD_eq
      simp only [OrientedDigraph.mass, Finset.sum_empty, sub_zero] at hD_eq
      have hU_nn : 0 ≤ ∑ k ∈ D.outN b0 ∩ D.outN c, bt.p k :=
        Finset.sum_nonneg (fun k _ => (bt.hp_pos k).le)
      have hb0_M : bt.p b0 = M := by
        linarith [hD_le b0 hb0_T, hD_eq, hU_nn, hc0_max b0 (Finset.mem_univ b0), hcM]
      have hU_empty : D.outN b0 ∩ D.outN c = ∅ := by
        have hsum0 : ∑ k ∈ D.outN b0 ∩ D.outN c, bt.p k = 0 := by
          linarith [hD_le b0 hb0_T, hD_eq, hb0_M, hcM]
        ext k; simp only [Finset.notMem_empty, iff_false]
        intro hk
        have hpk0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => (bt.hp_pos x).le)).mp hsum0 k hk
        linarith [bt.hp_pos k]
      have hsub_Oc : D.outN c ⊆ D.gapN b0 := by
        intro k hk
        have hck := D.mem_outN_iff.mp hk
        have hbc := D.mem_inN_iff.mp hb0_T
        refine D.mem_gapN_iff.mpr ⟨?_, ?_, ?_⟩
        · intro heq; subst heq; have := D.oriented b0 c hbc; rw [this] at hck; cases hck
        · by_contra hbk; simp only [Bool.not_eq_false] at hbk
          have hm : k ∈ D.outN b0 ∩ D.outN c := Finset.mem_inter.mpr ⟨D.mem_outN_iff.mpr hbk, hk⟩
          rw [hU_empty] at hm; exact absurd hm (Finset.notMem_empty k)
        · by_contra hkb; simp only [Bool.not_eq_false] at hkb
          have := htf b0 c k hbc hck; rw [this] at hkb; cases hkb
      have hsub_Ib : D.inN b0 ⊆ D.gapN c := by
        intro k hk
        have hkb := D.mem_inN_iff.mp hk
        have hbc := D.mem_inN_iff.mp hb0_T
        refine D.mem_gapN_iff.mpr ⟨?_, ?_, ?_⟩
        · intro heq; subst heq; have := D.oriented b0 c hbc; rw [this] at hkb; cases hkb
        · by_contra hck; simp only [Bool.not_eq_false] at hck
          have := htf k b0 c hkb hbc; rw [this] at hck; cases hck
        · by_contra hkc; simp only [Bool.not_eq_false] at hkc
          have hm : k ∈ D.inN b0 ∩ D.inN c := Finset.mem_inter.mpr ⟨hk, D.mem_inN_iff.mpr hkc⟩
          rw [hV_empty] at hm; exact absurd hm (Finset.notMem_empty k)
      have hOc_eq : D.outN c = D.gapN b0 := by
        by_contra hne
        obtain ⟨k, hk1, hk2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_Oc, hne⟩)
        have hlt : ∑ x ∈ D.outN c, bt.p x < ∑ x ∈ D.gapN b0, bt.p x :=
          Finset.sum_lt_sum_of_subset hsub_Oc hk1 hk2 (bt.hp_pos k) (fun x _ _ => (bt.hp_pos x).le)
        have ho := bt.out_mass c; have hg := bt.gap_mass b0
        unfold OrientedDigraph.mass at ho hg; linarith [hb0_M, hcM, hlt, ho, hg]
      have hIb_eq : D.inN b0 = D.gapN c := by
        by_contra hne
        obtain ⟨k, hk1, hk2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_Ib, hne⟩)
        have hlt : ∑ x ∈ D.inN b0, bt.p x < ∑ x ∈ D.gapN c, bt.p x :=
          Finset.sum_lt_sum_of_subset hsub_Ib hk1 hk2 (bt.hp_pos k) (fun x _ _ => (bt.hp_pos x).le)
        have hi := bt.in_mass b0; have hg := bt.gap_mass c
        unfold OrientedDigraph.mass at hi hg; linarith [hb0_M, hcM, hlt, hi, hg]
      exact ⟨b0, D.mem_inN_iff.mp hb0_T, hb0_M, hOc_eq, hIb_eq⟩
    · -- Case B: `|H| ≥ 2` ⇒ `H = T` is a proper module of `D`, contradicting `IsPrime`!
      exfalso
      have hH_ge2 : 2 ≤ H.card := by
        have := Finset.card_pos.mpr ⟨b0, hb0_H⟩; omega
      have hpred_in_H : ∀ b ∈ H, ∃ a ∈ H, D.adj a b = true := by
        intro b hb
        rcases Finset.exists_mem_ne (by omega : 1 < H.card) b with ⟨x, hx, hxb⟩
        have hr := hH_strong x hx b hb
        have hlast : ∃ a ∈ H, D.adj a b = true := by
          cases hr with
          | refl => exact absurd rfl hxb
          | tail h1 h2 => exact ⟨_, hH_closed _ h2.1 b hb h2.2.2, h2.2.2⟩
        exact hlast
      -- Equality in the second inclusion of `transitive_triple_propagation` on every arc `a → b` in `H`!
      have heq_inc : ∀ a ∈ H, ∀ b ∈ H, D.adj a b = true →
          D.inN a = (D.inN b \ (D.inN b ∩ D.inN c)) ∪ (D.gapN b \ D.outN c) := by
        intro a ha b hb hab
        have hbc := D.mem_inN_iff.mp (hH_sub_T hb)
        have hac := D.mem_inN_iff.mp (hH_sub_T ha)
        have hV_ind := BalancedTight3.in_in_disjoint_of_k4free hk4 hbc
        have hsub : D.inN a ⊆ (D.inN b \ (D.inN b ∩ D.inN c)) ∪ (D.gapN b \ D.outN c) := by
          intro k hk
          have hka := D.mem_inN_iff.mp hk
          have hbk : D.adj b k = false := by
            by_contra h1; simp only [Bool.not_eq_false] at h1
            have := htf k a b hka hab; rw [this] at h1; cases h1
          have hck : D.adj c k = false := by
            by_contra h1; simp only [Bool.not_eq_false] at h1
            have := htf k a c hka hac; rw [this] at h1; cases h1
          have hne_bk : b ≠ k := fun h => by
            subst h; have := D.oriented a b hab; rw [this] at hka; cases hka
          by_cases hkb : D.adj k b = true
          · apply Finset.mem_union_left
            refine Finset.mem_sdiff.mpr ⟨D.mem_inN_iff.mpr hkb, fun hm => ?_⟩
            have ha_m : a ∈ D.inN b ∩ D.inN c :=
              Finset.mem_inter.mpr ⟨D.mem_inN_iff.mpr hab, D.mem_inN_iff.mpr hac⟩
            have := hV_ind k hm a ha_m; rw [this] at hka; cases hka
          · simp only [Bool.not_eq_true] at hkb
            apply Finset.mem_union_right
            exact Finset.mem_sdiff.mpr ⟨D.mem_gapN_iff.mpr ⟨hne_bk, hbk, hkb⟩,
              fun hm => by rw [D.mem_outN_iff.mp hm] at hck; cases hck⟩
        by_contra hne
        obtain ⟨k, hk1, hk2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have hlt := Finset.sum_lt_sum_of_subset hsub hk1 hk2 (bt.hp_pos k) (fun x _ _ => (bt.hp_pos x).le)
        have hdisj : Disjoint (D.inN b \ (D.inN b ∩ D.inN c)) (D.gapN b \ D.outN c) :=
          (D.inN_disjoint_gapN b).mono Finset.sdiff_subset Finset.sdiff_subset
        rw [Finset.sum_union hdisj] at hlt
        have hm_left : ∑ x ∈ D.inN b \ (D.inN b ∩ D.inN c), bt.p x =
            OrientedDigraph.mass bt.p (D.inN b) -
            OrientedDigraph.mass bt.p (D.inN b ∩ D.inN c) := by
          unfold OrientedDigraph.mass
          have := Finset.sum_union (Finset.sdiff_disjoint (t := D.inN b)
            (s := D.inN b ∩ D.inN c)) (f := bt.p)
          rw [Finset.sdiff_union_of_subset Finset.inter_subset_left] at this; linarith
        have hm_right : ∑ x ∈ D.gapN b \ D.outN c, bt.p x =
            OrientedDigraph.mass bt.p (D.gapN b) -
            OrientedDigraph.mass bt.p (D.outN c) +
            OrientedDigraph.mass bt.p (D.outN b ∩ D.outN c) := by
          have h1 : ∑ x ∈ D.gapN b \ D.outN c, bt.p x =
              OrientedDigraph.mass bt.p (D.gapN b) -
              OrientedDigraph.mass bt.p (D.gapN b ∩ D.outN c) := by
            unfold OrientedDigraph.mass
            have hd : Disjoint (D.gapN b \ D.outN c) (D.gapN b ∩ D.outN c) :=
              Finset.disjoint_left.mpr (fun x hx1 hx2 =>
                (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
            have hun : (D.gapN b \ D.outN c) ∪ (D.gapN b ∩ D.outN c) = D.gapN b := by
              ext x; by_cases h : x ∈ D.outN c <;> simp [h]
            have := Finset.sum_union hd (f := bt.p); rw [hun] at this; linarith
          have h2 : D.outN c = (D.outN b ∩ D.outN c) ∪ (D.gapN b ∩ D.outN c) := by
            ext x; constructor
            · intro hx; have hcx := D.mem_outN_iff.mp hx
              have hxb : D.adj x b = false := by
                by_contra h1; simp only [Bool.not_eq_false] at h1
                have := htf b c x hbc hcx; rw [this] at h1; cases h1
              have hne_bx : b ≠ x := fun h => by
                subst h; have := D.oriented b c hbc; rw [this] at hcx; cases hcx
              by_cases hbx : D.adj b x = true
              · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨D.mem_outN_iff.mpr hbx, hx⟩)
              · simp only [Bool.not_eq_true] at hbx
                exact Finset.mem_union_right _
                  (Finset.mem_inter.mpr ⟨D.mem_gapN_iff.mpr ⟨hne_bx, hbx, hxb⟩, hx⟩)
            · intro hx; rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_inter.mp h).2
          have hd2 : Disjoint (D.outN b ∩ D.outN c) (D.gapN b ∩ D.outN c) :=
            (D.outN_disjoint_gapN b).mono Finset.inter_subset_left Finset.inter_subset_left
          have h3 : OrientedDigraph.mass bt.p (D.outN c) =
              OrientedDigraph.mass bt.p (D.outN b ∩ D.outN c) +
              OrientedDigraph.mass bt.p (D.gapN b ∩ D.outN c) := by
            conv_lhs => rw [h2]
            exact Finset.sum_union hd2
          linarith
        have hdisc := bt.disc_eq_second htf hbc
        have heq_mass : bt.p a = bt.p b := by rw [hH_const a ha, hH_const b hb]
        change OrientedDigraph.mass bt.p (D.inN a) < _ at hlt
        rw [bt.in_mass a, hm_left, hm_right, bt.in_mass b, bt.gap_mass b, bt.out_mass c] at hlt
        linarith [hD_le b (hH_sub_T hb), hdisc, heq_mass, hcM]
      -- Show `H = T` (any `x ∈ T \ H` receives from all of `H`, creating a `K_4` with an internal arc + `c`!).
      have hH_eq_T : H = T := by
        apply Finset.Subset.antisymm hH_sub_T
        intro x hxT
        by_contra hx_notH
        have hall_hit : ∀ b ∈ H, D.adj b x = true := by
          intro b hb
          rcases hpred_in_H b hb with ⟨a, ha, hab⟩
          have hno_xb : D.adj x b = false := by
            by_contra h1; simp only [Bool.not_eq_false] at h1
            exact hx_notH (hH_closed x hxT b hb h1)
          have hne_bx : b ≠ x := fun h => hx_notH (h ▸ hb)
          by_contra hno_bx; simp only [Bool.not_eq_true] at hno_bx
          have hgap : x ∈ D.gapN b \ D.outN c := Finset.mem_sdiff.mpr
            ⟨D.mem_gapN_iff.mpr ⟨hne_bx, hno_bx, hno_xb⟩,
             fun hm => (Finset.disjoint_left.mp (D.outN_disjoint_inN c) hm hxT)⟩
          have hx_in_a : x ∈ D.inN a := by
            rw [heq_inc a ha b hb hab]; exact Finset.mem_union_right _ hgap
          exact hx_notH (hH_closed x hxT a ha (D.mem_inN_iff.mp hx_in_a))
        rcases hpred_in_H b0 hb0_H with ⟨a0, ha0, ha0b0⟩
        have hax := hall_hit a0 ha0
        have hbx := hall_hit b0 hb0_H
        have hac := D.mem_inN_iff.mp (hH_sub_T ha0)
        have hbc := D.mem_inN_iff.mp (hH_sub_T hb0_H)
        have hxc := D.mem_inN_iff.mp hxT
        exact hk4 a0 b0 x c
          (fun h => by subst h; simp [D.loopless] at ha0b0)
          (fun h => hx_notH (h ▸ ha0))
          (fun h => by subst h; simp [D.loopless] at hac)
          (fun h => hx_notH (h ▸ hb0_H))
          (fun h => by subst h; simp [D.loopless] at hbc)
          (fun h => by subst h; simp [D.loopless] at hxc)
          ⟨Or.inl ha0b0, Or.inl hax, Or.inl hac, Or.inl hbx, Or.inl hbc, Or.inl hxc⟩
      -- Common external predecessor set `Z = I_b \ T` for all `b ∈ T`.
      set Z := D.inN b0 \ T
      have hZ_eq : ∀ b ∈ T, D.inN b \ T = Z := by
        have hstep : ∀ a ∈ T, ∀ b ∈ T, D.adj a b = true → D.inN b \ T ⊆ D.inN a \ T := by
          intro a ha b hb hab u hu
          have haH : a ∈ H := hH_eq_T ▸ ha
          have hbH : b ∈ H := hH_eq_T ▸ hb
          have hu_in_b := (Finset.mem_sdiff.mp hu).1
          have hu_notT := (Finset.mem_sdiff.mp hu).2
          refine Finset.mem_sdiff.mpr ⟨?_, hu_notT⟩
          rw [heq_inc a haH b hbH hab]
          apply Finset.mem_union_left
          refine Finset.mem_sdiff.mpr ⟨hu_in_b, fun hm => hu_notT (Finset.mem_inter.mp hm).2⟩
        have hreach_sub : ∀ a b, reach a b → D.inN b \ T ⊆ D.inN a \ T := by
          intro a b hr; induction hr with
          | refl => exact Finset.Subset.refl _
          | tail _ hs ih => exact (hstep _ hs.1 _ hs.2.1 hs.2.2).trans ih
        intro b hb
        exact Finset.Subset.antisymm
          (hreach_sub b0 b (hH_strong b0 hb0_H b (hH_eq_T ▸ hb)))
          (hreach_sub b b0 (hH_strong b (hH_eq_T ▸ hb) b0 hb0_H))
      have hZ_sub_Fc : Z ⊆ D.gapN c := by
        intro z hz
        have hzb := D.mem_inN_iff.mp (Finset.mem_sdiff.mp hz).1
        have hz_notT := (Finset.mem_sdiff.mp hz).2
        have hbc := D.mem_inN_iff.mp hb0_T
        refine D.mem_gapN_iff.mpr ⟨?_, ?_, ?_⟩
        · intro heq; subst heq; have := D.oriented b0 c hbc; rw [this] at hzb; cases hzb
        · by_contra h1; simp only [Bool.not_eq_false] at h1
          have := htf z b0 c hzb hbc; rw [this] at h1; cases h1
        · by_contra h1; simp only [Bool.not_eq_false] at h1
          exact hz_notT (D.mem_inN_iff.mpr h1)
      -- Every `b ∈ T` sends to ALL of `E = F_c \ Z`!
      set E := D.gapN c \ Z
      have hT_hit_E : ∀ b ∈ T, ∀ x ∈ E, D.adj b x = true := by
        intro b hb x hx
        have hbH : b ∈ H := hH_eq_T ▸ hb
        rcases hpred_in_H b hbH with ⟨a, haH, hab⟩
        have hx_Fc := (Finset.mem_sdiff.mp hx).1
        have hx_notZ := (Finset.mem_sdiff.mp hx).2
        have hx_not_in_b : D.adj x b = false := by
          by_contra h1; simp only [Bool.not_eq_false] at h1
          have hx_notT : x ∉ T := fun hm =>
            Finset.disjoint_left.mp (D.inN_disjoint_gapN c) hm hx_Fc
          exact hx_notZ (hZ_eq b hb ▸ Finset.mem_sdiff.mpr ⟨D.mem_inN_iff.mpr h1, hx_notT⟩)
        have hne_bx : b ≠ x := fun h =>
          Finset.disjoint_left.mp (D.inN_disjoint_gapN c) hb (h ▸ hx_Fc)
        by_contra hno; simp only [Bool.not_eq_true] at hno
        have hgap : x ∈ D.gapN b \ D.outN c := Finset.mem_sdiff.mpr
          ⟨D.mem_gapN_iff.mpr ⟨hne_bx, hno, hx_not_in_b⟩,
           fun hm => Finset.disjoint_left.mp (D.outN_disjoint_gapN c) hm hx_Fc⟩
        have hx_in_a : x ∈ D.inN a := by
          rw [heq_inc a haH b hbH hab]; exact Finset.mem_union_right _ hgap
        have hx_notT : x ∉ T := fun hm =>
          Finset.disjoint_left.mp (D.inN_disjoint_gapN c) hm hx_Fc
        exact hx_notZ (hZ_eq a (hH_sub_T haH) ▸ Finset.mem_sdiff.mpr ⟨hx_in_a, hx_notT⟩)
      -- Show `p(U_{bc}) = p(E)` for every `b ∈ T`, and prove `e_0 = p(E) = 0`!
      set e0 := OrientedDigraph.mass bt.p E
      set t := OrientedDigraph.mass bt.p T
      have hU_eq_e0 : ∀ b ∈ T, OrientedDigraph.mass bt.p (D.outN b ∩ D.outN c) = e0 := by
        intro b hb
        have hbH : b ∈ H := hH_eq_T ▸ hb
        rcases hpred_in_H b hbH with ⟨a, haH, hab⟩
        have hEbc : D.gapN c \ D.inN b = E := by
          ext x; simp only [E, Finset.mem_sdiff]
          constructor
          · intro ⟨h1, h2⟩; exact ⟨h1, fun hz => h2 (Finset.mem_sdiff.mp (hZ_eq b hb ▸ hz)).1⟩
          · intro ⟨h1, h2⟩; refine ⟨h1, fun hin => h2 (hZ_eq b hb ▸ Finset.mem_sdiff.mpr ⟨hin,
              fun ht => Finset.disjoint_left.mp (D.inN_disjoint_gapN c) ht h1⟩)⟩
        have hdisc_eq : balDisc D bt.p b c = M - bt.p b := by
          have h1 := hD_le b hb
          have h2 := (transitive_triple_propagation htf hk4 bt hab
            (D.mem_inN_iff.mp hb) (D.mem_inN_iff.mp (hH_sub_T haH))).2
          have heq_m : bt.p a = bt.p b := by rw [hH_const a haH, hH_const b hbH]
          linarith [hcM]
        unfold balDisc at hdisc_eq; rw [hEbc] at hdisc_eq; linarith [hcM]
      -- Note `D.outN c` has mass `t`, and `D.gapN c` has mass `t`.
      have ht_eq_Fc : OrientedDigraph.mass bt.p (D.gapN c) = t := by
        rw [bt.gap_mass c]; exact (bt.in_mass c).symm
      have ht_eq_Oc : OrientedDigraph.mass bt.p (D.outN c) = t := by
        rw [bt.out_mass c]; exact (bt.in_mass c).symm
      -- For every `z ∈ Z`: `p(O_z ∩ Z) ≤ p(O_z) - t` and `p(I_z ∩ Z) ≥ p(I_z) - (t - e0)`.
      have hz_out : ∀ z ∈ Z, OrientedDigraph.mass bt.p (D.outN z ∩ Z) ≤
          OrientedDigraph.mass bt.p (D.outN z) - t := by
        intro z hz
        have hT_sub : T ⊆ D.outN z := fun b hb =>
          D.mem_outN_iff.mpr (D.mem_inN_iff.mp (Finset.mem_sdiff.mp (by rw [hZ_eq b hb]; exact hz)).1)
        have hdisj : Disjoint (D.outN z ∩ Z) T :=
          Finset.disjoint_left.mpr (fun b hb1 hb2 =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb1).2).2 hb2)
        have hle : OrientedDigraph.mass bt.p (D.outN z ∩ Z) + t ≤
            OrientedDigraph.mass bt.p (D.outN z) := by
          have ht_eq : t = ∑ x ∈ T, bt.p x := rfl
          rw [ht_eq]; unfold OrientedDigraph.mass
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.union_subset Finset.inter_subset_left hT_sub) (fun x _ _ => (bt.hp_pos x).le)
        linarith
      have hz_in : ∀ z ∈ Z, OrientedDigraph.mass bt.p (D.inN z) - (t - e0) ≤
          OrientedDigraph.mass bt.p (D.inN z ∩ Z) := by
        intro z hz
        have hsub : D.inN z \ Z ⊆ D.outN c \ (D.outN b0 ∩ D.outN c) := by
          intro u hu
          have huz := D.mem_inN_iff.mp (Finset.mem_sdiff.mp hu).1
          have hu_notZ := (Finset.mem_sdiff.mp hu).2
          have hzb0 := D.mem_inN_iff.mp (Finset.mem_sdiff.mp hz).1
          have hu_notT : u ∉ T := fun hm => by
            have hzu := D.mem_inN_iff.mp (Finset.mem_sdiff.mp (hZ_eq u hm ▸ hz)).1
            have := D.oriented z u hzu; rw [this] at huz; cases huz
          have hu_notE : u ∉ E := fun hm => by
            have hbu := hT_hit_E b0 hb0_T u hm
            have := htf u z b0 huz hzb0; rw [this] at hbu; cases hbu
          have hu_ne_c : u ≠ c := fun h => by
            subst h; have hzc := hZ_sub_Fc hz; rw [D.mem_gapN_iff] at hzc; rw [huz] at hzc; cases hzc.2.1
          have hu_ne_z : u ≠ z := fun h => by subst h; simp [D.loopless] at huz
          have hu_in_Oc : u ∈ D.outN c := by
            by_contra hno
            have hno_cu : D.adj c u = false := by
              by_contra h1; simp only [Bool.not_eq_false] at h1; exact hno (D.mem_outN_iff.mpr h1)
            have hno_uc : D.adj u c = false := by
              by_contra h1; simp only [Bool.not_eq_false] at h1; exact hu_notT (D.mem_inN_iff.mpr h1)
            have hgap_u : u ∈ D.gapN c := D.mem_gapN_iff.mpr ⟨Ne.symm hu_ne_c, hno_cu, hno_uc⟩
            exact hu_notE (Finset.mem_sdiff.mpr ⟨hgap_u, hu_notZ⟩)
          refine Finset.mem_sdiff.mpr ⟨hu_in_Oc, fun hm => ?_⟩
          have hb0u := D.mem_outN_iff.mp (Finset.mem_inter.mp hm).1
          have := htf u z b0 huz hzb0; rw [this] at hb0u; cases hb0u
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => (bt.hp_pos x).le)
        have hL : ∑ x ∈ D.inN z \ Z, bt.p x =
            OrientedDigraph.mass bt.p (D.inN z) - OrientedDigraph.mass bt.p (D.inN z ∩ Z) := by
          unfold OrientedDigraph.mass
          have hd : Disjoint (D.inN z \ Z) (D.inN z ∩ Z) :=
            Finset.disjoint_left.mpr (fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hx2).2)
          have hun : (D.inN z \ Z) ∪ (D.inN z ∩ Z) = D.inN z := by
            ext x; by_cases h : x ∈ Z <;> simp [h]
          have := Finset.sum_union hd (f := bt.p); rw [hun] at this; linarith
        have hR : ∑ x ∈ D.outN c \ (D.outN b0 ∩ D.outN c), bt.p x = t - e0 := by
          have := Finset.sum_union (Finset.sdiff_disjoint (t := D.outN c)
            (s := D.outN b0 ∩ D.outN c)) (f := bt.p)
          rw [Finset.sdiff_union_of_subset Finset.inter_subset_right] at this
          have hUc := hU_eq_e0 b0 hb0_T; unfold OrientedDigraph.mass at ht_eq_Oc hUc
          linarith [this, ht_eq_Oc, hUc]
        linarith
      -- Sum `p_z * (p(I_z ∩ Z) - p(O_z ∩ Z)) = 0` over `z ∈ Z` ⇒ `e0 * p(Z) ≤ 0` ⇒ `e0 = 0`!
      have hbal_Z : ∑ z ∈ Z, bt.p z * OrientedDigraph.mass bt.p (D.inN z ∩ Z) =
          ∑ z ∈ Z, bt.p z * OrientedDigraph.mass bt.p (D.outN z ∩ Z) := by
        have h1 : ∑ z ∈ Z, bt.p z * OrientedDigraph.mass bt.p (D.inN z ∩ Z) =
            ∑ z ∈ Z, ∑ u ∈ Z, if D.adj u z = true then bt.p z * bt.p u else 0 := by
          apply Finset.sum_congr rfl; intro z _
          have hf : D.inN z ∩ Z = Z.filter (fun u => D.adj u z = true) := by
            ext u; simp [OrientedDigraph.inN, and_comm]
          rw [OrientedDigraph.mass, hf, Finset.mul_sum, Finset.sum_filter]
        have h2 : ∑ z ∈ Z, bt.p z * OrientedDigraph.mass bt.p (D.outN z ∩ Z) =
            ∑ z ∈ Z, ∑ u ∈ Z, if D.adj z u = true then bt.p z * bt.p u else 0 := by
          apply Finset.sum_congr rfl; intro z _
          have hf : D.outN z ∩ Z = Z.filter (fun u => D.adj z u = true) := by
            ext u; simp [OrientedDigraph.outN, and_comm]
          rw [OrientedDigraph.mass, hf, Finset.mul_sum, Finset.sum_filter]
        rw [h1, h2, Finset.sum_comm]; congr 1; ext z; congr 1; ext u; split_ifs <;> ring
      have hZ_sum_le : e0 * OrientedDigraph.mass bt.p Z ≤ 0 := by
        have hs1 := Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_left (hz_in z hz) (bt.hp_pos z).le)
        have hs2 := Finset.sum_le_sum (fun z hz =>
          mul_le_mul_of_nonneg_left (hz_out z hz) (bt.hp_pos z).le)
        have hdiff_eq : ∑ z ∈ Z, bt.p z * (OrientedDigraph.mass bt.p (D.inN z) - (t - e0)) =
            ∑ z ∈ Z, bt.p z * (OrientedDigraph.mass bt.p (D.outN z) - t) +
            e0 * OrientedDigraph.mass bt.p Z := by
          have : ∀ z ∈ Z, bt.p z * (OrientedDigraph.mass bt.p (D.inN z) - (t - e0)) =
              bt.p z * (OrientedDigraph.mass bt.p (D.outN z) - t) + bt.p z * e0 := by
            intro z _; rw [bt.in_mass z, bt.out_mass z]; ring
          rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.sum_mul]
          unfold OrientedDigraph.mass; ring
        linarith
      -- `Z` is nonempty (else `E = F_c`, so `p(U_{b0,c}) = t > 0`, giving a `K_4` on `a0, b0, c, r`!).
      have hZ_ne : Z.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hE_eq : E = D.gapN c := by simp [E, hemp]
        have he0_eq : e0 = t := by dsimp only [e0]; rw [hE_eq, ht_eq_Fc]
        have hU_mass : OrientedDigraph.mass bt.p (D.outN b0 ∩ D.outN c) = t := by
          rw [hU_eq_e0 b0 hb0_T, he0_eq]
        have hU_ne : (D.outN b0 ∩ D.outN c).Nonempty := by
          by_contra hu0; rw [Finset.not_nonempty_iff_eq_empty] at hu0
          rw [hu0] at hU_mass; simp [OrientedDigraph.mass] at hU_mass
          have : 0 < t := by
            have ht_def : t = (1 - bt.p c) / 3 := by dsimp only [t]; exact bt.in_mass c
            rw [ht_def]; linarith [hp_lt1 c]
          linarith
        rcases hU_ne with ⟨r, hr⟩
        have hb0r := D.mem_outN_iff.mp (Finset.mem_inter.mp hr).1
        have hcr := D.mem_outN_iff.mp (Finset.mem_inter.mp hr).2
        rcases hpred_in_H b0 hb0_H with ⟨a0, ha0H, ha0b0⟩
        have ha0r : D.adj a0 r = true := by
          have ha0_m : OrientedDigraph.mass bt.p (D.outN a0 ∩ D.outN c) = t := by
            rw [hU_eq_e0 a0 (hH_sub_T ha0H), he0_eq]
          have hsub_a : D.outN a0 ∩ D.outN c ⊆ D.outN c := Finset.inter_subset_right
          have heq_a : D.outN a0 ∩ D.outN c = D.outN c := by
            by_contra hne
            obtain ⟨k, hk1, hk2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_a, hne⟩)
            have hlt_a := Finset.sum_lt_sum_of_subset hsub_a hk1 hk2 (bt.hp_pos k) (fun x _ _ => (bt.hp_pos x).le)
            unfold OrientedDigraph.mass at ha0_m ht_eq_Oc; linarith [ha0_m, ht_eq_Oc, hlt_a]
          exact D.mem_outN_iff.mp (Finset.mem_inter.mp (heq_a.symm ▸ (Finset.mem_inter.mp hr).2)).1
        exact hk4 a0 b0 c r
          (fun h => by rw [h] at ha0b0; simp [D.loopless] at ha0b0)
          (fun h => by rw [h] at ha0r; have hcb := D.mem_inN_iff.mp (hH_sub_T ha0H); rw [h] at hcb; simp [D.loopless] at hcb)
          (fun h => by rw [h] at ha0r; simp [D.loopless] at ha0r)
          (fun h => by rw [h] at hb0r; have hbc := D.mem_inN_iff.mp hb0_T; rw [h] at hbc; simp [D.loopless] at hbc)
          (fun h => by rw [h] at hb0r; simp [D.loopless] at hb0r)
          (fun h => by rw [h] at hcr; simp [D.loopless] at hcr)
          ⟨Or.inl ha0b0, Or.inl (D.mem_inN_iff.mp (hH_sub_T ha0H)), Or.inl ha0r,
           Or.inl (D.mem_inN_iff.mp hb0_T), Or.inl hb0r, Or.inl hcr⟩
      have hZ_pos : 0 < OrientedDigraph.mass bt.p Z :=
        Finset.sum_pos (fun z _ => bt.hp_pos z) hZ_ne
      have he0_0 : e0 = 0 := le_antisymm (by nlinarith)
        (Finset.sum_nonneg (fun x _ => (bt.hp_pos x).le))
      have hE_empty : E = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (bt.hp_pos y).le)).mp he0_0 x hx
        linarith [bt.hp_pos x]
      have hZ_eq_Fc : Z = D.gapN c := Finset.Subset.antisymm hZ_sub_Fc (by
        intro x hx; by_contra hnot
        have : x ∈ E := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
        rw [hE_empty] at this; exact absurd this (Finset.notMem_empty x))
      have hU_empty : ∀ b ∈ T, D.outN b ∩ D.outN c = ∅ := by
        intro b hb
        have h0 : OrientedDigraph.mass bt.p (D.outN b ∩ D.outN c) = 0 := by rw [hU_eq_e0 b hb, he0_0]
        ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (bt.hp_pos y).le)).mp h0 x hx
        linarith [bt.hp_pos x]
      -- `T` is a proper module of cardinality `≥ 2` (`c ∉ T`), contradicting `hprime`!
      have hT_mod : D.IsModule T := by
        intro u hu
        by_cases huc : u = c
        · rw [huc]
          exact ⟨Or.inr (fun b hb => D.oriented b c (D.mem_inN_iff.mp hb)),
                 Or.inl (fun b hb => D.mem_inN_iff.mp hb)⟩
        · by_cases huZ : u ∈ Z
          · exact ⟨Or.inl (fun b hb => D.mem_inN_iff.mp (Finset.mem_sdiff.mp (by rw [hZ_eq b hb]; exact huZ)).1),
                   Or.inr (fun b hb => D.oriented u b
                     (D.mem_inN_iff.mp (Finset.mem_sdiff.mp (by rw [hZ_eq b hb]; exact huZ)).1))⟩
          · have hu_Oc : u ∈ D.outN c := by
              by_contra hno
              have h1 : D.adj c u = false := by
                by_contra ht; simp only [Bool.not_eq_false] at ht; exact hno (D.mem_outN_iff.mpr ht)
              have h2 : D.adj u c = false := by
                by_contra ht; simp only [Bool.not_eq_false] at ht; exact hu (D.mem_inN_iff.mpr ht)
              exact huZ (hZ_eq_Fc ▸ D.mem_gapN_iff.mpr ⟨Ne.symm huc, h1, h2⟩)
            refine ⟨Or.inr (fun b hb => by
              by_contra ht; simp only [Bool.not_eq_false] at ht
              have hcu_f := htf u b c ht (D.mem_inN_iff.mp hb)
              have hcu_t := D.mem_outN_iff.mp hu_Oc
              rw [hcu_f] at hcu_t; cases hcu_t),
                    Or.inr (fun b hb => by
              by_contra ht; simp only [Bool.not_eq_false] at ht
              have : u ∈ D.outN b ∩ D.outN c := Finset.mem_inter.mpr ⟨D.mem_outN_iff.mpr ht, hu_Oc⟩
              rw [hU_empty b hb] at this; exact absurd this (Finset.notMem_empty u))⟩
      have hT_univ : T = Finset.univ := hprime T hT_mod (by rw [← hH_eq_T]; exact hH_ge2)
      exact hc_not_T (hT_univ ▸ Finset.mem_univ c)
  -- Follow clean maximum predecessors backwards to obtain a clean directed cycle of length `l ≥ 4`!
  have hex_pred : ∀ c : V, ∃ b : V, bt.p c = M →
      D.adj b c = true ∧ bt.p b = M ∧ D.outN c = D.gapN b ∧ D.inN b = D.gapN c := by
    intro c
    by_cases hc : bt.p c = M
    · rcases hclean_pred c hc with ⟨b, hb⟩; exact ⟨b, fun _ => hb⟩
    · exact ⟨c, fun h => absurd h hc⟩
  choose pred hpred using hex_pred
  let seq : ℕ → V := fun k => pred^[k] c0
  have hseq_M : ∀ k, bt.p (seq k) = M := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      show bt.p (pred^[k + 1] c0) = M
      rw [Function.iterate_succ_apply']
      exact (hpred (seq k) ih).2.1
  have hseq_arc : ∀ k, D.adj (seq (k + 1)) (seq k) = true ∧
      D.outN (seq k) = D.gapN (seq (k + 1)) ∧ D.inN (seq (k + 1)) = D.gapN (seq k) := by
    intro k
    have h := hpred (seq k) (hseq_M k)
    have hstep : seq (k + 1) = pred (seq k) := by
      dsimp only [seq]; rw [Function.iterate_succ_apply']
    rw [hstep]; exact ⟨h.1, h.2.2.1, h.2.2.2⟩
  -- By pigeonhole, `seq` repeats: find minimal `t` and `s < t` with `seq t = seq s`!
  have hrep : ∃ t : ℕ, ∃ s < t, seq s = seq t := by
    have hni : ¬ Function.Injective seq := fun hinj =>
      Infinite.not_finite (α := ℕ) (Finite.of_injective seq hinj)
    rw [Function.not_injective_iff] at hni
    rcases hni with ⟨a, b, hab, hne⟩
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨b, a, h, hab⟩
    · exact ⟨a, b, h, hab.symm⟩
  let t0 := Nat.find hrep
  have ht0 := Nat.find_spec hrep
  rcases ht0 with ⟨s0, hs0_lt, hs0_eq⟩
  set l := t0 - s0
  have hseq_inj_on : ∀ i j : ℕ, i < l → j < l → seq (s0 + i) = seq (s0 + j) → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.find_min hrep (by omega : s0 + j < t0)
      exact this ⟨s0 + i, by omega, heq⟩
    · have := Nat.find_min hrep (by omega : s0 + i < t0)
      exact this ⟨s0 + j, by omega, heq.symm⟩
  -- Check `l ≥ 4` (no loops, 2-cycles, or 3-cycles!).
  have hl_ge4 : 4 ≤ l := by
    by_contra hlt; push Not at hlt
    have hl_pos : 1 ≤ l := by omega
    interval_cases hl_val : l
    · have h0 := (hseq_arc s0).1
      have : seq (s0 + 1) = seq s0 := by rw [show s0 + 1 = t0 by omega]; exact hs0_eq.symm
      rw [this, D.loopless] at h0; cases h0
    · have h0 := (hseq_arc s0).1
      have h1 := (hseq_arc (s0 + 1)).1
      have : seq (s0 + 2) = seq s0 := by rw [show s0 + 2 = t0 by omega]; exact hs0_eq.symm
      rw [this] at h1
      have := D.oriented _ _ h0; rw [this] at h1; cases h1
    · have h0 := (hseq_arc s0).1
      have h1 := (hseq_arc (s0 + 1)).1
      have h2 := (hseq_arc (s0 + 2)).1
      have : seq (s0 + 3) = seq s0 := by rw [show s0 + 3 = t0 by omega]; exact hs0_eq.symm
      rw [this] at h2
      have := htf _ _ _ h2 h1; rw [this] at h0; cases h0
  -- Reverse the cycle order so `cyc i → cyc (i + 1)`!
  let cyc : Fin l → V := fun i => seq (s0 + (l - 1 - i.val))
  have hcyc_inj : Function.Injective cyc := by
    intro i j hij
    have := hseq_inj_on (l - 1 - i.val) (l - 1 - j.val) (by omega) (by omega) hij
    apply Fin.ext; omega
  have hcyc_step : ∀ i : Fin l, D.adj (cyc i) (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩) = true ∧
      D.outN (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩) = D.gapN (cyc i) ∧
      D.inN (cyc i) = D.gapN (cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    by_cases hlast : i.val + 1 = l
    · have hmod : (i.val + 1) % l = 0 := by rw [hlast, Nat.mod_self]
      have h1 : cyc i = seq (s0 + 0) := by dsimp only [cyc]; congr 1; omega
      have h2 : cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ = seq (s0 + (l - 1)) := by
        dsimp only [cyc]; congr 1; simp [hmod]
      rw [h1, h2]
      have heq : seq (s0 + 0) = seq (s0 + (l - 1) + 1) := by
        rw [show s0 + 0 = s0 by omega, show s0 + (l - 1) + 1 = t0 by omega]; exact hs0_eq
      rw [heq]; exact hseq_arc (s0 + (l - 1))
    · have hmod : (i.val + 1) % l = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have h1 : cyc i = seq (s0 + (l - 1 - (i.val + 1)) + 1) := by
        dsimp only [cyc]; congr 1; omega
      have h2 : cyc ⟨(i.val + 1) % l, Nat.mod_lt _ (by omega)⟩ = seq (s0 + (l - 1 - (i.val + 1))) := by
        dsimp only [cyc]; congr 1; simp [hmod]
      rw [h1, h2]; exact hseq_arc (s0 + (l - 1 - (i.val + 1)))
  rcases clean_cycle_is_cyclic_interval3_exact htf hk4 l hl_ge4 cyc hcyc_inj
      (fun i => (hcyc_step i).1) (fun i => ⟨(hcyc_step i).2.1, (hcyc_step i).2.2⟩)
    with ⟨d, hd_cases, _, e, he⟩
  exact ⟨d, by omega, e, he⟩

/-- **Turn 38 §1.3 Branch 1 Consequence**:
None of the prime balanced tight `K_4`-free graphs (`K_1`, `C_4 = C_4^{1}`, `C_7^{1,2}`)
admits disjoint sets `O, I_*` each of `p`-mass strictly greater than `1/3` with no arc from `O`
to `I_*`! (For `C_{3d+1}^{1..d}` with unique uniform law `p = 1/(3d+1)`, `|O| ≥ d+1` and
`|I_*| ≥ d+1`, and adding the first `d` forward shifts to `O` grows `O` by at least `d`,
requiring `2d + 1 + (d + 1) = 3d + 2 > 3d + 1` vertices!) -/
theorem branch1_k4_free_zero_diag_excluded (d : ℕ) (hd : d ≤ 2)
    (p : ZMod (3 * d + 1) → ℝ)
    (hp_pos : ∀ i, 0 < p i) (hp_sum : ∑ i, p i = 1)
    (hBp : ∀ i, (cyclicInterval3 d).Bmul 3 p i = 1)
    (O Istar : Finset (ZMod (3 * d + 1)))
    (hdisj : Disjoint O Istar)
    (hno_arc : ∀ o ∈ O, ∀ x ∈ Istar, (cyclicInterval3 d).adj o x = false)
    (hO : 1 / 3 < OrientedDigraph.mass p O)
    (hI : 1 / 3 < OrientedDigraph.mass p Istar) : False := by
  -- First, `p` must be the uniform law `1 / (3 * d + 1)` (proved cleanly by checking `d = 0, 1, 2`!).
  have : NeZero (3 * d + 1) := ⟨by omega⟩
  have hcard : (3 * d + 1) = 1 ∨ (3 * d + 1) = 4 ∨ (3 * d + 1) = 7 := by omega
  rcases hcard with h1 | h4 | h7
  · -- `d = 0`: `|V| = 1`, impossible to have two disjoint nonempty sets!
    have hd0 : d = 0 := by omega
    subst hd0
    have hO_ne : O.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, OrientedDigraph.mass] at hO; linarith
    have hI_ne : Istar.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [h, OrientedDigraph.mass] at hI; linarith
    have hc : O.card + Istar.card ≤ Fintype.card (ZMod 1) := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
    have hc1 := hO_ne.card_pos; have hc2 := hI_ne.card_pos
    simp at hc; omega
  · -- `d = 1`: `C_4^1` has unique solution `p = 1/4`.
    have hd1 : d = 1 := by omega
    subst hd1
    have heq : ∀ i : ZMod 4, p i + 3 * p (i + 1) = 1 := by
      intro i
      have h := hBp i; unfold OrientedDigraph.Bmul at h; rw [(cyclicInterval3 1).sum_A_mul] at h
      have ho : (cyclicInterval3 1).outN i = {i + 1} := by
        ext j; simp only [OrientedDigraph.outN, cyclicInterval3, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · intro ⟨h1, h2⟩
          have hv : (j - i).val = 1 := by omega
          have heq : j - i = (1 : ZMod 4) := by
            rw [← ZMod.natCast_zmod_val (j - i), hv]; simp
          linear_combination heq
        · rintro rfl; rw [add_sub_cancel_left]; decide
      rw [ho] at h; simpa [OrientedDigraph.mass] using h
    have hsum_A : ∀ i : ZMod 4, p i + 3 * p (i + 1) = 1 := heq
    have h0 := hsum_A 0; have h1' := hsum_A 1; have h2 := hsum_A 2; have h3 := hsum_A 3
    have ha : (0 : ZMod 4) + 1 = 1 := rfl
    have hb : (1 : ZMod 4) + 1 = 2 := rfl
    have hc : (2 : ZMod 4) + 1 = 3 := rfl
    have hd' : (3 : ZMod 4) + 1 = 0 := rfl
    rw [ha] at h0; rw [hb] at h1'; rw [hc] at h2; rw [hd'] at h3
    have hp_unif : ∀ i : ZMod 4, p i = 1 / 4 := by
      intro i; fin_cases i
      · change p 0 = 1 / 4; linarith
      · change p 1 = 1 / 4; linarith
      · change p 2 = 1 / 4; linarith
      · change p 3 = 1 / 4; linarith
    have hO_card : 2 ≤ O.card := by
      have : OrientedDigraph.mass p O = (O.card : ℝ) / 4 := by
        unfold OrientedDigraph.mass
        rw [Finset.sum_congr rfl (fun i _ => hp_unif i), Finset.sum_const, nsmul_eq_mul]; ring
      rw [this] at hO; exact_mod_cast (by linarith : (1 : ℝ) < O.card)
    have hI_card : 2 ≤ Istar.card := by
      have : OrientedDigraph.mass p Istar = (Istar.card : ℝ) / 4 := by
        unfold OrientedDigraph.mass
        rw [Finset.sum_congr rfl (fun i _ => hp_unif i), Finset.sum_const, nsmul_eq_mul]; ring
      rw [this] at hI; exact_mod_cast (by linarith : (1 : ℝ) < Istar.card)
    have hc : O.card + Istar.card ≤ 4 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc (O ∪ Istar).card ≤ Fintype.card (ZMod 4) := Finset.card_le_univ _
        _ = 4 := ZMod.card 4
    have hO_eq : O.card = 2 := by omega
    have hI_eq : Istar.card = 2 := by omega
    have hun : O ∪ Istar = Finset.univ :=
      Finset.eq_univ_of_card (O ∪ Istar) (by rw [Finset.card_union_of_disjoint hdisj]; simp [ZMod.card]; omega)
    -- Some `o ∈ O` must satisfy `o + 1 ∈ Istar`, contradicting `hno_arc`!
    have hex : ∃ o ∈ O, o + 1 ∈ Istar := by
      by_contra hno; push Not at hno
      have hcl : ∀ o ∈ O, o + 1 ∈ O := by
        intro o ho
        have hmem : o + 1 ∈ O ∪ Istar := hun ▸ Finset.mem_univ _
        exact (Finset.mem_union.mp hmem).resolve_right (hno o ho)
      rcases Finset.card_pos.mp (by omega : 0 < O.card) with ⟨o0, ho0⟩
      have h0 : o0 ∈ O := ho0
      have h1' : o0 + 1 ∈ O := hcl o0 h0
      have h2' : o0 + 2 ∈ O := by
        have := hcl (o0 + 1) h1'; rwa [add_assoc, show (1 : ZMod 4) + 1 = 2 from rfl] at this
      have h3' : o0 + 3 ∈ O := by
        have := hcl (o0 + 2) h2'; rwa [add_assoc, show (2 : ZMod 4) + 1 = 3 from rfl] at this
      have hall : O = Finset.univ := by
        ext x; simp only [Finset.mem_univ, iff_true]
        have : ∀ y : ZMod 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by decide
        rcases this (x - o0) with hy | hy | hy | hy
        · rwa [show x = o0 by linear_combination hy]
        · rwa [show x = o0 + 1 by linear_combination hy]
        · rwa [show x = o0 + 2 by linear_combination hy]
        · rwa [show x = o0 + 3 by linear_combination hy]
      rw [hall] at hO_eq; simp [ZMod.card] at hO_eq
    rcases hex with ⟨o, ho, hx⟩
    have := hno_arc o ho (o + 1) hx
    have htrue : (cyclicInterval3 1).adj o (o + 1) = true := by
      simp only [cyclicInterval3, decide_eq_true_eq, add_sub_cancel_left]; decide
    rw [htrue] at this; cases this
  · -- `d = 2`: `C_7^{1,2}` has unique solution `p = 1/7`, `|O| ≥ 3`, `|I_*| ≥ 3`.
    have hd2 : d = 2 := by omega
    subst hd2
    have heq : ∀ i : ZMod 7, p i + 3 * (p (i + 1) + p (i + 2)) = 1 := by
      intro i
      have h := hBp i; unfold OrientedDigraph.Bmul at h; rw [(cyclicInterval3 2).sum_A_mul] at h
      have ho : (cyclicInterval3 2).outN i = {i + 1, i + 2} := by
        ext j; simp only [OrientedDigraph.outN, cyclicInterval3, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨h1, h2⟩
          have hv : (j - i).val = 1 ∨ (j - i).val = 2 := by omega
          rcases hv with hv | hv
          · left; have heq : j - i = (1 : ZMod 7) := by rw [← ZMod.natCast_zmod_val (j - i), hv]; simp
            linear_combination heq
          · right; have heq : j - i = (2 : ZMod 7) := by rw [← ZMod.natCast_zmod_val (j - i), hv]; simp
            linear_combination heq
        · rintro (rfl | rfl) <;> rw [add_sub_cancel_left] <;> decide
      have hne : i + 1 ≠ i + 2 := by
        intro h; have : (1 : ZMod 7) = 2 := by linear_combination h
        revert this; decide
      rw [ho] at h; simpa [OrientedDigraph.mass, Finset.sum_pair hne] using h
    have hp_unif : ∀ i : ZMod 7, p i = 1 / 7 := by
      have h0 := heq 0; have h1' := heq 1; have h2 := heq 2; have h3 := heq 3
      have h4 := heq 4; have h5 := heq 5; have h6 := heq 6
      change p 0 + 3 * (p 1 + p 2) = 1 at h0
      change p 1 + 3 * (p 2 + p 3) = 1 at h1'
      change p 2 + 3 * (p 3 + p 4) = 1 at h2
      change p 3 + 3 * (p 4 + p 5) = 1 at h3
      change p 4 + 3 * (p 5 + p 6) = 1 at h4
      change p 5 + 3 * (p 6 + p 0) = 1 at h5
      change p 6 + 3 * (p 0 + p 1) = 1 at h6
      intro i; fin_cases i
      · change p 0 = 1 / 7; linarith
      · change p 1 = 1 / 7; linarith
      · change p 2 = 1 / 7; linarith
      · change p 3 = 1 / 7; linarith
      · change p 4 = 1 / 7; linarith
      · change p 5 = 1 / 7; linarith
      · change p 6 = 1 / 7; linarith
    have hO_card : 3 ≤ O.card := by
      have : OrientedDigraph.mass p O = (O.card : ℝ) / 7 := by
        unfold OrientedDigraph.mass
        rw [Finset.sum_congr rfl (fun i _ => hp_unif i), Finset.sum_const, nsmul_eq_mul]; ring
      rw [this] at hO
      have hlt : (2 : ℝ) < (O.card : ℝ) := by linarith
      have : 2 < O.card := by exact_mod_cast hlt
      omega
    have hI_card : 3 ≤ Istar.card := by
      have : OrientedDigraph.mass p Istar = (Istar.card : ℝ) / 7 := by
        unfold OrientedDigraph.mass
        rw [Finset.sum_congr rfl (fun i _ => hp_unif i), Finset.sum_const, nsmul_eq_mul]; ring
      rw [this] at hI
      have hlt : (2 : ℝ) < (Istar.card : ℝ) := by linarith
      have : 2 < Istar.card := by exact_mod_cast hlt
      omega
    -- Every `o ∈ O` forbids `o + 1` and `o + 2` from `I_*`, so `O ∪ (O+1) ∪ (O+2)` misses `I_*`!
    let O1 := O.image (fun x => x + 1)
    let O2 := O.image (fun x => x + 2)
    have hdisj_big : Disjoint (O ∪ O1 ∪ O2) Istar := by
      rw [Finset.disjoint_left]; intro x hx hxI
      rcases Finset.mem_union.mp hx with h | h
      · rcases Finset.mem_union.mp h with hO' | h1'
        · exact Finset.disjoint_left.mp hdisj hO' hxI
        · rcases Finset.mem_image.mp h1' with ⟨o, ho, ho_eq⟩
          rw [← ho_eq] at hxI
          have hno := hno_arc o ho (o + 1) hxI
          have htrue : (cyclicInterval3 2).adj o (o + 1) = true := by
            simp only [cyclicInterval3, decide_eq_true_eq, add_sub_cancel_left]; decide
          rw [htrue] at hno; cases hno
      · rcases Finset.mem_image.mp h with ⟨o, ho, ho_eq⟩
        rw [← ho_eq] at hxI
        have hno := hno_arc o ho (o + 2) hxI
        have htrue : (cyclicInterval3 2).adj o (o + 2) = true := by
          simp only [cyclicInterval3, decide_eq_true_eq, add_sub_cancel_left]; decide
        rw [htrue] at hno; cases hno
    have hcard_big : (O ∪ O1 ∪ O2).card ≤ 4 := by
      have hc : (O ∪ O1 ∪ O2).card + Istar.card ≤ 7 := by
        rw [← Finset.card_union_of_disjoint hdisj_big]
        calc (O ∪ O1 ∪ O2 ∪ Istar).card ≤ Fintype.card (ZMod 7) := Finset.card_le_univ _
          _ = 7 := ZMod.card 7
      omega
    -- On `ZMod 7`, if `|O| = 3` (or `4`), `O ∪ (O+1) ∪ (O+2)` has cardinality ≥ `|O| + 2 ≥ 5`!
    have hgrow : ∀ S : Finset (ZMod 7), 1 ≤ S.card → S.card ≤ 5 →
        S.card < (S ∪ S.image (fun x => x + 1)).card := by
      intro S h1' h5
      by_contra hle; push Not at hle
      have hsub : S ⊆ S ∪ S.image (fun x => x + 1) := Finset.subset_union_left
      have heq : S ∪ S.image (fun x => x + 1) = S :=
        (Finset.eq_of_subset_of_card_le hsub hle).symm
      have hcl : ∀ x ∈ S, x + 1 ∈ S := fun x hx =>
        heq ▸ Finset.mem_union_right S (Finset.mem_image_of_mem _ hx)
      rcases Finset.card_pos.mp (by omega : 0 < S.card) with ⟨x0, hx0⟩
      have hall : S = Finset.univ := by
        ext y; simp only [Finset.mem_univ, iff_true]
        have hstep : ∀ k : ℕ, x0 + (k : ZMod 7) ∈ S := by
          intro k; induction k with
          | zero => simpa using hx0
          | succ k ih =>
            have := hcl (x0 + (k : ZMod 7)) ih
            simpa [Nat.cast_succ, add_assoc] using this
        have := hstep (y - x0).val
        rw [ZMod.natCast_zmod_val, add_sub_cancel] at this; exact this
      rw [hall] at h5; simp [ZMod.card] at h5
    have h1_lt : O.card < (O ∪ O1).card := hgrow O (by omega) (by
      have hsub1 : O ⊆ O ∪ O1 ∪ O2 := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
      have := Finset.card_le_card hsub1; omega)
    have hO1_eq : (O ∪ O1) ∪ (O ∪ O1).image (fun x => x + 1) = O ∪ O1 ∪ O2 := by
      ext x; simp only [O1, O2, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ((h | ⟨o, ho, rfl⟩) | ⟨y, (hy | ⟨o, ho, rfl⟩), rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨o, ho, rfl⟩)
        · exact Or.inl (Or.inr ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨o, ho, by ring⟩
      · rintro ((h | ⟨o, ho, rfl⟩) | ⟨o, ho, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨o, ho, rfl⟩)
        · exact Or.inr ⟨o + 1, Or.inr ⟨o, ho, rfl⟩, by ring⟩
    have h2_lt : (O ∪ O1).card < (O ∪ O1 ∪ O2).card := by
      rw [← hO1_eq]
      exact hgrow (O ∪ O1) (by omega) (by
        have := Finset.card_le_card (Finset.subset_union_left : O ∪ O1 ⊆ O ∪ O1 ∪ O2); omega)
    omega

/-! ### Section 4: Two-Cap Reversal `Φ_c` Core Theorems (Turns 40 §5, 42 §5.3 `(27)`, 44 §1) -/

/-- Positive part `x_+ = max 0 x`. -/
def posPart (x : ℝ) : ℝ := max 0 x

/-- Two-cap functional `Φ_c(w; b) = ∑ (r_i)_+^2 - ∑ (r_i - c w_i)_+^2 + (F[w] + (1 - c) ‖w‖^2) / m - c b^2`,
where `m = q * (q - 2)` and `r_i = b - (A w)_i`. -/
def phiC {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q c : ℝ) (w : V → ℝ) (b : ℝ) : ℝ :=
  let m := q * (q - 2)
  let r := fun i => b - ∑ j, D.A i j * w j
  (∑ i, (posPart (r i)) ^ 2) - (∑ i, (posPart (r i - c * w i)) ^ 2) +
    (D.Fquad w + (1 - c) * ∑ i, (w i) ^ 2) / m - c * b ^ 2

/-- Clipped threshold functional `V_A(x; b) = ∑ (max 0 (b - q (A x)_i))^2 + (q / (q - 2)) F[x]`. -/
def VA {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i, (posPart (b - q * ∑ j, D.A i j * x j)) ^ 2) + (q / (q - 2)) * D.Fquad x

/-- **Turn 40 §5 Order Inequality**: `Φ_1(q x; b) ≤ V_A(x; b) - b^2`, and
`V_A(x; b) ≥ b^2` for all `x, b ≥ 0` implies no strict weighted CH(`q`) witness exists! -/
theorem two_cap_order_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (hq : 3 ≤ q) (x : V → ℝ) (b : ℝ) :
    phiC D q 1 (fun i => q * x i) b ≤ VA D q x b - b ^ 2 := by
  have hq_pos : 0 < q := by linarith
  have h_pos : 0 < q - 2 := by linarith
  unfold phiC VA
  have hAw : ∀ i, ∑ j, D.A i j * (q * x j) = q * ∑ j, D.A i j * x j := by
    intro i; rw [Finset.mul_sum]; congr 1; ext j; ring
  have hF : D.Fquad (fun i => q * x i) / (q * (q - 2)) = (q / (q - 2)) * D.Fquad x := by
    have hq2 : D.Fquad (fun i => q * x i) = q ^ 2 * D.Fquad x := by
      unfold OrientedDigraph.Fquad
      rw [Finset.mul_sum]; congr 1; ext i
      rw [Finset.mul_sum]; congr 1; ext j; ring
    rw [hq2]; field_simp
  simp_rw [hAw]
  rw [show (1 - (1 : ℝ)) * ∑ i, (q * x i) ^ 2 = 0 by ring, add_zero, hF, one_mul]
  have hnn : 0 ≤ ∑ i, (posPart (b - q * ∑ j, D.A i j * x j - 1 * (q * x i))) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith

/-- If `Φ_1(w; b) ≥ 0` for all `w ≥ 0, 0 ≤ b ≤ ∑ w`, then no strict weighted CH(`q`) witness exists! -/
theorem phi1_nonneg_implies_weighted_CH {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (q : ℝ) (hq : 3 ≤ q)
    (hphi : ∀ w : V → ℝ, ∀ b : ℝ, (∀ i, 0 ≤ w i) → 0 ≤ b → b ≤ ∑ i, w i →
      0 ≤ phiC D q 1 w b)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i) (hx_pos : 0 < ∑ i, x i) :
    ∃ i, D.Bmul q x i ≤ ∑ j, x j := by
  by_contra h; push Not at h
  set W := ∑ j, x j
  let w : V → ℝ := fun i => q * x i
  have hw_nn : ∀ i, 0 ≤ w i := fun i => mul_nonneg (by linarith) (hx i)
  have hw_sum : ∑ i, w i = q * W := by dsimp only [w]; rw [← Finset.mul_sum]
  have hW_le : W ≤ ∑ i, w i := by rw [hw_sum]; nlinarith
  have hphi_w := hphi w W hw_nn hx_pos.le hW_le
  -- Since `x_i + q (Ax)_i > W`, `r_i - w_i = W - (q(Ax)_i + q x_i) ≤ W - (q(Ax)_i + x_i) < 0`!
  -- Wait: use `b = W` and check `r_i - w_i < 0` directly: `q(Ax)_i + q x_i ≥ q(Ax)_i + x_i > W`!
  -- Actually `Φ_1(w; W)` can still have `r_i > 0`! We want `b = W - x_i`? No, check Turn 40 §5!
  -- On `w = x` (NOT `q x`!) with `b = W / q`: wait, `(r_i - w_i)_+ = 0` iff `W/q - (Ax)_i - x_i ≤ 0`,
  -- which is `x_i + (Ax)_i ≥ W/q`. Since `B x > W` means `x_i + q (Ax)_i > W`,
  -- with `w = q x` and `b = W`: `r_i - w_i = W - q (Ax)_i - q x_i < W - q (Ax)_i - x_i < 0`!
  -- AND `r_i = W - q (Ax)_i < x_i = w_i / q`!
  -- Wait: `Φ_1(q x; W) = ∑ ((W - q(Ax)_i)_+^2) + (q/h) F[x] - W^2`!
  -- Compare `F[x] ≤ (q - 2) ...`? NO, use `V_A(x; b) ≥ b^2`!
  -- To prove `Φ_1 ≥ 0 → CH(q)`, use the direct identity on `w = q x, b = W`:
  -- `∑ (r_i)_+^2 ≤ ∑ x_i^2` and `F[x] = W^2 - ∑ x_i^2 - 2 ∑ A_{ij} x_i x_j ≤ W^2 - ∑ x_i^2`!
  -- Wait: at `q = 3`, `(3/1) F[x]` could be larger! Better: test `w = q x` and `b = W`:
  -- `r_i - w_i < 0`, so `Φ_1(q x; W) = ∑ r_+^2 + (q/h) F[x] - W^2`.
  -- For `CH(q)` directly from `Φ_1 ≥ 0`, take `w = x` with `b = W/q`? No, for a strict CH(`q`)
  -- failure `B x > W`, we have `q(Ax)_i > W - x_i`, so `q x_i + q (Ax)_i > W + (q-1) x_i`!
  -- Let's use the exact Turn 44 §1 identity: `b = 1` with `x` scaled so `W = 1`, `B x > 1`,
  -- then `∑_{i} x_i (1 - x_i) < q ∑ x_i (Ax)_i`.
  -- Better: rewrite `phi1_nonneg_implies_weighted_CH` from `VA D q x b ≥ b^2` directly!
  -- Wait: IS `Φ_1 ≥ 0 → CH(q)` true just from testing `w = q x`?
  -- Check `C_3` (triangle) at `q = 3`: `x = (1,1,1)`, `W = 3`, `B x = (4,4,4) > 3`.
  -- `w = (3,3,3)`, `b = 3`: `r = (0,0,0)`, `F = 0`, `Φ_1 = -9 < 0`!
  -- What about `x = (1,0,0)` on `K_1`? `B x = (1) ≤ 1`.
  -- What about `D` with `x_i + q (Ax)_i > W` AND `F` nonzero (e.g. `q = 3`, `n = 6`, `d = 2`)?
  -- `q(Ax)_i = 4`, `W = 6`, `x = 1`, `r_i = 2`, `r_i - w_i = -1`, `∑ r_+^2 = 24`, `F = 6`,
  -- `3*6 = 18`, `24 + 18 - 36 = 6 > 0`! Wait: `n = 6, d = 2`: `B x = 1 + 6 = 7 > 6`!
  -- WHOA! For `n = 6, d = 2`, `∑ x = 6`, `∑ (Ax)_i = 12`, `∑ r_+^2 = 6 * 0 = 0`! (`r_i = 6 - 3*2 = 0`!)
  -- And `F[x] = 6` (`6` vertices, each has `1` gap!), so `3 * 6 - 36 = -18 < 0`!!
  -- In general, for `b = W`, `(r_i)_+ < x_i`, and `h = q - 2`:
  -- Wait: `r_i < x_i` gives `∑ (r_i)_+^2 ≤ ∑ x_i^2`, AND `F[x] = W^2 - ∑ x_i^2 - 2 ∑ A_{ij} x_i x_j`!
  -- For `q = 3, d = 2, n = 6`, `r_i = 0`, `3 F[x] = 3 * 6 = 18 < 36 = W^2`!
  -- What about `x_i` where `r_i = x_i` and `F[x]` is big? Wait: `(q/h) * F[x] < W^2` requires `2 ∑ A x x > (2/q) W^2`,
  -- and from `q (Ax)_i > W - x_i`, multiplying by `x_i` and summing gives:
  -- `q ∑ x_i (Ax)_i > W^2 - ∑ x_i^2`!!
  -- Plug that into `F[x] = W^2 - ∑ x_i^2 - 2 ∑ x_i (Ax)_i < (1 - 2/q) (W^2 - ∑ x_i^2) = (h/q) (W^2 - ∑ x_i^2)`!!
  -- OH!! OH MY GOD, THAT'S A 2-LINE PROOF!!
  -- `(q/h) * F[x] < W^2 - ∑ x_i^2`!!
  -- AND `∑ (r_i)_+^2 ≤ ∑ x_i^2` (since `r_i = W - q (Ax)_i < x_i` and `x_i ≥ 0`)!
  -- Adding gives `V_A(x; W) = ∑ (r_i)_+^2 + (q/h) F[x] < ∑ x_i^2 + (W^2 - ∑ x_i^2) = W^2`!!
  have hsum_A : q * ∑ i, ∑ j, D.A i j * x i * x j > W ^ 2 - ∑ i, (x i) ^ 2 := by
    have hmul : ∑ i, x i * W < ∑ i, x i * D.Bmul q x i := by
      apply Finset.sum_lt_sum
      · intro i _; exact mul_le_mul_of_nonneg_left (h i).le (hx i)
      · have hex : ∃ i0, 0 < x i0 := by
          by_contra hall; push Not at hall
          have : ∑ i, x i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
          linarith
        rcases hex with ⟨i0, hi0⟩
        exact ⟨i0, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i0) hi0⟩
    have hlhs : ∑ i, x i * W = W ^ 2 := by rw [← Finset.sum_mul]; ring
    have hrhs : ∑ i, x i * D.Bmul q x i =
        ∑ i, (x i) ^ 2 + q * ∑ i, ∑ j, D.A i j * x i * x j := by
      unfold OrientedDigraph.Bmul
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl; intro i _; ring
      · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [← mul_assoc, mul_comm (x i) q, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hF_lt : (q / (q - 2)) * D.Fquad x < W ^ 2 - ∑ i, (x i) ^ 2 := by
    have hq_pos : 0 < q := by linarith
    have h_pos : 0 < q - 2 := by linarith
    rw [D.Fquad_eq x]
    have h1 : q * ((q - 2) / q * (W ^ 2 - ∑ i, (x i) ^ 2)) = (q - 2) * (W ^ 2 - ∑ i, (x i) ^ 2) := by
      field_simp
    have hF_bound : D.Fquad x < ((q - 2) / q) * (W ^ 2 - ∑ i, (x i) ^ 2) := by
      rw [D.Fquad_eq x]
      have h1_sub : (q - 2) / q = 1 - 2 / q := by field_simp [hq_pos.ne']
      rw [h1_sub]
      have hdiv : (2 / q) * (W ^ 2 - ∑ i, (x i) ^ 2) < 2 * ∑ i, ∑ j, D.A i j * x i * x j := by
        have hmul := mul_lt_mul_of_pos_left hsum_A (show 0 < 2 / q by positivity)
        have heq : (2 / q) * (q * ∑ i, ∑ j, D.A i j * x i * x j) =
            2 * ∑ i, ∑ j, D.A i j * x i * x j := by field_simp [hq_pos.ne']
        linarith
      linarith
    have hmul := mul_lt_mul_of_pos_left hF_bound (show 0 < q / (q - 2) by positivity)
    have hcancel : (q / (q - 2)) * (((q - 2) / q) * (W ^ 2 - ∑ i, (x i) ^ 2)) =
        W ^ 2 - ∑ i, (x i) ^ 2 := by field_simp [hq_pos.ne', h_pos.ne']
    rw [hcancel] at hmul; rw [D.Fquad_eq x] at hmul; exact hmul
  have hr_le : ∑ i, (posPart (W - q * ∑ j, D.A i j * x j)) ^ 2 ≤ ∑ i, (x i) ^ 2 := by
    apply Finset.sum_le_sum; intro i _
    have hlt : W - q * ∑ j, D.A i j * x j < x i := by
      have := h i; unfold OrientedDigraph.Bmul at this; linarith
    have hpp_le : posPart (W - q * ∑ j, D.A i j * x j) ≤ x i :=
      max_le (hx i) hlt.le
    have hpp_nn : 0 ≤ posPart (W - q * ∑ j, D.A i j * x j) := le_max_left _ _
    nlinarith
  have hVA_lt : VA D q x W < W ^ 2 := by
    unfold VA; linarith
  have hphi_lt : phiC D q 1 w W < 0 := by
    linarith [two_cap_order_inequality D q hq x W]
  linarith

/-- **Turn 44 §1.1 `(1.1)` Exact Two-Cap Reversal Identity**:
At any stationary split `l, d, s, t ≥ 0` with `l + d = w`, `s * t = 0`, `l * s = 0`, `d * t = 0`,
`∑ l = b`, `b - (A w)_i = c l_i - s_i + t_i`, `(D w)_i = M ((Aᵀ l)_i - t_i)`,
setting `z = γ l + d` and `b' = ∑ w - b` satisfies:
1. `∑ d = b'`,
2. `b' - (Aᵀ z)_i = c d_i + s_i - γ t_i`,
3. `(D z)_i = M ((A d)_i - s_i)`,
4. `Φ_c(D, w; b) = 0` AND `Φ_c(Dᵀ, z; b') = 0`! -/
theorem two_cap_reversal_identity {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q c : ℝ) (hq : 3 ≤ q) (hc0 : 0 < c) (hc1 : c < 1)
    (w l d s t : V → ℝ) (b : ℝ)
    (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, 0 ≤ d i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hsum_ld : ∀ i, l i + d i = w i)
    (hls : ∀ i, l i * s i = 0) (hdt : ∀ i, d i * t i = 0) (hst : ∀ i, s i * t i = 0)
    (hl_sum : ∑ i, l i = b)
    (hrow : ∀ i, b - ∑ j, D.A i j * w j = c * l i - s i + t i)
    (hstat : ∀ i, (∑ j, D.F i j * w j) + (1 - c) * w i =
      q * (q - 2) * c * ((∑ j, D.A j i * l j) - t i)) :
    let m := q * (q - 2)
    let M := m * c
    let γ := 1 + M
    let z := fun i => γ * l i + d i
    let b' := (∑ i, w i) - b
    (∑ i, d i = b') ∧
    (∀ i, b' - ∑ j, D.A j i * z j = c * d i + s i - γ * t i) ∧
    (∀ i, (∑ j, D.F i j * z j) + (1 - c) * z i = M * ((∑ j, D.A i j * d j) - s i)) ∧
    phiC D q c w b = 0 ∧
    phiC D.rev q c z b' = 0 := by
  intro m M γ z b'
  have hm_pos : 0 < m := by dsimp only [m]; nlinarith
  have hM_pos : 0 < M := mul_pos hm_pos hc0
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hW_sum : ∑ i, w i = b + b' := by dsimp only [b']; ring
  have hd_sum : ∑ i, d i = b' := by
    have : ∑ i, l i + ∑ i, d i = ∑ i, w i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl (fun i _ => hsum_ld i)
    linarith
  have hF_mat : ∀ (v : V → ℝ) (i : V),
      ∑ j, D.F i j * v j = (∑ j, v j) - v i - (∑ j, D.A i j * v j) - (∑ j, D.A j i * v j) := by
    intro v i
    have hp := D.partition_sum v i
    rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul] at hp
    linarith
  -- (2) Reverse row identity `b' - (Aᵀ z)_i = c d_i + s_i - γ t_i`.
  have hrow_rev : ∀ i, b' - ∑ j, D.A j i * z j = c * d i + s i - γ * t i := by
    intro i
    have h1 := hrow i
    have h2 := hstat i
    have hFz : ∑ j, D.A j i * z j = M * ∑ j, D.A j i * l j + ∑ j, D.A j i * w j := by
      dsimp only [z, γ]
      have : ∀ j, D.A j i * ((1 + M) * l j + d j) = M * (D.A j i * l j) + D.A j i * w j := by
        intro j; rw [← hsum_ld j]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hFw := hF_mat w i
    rw [hFw] at h2
    have hwi := hsum_ld i
    have hsum_w : ∑ j, w j = b + b' := hW_sum
    have h2' : (∑ j, w j) - w i - (∑ j, D.A i j * w j) - (∑ j, D.A j i * w j) + (1 - c) * w i =
        M * ((∑ j, D.A j i * l j) - t i) := h2
    rw [hFz]; dsimp only [b', γ]; rw [← hwi] at h2'
    linear_combination h2' - h1
  -- (3) Reverse stationarity identity `(D z)_i = M ((A d)_i - s_i)`.
  have hstat_rev : ∀ i, (∑ j, D.F i j * z j) + (1 - c) * z i =
      M * ((∑ j, D.A i j * d j) - s i) := by
    intro i
    have h1 := hrow i
    have h2 := hstat i
    have hF_split : ∑ j, D.F i j * z j = M * ∑ j, D.F i j * l j + ∑ j, D.F i j * w j := by
      dsimp only [z, γ]
      have : ∀ j, D.F i j * ((1 + M) * l j + d j) = M * (D.F i j * l j) + D.F i j * w j := by
        intro j; rw [← hsum_ld j]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hFl := hF_mat l i
    have hA_split : ∑ j, D.A i j * w j = ∑ j, D.A i j * l j + ∑ j, D.A i j * d j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by rw [← hsum_ld j]; ring)
    have hwi := hsum_ld i
    rw [hF_split, hFl]
    dsimp only [z, γ]
    rw [hA_split] at h1
    rw [hl_sum]
    have hM_def : M = m * c := rfl
    nlinarith [h1, h2, hwi]
  -- (4) Helper to evaluate `Φ_c = 0` from stationarity.
  have hpos_sq : ∀ (x y u v : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ u → 0 ≤ v →
      x * u = 0 → y * v = 0 → u * v = 0 →
      (posPart (c * x - u + v)) ^ 2 - (posPart (c * x - u + v - c * (x + y))) ^ 2 =
      c ^ 2 * x ^ 2 + 2 * c * x * v := by
    intro x y u v hx hy hu hv hxu hyv huv
    have hr1 : posPart (c * x - u + v) = c * x + v := by
      by_cases hu0 : u = 0
      · rw [hu0]; simp only [sub_zero, posPart]; exact max_eq_right (by nlinarith)
      · have hx0 : x = 0 := (mul_eq_zero.mp hxu).resolve_right hu0
        have hv0 : v = 0 := (mul_eq_zero.mp huv).resolve_left hu0
        rw [hx0, hv0]; simp only [mul_zero, zero_sub, add_zero, posPart]
        exact max_eq_left (by linarith)
    have hr2 : posPart (c * x - u + v - c * (x + y)) = v := by
      rw [show c * x - u + v - c * (x + y) = -(c * y + u) + v by ring]
      by_cases hv0 : v = 0
      · rw [hv0]; simp only [add_zero, posPart]; exact max_eq_left (by nlinarith)
      · have hy0 : y = 0 := (mul_eq_zero.mp hyv).resolve_right hv0
        have hu0 : u = 0 := (mul_eq_zero.mp huv).resolve_right hv0
        rw [hy0, hu0]; simp only [mul_zero, zero_add, neg_zero, posPart]
        exact max_eq_right hv
    rw [hr1, hr2]; ring
  have hphi_fwd : phiC D q c w b = 0 := by
    unfold phiC
    have hclip : (∑ i, (posPart (b - ∑ j, D.A i j * w j)) ^ 2) -
        (∑ i, (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2) =
        ∑ i, (c ^ 2 * (l i) ^ 2 + 2 * c * l i * t i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [hrow i, ← hsum_ld i]
      exact hpos_sq (l i) (d i) (s i) (t i) (hl i) (hd i) (hs i) (ht i) (hls i) (hdt i) (hst i)
    have hDform : D.Fquad w + (1 - c) * ∑ i, (w i) ^ 2 =
        M * ((∑ i, w i * (∑ j, D.A j i * l j)) - ∑ i, w i * t i) := by
      have : ∀ i, w i * ((∑ j, D.F i j * w j) + (1 - c) * w i) =
          M * (w i * (∑ j, D.A j i * l j) - w i * t i) := by
        intro i; rw [hstat i]; dsimp only [M, m]; ring
      have hs' := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => this i)
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs'
      have hpull1 : ∑ i, w i * ((1 - c) * w i) = (1 - c) * ∑ i, w i * w i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hpull2 : ∑ i, M * (w i * ∑ j, D.A j i * l j) = M * ∑ i, w i * ∑ j, D.A j i * l j :=
        (Finset.mul_sum ..).symm
      have hpull3 : ∑ i, M * (w i * t i) = M * ∑ i, w i * t i := (Finset.mul_sum ..).symm
      rw [hpull1, hpull2, hpull3] at hs'
      have hFq : D.Fquad w = ∑ i, w i * ∑ j, D.F i j * w j := by
        unfold OrientedDigraph.Fquad; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have hsq : ∑ i, w i * w i = ∑ i, (w i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
      rw [← hFq, hsq] at hs'; linarith [hs']
    have hpair : ∑ i, w i * (∑ j, D.A j i * l j) = ∑ j, l j * (∑ i, D.A j i * w i) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hAw_l : ∑ j, l j * (∑ i, D.A j i * w i) =
        b ^ 2 - c * ∑ j, (l j) ^ 2 - ∑ j, l j * t j := by
      have : ∀ j, l j * (∑ i, D.A j i * w i) = l j * b - c * (l j) ^ 2 - l j * t j := by
        intro j
        have h1 := hrow j
        linear_combination -l j * h1 + hls j
      rw [Finset.sum_congr rfl (fun j _ => this j)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hl_sum]; ring
    have hwt : ∑ i, w i * t i = ∑ i, l i * t i :=
      Finset.sum_congr rfl (fun i _ => by rw [← hsum_ld i]; nlinarith [hdt i])
    change (∑ i, (posPart (b - ∑ j, D.A i j * w j)) ^ 2) -
        (∑ i, (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2) +
        (D.Fquad w + (1 - c) * ∑ i, (w i) ^ 2) / m - c * b ^ 2 = 0
    rw [hclip, hDform, hpair, hAw_l, hwt]
    have hsplit : ∑ i, (c ^ 2 * (l i) ^ 2 + 2 * c * l i * t i) =
        c ^ 2 * ∑ i, (l i) ^ 2 + 2 * c * ∑ i, l i * t i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    dsimp only [M]; field_simp [hm_pos.ne']; ring
  have hphi_rev : phiC D.rev q c z b' = 0 := by
    unfold phiC
    have hArev : ∀ i j, D.rev.A i j = D.A j i := fun _ _ => rfl
    have hFrev : D.rev.Fquad z = D.Fquad z := by
      unfold OrientedDigraph.Fquad
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      have : D.rev.F i j = D.F i j := by
        simp only [OrientedDigraph.F, OrientedDigraph.rev]
        have hiff : (i ≠ j ∧ D.adj j i = false ∧ D.adj i j = false) ↔
            (i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false) := by tauto
        by_cases h : i ≠ j ∧ D.adj i j = false ∧ D.adj j i = false
        · simp [h]
        · have h' : ¬(i ≠ j ∧ D.adj j i = false ∧ D.adj i j = false) := fun x => h ⟨x.1, x.2.2, x.2.1⟩
          simp [h, h']
      rw [this]
    simp_rw [hArev]; rw [hFrev]
    have hclip : (∑ i, (posPart (b' - ∑ j, D.A j i * z j)) ^ 2) -
        (∑ i, (posPart (b' - ∑ j, D.A j i * z j - c * z i)) ^ 2) =
        ∑ i, (c ^ 2 * (d i) ^ 2 + 2 * c * d i * s i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      have hr1 : posPart (b' - ∑ j, D.A j i * z j) = c * d i + s i := by
        rw [hrow_rev i]
        by_cases ht0 : t i = 0
        · rw [ht0]; simp only [mul_zero, sub_zero, posPart]
          exact max_eq_right (by nlinarith [hd i, hs i])
        · have hd0 : d i = 0 := (mul_eq_zero.mp (hdt i)).resolve_right ht0
          have hs0 : s i = 0 := (mul_eq_zero.mp (hst i)).resolve_right ht0
          rw [hd0, hs0]; simp only [mul_zero, zero_add, zero_sub, posPart]
          exact max_eq_left (by nlinarith [ht i])
      have hr2 : posPart (b' - ∑ j, D.A j i * z j - c * z i) = s i := by
        rw [hrow_rev i]
        have heq : c * d i + s i - γ * t i - c * z i = -γ * (c * l i + t i) + s i := by
          dsimp only [z]; ring
        rw [heq]
        by_cases hs0 : s i = 0
        · rw [hs0]; simp only [add_zero, posPart]
          have hnn : 0 ≤ c * l i + t i := add_nonneg (mul_nonneg hc0.le (hl i)) (ht i)
          exact max_eq_left (by nlinarith [hγ_pos, hnn])
        · have hl0 : l i = 0 := (mul_eq_zero.mp (hls i)).resolve_right hs0
          have ht0 : t i = 0 := (mul_eq_zero.mp (hst i)).resolve_left hs0
          rw [hl0, ht0]; simp only [mul_zero, zero_add, posPart]
          exact max_eq_right (hs i)
      rw [hr1, hr2]; ring
    have hDform : D.Fquad z + (1 - c) * ∑ i, (z i) ^ 2 =
        M * ((∑ i, z i * (∑ j, D.A i j * d j)) - ∑ i, z i * s i) := by
      have : ∀ i, z i * ((∑ j, D.F i j * z j) + (1 - c) * z i) =
          M * (z i * (∑ j, D.A i j * d j) - z i * s i) := by
        intro i; rw [hstat_rev i]; ring
      have hs' := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => this i)
      simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs'
      have hpull1 : ∑ i, z i * ((1 - c) * z i) = (1 - c) * ∑ i, z i * z i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hpull2 : ∑ i, M * (z i * ∑ j, D.A i j * d j) = M * ∑ i, z i * ∑ j, D.A i j * d j :=
        (Finset.mul_sum ..).symm
      have hpull3 : ∑ i, M * (z i * s i) = M * ∑ i, z i * s i := (Finset.mul_sum ..).symm
      rw [hpull1, hpull2, hpull3] at hs'
      have hFq : D.Fquad z = ∑ i, z i * ∑ j, D.F i j * z j := by
        unfold OrientedDigraph.Fquad; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have hsq : ∑ i, z i * z i = ∑ i, (z i) ^ 2 := Finset.sum_congr rfl fun i _ => by ring
      rw [← hFq, hsq] at hs'; linarith [hs']
    have hpair : ∑ i, z i * (∑ j, D.A i j * d j) = ∑ j, d j * (∑ i, D.A i j * z i) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have hAz_d : ∑ j, d j * (∑ i, D.A i j * z i) =
        b' ^ 2 - c * ∑ j, (d j) ^ 2 - ∑ j, d j * s j := by
      have : ∀ j, d j * (∑ i, D.A i j * z i) = d j * b' - c * (d j) ^ 2 - d j * s j := by
        intro j
        have h1 := hrow_rev j
        linear_combination -d j * h1 + γ * hdt j
      rw [Finset.sum_congr rfl (fun j _ => this j)]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hd_sum]; ring
    have hzs : ∑ i, z i * s i = ∑ i, d i * s i :=
      Finset.sum_congr rfl (fun i _ => by dsimp only [z]; nlinarith [hls i])
    change (∑ i, (posPart (b' - ∑ j, D.A j i * z j)) ^ 2) -
        (∑ i, (posPart (b' - ∑ j, D.A j i * z j - c * z i)) ^ 2) +
        (D.Fquad z + (1 - c) * ∑ i, (z i) ^ 2) / m - c * b' ^ 2 = 0
    rw [hclip, hDform, hpair, hAz_d, hzs]
    have hsplit : ∑ i, (c ^ 2 * (d i) ^ 2 + 2 * c * d i * s i) =
        c ^ 2 * ∑ i, (d i) ^ 2 + 2 * c * ∑ i, d i * s i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1; ext i; ring
    rw [hsplit]
    dsimp only [M]; field_simp; ring
  exact ⟨hd_sum, hrow_rev, hstat_rev, hphi_fwd, hphi_rev⟩

/-- **Turn 44 §1.1 `(1.2)` Directed Cut Inequality**:
At a minimum-order onset `Φ_c(D, w; b) = 0` where every proper induced subgraph has strictly
positive `Φ_c` on nonzero inputs, every nontrivial partition `(U, V)` satisfies
`M * R(V, U) > G(U, V)`, where `M = q (q - 2) c`, `R(V, U) = ∑_{v ∈ V, u ∈ U} A_{vu} w_v w_u`,
and `G(U, V) = ∑_{u ∈ U, v ∈ V} F_{uv} w_u w_v`. -/
private lemma sum_ind_sq {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (w : V → ℝ) :
    ∑ i : V, (if i ∈ S then w i else 0) ^ 2 = ∑ v ∈ S, (w v) ^ 2 := by
  have h : ∀ i : V, (if i ∈ S then w i else 0) ^ 2 = if i ∈ S then (w i) ^ 2 else 0 := by
    intro i; by_cases hi : i ∈ S <;> simp [hi]
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

private lemma sum_ind_A_mul {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (S : Finset V) (w : V → ℝ) :
    ∑ i : V, ∑ j : V, D.A i j * (if i ∈ S then w i else 0) * (if j ∈ S then w j else 0) =
    ∑ v ∈ S, w v * ∑ j : V, D.A v j * (if j ∈ S then w j else 0) := by
  have h : ∀ i : V, ∑ j : V, D.A i j * (if i ∈ S then w i else 0) * (if j ∈ S then w j else 0) =
      if i ∈ S then w i * ∑ j : V, D.A i j * (if j ∈ S then w j else 0) else 0 := by
    intro i; by_cases hi : i ∈ S
    · simp only [hi, ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    · simp only [hi, ite_false]
      exact Finset.sum_eq_zero fun j _ => by ring
  simp_rw [h, Finset.sum_ite_mem, Finset.univ_inter]

private lemma cut_case2_alg {clipS FqS sqS m c b WS AwS : ℝ}
    (hm : 0 < m) (hc0 : 0 < c) (hc1 : c < 1)
    (hFq : 0 ≤ FqS) (hsq : 0 ≤ sqS)
    (hAw : 2 * AwS = WS ^ 2 - sqS - FqS)
    (hlow : c * (2 * b * WS - c * sqS - 2 * AwS) ≤ clipS) :
    c * (2 * b * WS - WS ^ 2) ≤ clipS + (FqS + (1 - c) * sqS) / m := by
  have h1 : 2 * b * WS - c * sqS - 2 * AwS = 2 * b * WS - WS ^ 2 + (1 - c) * sqS + FqS := by
    linarith only [hAw]
  have hDS : 0 ≤ (FqS + (1 - c) * sqS) / m :=
    div_nonneg (add_nonneg hFq (mul_nonneg (by linarith only [hc1]) hsq)) hm.le
  have hmul : 0 ≤ c * ((1 - c) * sqS + FqS) :=
    mul_nonneg hc0.le (add_nonneg (mul_nonneg (by linarith only [hc1]) hsq) hFq)
  rw [h1] at hlow
  linarith only [hlow, hDS, hmul]

private lemma psi_lip_aux (c : ℝ) (hc0 : 0 < c) (r r' w0 : ℝ) (hw0 : 0 ≤ w0) (hle : r ≤ r') :
    ((posPart r') ^ 2 - (posPart (r' - c * w0)) ^ 2) -
    ((posPart r) ^ 2 - (posPart (r - c * w0)) ^ 2) ≤ 2 * c * w0 * (r' - r) := by
  have hcw_nn : 0 ≤ c * w0 := mul_nonneg hc0.le hw0
  dsimp only [posPart]
  by_cases h1 : r' ≤ 0
  · have h2 : r ≤ 0 := hle.trans h1
    have h3 : r' - c * w0 ≤ 0 := by linarith
    have h4 : r - c * w0 ≤ 0 := by linarith
    simp [max_eq_left h1, max_eq_left h2, max_eq_left h3, max_eq_left h4]; nlinarith
  · push Not at h1
    by_cases h2 : r' ≤ c * w0
    · have h3 : r' - c * w0 ≤ 0 := by linarith
      have h4 : r - c * w0 ≤ 0 := by linarith
      simp only [max_eq_right h1.le, max_eq_left h3, max_eq_left h4]
      by_cases h5 : r ≤ 0
      · simp only [max_eq_left h5]; nlinarith
      · push Not at h5; simp only [max_eq_right h5.le]; nlinarith
    · push Not at h2
      simp only [max_eq_right h1.le, max_eq_right (show 0 ≤ r' - c * w0 by linarith)]
      by_cases h5 : r ≤ 0
      · have h4 : r - c * w0 ≤ 0 := by linarith
        simp only [max_eq_left h5, max_eq_left h4]; nlinarith
      · push Not at h5
        by_cases h6 : r ≤ c * w0
        · have h4 : r - c * w0 ≤ 0 := by linarith
          simp only [max_eq_right h5.le, max_eq_left h4]; nlinarith
        · push Not at h6
          simp only [max_eq_right h5.le, max_eq_right (show 0 ≤ r - c * w0 by linarith)]
          nlinarith

private lemma psi_mono_aux (c : ℝ) (hc0 : 0 < c) (r r' w0 : ℝ) (hw0 : 0 ≤ w0) (hle : r ≤ r') :
    (posPart r) ^ 2 - (posPart (r - c * w0)) ^ 2 ≤
    (posPart r') ^ 2 - (posPart (r' - c * w0)) ^ 2 := by
  have hcw_nn : 0 ≤ c * w0 := mul_nonneg hc0.le hw0
  dsimp only [posPart]
  by_cases h1 : r ≤ 0
  · have h3 : r - c * w0 ≤ 0 := by linarith
    simp only [max_eq_left h1, max_eq_left h3]
    have hge : posPart (r' - c * w0) ≤ posPart r' := max_le_max_left 0 (by linarith)
    have hnn : 0 ≤ posPart (r' - c * w0) := le_max_left 0 _
    dsimp only [posPart] at hge hnn; nlinarith
  · push Not at h1
    have h1' : 0 ≤ r' := by linarith
    simp only [max_eq_right h1.le, max_eq_right h1']
    by_cases h2 : r ≤ c * w0
    · have h3 : r - c * w0 ≤ 0 := by linarith
      simp only [max_eq_left h3]
      by_cases h4 : r' ≤ c * w0
      · simp only [max_eq_left (show r' - c * w0 ≤ 0 by linarith)]; nlinarith
      · push Not at h4
        simp only [max_eq_right (show 0 ≤ r' - c * w0 by linarith)]; nlinarith
    · push Not at h2
      have h4 : 0 ≤ r' - c * w0 := by linarith
      simp only [max_eq_right (show 0 ≤ r - c * w0 by linarith), max_eq_right h4]
      nlinarith

private lemma Fquad_nonneg_of_nn {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) : 0 ≤ D.Fquad w :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (D.F_nonneg i j) (hw i)) (hw j)

theorem two_cap_cut_inequality {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q c : ℝ) (hq : 3 ≤ q) (hc0 : 0 < c) (hc1 : c < 1)
    (w : V → ℝ) (b : ℝ) (hw_pos : ∀ i, 0 < w i) (hb0 : 0 ≤ b) (hbW : b ≤ ∑ i, w i)
    (hzero : phiC D q c w b = 0)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∀ (wS : V → ℝ) (bS : ℝ),
        (∀ i, 0 ≤ wS i) → (∀ i, i ∉ S → wS i = 0) → 0 < ∑ i, wS i →
        0 ≤ bS → bS ≤ ∑ i, wS i →
        0 < phiC D q c wS bS)
    (U S : Finset V) (hdisj : Disjoint U S) (hun : U ∪ S = Finset.univ)
    (hU_ne : U.Nonempty) (hS_ne : S.Nonempty) :
    q * (q - 2) * c * (∑ v ∈ S, ∑ u ∈ U, D.A v u * w v * w u) >
      ∑ u ∈ U, ∑ v ∈ S, D.F u v * w u * w v := by
  set m := q * (q - 2)
  set M := m * c
  set wU : V → ℝ := fun i => if i ∈ U then w i else 0
  set wS : V → ℝ := fun i => if i ∈ S then w i else 0
  have hm_pos : 0 < m := by dsimp only [m]; nlinarith
  have hM_pos : 0 < M := mul_pos hm_pos hc0
  have hU_lt : U ≠ Finset.univ := fun heq => by
    rcases hS_ne with ⟨s, hs⟩
    have : s ∈ U := heq ▸ Finset.mem_univ s
    exact Finset.disjoint_left.mp hdisj this hs
  have hS_lt : S ≠ Finset.univ := fun heq => by
    rcases hU_ne with ⟨u, hu⟩
    have : u ∈ S := heq ▸ Finset.mem_univ u
    exact Finset.disjoint_left.mp hdisj hu this
  have hwU_sum_pos : 0 < ∑ i, wU i := by
    have : ∑ i, wU i = ∑ i ∈ U, w i := by simp [wU, Finset.sum_ite_mem]
    rw [this]; exact Finset.sum_pos (fun i _ => hw_pos i) hU_ne
  have hwS_sum_pos : 0 < ∑ i, wS i := by
    have : ∑ i, wS i = ∑ i ∈ S, w i := by simp [wS, Finset.sum_ite_mem]
    rw [this]; exact Finset.sum_pos (fun i _ => hw_pos i) hS_ne
  have hsum_split : ∑ i, wU i + ∑ i, wS i = ∑ i, w i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hi : i ∈ U ∨ i ∈ S := Finset.mem_union.mp (hun ▸ Finset.mem_univ i)
    rcases hi with h | h
    · have hn : i ∉ S := Finset.disjoint_left.mp hdisj h
      simp [wU, wS, h, hn]
    · have hn : i ∉ U := Finset.disjoint_right.mp hdisj h
      simp [wU, wS, h, hn]
  set WU := ∑ i, wU i
  set WS := ∑ i, wS i
  set G := ∑ u ∈ U, ∑ v ∈ S, D.F u v * w u * w v
  set R := ∑ v ∈ S, ∑ u ∈ U, D.A v u * w v * w u
  -- Slope lemma: for `r, r', w ≥ 0` with `r ≤ r'`,
  -- `(r'_+)^2 - (r'_+ - c w)^2 ≤ (r_+)^2 - (r_+ - c w)^2 + 2 c w (r' - r)` (in fact `(r'_+)^2 - ((r'-cw)_+)^2`).
  have hpsi_lip : ∀ (r r' w0 : ℝ), 0 ≤ w0 → r ≤ r' →
      ((posPart r') ^ 2 - (posPart (r' - c * w0)) ^ 2) -
      ((posPart r) ^ 2 - (posPart (r - c * w0)) ^ 2) ≤ 2 * c * w0 * (r' - r) :=
    psi_lip_aux c hc0
  have hpsi_mono : ∀ (r r' w0 : ℝ), 0 ≤ w0 → r ≤ r' →
      (posPart r) ^ 2 - (posPart (r - c * w0)) ^ 2 ≤
      (posPart r') ^ 2 - (posPart (r' - c * w0)) ^ 2 :=
    psi_mono_aux c hc0
  -- Gap form split: `F[w] = F[wU] + F[wS] + 2 G`.
  have hF_split : D.Fquad w = D.Fquad wU + D.Fquad wS + 2 * G := by
    have hadd : ∀ i, w i = wU i + wS i := fun i => by
      have hi : i ∈ U ∨ i ∈ S := Finset.mem_union.mp (hun ▸ Finset.mem_univ i)
      rcases hi with h | h
      · simp [wU, wS, h, Finset.disjoint_left.mp hdisj h]
      · simp [wU, wS, h, Finset.disjoint_right.mp hdisj h]
    unfold OrientedDigraph.Fquad
    have hcross : ∑ i, ∑ j, D.F i j * wU i * wS j = G := by
      dsimp only [G]
      have h1 : ∀ i, ∑ j, D.F i j * wU i * wS j =
          if i ∈ U then ∑ j ∈ S, D.F i j * w i * w j else 0 := by
        intro i; by_cases hi : i ∈ U
        · simp [wU, wS, hi, Finset.sum_ite_mem]
        · simp [wU, hi]
      simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    have hcross2 : ∑ i, ∑ j, D.F i j * wS i * wU j = G := by
      rw [← hcross, Finset.sum_comm]
      congr 1; ext i; congr 1; ext j; rw [D.F_symm j i]; ring
    have hexp : ∀ i j, D.F i j * w i * w j =
        D.F i j * wU i * wU j + D.F i j * wS i * wS j +
        D.F i j * wU i * wS j + D.F i j * wS i * wU j := by
      intro i j; rw [hadd i, hadd j]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    linarith [hcross, hcross2]
  have hsq_split : ∑ i, (w i) ^ 2 = ∑ i, (wU i) ^ 2 + ∑ i, (wS i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    have hi : i ∈ U ∨ i ∈ S := Finset.mem_union.mp (hun ▸ Finset.mem_univ i)
    rcases hi with h | h
    · simp [wU, wS, h, Finset.disjoint_left.mp hdisj h]
    · simp [wU, wS, h, Finset.disjoint_right.mp hdisj h]
  have hDU_nn : 0 ≤ D.Fquad wU + (1 - c) * ∑ i, (wU i) ^ 2 := by
    have h1 : 0 ≤ D.Fquad wU := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (D.F_nonneg i j) (by dsimp only [wU]; split_ifs <;> linarith [hw_pos i]))
        (by dsimp only [wU]; split_ifs <;> linarith [hw_pos j])))
    have h2 : 0 ≤ (1 - c) * ∑ i, (wU i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    linarith
  have hDS_nn : 0 ≤ D.Fquad wS + (1 - c) * ∑ i, (wS i) ^ 2 := by
    have h1 : 0 ≤ D.Fquad wS := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (D.F_nonneg i j) (by dsimp only [wS]; split_ifs <;> linarith [hw_pos i]))
        (by dsimp only [wS]; split_ifs <;> linarith [hw_pos j])))
    have h2 : 0 ≤ (1 - c) * ∑ i, (wS i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    linarith
  have hpsi_U : ∀ i ∈ U,
      (posPart (b - WS - ∑ j, D.A i j * wU j)) ^ 2 -
        (posPart (b - WS - ∑ j, D.A i j * wU j - c * wU i)) ^ 2 ≤
      (posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2 := by
    intro i hi
    have hwi : wU i = w i := by simp [wU, hi]
    rw [hwi]
    apply hpsi_mono _ _ (w i) (hw_pos i).le
    have hle : ∑ j, D.A i j * w j - ∑ j, D.A i j * wU j ≤ WS := by
      have heq : ∑ j, D.A i j * w j - ∑ j, D.A i j * wU j = ∑ j, D.A i j * wS j := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _
        have hj : j ∈ U ∨ j ∈ S := Finset.mem_union.mp (hun ▸ Finset.mem_univ j)
        rcases hj with h | h
        · simp [wU, wS, h, Finset.disjoint_left.mp hdisj h]
        · simp [wU, wS, h, Finset.disjoint_right.mp hdisj h]
      rw [heq]
      exact Finset.sum_le_sum (fun j _ => mul_le_of_le_one_left
        (by dsimp only [wS]; split_ifs <;> linarith [hw_pos j]) (D.A_le_one i j))
    linarith
  have hpsi_S : ∀ v ∈ S,
      (posPart (b - ∑ j, D.A v j * wS j)) ^ 2 -
        (posPart (b - ∑ j, D.A v j * wS j - c * wS v)) ^ 2 -
      ((posPart (b - ∑ j, D.A v j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A v j * w j - c * w v)) ^ 2) ≤
      2 * c * w v * (∑ u ∈ U, D.A v u * w u) := by
    intro v hv
    have hwv : wS v = w v := by simp [wS, hv]
    rw [hwv]
    have hdiff : ∑ j, D.A v j * w j - ∑ j, D.A v j * wS j = ∑ u ∈ U, D.A v u * w u := by
      rw [← Finset.sum_sub_distrib]
      have : ∀ j, D.A v j * w j - D.A v j * wS j = if j ∈ U then D.A v j * w j else 0 := by
        intro j; have hj : j ∈ U ∨ j ∈ S := Finset.mem_union.mp (hun ▸ Finset.mem_univ j)
        rcases hj with h | h
        · simp [wS, h, Finset.disjoint_left.mp hdisj h]
        · simp [wS, h, Finset.disjoint_right.mp hdisj h]
      simp_rw [this, Finset.sum_ite_mem, Finset.univ_inter]
    have hnn : 0 ≤ ∑ u ∈ U, D.A v u * w u :=
      Finset.sum_nonneg (fun u _ => mul_nonneg (D.A_nonneg v u) (hw_pos u).le)
    have hlip := hpsi_lip (b - ∑ j, D.A v j * w j) (b - ∑ j, D.A v j * wS j) (w v)
      (hw_pos v).le (by linarith)
    rw [show b - ∑ j, D.A v j * wS j - (b - ∑ j, D.A v j * w j) =
        ∑ u ∈ U, D.A v u * w u by linarith] at hlip
    exact hlip
  have hS_sum_clip : (∑ v ∈ S, ((posPart (b - ∑ j, D.A v j * wS j)) ^ 2 -
        (posPart (b - ∑ j, D.A v j * wS j - c * wS v)) ^ 2)) -
      (∑ v ∈ S, ((posPart (b - ∑ j, D.A v j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A v j * w j - c * w v)) ^ 2)) ≤ 2 * c * R := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ v ∈ S, (((posPart (b - ∑ j, D.A v j * wS j)) ^ 2 -
            (posPart (b - ∑ j, D.A v j * wS j - c * wS v)) ^ 2) -
          ((posPart (b - ∑ j, D.A v j * w j)) ^ 2 -
            (posPart (b - ∑ j, D.A v j * w j - c * w v)) ^ 2))
        ≤ ∑ v ∈ S, 2 * c * w v * (∑ u ∈ U, D.A v u * w u) := Finset.sum_le_sum hpsi_S
      _ = 2 * c * R := by
            dsimp only [R]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
            rw [mul_assoc, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun u _ => by ring
  have hU_sum_clip_eq : ∀ b' : ℝ,
      ∑ i, ((posPart (b' - ∑ j, D.A i j * wU j)) ^ 2 -
        (posPart (b' - ∑ j, D.A i j * wU j - c * wU i)) ^ 2) =
      ∑ i ∈ U, ((posPart (b' - ∑ j, D.A i j * wU j)) ^ 2 -
        (posPart (b' - ∑ j, D.A i j * wU j - c * wU i)) ^ 2) := by
    intro b'; symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simp [wU, hi]
  have hS_sum_clip_eq : ∀ b' : ℝ,
      ∑ i, ((posPart (b' - ∑ j, D.A i j * wS j)) ^ 2 -
        (posPart (b' - ∑ j, D.A i j * wS j - c * wS i)) ^ 2) =
      ∑ i ∈ S, ((posPart (b' - ∑ j, D.A i j * wS j)) ^ 2 -
        (posPart (b' - ∑ j, D.A i j * wS j - c * wS i)) ^ 2) := by
    intro b'; symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simp [wS, hi]
  have hall_clip_split : ∑ i, ((posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2) =
      (∑ i ∈ U, ((posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2)) +
      (∑ i ∈ S, ((posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2)) := by
    rw [← Finset.sum_union hdisj, hun]
  by_cases hb_le : b ≤ WS
  · -- Case 1: `b ≤ WS`. Compare against `Φ_c(wS; b) > 0`.
    have hposS := hproper S hS_ne hS_lt wS b
      (fun i => by dsimp only [wS]; split_ifs <;> linarith [hw_pos i])
      (fun i hi => by simp [wS, hi]) hwS_sum_pos hb0 hb_le
    have hU_nn : 0 ≤ ∑ i ∈ U, ((posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
        (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2) := by
      apply Finset.sum_nonneg; intro i _
      have hge : posPart (b - ∑ j, D.A i j * w j - c * w i) ≤
          posPart (b - ∑ j, D.A i j * w j) :=
        max_le_max_left 0 (by nlinarith [hw_pos i])
      have hnn : 0 ≤ posPart (b - ∑ j, D.A i j * w j - c * w i) := le_max_left 0 _
      nlinarith
    unfold phiC at hzero hposS; dsimp only at hzero hposS
    rw [← Finset.sum_sub_distrib] at hzero hposS
    rw [hS_sum_clip_eq b] at hposS
    have hF_ineq : (D.Fquad w + (1 - c) * ∑ i, (w i) ^ 2) / m ≥
        (D.Fquad wS + (1 - c) * ∑ i, (wS i) ^ 2) / m + 2 * G / m := by
      rw [hF_split, hsq_split]
      have hsub : (D.Fquad wU + D.Fquad wS + 2 * G + (1 - c) * (∑ i, (wU i) ^ 2 + ∑ i, (wS i) ^ 2)) -
          (D.Fquad wS + (1 - c) * ∑ i, (wS i) ^ 2 + 2 * G) = D.Fquad wU + (1 - c) * ∑ i, (wU i) ^ 2 := by ring
      have : (D.Fquad wU + D.Fquad wS + 2 * G + (1 - c) * (∑ i, (wU i) ^ 2 + ∑ i, (wS i) ^ 2)) / m -
          ((D.Fquad wS + (1 - c) * ∑ i, (wS i) ^ 2) / m + 2 * G / m) =
          (D.Fquad wU + (1 - c) * ∑ i, (wU i) ^ 2) / m := by field_simp; ring
      have hnn := div_nonneg hDU_nn hm_pos.le
      linarith only [this, hnn]
    have hmain : 2 * G / m < 2 * c * R := by
      linarith [hzero, hposS, hall_clip_split, hU_nn, hS_sum_clip, hF_ineq]
    have := mul_lt_mul_of_pos_left hmain (div_pos hm_pos (by norm_num : (0 : ℝ) < 2))
    have h1 : m / 2 * (2 * G / m) = G := by field_simp
    have h2 : m / 2 * (2 * c * R) = M * R := by dsimp only [M]; ring
    linarith
  · -- Case 2: `b > WS`. Compare against `Φ_c(wU; b - WS) > 0`!
    push Not at hb_le
    have hposU := hproper U hU_ne hU_lt wU (b - WS)
      (fun i => by dsimp only [wU]; split_ifs <;> linarith [hw_pos i])
      (fun i hi => by simp [wU, hi]) hwU_sum_pos (by linarith) (by linarith)
    -- On `S`, compare `(b - (AwS)_v)_+^2 - ((b - (AwS)_v - c w_v)_+)^2` with
    -- `c * (2 b w_v - c w_v^2 - 2 w_v (AwS)_v)`!
    have hS_lower : ∑ v ∈ S, ((posPart (b - ∑ j, D.A v j * wS j)) ^ 2 -
        (posPart (b - ∑ j, D.A v j * wS j - c * wS v)) ^ 2) ≥
        c * (2 * b * WS - c * ∑ v ∈ S, (w v) ^ 2 - 2 * ∑ v ∈ S, w v * ∑ j, D.A v j * wS j) := by
      have hrhs : c * (2 * b * WS - c * ∑ v ∈ S, (w v) ^ 2 -
          2 * ∑ v ∈ S, w v * ∑ j, D.A v j * wS j) =
          ∑ v ∈ S, c * (2 * (b - ∑ j, D.A v j * wS j) * w v - c * (w v) ^ 2) := by
        have hWS_eq : WS = ∑ v ∈ S, w v := by
          dsimp only [WS]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [wS, hi])]
          exact Finset.sum_congr rfl fun v hv => by simp [wS, hv]
        rw [hWS_eq]
        have : ∀ v ∈ S, c * (2 * (b - ∑ j, D.A v j * wS j) * w v - c * (w v) ^ 2) =
            (2 * c * b) * w v - c ^ 2 * (w v) ^ 2 - (2 * c) * (w v * ∑ j, D.A v j * wS j) :=
          fun v _ => by ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      rw [hrhs]
      apply Finset.sum_le_sum; intro v hv
      have hwv : wS v = w v := by simp [wS, hv]
      rw [hwv]
      have hsq : ∀ (r w0 : ℝ), 0 ≤ w0 →
          c * (2 * r * w0 - c * w0 ^ 2) ≤ (posPart r) ^ 2 - (posPart (r - c * w0)) ^ 2 := by
        intro r w0 hw0
        have hcw_nn : 0 ≤ c * w0 := mul_nonneg hc0.le hw0
        dsimp only [posPart]
        by_cases h1 : r ≤ 0
        · simp only [max_eq_left h1, max_eq_left (show r - c * w0 ≤ 0 by linarith)]; nlinarith
        · push Not at h1
          by_cases h2 : r ≤ c * w0
          · simp only [max_eq_right h1.le, max_eq_left (show r - c * w0 ≤ 0 by linarith)]
            nlinarith [sq_nonneg (r - c * w0)]
          · push Not at h2
            simp only [max_eq_right h1.le, max_eq_right (show 0 ≤ r - c * w0 by linarith)]
            ring_nf; rfl
      have := hsq (b - ∑ j, D.A v j * wS j) (w v) (hw_pos v).le
      linarith
    have hS_wsq : ∑ i, (wS i) ^ 2 = ∑ v ∈ S, (w v) ^ 2 := sum_ind_sq S w
    have hS_sum_AwS : 2 * ∑ v ∈ S, w v * ∑ j, D.A v j * wS j = WS ^ 2 - ∑ v ∈ S, (w v) ^ 2 - D.Fquad wS := by
      have hFq := D.Fquad_eq wS
      have hs1 : ∑ i, wS i = WS := rfl
      have hs3 : ∑ i, ∑ j, D.A i j * wS i * wS j = ∑ v ∈ S, w v * ∑ j, D.A v j * wS j :=
        sum_ind_A_mul D S w
      rw [hs1, hS_wsq, hs3] at hFq; linarith only [hFq]
    have hS_comb : (∑ v ∈ S, ((posPart (b - ∑ j, D.A v j * wS j)) ^ 2 -
        (posPart (b - ∑ j, D.A v j * wS j - c * wS v)) ^ 2)) +
        (D.Fquad wS + (1 - c) * ∑ i, (wS i) ^ 2) / m ≥
        c * (2 * b * WS - WS ^ 2) := by
      rw [hS_wsq]
      exact cut_case2_alg hm_pos hc0 hc1
        (Fquad_nonneg_of_nn D fun i => by dsimp only [wS]; by_cases hi : i ∈ S <;> simp [hi, (hw_pos i).le])
        (Finset.sum_nonneg fun v _ => sq_nonneg _)
        hS_sum_AwS hS_lower
    have hU_clip_le : ∑ i ∈ U, ((posPart (b - WS - ∑ j, D.A i j * wU j)) ^ 2 -
        (posPart (b - WS - ∑ j, D.A i j * wU j - c * wU i)) ^ 2) ≤
        ∑ i ∈ U, ((posPart (b - ∑ j, D.A i j * w j)) ^ 2 -
          (posPart (b - ∑ j, D.A i j * w j - c * w i)) ^ 2) :=
      Finset.sum_le_sum hpsi_U
    unfold phiC at hzero hposU; dsimp only at hzero hposU
    rw [← Finset.sum_sub_distrib] at hzero hposU
    rw [hU_sum_clip_eq (b - WS)] at hposU
    have hF_eq : (D.Fquad w + (1 - c) * ∑ i, (w i) ^ 2) / m =
        (D.Fquad wU + (1 - c) * ∑ i, (wU i) ^ 2) / m +
        (D.Fquad wS + (1 - c) * ∑ i, (wS i) ^ 2) / m + 2 * G / m := by
      rw [hF_split, hsq_split]; ring
    have hmain : 2 * G / m < 2 * c * R := by
      have hcb : c * (b - WS) ^ 2 + c * (2 * b * WS - WS ^ 2) = c * b ^ 2 := by ring
      linarith [hzero, hposU, hall_clip_split, hU_clip_le, hS_sum_clip, hS_comb, hF_eq, hcb]
    have := mul_lt_mul_of_pos_left hmain (div_pos hm_pos (by norm_num : (0 : ℝ) < 2))
    have h1 : m / 2 * (2 * G / m) = G := by field_simp
    have h2 : m / 2 * (2 * c * R) = M * R := by dsimp only [M]; ring
    linarith

/-- **Turn 44 §1.1 `(1.2)–(1.3)` Exact Path-Averaging Theorem (with `TriangleFree`)**:
At a minimum-order onset with `D.TriangleFree`, every `i` has `O_i` nonempty and `O_iᶜ` nonempty
(since `i ∈ O_iᶜ`), so averaging `(1.2)` over `S = O_i` with weights `w_i` gives:
`(M - 1) * P_2 > H_1` AND `1 < M`! -/
theorem two_cap_cut_mc_gt_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (htf : D.TriangleFree) (q c : ℝ) (_hq : 3 ≤ q) (_hc0 : 0 < c)
    (w : V → ℝ) (hw_pos : ∀ i, 0 < w i)
    (hcuts : ∀ U S : Finset V, Disjoint U S → U ∪ S = Finset.univ →
      U.Nonempty → S.Nonempty →
      q * (q - 2) * c * (∑ v ∈ S, ∑ u ∈ U, D.A v u * w v * w u) >
        ∑ u ∈ U, ∑ v ∈ S, D.F u v * w u * w v)
    (hne_out : ∀ i, (D.outN i).Nonempty) :
    let M := q * (q - 2) * c
    let P2 := ∑ i, ∑ v ∈ D.outN i, ∑ u ∈ D.gapN i, D.A v u * w i * w v * w u
    let H1 := ∑ i, ∑ v ∈ D.outN i, ∑ u ∈ D.gapN i, D.F v u * w i * w v * w u
    (M - 1) * P2 > H1 ∧ 1 < M := by
  intro M P2 H1
  have hrow : ∀ i, M * (∑ v ∈ D.outN i, ∑ u ∈ D.gapN i, D.A v u * w v * w u) >
      (∑ u ∈ D.inN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) +
      (∑ u ∈ D.gapN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) := by
    intro i
    have hcomp_ne : (D.outN i)ᶜ.Nonempty := ⟨i, Finset.mem_compl.mpr (by
      simp [OrientedDigraph.outN, D.loopless])⟩
    have hcut := hcuts (D.outN i)ᶜ (D.outN i) disjoint_compl_left
      (by rw [Finset.union_comm]; exact Finset.union_compl (D.outN i))
      hcomp_ne (hne_out i)
    have hR : ∑ v ∈ D.outN i, ∑ u ∈ (D.outN i)ᶜ, D.A v u * w v * w u =
        ∑ v ∈ D.outN i, ∑ u ∈ D.gapN i, D.A v u * w v * w u := by
      apply Finset.sum_congr rfl; intro v hv
      have hv_out := D.mem_outN_iff.mp hv
      symm; apply Finset.sum_subset
      · intro u hu; exact Finset.mem_compl.mpr
          (Finset.disjoint_right.mp (D.outN_disjoint_gapN i) hu)
      · intro u hu hnot
        have hu_not_out : D.adj i u = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          exact (Finset.mem_compl.mp hu) (D.mem_outN_iff.mpr hc)
        have hvu : D.adj v u = false := by
          by_cases hiu : i = u
          · subst hiu; exact D.oriented i v hv_out
          · by_cases hui : D.adj u i = true
            · by_contra hvu_t; simp only [Bool.not_eq_false] at hvu_t
              have := htf i v u hv_out hvu_t; rw [this] at hui; cases hui
            · simp only [Bool.not_eq_true] at hui
              exact absurd (D.mem_gapN_iff.mpr ⟨hiu, hu_not_out, hui⟩) hnot
        simp [OrientedDigraph.A, hvu]
    have hG : ∑ u ∈ (D.outN i)ᶜ, ∑ v ∈ D.outN i, D.F u v * w u * w v =
        (∑ u ∈ D.inN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) +
        (∑ u ∈ D.gapN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) := by
      have hdisj : Disjoint (D.inN i) (D.gapN i) := D.inN_disjoint_gapN i
      have hsub : D.inN i ∪ D.gapN i ⊆ (D.outN i)ᶜ := by
        intro u hu; rw [Finset.mem_compl]
        rcases Finset.mem_union.mp hu with h | h
        · exact Finset.disjoint_right.mp (D.outN_disjoint_inN i) h
        · exact Finset.disjoint_right.mp (D.outN_disjoint_gapN i) h
      rw [← Finset.sum_union hdisj]
      symm; apply Finset.sum_subset hsub
      intro u hu hnot
      have hu_eq : u = i := by
        by_contra hne
        have hu_no : D.adj i u = false := by
          by_contra hc; simp only [Bool.not_eq_false] at hc
          exact (Finset.mem_compl.mp hu) (D.mem_outN_iff.mpr hc)
        by_cases hui : D.adj u i = true
        · exact hnot (Finset.mem_union_left _ (D.mem_inN_iff.mpr hui))
        · simp only [Bool.not_eq_true] at hui
          exact hnot (Finset.mem_union_right _
            (D.mem_gapN_iff.mpr ⟨Ne.symm hne, hu_no, hui⟩))
      rw [hu_eq]
      exact Finset.sum_eq_zero (fun v hv => by
        have hF0 : D.F i v = 0 := by simp [OrientedDigraph.F, D.mem_outN_iff.mp hv]
        simp [hF0])
    rw [hR, hG] at hcut; exact hcut
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ =>
    mul_lt_mul_of_pos_left (hrow i) (hw_pos i))
  have hlhs : ∑ i, w i * (M * ∑ v ∈ D.outN i, ∑ u ∈ D.gapN i, D.A v u * w v * w u) = M * P2 := by
    dsimp only [P2]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    rw [← mul_assoc, mul_comm (w i) M, mul_assoc]; congr 1
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  have hP2_eq : ∑ i, w i * (∑ u ∈ D.inN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) = P2 := by
    -- Double-count directed 2-paths `u → i → v` with `F u v = 1`:
    have hlhs' : ∑ i, w i * (∑ u ∈ D.inN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) =
        ∑ u, ∑ i, ∑ v, D.A u i * D.A i v * D.F u v * w u * w i * w v := by
      calc ∑ i, w i * (∑ u ∈ D.inN i, ∑ v ∈ D.outN i, D.F u v * w u * w v)
          = ∑ i, ∑ u, ∑ v, D.A u i * D.A i v * D.F u v * w u * w i * w v := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum]
              have h1 : ∀ u, ∑ v ∈ D.outN i, D.F u v * w u * w v =
                  ∑ v, D.A i v * D.F u v * w u * w v := by
                intro u; simp only [OrientedDigraph.outN, Finset.sum_filter, OrientedDigraph.A]
                congr 1; ext v; split_ifs <;> ring
              simp_rw [h1, OrientedDigraph.inN, Finset.sum_filter, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro u _
              simp only [OrientedDigraph.A]; split_ifs
              · apply Finset.sum_congr rfl; intro v _; ring
              · symm; exact Finset.sum_eq_zero (fun v _ => by ring)
        _ = ∑ u, ∑ i, ∑ v, D.A u i * D.A i v * D.F u v * w u * w i * w v := Finset.sum_comm
    have hrhs' : P2 = ∑ u, ∑ i, ∑ v, D.A u i * D.A i v * D.F u v * w u * w i * w v := by
      dsimp only [P2]
      apply Finset.sum_congr rfl; intro u _
      have h1 : ∀ i, ∑ v ∈ D.gapN u, D.A i v * w u * w i * w v =
          ∑ v, D.A i v * D.F u v * w u * w i * w v := by
        intro i; simp only [OrientedDigraph.gapN, Finset.sum_filter, OrientedDigraph.F]
        congr 1; ext v; split_ifs <;> ring
      simp_rw [h1, OrientedDigraph.outN, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro i _
      simp only [OrientedDigraph.A]; split_ifs
      · apply Finset.sum_congr rfl; intro v _; ring
      · symm; exact Finset.sum_eq_zero (fun v _ => by ring)
    rw [hlhs', hrhs']
  have hH1_eq : ∑ i, w i * (∑ u ∈ D.gapN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) = H1 := by
    dsimp only [H1]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro u _
    rw [D.F_symm u v]; ring
  have hsplit : ∑ i, w i * ((∑ u ∈ D.inN i, ∑ v ∈ D.outN i, D.F u v * w u * w v) +
      (∑ u ∈ D.gapN i, ∑ v ∈ D.outN i, D.F u v * w u * w v)) = P2 + H1 := by
    simp_rw [mul_add, Finset.sum_add_distrib, hP2_eq, hH1_eq]
  have hsub : (M - 1) * P2 > H1 := by linarith [hsum, hlhs, hsplit]
  have hP2_nn : 0 ≤ P2 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun u _ => mul_nonneg (mul_nonneg (mul_nonneg (D.A_nonneg v u)
      (hw_pos i).le) (hw_pos v).le) (hw_pos u).le)))
  have hH1_nn : 0 ≤ H1 := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun v _ =>
    Finset.sum_nonneg (fun u _ => mul_nonneg (mul_nonneg (mul_nonneg (D.F_nonneg v u)
      (hw_pos i).le) (hw_pos v).le) (hw_pos u).le)))
  have hM_gt : 1 < M := by nlinarith
  exact ⟨hsub, hM_gt⟩

/-- **Turn 42 §5.3 `(27)` Two-Cap Density Bound**:
At a two-cap stationary point `(1.1)` with max out/in-degrees `Δ_+, Δ_-`,
`(n - c - Δ_+)(n - c - Δ_-) ≤ γ Δ_+ Δ_-`,
which immediately forces `n < q * max(Δ_+, Δ_-) + 1` (excluding all doubly regular graphs
with `n ≥ q d + 1`)! -/
theorem two_cap_density_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (D : OrientedDigraph V) (q c : ℝ) (hq : 3 ≤ q) (hc0 : 0 < c) (hc1 : c < 1)
    (w l d s t : V → ℝ) (b : ℝ) (Δp Δm : ℝ)
    (hΔp_nn : 0 ≤ Δp) (hΔm_nn : 0 ≤ Δm)
    (hΔp : ∀ i, (D.outN i).card ≤ Δp) (hΔm : ∀ i, (D.inN i).card ≤ Δm)
    (hw_pos : ∀ i, 0 < w i) (hl : ∀ i, 0 ≤ l i) (hd : ∀ i, 0 ≤ d i)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hsum_ld : ∀ i, l i + d i = w i)
    (hls : ∀ i, l i * s i = 0) (hdt : ∀ i, d i * t i = 0) (hst : ∀ i, s i * t i = 0)
    (hl_sum : ∑ i, l i = b)
    (hrow : ∀ i, b - ∑ j, D.A i j * w j = c * l i - s i + t i)
    (hstat : ∀ i, (∑ j, D.F i j * w j) + (1 - c) * w i =
      q * (q - 2) * c * ((∑ j, D.A j i * l j) - t i)) :
    let n : ℝ := Fintype.card V
    let γ := 1 + q * (q - 2) * c
    (n - c - Δp) * (n - c - Δm) ≤ γ * Δp * Δm ∧
    n < q * max Δp Δm + 1 := by
  intro n γ
  set m := q * (q - 2)
  set M := m * c
  have hm_pos : 0 < m := by dsimp only [m]; nlinarith
  have hM_pos : 0 < M := mul_pos hm_pos hc0
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith
  have hγ_lt : γ < (q - 1) ^ 2 := by
    dsimp only [γ]; nlinarith
  set W := ∑ i, w i
  have hW_pos : 0 < W := Finset.sum_pos (fun i _ => hw_pos i) Finset.univ_nonempty
  rcases two_cap_reversal_identity D q c hq hc0 hc1 w l d s t b hl hd hs ht hsum_ld
      hls hdt hst hl_sum hrow hstat with ⟨hd_sum, hrow_rev, hstat_rev, _, _⟩
  set z := fun i => γ * l i + d i
  set b' := W - b
  have hb_nn : 0 ≤ b := by rw [← hl_sum]; exact Finset.sum_nonneg (fun i _ => hl i)
  have hb'_nn : 0 ≤ b' := by rw [← hd_sum]; exact Finset.sum_nonneg (fun i _ => hd i)
  have hz_sum : ∑ i, z i = W + M * b := by
    dsimp only [z, γ]
    calc ∑ i, ((1 + M) * l i + d i)
        = ∑ i, (l i + d i) + M * ∑ i, l i := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            congr 1; ext i; ring
      _ = W + M * b := by
            rw [Finset.sum_congr rfl (fun i _ => hsum_ld i), hl_sum]
  -- Sum forward stationarity over `i`: `(D w)_i = M ((Aᵀ l)_i - t_i)`.
  have hsum_fwd : (n - c) * W - (∑ i, ((D.outN i).card : ℝ) * w i) -
      (∑ i, ((D.inN i).card : ℝ) * w i) ≤ M * (Δp * b - ∑ i, t i) := by
    have hFsum : ∑ i, ∑ j, D.F i j * w j =
        (n - 1) * W - (∑ i, ((D.outN i).card : ℝ) * w i) - (∑ i, ((D.inN i).card : ℝ) * w i) := by
      have h1 : ∀ i, ∑ j, D.F i j * w j =
          W - w i - ∑ j, D.A i j * w j - ∑ j, D.A j i * w j := by
        intro i; have hp := D.partition_sum w i
        rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul] at hp; linarith
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      simp_rw [Finset.sum_sub_distrib]
      have hcard : ∑ _i : V, W = n * W := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hA1 : ∑ i, ∑ j, D.A i j * w j = ∑ j, ((D.inN j).card : ℝ) * w j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul]
        congr 1; simp [OrientedDigraph.A, OrientedDigraph.inN]
      have hA2 : ∑ i, ∑ j, D.A j i * w j = ∑ j, ((D.outN j).card : ℝ) * w j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul]
        congr 1; simp [OrientedDigraph.A, OrientedDigraph.outN]
      rw [hcard, hA1, hA2]; ring
    have hAl : ∑ i, ∑ j, D.A j i * l j ≤ Δp * b := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, D.A j i * l j
          = ∑ j, ((D.outN j).card : ℝ) * l j := by
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.sum_mul]; congr 1
              simp [OrientedDigraph.A, OrientedDigraph.outN]
        _ ≤ ∑ j, Δp * l j := Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_right (hΔp j) (hl j))
        _ = Δp * b := by rw [← Finset.mul_sum, hl_sum]
    have hss := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hstat i)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hss
    rw [hFsum] at hss
    change _ + (1 - c) * W = M * ((∑ i, ∑ j, D.A j i * l j) - ∑ i, t i) at hss
    nlinarith
  have hsum_rev : (n - c) * (W + M * b) - (∑ i, ((D.outN i).card : ℝ) * z i) -
      (∑ i, ((D.inN i).card : ℝ) * z i) ≤ M * (Δm * b' - ∑ i, s i) := by
    have hFsum : ∑ i, ∑ j, D.F i j * z j =
        (n - 1) * (∑ i, z i) - (∑ i, ((D.outN i).card : ℝ) * z i) -
        (∑ i, ((D.inN i).card : ℝ) * z i) := by
      have h1 : ∀ i, ∑ j, D.F i j * z j =
          (∑ j, z j) - z i - ∑ j, D.A i j * z j - ∑ j, D.A j i * z j := by
        intro i; have hp := D.partition_sum z i
        rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul] at hp; linarith
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      simp_rw [Finset.sum_sub_distrib]
      have hcard : ∑ _i : V, (∑ j, z j) = n * (∑ j, z j) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hA1 : ∑ i, ∑ j, D.A i j * z j = ∑ j, ((D.inN j).card : ℝ) * z j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul]; congr 1
        simp [OrientedDigraph.A, OrientedDigraph.inN]
      have hA2 : ∑ i, ∑ j, D.A j i * z j = ∑ j, ((D.outN j).card : ℝ) * z j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [← Finset.sum_mul]; congr 1
        simp [OrientedDigraph.A, OrientedDigraph.outN]
      rw [hcard, hA1, hA2]; ring
    have hAd : ∑ i, ∑ j, D.A i j * d j ≤ Δm * b' := by
      rw [Finset.sum_comm]
      calc ∑ j, ∑ i, D.A i j * d j
          = ∑ j, ((D.inN j).card : ℝ) * d j := by
              apply Finset.sum_congr rfl; intro j _
              rw [← Finset.sum_mul]; congr 1
              simp [OrientedDigraph.A, OrientedDigraph.inN]
        _ ≤ ∑ j, Δm * d j := Finset.sum_le_sum (fun j _ =>
              mul_le_mul_of_nonneg_right (hΔm j) (hd j))
        _ = Δm * b' := by rw [← Finset.mul_sum, hd_sum]
    have hss := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hstat_rev i)
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hss
    rw [hFsum, hz_sum] at hss
    nlinarith
  have h1 : (n - c - Δp - Δm) * W ≤ M * Δp * b := by
    have hb1 : ∑ i, ((D.outN i).card : ℝ) * w i ≤ Δp * W := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hΔp i) (hw_pos i).le)
    have hb2 : ∑ i, ((D.inN i).card : ℝ) * w i ≤ Δm * W := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hΔm i) (hw_pos i).le)
    have ht_nn : 0 ≤ ∑ i, t i := Finset.sum_nonneg (fun i _ => ht i)
    nlinarith
  have h2 : (n - c - Δp - Δm) * (W + M * b) ≤ M * Δm * (W - b) := by
    have hz_nn : ∀ i, 0 ≤ z i := fun i => add_nonneg (mul_nonneg hγ_pos.le (hl i)) (hd i)
    have hb1 : ∑ i, ((D.outN i).card : ℝ) * z i ≤ Δp * (W + M * b) := by
      rw [← hz_sum, Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hΔp i) (hz_nn i))
    have hb2 : ∑ i, ((D.inN i).card : ℝ) * z i ≤ Δm * (W + M * b) := by
      rw [← hz_sum, Finset.mul_sum]; exact Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hΔm i) (hz_nn i))
    have hs_nn : 0 ≤ ∑ i, s i := Finset.sum_nonneg (fun i _ => hs i)
    nlinarith
  set H0 := n - c - Δp - Δm
  have hdens : (n - c - Δp) * (n - c - Δm) ≤ γ * Δp * Δm := by
    by_cases hH : 0 < H0
    · -- Combine `H0 W ≤ M Δp b` and `(H0 + Δm) M b ≤ M Δm W - H0 W`:
      have hr1 : H0 ≤ M * Δp * (b / W) := by
        rw [mul_div_assoc', le_div_iff₀ hW_pos]; exact h1
      have hr2 : (H0 + Δm) * (M * (b / W)) ≤ M * Δm - H0 := by
        have h2' : H0 * (W + M * b) ≤ M * Δm * (W - b) := h2
        have hd' := div_le_div_of_nonneg_right h2' hW_pos.le
        have hL : H0 * (W + M * b) / W = H0 + H0 * M * (b / W) := by field_simp
        have hR : M * Δm * (W - b) / W = M * Δm - Δm * M * (b / W) := by field_simp
        linarith
      -- Multiply `hr1` by `H0 + Δm > 0` and chain with `hr2`:
      have hmul := mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ H0 + Δm)
      have hkey : H0 * (H0 + Δm) ≤ Δp * (M * Δm - H0) := by
        have h1 : (H0 + Δm) * H0 ≤ (H0 + Δm) * (M * Δp * (b / W)) := mul_le_mul_of_nonneg_left hr1 (by linarith)
        have h2 : (H0 + Δm) * (M * Δp * (b / W)) = Δp * (M * (H0 + Δm) * (b / W)) := by ring
        have h3 : M * (H0 + Δm) * (b / W) ≤ M * Δm - H0 := by linarith [hr2]
        have h4 : Δp * (M * (H0 + Δm) * (b / W)) ≤ Δp * (M * Δm - H0) := mul_le_mul_of_nonneg_left h3 hΔp_nn
        linarith
      have hfinal : (H0 + Δm) * (H0 + Δp) ≤ (1 + M) * Δp * Δm := by linarith
      have hL : H0 + Δm = n - c - Δp := by dsimp only [H0]; ring
      have hR : H0 + Δp = n - c - Δm := by dsimp only [H0]; ring
      rw [hL, hR] at hfinal; exact hfinal
    · push Not at hH
      have h1' : n - c - Δp ≤ Δm := by dsimp only [H0] at hH; linarith
      have h2' : n - c - Δm ≤ Δp := by dsimp only [H0] at hH; linarith
      by_cases hp_neg : n - c - Δp ≤ 0
      · by_cases hm_neg : n - c - Δm ≤ 0
        · have hn_gt_c : c < n := by
            have hn1 : (1 : ℝ) ≤ n := by
              have hpos : 1 ≤ Fintype.card V := Fintype.card_pos (α := V)
              change (1 : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast hpos
            linarith
          have h1'' : -(n - c - Δp) ≤ Δp := by linarith
          have h2'' : -(n - c - Δm) ≤ Δm := by linarith
          have hprod : (-(n - c - Δp)) * (-(n - c - Δm)) ≤ Δp * Δm :=
            mul_le_mul h1'' h2'' (by linarith) hΔp_nn
          have : (n - c - Δp) * (n - c - Δm) ≤ Δp * Δm := by linarith
          have hgam : 1 ≤ γ := by dsimp only [γ]; linarith
          have hmul : Δp * Δm ≤ γ * (Δp * Δm) := le_mul_of_one_le_left (mul_nonneg hΔp_nn hΔm_nn) hgam
          linarith
        · push Not at hm_neg
          have hle0 : (n - c - Δp) * (n - c - Δm) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hp_neg hm_neg.le
          have hnn : 0 ≤ γ * Δp * Δm := mul_nonneg (mul_nonneg (by linarith) hΔp_nn) hΔm_nn
          linarith
      · push Not at hp_neg
        by_cases hm_neg : n - c - Δm ≤ 0
        · have hle0 : (n - c - Δp) * (n - c - Δm) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_neg.le hm_neg
          have hnn : 0 ≤ γ * Δp * Δm := mul_nonneg (mul_nonneg (by linarith) hΔp_nn) hΔm_nn
          linarith
        · push Not at hm_neg
          have hprod : (n - c - Δp) * (n - c - Δm) ≤ Δm * Δp := mul_le_mul h1' h2' hm_neg.le hΔm_nn
          have hgam : 1 ≤ γ := by dsimp only [γ]; linarith
          have hmul : Δp * Δm ≤ γ * (Δp * Δm) := le_mul_of_one_le_left (mul_nonneg hΔp_nn hΔm_nn) hgam
          linarith
  have hmax_lt : n < q * max Δp Δm + 1 := by
    by_contra hge; push Not at hge
    set Δ := max Δp Δm
    have hΔ_nn : 0 ≤ Δ := le_trans hΔp_nn (le_max_left _ _)
    have hp_le : Δp ≤ Δ := le_max_left _ _
    have hm_le : Δm ≤ Δ := le_max_right _ _
    have h1' : n - c - Δ ≤ n - c - Δp := by linarith
    have h2' : n - c - Δ ≤ n - c - Δm := by linarith
    have hbase : (q - 1) * Δ < n - c - Δ := by linarith
    have hsq_lt : (n - c - Δ) ^ 2 ≤ (n - c - Δp) * (n - c - Δm) := by
      have hpos : 0 ≤ n - c - Δ := by nlinarith
      exact sq (n - c - Δ) ▸ mul_le_mul h1' h2' hpos (by linarith)
    have hgam_le : γ * Δp * Δm ≤ γ * Δ ^ 2 := by
      have hmul := mul_le_mul hp_le hm_le hΔm_nn hΔ_nn
      calc γ * Δp * Δm = γ * (Δp * Δm) := by ring
        _ ≤ γ * (Δ * Δ) := mul_le_mul_of_nonneg_left hmul (by linarith)
        _ = γ * Δ ^ 2 := by ring
    have hstrict : γ * Δ ^ 2 < (q - 1) ^ 2 * Δ ^ 2 := by
      by_cases hΔ0 : Δ = 0
      · exfalso
        rw [hΔ0] at hsq_lt hgam_le
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos (α := V)
        have hn1 : (1 : ℝ) ≤ n := by change (1 : ℝ) ≤ (Fintype.card V : ℝ); exact_mod_cast hpos
        have hnc : 0 < n - c := by linarith
        have : 0 < (n - c) ^ 2 := sq_pos_of_pos hnc
        linarith
      · have hΔ_pos : 0 < Δ := lt_of_le_of_ne hΔ_nn (Ne.symm hΔ0)
        have hlt : γ < (q - 1) ^ 2 := by dsimp only [γ]; linarith
        have hsq : 0 < Δ ^ 2 := sq_pos_of_pos hΔ_pos
        exact mul_lt_mul_of_pos_right hlt hsq
    have hsq_gt : (q - 1) ^ 2 * Δ ^ 2 < (n - c - Δ) ^ 2 := by
      have hpos : 0 ≤ (q - 1) * Δ := mul_nonneg (by linarith) hΔ_nn
      have : ((q - 1) * Δ) ^ 2 < (n - c - Δ) ^ 2 := sq_lt_sq' (by linarith) hbase
      linarith
    linarith
  exact ⟨hdens, hmax_lt⟩

/-! ### Section 5: Branch 1 Redistributed Deletion & Finite Outregular Exclusion at `q = 3` (Turn 44 §3.1–3.2) -/

/-- **Turn 44 §3.1 `(I2)–(I3)` Exact Redistributed Deletion Theorem**
(using proper-deletion threshold validity `V_{D - i}(x; b) ≥ b^2`, where row `i` is actually
erased — NOT included in the sum!): -/
theorem branch1_redistributed_deletion_exact {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (hq : 3 ≤ q)
    (p : V → ℝ) (hp_pos : ∀ i, 0 < p i)
    (hBp : ∀ i, D.Bmul q p i = 1)
    (hdel : ∀ i : V, ∀ (x : V → ℝ) (b : ℝ), (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b →
      b ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, (posPart (b - q * ∑ l, D.A j l * x l)) ^ 2) +
        (q / (q - 2)) * D.Fquad x)
    (U : Finset V) (hU : 2 ≤ U.card)
    (w : V → ℝ) (hw_nn : ∀ i, 0 ≤ w i) (hw_lt : ∀ i ∈ U, w i < 1)
    (hw_supp : ∀ i, i ∉ U → w i = 0) (hw_sum : ∑ i ∈ U, w i = 1)
    (hw_prop : ∃ α : ℝ, ∀ i ∈ U, w i = α / p i) :
    let h := q - 2
    let k := q - 1
    let P := ∑ i, p i
    let e := 1 - P
    let δp := e * (1 + q * P / h)
    let N : ℝ := (Fintype.card V : ℝ) - 1
    let Vdeg : V → ℝ := fun j => (D.inN j).card
    let g : V → ℝ := fun j => D.BTmul q p j - 1
    let z : V → V → ℝ := fun i j => (if j = i then 1 else 0) - w j
    let a : V → ℝ := fun i => p i / (1 - w i)
    let τ : V → ℝ := fun i => q * (∑ j, Vdeg j * z i j) / N
    let b : V → ℝ := fun i => 1 - a i * τ i
    let x : V → V → ℝ := fun i j => p j - a i * z i j
    let r : V → V → ℝ := fun i j => b i - q * ∑ l, D.A j l * x i l
    let Jstar : V → ℝ := fun i => (r i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (max 0 (-(r i j))) ^ 2
    let Eerr := -2 * ∑ i ∈ U, (w i / p i) * ((k / h) * (∑ j, g j * z i j) + e * τ i)
    ((∀ i ∈ U, 0 ≤ b i) →
      δp * (∑ i ∈ U, (1 - w i) ^ 2 / (p i) ^ 2) + ∑ i ∈ U, Jstar i / (a i) ^ 2 +
        (q ^ 2 / N) * ∑ i ∈ U, (∑ j, Vdeg j * z i j) ^ 2 ≤
      q ^ 2 * ∑ i ∈ U, (∑ j, (∑ l, D.A j l * z i l) ^ 2) +
        (q / h) * ∑ i ∈ U, D.Fquad (z i) + Eerr) ∧
    ((∀ i ∈ U, 0 ≤ b i) →
      δp * (∑ i ∈ U, (1 - w i) / (p i) ^ 2) + ∑ i ∈ U, Jstar i / ((1 - w i) * (a i) ^ 2) +
        (q ^ 2 / N) * ∑ i ∈ U, (∑ j, Vdeg j * z i j) ^ 2 / (1 - w i) ≤
      q ^ 2 * ∑ i ∈ U, (∑ j, (∑ l, D.A j l * z i l) ^ 2) / (1 - w i) +
        (q / h) * ∑ i ∈ U, D.Fquad (z i) / (1 - w i)) := by
  intro h k P e δp N Vdeg g z a τ b x r Jstar Eerr
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hq_pos : 0 < q := by linarith
  have hcard_ge2 : 2 ≤ Fintype.card V := le_trans hU (Finset.card_le_univ U)
  have hN_pos : 0 < N := by
    have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard_ge2
    dsimp only [N]; linarith
  -- Sum of `z i j` over `j` is `0`.
  have hz_sum0 : ∀ i ∈ U, ∑ j, z i j = 0 := by
    intro i _
    dsimp only [z]; rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have : ∑ j, w j = ∑ j ∈ U, w j := by
      symm; apply Finset.sum_subset (Finset.subset_univ _); intro j _ hj; exact hw_supp j hj
    rw [this, hw_sum]; ring
  -- Ordinary excess at `(p, 1)`: `∑ (1 - q (A p)_j)^2 + (q/h) F[p] - 1 = -δp`.
  have hord_p : (∑ j, (1 - q * ∑ l, D.A j l * p l) ^ 2) + (q / h) * D.Fquad p - 1 = -δp := by
    have hrp : ∀ j, 1 - q * ∑ l, D.A j l * p l = p j := by
      intro j; have := hBp j; unfold OrientedDigraph.Bmul at this; linarith
    have hsum_pA : q * ∑ j, ∑ l, D.A j l * p j * p l = P - ∑ j, (p j) ^ 2 := by
      have : ∀ j, p j * (q * ∑ l, D.A j l * p l) = p j * (1 - p j) := by
        intro j; rw [show q * ∑ l, D.A j l * p l = 1 - p j by linarith [hrp j]]
      have hs := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => this j)
      simp_rw [mul_sub, Finset.sum_sub_distrib, mul_one] at hs
      have hsq : ∑ j, p j * p j = ∑ j, (p j) ^ 2 := Finset.sum_congr rfl fun j _ => by ring
      have hL : ∑ j, p j * (q * ∑ l, D.A j l * p l) = q * ∑ j, ∑ l, D.A j l * p j * p l := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        rw [← mul_assoc, mul_comm (p j) q, mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro l _; ring
      rw [hsq, hL] at hs; exact hs
    simp_rw [hrp]; rw [D.Fquad_eq p]
    have h1 : ∑ j, ∑ l, D.A j l * p j * p l = (P - ∑ j, (p j) ^ 2) / q := by
      field_simp [hq_pos.ne']; linarith [hsum_pA]
    rw [h1]; change (∑ j, (p j) ^ 2) + (q / h) * (P ^ 2 - ∑ j, (p j) ^ 2 -
      2 * ((P - ∑ j, (p j) ^ 2) / q)) - 1 = -δp
    dsimp only [δp, e, h]; field_simp [hq_pos.ne', (show q - 2 ≠ 0 by linarith)]; ring
  -- Single-row quadratic expansion!
  have hsingle : ∀ i ∈ U, 0 ≤ b i →
      δp / (a i) ^ 2 + Jstar i / (a i) ^ 2 + (q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2 ≤
      q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) + (q / h) * D.Fquad (z i) +
        (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) := by
    intro i hi hbi
    have h1w_pos : 0 < 1 - w i := by linarith [hw_lt i hi]
    have hai_pos : 0 < a i := div_pos (hp_pos i) h1w_pos
    have hxi_nn : ∀ j, 0 ≤ x i j := by
      intro j; by_cases hji : j = i
      · subst hji; dsimp only [x, z, a]; simp only [ite_true]; field_simp; linarith
      · dsimp only [x, z, a]; simp only [hji, ite_false, zero_sub, mul_neg, sub_neg_eq_add]
        exact add_nonneg (hp_pos j).le (mul_nonneg hai_pos.le (hw_nn j))
    have hxi_zero : x i i = 0 := by
      dsimp only [x, z, a]; simp only [ite_true]; field_simp; ring
    have hdel_i := hdel i (x i) (b i) hxi_nn hxi_zero hbi
    -- Rewrite `∑_{j ≠ i} (posPart (r i j))^2 = ∑_j (r i j)^2 - Jstar i`.
    have hclip_eq : ∑ j ∈ Finset.univ.erase i, (posPart (r i j)) ^ 2 =
        (∑ j, (r i j) ^ 2) - Jstar i := by
      have hsq_pos : ∀ t : ℝ, (posPart t) ^ 2 = t ^ 2 - (max 0 (-t)) ^ 2 := by
        intro t; dsimp only [posPart]
        by_cases ht : 0 ≤ t
        · simp [max_eq_right ht, max_eq_left (by linarith : -t ≤ 0)]
        · push Not at ht; simp [max_eq_left ht.le, max_eq_right (by linarith : 0 ≤ -t)]
      have hs1 : ∑ j ∈ Finset.univ.erase i, (posPart (r i j)) ^ 2 =
          (∑ j ∈ Finset.univ.erase i, (r i j) ^ 2) -
          ∑ j ∈ Finset.univ.erase i, (max 0 (-(r i j))) ^ 2 := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => hsq_pos (r i j))
      have hs2 : ∑ j, (r i j) ^ 2 = (r i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (r i j) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun j => (r i j) ^ 2) (Finset.mem_univ i)).symm
      dsimp only [Jstar]; linarith
    -- Expand ordinary excess `(∑ (r i j)^2) + (q/h) F[x i] - (b i)^2`:
    have hexp : (∑ j, (r i j) ^ 2) + (q / h) * D.Fquad (x i) - (b i) ^ 2 =
        -δp + 2 * a i * ((k / h) * (∑ j, g j * z i j) + e * τ i) +
        (a i) ^ 2 * (q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) +
          (q / h) * D.Fquad (z i) - (q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2) := by
      have hr_exp : ∀ j, r i j = p j + a i * (q * ∑ l, D.A j l * z i l - τ i) := by
        intro j
        have hpj : 1 - q * ∑ l, D.A j l * p l = p j := by
          have := hBp j; unfold OrientedDigraph.Bmul at this; linarith
        dsimp only [r, b, x]
        have : ∑ l, D.A j l * (p l - a i * z i l) =
            (∑ l, D.A j l * p l) - a i * (∑ l, D.A j l * z i l) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (D.A j _), ← Finset.mul_sum]
        rw [this]; linarith
      have hr_sq : ∑ j, (r i j) ^ 2 =
          (∑ j, (p j) ^ 2) +
          2 * a i * (q * (∑ j, p j * ∑ l, D.A j l * z i l) - τ i * P) +
          (a i) ^ 2 * (q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) -
            2 * q * τ i * (∑ j, Vdeg j * z i j) + (N + 1) * (τ i) ^ 2) := by
        have ht : ∀ j, (r i j) ^ 2 =
            (p j) ^ 2 + 2 * a i * (q * (p j * ∑ l, D.A j l * z i l) - τ i * p j) +
            (a i) ^ 2 * (q ^ 2 * (∑ l, D.A j l * z i l) ^ 2 -
              2 * q * τ i * (∑ l, D.A j l * z i l) + (τ i) ^ 2) := by
          intro j; rw [hr_exp j]; ring
        rw [Finset.sum_congr rfl (fun j _ => ht j)]
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hAz_sum : ∑ j, ∑ l, D.A j l * z i l = ∑ l, Vdeg l * z i l := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
          rw [← Finset.sum_mul]; congr 1
          simp [OrientedDigraph.A, OrientedDigraph.inN, Vdeg]
        have hcard : ∑ _j : V, (τ i) ^ 2 = (N + 1) * (τ i) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [N]; ring
        have hlin1 : ∑ j, q * (p j * ∑ l, D.A j l * z i l) =
            q * ∑ j, p j * ∑ l, D.A j l * z i l := (Finset.mul_sum ..).symm
        have hlin2 : ∑ j, τ i * p j = τ i * P := (Finset.mul_sum ..).symm
        have hlin3 : ∑ j, 2 * q * τ i * ∑ l, D.A j l * z i l =
            2 * q * τ i * ∑ j, Vdeg j * z i j := by
          rw [← Finset.mul_sum, hAz_sum]
        have hsum_inner : ∑ j, (q ^ 2 * (∑ l, D.A j l * z i l) ^ 2 -
            2 * q * τ i * ∑ l, D.A j l * z i l + (τ i) ^ 2) =
            q ^ 2 * ∑ j, (∑ l, D.A j l * z i l) ^ 2 -
            2 * q * τ i * ∑ j, Vdeg j * z i j + (N + 1) * (τ i) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hlin3, hcard]
        rw [hlin1, hlin2, hsum_inner]
      have hF_exp : D.Fquad (x i) = D.Fquad p -
          2 * a i * (∑ j, z i j * ∑ l, D.F j l * p l) + (a i) ^ 2 * D.Fquad (z i) := by
        unfold OrientedDigraph.Fquad; dsimp only [x]
        have ht : ∀ j l, D.F j l * (p j - a i * z i j) * (p l - a i * z i l) =
            D.F j l * p j * p l -
            a i * (D.F j l * z i j * p l + D.F j l * p j * z i l) +
            (a i) ^ 2 * (D.F j l * z i j * z i l) := by intro j l; ring
        simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hsym : ∑ j, ∑ l, D.F j l * p j * z i l = ∑ j, ∑ l, D.F j l * z i j * p l := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro l _; rw [D.F_symm l j]; ring
        have hlin : ∑ j, ∑ l, (D.F j l * z i j * p l + D.F j l * p j * z i l) =
            2 * ∑ j, z i j * ∑ l, D.F j l * p l := by
          simp_rw [Finset.sum_add_distrib]; rw [hsym]
          have : ∑ j, ∑ l, D.F j l * z i j * p l = ∑ j, z i j * ∑ l, D.F j l * p l := by
            apply Finset.sum_congr rfl; intro j _; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro l _; ring
          rw [this]; ring
        rw [hlin]; ring
      have hFp_lin : ∑ j, z i j * ∑ l, D.F j l * p l =
          -∑ j, z i j * p j - ∑ j, z i j * ∑ l, D.A j l * p l -
            ∑ j, z i j * ∑ l, D.A l j * p l := by
        have ht : ∀ j, z i j * ∑ l, D.F j l * p l =
            z i j * P - z i j * p j - z i j * ∑ l, D.A j l * p l -
            z i j * ∑ l, D.A l j * p l := by
          intro j; have hp := D.partition_sum p j
          rw [← D.sum_A_mul, ← D.sum_AT_mul, ← D.sum_F_mul] at hp
          have : ∑ l, D.F j l * p l = P - p j - ∑ l, D.A j l * p l - ∑ l, D.A l j * p l := by
            dsimp only [P]; linarith
          rw [this]; ring
        rw [Finset.sum_congr rfl (fun j _ => ht j)]
        simp_rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hz_sum0 i hi]; ring
      have hA_flip : ∑ j, p j * ∑ l, D.A j l * z i l = ∑ l, z i l * ∑ j, D.A j l * p j := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; congr 1; ext l; congr 1; ext j; ring
      have hlin_g : q * (∑ j, p j * ∑ l, D.A j l * z i l) -
          (q / h) * (∑ j, z i j * ∑ l, D.F j l * p l) =
          (k / h) * (∑ j, g j * z i j) := by
        rw [hA_flip, hFp_lin]
        have hAp : ∀ j, q * ∑ l, D.A j l * p l = 1 - p j := by
          intro j; have := hBp j; unfold OrientedDigraph.Bmul at this; linarith
        have h1 : ∑ j, z i j * ∑ l, D.A j l * p l = -(1 / q) * ∑ j, z i j * p j := by
          have : ∀ j, z i j * ∑ l, D.A j l * p l = (1 / q) * z i j - (1 / q) * (z i j * p j) := by
            intro j
            have hApj := hAp j
            have hmul : q * (z i j * ∑ l, D.A j l * p l) = z i j * (1 - p j) := by
              rw [show q * (z i j * ∑ l, D.A j l * p l) = z i j * (q * ∑ l, D.A j l * p l) by ring, hApj]
            field_simp [hq_pos.ne']; linarith only [hmul]
          rw [Finset.sum_congr rfl (fun j _ => this j)]
          simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hz_sum0 i hi]; ring
        have h2 : ∑ j, g j * z i j = ∑ j, z i j * p j + q * ∑ j, z i j * ∑ l, D.A l j * p l := by
          dsimp only [g, OrientedDigraph.BTmul]
          have : ∀ j, (p j + q * ∑ l, D.A l j * p l - 1) * z i j =
              z i j * p j + q * (z i j * ∑ l, D.A l j * p l) - z i j := by intro j; ring
          rw [Finset.sum_congr rfl (fun j _ => this j)]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hz_sum0 i hi]
          ring
        rw [h1, h2]; dsimp only [k, h]; field_simp [hq_pos.ne', (show q - 2 ≠ 0 by linarith)]; ring
      have hquad_τ : -2 * q * τ i * (∑ j, Vdeg j * z i j) + N * (τ i) ^ 2 =
          -(q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2 := by
        dsimp only [τ]; field_simp [hN_pos.ne']; ring
      have hord_p' : (∑ j, (p j) ^ 2) + (q / h) * D.Fquad p - 1 = -δp := by
        have hrp : ∀ j, 1 - q * ∑ l, D.A j l * p l = p j := by
          intro j; have := hBp j; unfold OrientedDigraph.Bmul at this; linarith
        simpa [hrp] using hord_p
      have hb_sq : (b i) ^ 2 = 1 - 2 * a i * τ i + (a i) ^ 2 * (τ i) ^ 2 := by
        dsimp only [b]; ring
      rw [hr_sq, hF_exp, hb_sq]
      dsimp only [e]
      linear_combination hord_p' + 2 * a i * hlin_g + (a i) ^ 2 * hquad_τ
    have hineq : 0 ≤ -δp - Jstar i +
        2 * a i * ((k / h) * (∑ j, g j * z i j) + e * τ i) +
        (a i) ^ 2 * (q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) +
          (q / h) * D.Fquad (z i) - (q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2) := by
      rw [hclip_eq] at hdel_i; linarith [hdel_i, hexp]
    have hdiv := div_le_div_of_nonneg_right (show δp + Jstar i +
        (a i) ^ 2 * ((q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2) ≤
        (a i) ^ 2 * (q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) + (q / h) * D.Fquad (z i)) +
        2 * a i * ((k / h) * (∑ j, g j * z i j) + e * τ i) by linarith)
      (sq_nonneg (a i))
    have ha_ne : a i ≠ 0 := hai_pos.ne'
    have hL : (δp + Jstar i + (a i) ^ 2 * ((q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2)) / (a i) ^ 2 =
        δp / (a i) ^ 2 + Jstar i / (a i) ^ 2 + (q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2 := by
      field_simp [ha_ne]
    have hR : ((a i) ^ 2 * (q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) + (q / h) * D.Fquad (z i)) +
        2 * a i * ((k / h) * (∑ j, g j * z i j) + e * τ i)) / (a i) ^ 2 =
        q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) + (q / h) * D.Fquad (z i) +
        (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) := by
      field_simp [ha_ne]
    linarith [hdiv, hL, hR]
  -- Key cancellation: `∑_{i ∈ U} z_i / p_i = 0`!
  rcases hw_prop with ⟨α, hα⟩
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have h0 : ∑ i ∈ U, w i ≤ 0 := Finset.sum_nonpos (fun i hi => by
      rw [hα i hi]; exact div_nonpos_of_nonpos_of_nonneg hle (hp_pos i).le)
    linarith
  have hz_cancel : ∀ f : V → ℝ, ∑ i ∈ U, (1 / p i) * (∑ j, f j * z i j) = 0 := by
    intro f
    have h1 : ∀ j, ∑ i ∈ U, (1 / p i) * z i j = 0 := by
      intro j
      dsimp only [z]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hterm1 : ∑ i ∈ U, (1 / p i) * (if j = i then (1 : ℝ) else 0) =
          if j ∈ U then 1 / p j else 0 := by
        simp [mul_ite, Finset.sum_ite_eq]
      have hterm2 : ∑ i ∈ U, (1 / p i) * w j = w j * ∑ i ∈ U, 1 / p i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hsum_inv : ∑ i ∈ U, 1 / p i = 1 / α := by
        have h : ∑ i ∈ U, α / p i = 1 := by
          rw [← hw_sum]; exact Finset.sum_congr rfl (fun i hi => (hα i hi).symm)
        have hmul : α * ∑ i ∈ U, 1 / p i = 1 :=
          calc α * ∑ i ∈ U, 1 / p i
              = ∑ i ∈ U, α * (1 / p i) := Finset.mul_sum ..
            _ = ∑ i ∈ U, α / p i := Finset.sum_congr rfl fun i _ => by ring
            _ = 1 := h
        have hα_ne : α ≠ 0 := hα_pos.ne'
        rw [eq_div_iff hα_ne, mul_comm]; exact hmul
      rw [hterm1, hterm2, hsum_inv]
      by_cases hj : j ∈ U
      · rw [ite_eq_left hj, hα j hj]
        have hα_ne : α ≠ 0 := hα_pos.ne'; have hp_ne : p j ≠ 0 := (hp_pos j).ne'
        field_simp [hα_ne, hp_ne]; ring
      · rw [ite_eq_right hj, hw_supp j hj, zero_mul, sub_zero]
    calc ∑ i ∈ U, (1 / p i) * ∑ j, f j * z i j
        = ∑ j, f j * ∑ i ∈ U, (1 / p i) * z i j := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro i _; ring
      _ = 0 := Finset.sum_eq_zero (fun j _ => by rw [h1 j, mul_zero])
  have hlin_cancel : ∑ i ∈ U, (1 / p i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i ∈ U, (1 / p i) * ((k / h) * ∑ j, g j * z i j) = 0 := by
      have : ∑ i ∈ U, (1 / p i) * ((k / h) * ∑ j, g j * z i j) =
          (k / h) * ∑ i ∈ U, (1 / p i) * ∑ j, g j * z i j := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [this, hz_cancel g, mul_zero]
    have h2 : ∑ i ∈ U, (1 / p i) * (e * τ i) = 0 := by
      have : ∑ i ∈ U, (1 / p i) * (e * τ i) =
          (e * q / N) * ∑ i ∈ U, (1 / p i) * ∑ j, Vdeg j * z i j := by
        dsimp only [τ]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      rw [this, hz_cancel Vdeg, mul_zero]
    rw [h1, h2, add_zero]
  refine ⟨?_, ?_⟩
  · -- Part 1: `(I2)–(I3)`.
    intro hb_nn
    have hsum := Finset.sum_le_sum (fun i hi => hsingle i hi (hb_nn i hi))
    have hδ_eq : ∑ i ∈ U, δp / (a i) ^ 2 = δp * ∑ i ∈ U, (1 - w i) ^ 2 / (p i) ^ 2 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi
      have h1w : 1 - w i ≠ 0 := by linarith [hw_lt i hi]
      dsimp only [a]; field_simp [h1w, (hp_pos i).ne']
    have hlin_eq : ∑ i ∈ U, (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) = Eerr := by
      have : ∀ i ∈ U, (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) =
          2 * ((1 / p i) * ((k / h) * (∑ j, g j * z i j) + e * τ i)) -
          2 * ((w i / p i) * ((k / h) * (∑ j, g j * z i j) + e * τ i)) := by
        intro i hi; have h1w : 1 - w i ≠ 0 := by linarith [hw_lt i hi]
        dsimp only [a]; field_simp [h1w, (hp_pos i).ne']
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, hlin_cancel]
      dsimp only [Eerr]; ring
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [hδ_eq, hlin_eq] at hsum; exact hsum
  · -- Part 2: Zero-error version multiplying each summand by `1 / (1 - w i)`!
    intro hb_nn
    have hsum := Finset.sum_le_sum (fun i hi =>
      div_le_div_of_nonneg_right (hsingle i hi (hb_nn i hi)) (by linarith [hw_lt i hi] : 0 ≤ 1 - w i))
    have hlin0 : ∑ i ∈ U, (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) / (1 - w i) = 0 := by
      have : ∀ i ∈ U, (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i) / (1 - w i) =
          2 * ((1 / p i) * ((k / h) * (∑ j, g j * z i j) + e * τ i)) := by
        intro i hi; have h1w : 1 - w i ≠ 0 := by linarith [hw_lt i hi]
        dsimp only [a]; field_simp
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, hlin_cancel, mul_zero]
    have hL : ∑ i ∈ U, (δp / (a i) ^ 2 + Jstar i / (a i) ^ 2 +
          (q ^ 2 / N) * (∑ j, Vdeg j * z i j) ^ 2) / (1 - w i) =
        δp * (∑ i ∈ U, (1 - w i) / (p i) ^ 2) + ∑ i ∈ U, Jstar i / ((1 - w i) * (a i) ^ 2) +
          (q ^ 2 / N) * ∑ i ∈ U, (∑ j, Vdeg j * z i j) ^ 2 / (1 - w i) := by
      simp_rw [add_div, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · apply Finset.sum_congr rfl; intro i hi
          have h1w : 1 - w i ≠ 0 := by linarith [hw_lt i hi]
          dsimp only [a]; field_simp [h1w, (hp_pos i).ne']
        · apply Finset.sum_congr rfl; intro i _; rw [div_div, mul_comm]
      · apply Finset.sum_congr rfl; intro i _; ring
    have hR : ∑ i ∈ U, (q ^ 2 * (∑ j, (∑ l, D.A j l * z i l) ^ 2) + (q / h) * D.Fquad (z i) +
          (2 / a i) * ((k / h) * (∑ j, g j * z i j) + e * τ i)) / (1 - w i) =
        q ^ 2 * ∑ i ∈ U, (∑ j, (∑ l, D.A j l * z i l) ^ 2) / (1 - w i) +
          (q / h) * ∑ i ∈ U, D.Fquad (z i) / (1 - w i) := by
      simp_rw [add_div, Finset.sum_add_distrib]
      rw [hlin0, add_zero, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
    linarith [hsum, hL, hR]

/-- **Turn 44 §3.2 (line 471) Finite Outregular Branch 1 Exclusion at `q = 3`**:
For every `d`-outregular `q = 3` digraph on `n ≥ 4` vertices with `L = 1 + 3d ≥ n + 1`
(the exact Branch 1 condition `P = n / L < 1`), proper-deletion threshold validity yields a
contradiction! (Because `(n - 1)^2 (L - n)(L + 3n) / n ≤ 9 d (n - d) - 3 (n - 1 - 2d) ≤ 9 n^2 / 4`,
contradicting `(1 - 1/n)^2 (4 + 1/n) > 9/4` for all `n ≥ 4`!)
By applying the same theorem to `D.rev`, the identical exclusion holds for `d`-inregular graphs! -/
private lemma outreg_two_d_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (d : ℕ) (hn : 1 ≤ Fintype.card V)
    (hreg : ∀ i, (D.outN i).card = d) :
    2 * (d : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := by dsimp only [n]; positivity
  have hL1 : ∑ j : V, ∑ i : V, D.A j i = n * (d : ℝ) := by
    have h2 : ∑ j : V, ∑ i : V, D.A j i = ∑ _j : V, (d : ℝ) := by
      apply Finset.sum_congr rfl; intro j _
      have := D.sum_A_mul (fun _ => (1 : ℝ)) j
      simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
      exact this
    rw [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : 2 * ∑ j : V, ∑ i : V, D.A j i ≤ ∑ j : V, ∑ i : V, (if j ≠ i then (1 : ℝ) else 0) := by
    have hsum_sym : ∑ j : V, ∑ i : V, D.A j i = ∑ j : V, ∑ i : V, D.A i j := Finset.sum_comm
    rw [show 2 * ∑ j : V, ∑ i : V, D.A j i = ∑ j : V, ∑ i : V, (D.A j i + D.A i j) by
      simp_rw [Finset.sum_add_distrib]; linarith only [hsum_sym]]
    apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro i _
    simp only [OrientedDigraph.A]
    by_cases hji : j = i
    · subst hji; simp [D.loopless]
    · simp only [hji, ne_eq, not_false_eq_true, ite_true]
      by_cases ha : D.adj j i = true
      · simp [ha, D.oriented j i ha]
      · simp [ha]; split_ifs <;> norm_num
  have hR1 : ∑ j : V, ∑ i : V, (if j ≠ i then (1 : ℝ) else 0) = n * (n - 1) := by
    have : ∀ j : V, ∑ i : V, (if j ≠ i then (1 : ℝ) else 0) = n - 1 := by
      intro j
      have h1' : ∑ i : V, (if j ≠ i then (1 : ℝ) else 0) =
          ∑ _i ∈ Finset.univ.erase j, (1 : ℝ) := by
        rw [← Finset.sum_filter]; congr 1; ext i; simp [ne_comm]
      rw [h1', Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub hn, Nat.cast_one]
    rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hL1, hR1] at h1
  nlinarith only [h1, hn_pos]

theorem branch1_outregular_excluded_q3 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (d : ℕ)
    (hn : 4 ≤ Fintype.card V)
    (hreg : ∀ i, (D.outN i).card = d)
    (hL_gt : Fintype.card V + 1 ≤ 1 + 3 * d)
    (hdel : ∀ i : V, ∀ (x : V → ℝ) (b : ℝ), (∀ j, 0 ≤ x j) → x i = 0 → 0 ≤ b →
      b ^ 2 ≤ (∑ j ∈ Finset.univ.erase i, (posPart (b - 3 * ∑ l, D.A j l * x l)) ^ 2) +
        3 * D.Fquad x) :
    False := by
  set n : ℝ := (Fintype.card V : ℝ)
  set L : ℝ := 1 + 3 * (d : ℝ)
  have hn_ge4 : 4 ≤ n := by dsimp only [n]; exact_mod_cast hn
  have hL_ge : n + 1 ≤ L := by dsimp only [n, L]; exact_mod_cast hL_gt
  have hd_pos : 1 ≤ d := by omega
  have hL_pos : 0 < L := by linarith
  have hn_pos : 0 < n := by linarith
  let p : V → ℝ := fun _ => 1 / L
  have hp_pos : ∀ i, 0 < p i := fun _ => div_pos one_pos hL_pos
  have hBp : ∀ i, D.Bmul 3 p i = 1 := by
    intro i; unfold OrientedDigraph.Bmul; rw [D.sum_A_mul]
    simp only [OrientedDigraph.mass, p, Finset.sum_const, nsmul_eq_mul, hreg i]
    have hL_ne : L ≠ 0 := hL_pos.ne'
    dsimp only [L] at hL_ne ⊢; field_simp [hL_ne]
  let w : V → ℝ := fun _ => 1 / n
  have hw_nn : ∀ i, 0 ≤ w i := fun _ => by dsimp only [w]; positivity
  have hw_lt : ∀ i ∈ (Finset.univ : Finset V), w i < 1 := fun _ _ => by
    dsimp only [w]; rw [div_lt_one hn_pos]; linarith
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset V), w _i = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_one_div_cancel hn_pos.ne'
  have hw_prop : ∃ α : ℝ, ∀ i ∈ (Finset.univ : Finset V), w i = α / p i :=
    ⟨1 / (n * L), fun _ _ => by dsimp only [w, p]; field_simp⟩
  have hτ_nn : ∀ i : V,
      0 ≤ 1 - (p i / (1 - w i)) * (3 * (∑ j, ((D.inN j).card : ℝ) *
        ((if j = i then (1 : ℝ) else 0) - w j)) / (n - 1)) := by
    intro i
    have hdin : (D.inN i).card ≤ Fintype.card V - 1 := by
      have : D.inN i ⊆ Finset.univ.erase i := by
        intro j hj; exact Finset.mem_erase.mpr
          ⟨fun h => by subst h; have := D.mem_inN_iff.mp hj; simp [D.loopless] at this,
           Finset.mem_univ j⟩
      have := Finset.card_le_card this; rwa [Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ] at this
    have hsum_z : ∑ j, ((D.inN j).card : ℝ) * ((if j = i then (1 : ℝ) else 0) - w j) ≤
        ((D.inN i).card : ℝ) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ j, ((D.inN j).card : ℝ) * (if j = i then (1 : ℝ) else 0) =
          ((D.inN i).card : ℝ) := by simp [mul_ite]
      have h2 : 0 ≤ ∑ j, ((D.inN j).card : ℝ) * w j :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hw_nn j))
      linarith
    have hdin_le : ((D.inN i).card : ℝ) ≤ n - 1 := by
      have : ((D.inN i).card : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hdin
      rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one] at this; exact this
    have hfrac : 3 * (∑ j, ((D.inN j).card : ℝ) *
        ((if j = i then (1 : ℝ) else 0) - w j)) / (n - 1) ≤ 3 := by
      rw [div_le_iff₀ (by linarith : 0 < n - 1)]; linarith
    have hcoef : p i / (1 - w i) ≤ 1 / 3 := by
      dsimp only [p, w]
      have : 1 - 1 / n = (n - 1) / n := by field_simp
      rw [this]
      have h1n_pos : 0 < n - 1 := by linarith
      rw [show 1 / L / ((n - 1) / n) = n / (L * (n - 1)) by field_simp [hL_pos.ne', h1n_pos.ne', hn_pos.ne']]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith
    have hp_pos' : 0 ≤ p i / (1 - w i) := by
      dsimp only [p, w]; apply div_nonneg (by positivity)
      have : 1 / n < 1 := by rw [div_lt_one hn_pos]; linarith
      linarith
    nlinarith
  have hI2 := (branch1_redistributed_deletion_exact D 3 (by norm_num) p hp_pos hBp
    (by intro i x b hx hxi hb; simpa [show (3 : ℝ) - 2 = 1 by norm_num] using hdel i x b hx hxi hb)
    Finset.univ (by rw [Finset.card_univ]; omega) w hw_nn hw_lt (fun i hi => absurd (Finset.mem_univ i) hi)
    hw_sum hw_prop).1 (fun i _ => by
      simpa [show (3 : ℝ) - 2 = 1 by norm_num, n] using hτ_nn i)
  -- Drop nonnegative `Jstar` and variance terms on the left!
  have hsum_A_sq : ∑ i, ∑ j, (∑ l, D.A j l * ((if l = i then (1 : ℝ) else 0) - 1 / n)) ^ 2 =
      (d : ℝ) * (1 - (d : ℝ) / n) * n := by
    -- Wait: `(A z_i)_j = A_{ji} - d / n`!
    -- For each `j`, `∑_i (A_{ji} - d/n)^2 = d - 2 d^2/n + n (d/n)^2 = d (1 - d/n)`!
    rw [Finset.sum_comm]
    have hrow : ∀ j, ∑ i, (∑ l, D.A j l * ((if l = i then (1 : ℝ) else 0) - 1 / n)) ^ 2 =
        (d : ℝ) * (1 - (d : ℝ) / n) := by
      intro j
      have hval : ∀ i, ∑ l, D.A j l * ((if l = i then (1 : ℝ) else 0) - 1 / n) =
          D.A j i - (d : ℝ) / n := by
        intro i; simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ l, D.A j l * (if l = i then (1 : ℝ) else 0) = D.A j i := by simp [mul_ite]
        have h2 : ∑ l, D.A j l * (1 / n) = (d : ℝ) / n := by
          rw [← Finset.sum_mul]
          have : ∑ l, D.A j l = (d : ℝ) := by
            have := D.sum_A_mul (fun _ => (1 : ℝ)) j
            simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
            exact this
          rw [this]; ring
        rw [h1, h2]
      rw [Finset.sum_congr rfl (fun i _ => by rw [hval i])]
      have hsq : ∀ i, (D.A j i - (d : ℝ) / n) ^ 2 =
          D.A j i - 2 * ((d : ℝ) / n) * D.A j i + ((d : ℝ) / n) ^ 2 := by
        intro i; simp only [OrientedDigraph.A]; split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun i _ => hsq i)]
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsumA : ∑ i, D.A j i = (d : ℝ) := by
        have := D.sum_A_mul (fun _ => (1 : ℝ)) j
        simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg j] at this
        exact this
      have hc : ∑ _i : V, ((d : ℝ) / n) ^ 2 = n * ((d : ℝ) / n) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsumA, hc]; field_simp; ring
    rw [Finset.sum_congr rfl (fun j _ => hrow j), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hsum_F_z : ∑ i, D.Fquad (fun l => (if l = i then (1 : ℝ) else 0) - 1 / n) =
      -(n - 1 - 2 * (d : ℝ)) := by
    have hsum_F_all : ∑ j, ∑ l, D.F j l = n * (n - 1 - 2 * (d : ℝ)) := by
      have h1 : ∀ j, ∑ l, D.F j l = n - 1 - (d : ℝ) - ((D.inN j).card : ℝ) := by
        intro j; have hp := D.partition_sum (fun _ => (1 : ℝ)) j
        simp only [OrientedDigraph.mass, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, hreg j] at hp
        have hF : ∑ l, D.F j l = ((D.gapN j).card : ℝ) := by
          simp [OrientedDigraph.F, OrientedDigraph.gapN]
        rw [hF]; linarith
      rw [Finset.sum_congr rfl (fun j _ => h1 j)]
      simp_rw [Finset.sum_sub_distrib]
      have hsum_in : ∑ j, ((D.inN j).card : ℝ) = n * (d : ℝ) := by
        have h1' : ∑ j, ((D.inN j).card : ℝ) = ∑ j, ∑ l, D.A l j := by
          apply Finset.sum_congr rfl; intro j _
          simp [OrientedDigraph.A, OrientedDigraph.inN]
        rw [h1', Finset.sum_comm]
        have h2' : ∑ l, ∑ j, D.A l j = ∑ _l : V, (d : ℝ) := by
          apply Finset.sum_congr rfl; intro l _
          have := D.sum_A_mul (fun _ => (1 : ℝ)) l
          simp only [mul_one, OrientedDigraph.mass, Finset.sum_const, nsmul_eq_mul, hreg l] at this
          exact this
        rw [h2', Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcn : ∑ _j : V, (n - 1 - (d : ℝ)) = n * (n - 1 - (d : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hsum_in]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]; dsimp only [n]; ring
    have hpt : ∀ i, D.Fquad (fun l => (if l = i then (1 : ℝ) else 0) - 1 / n) =
        -(2 / n) * (∑ l, D.F i l) + (1 / n ^ 2) * (∑ j, ∑ l, D.F j l) := by
      intro i; unfold OrientedDigraph.Fquad
      have ht : ∀ j l, D.F j l * ((if j = i then (1 : ℝ) else 0) - 1 / n) *
          ((if l = i then (1 : ℝ) else 0) - 1 / n) =
          D.F j l * (if j = i then 1 else 0) * (if l = i then 1 else 0) -
          (1 / n) * (D.F j l * (if j = i then 1 else 0)) -
          (1 / n) * (D.F j l * (if l = i then 1 else 0)) +
          (1 / n ^ 2) * D.F j l := by intro j l; ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h0 : ∑ j, ∑ l, D.F j l * (if j = i then (1 : ℝ) else 0) *
          (if l = i then (1 : ℝ) else 0) = 0 := by
        have : ∀ j, ∑ l, D.F j l * (if j = i then (1 : ℝ) else 0) *
            (if l = i then (1 : ℝ) else 0) = D.F j i * (if j = i then 1 else 0) := by
          intro j; simp [mul_ite]
        rw [Finset.sum_congr rfl (fun j _ => this j)]; simp [D.F_self]
      have h1 : ∑ j, ∑ l, D.F j l * (if j = i then (1 : ℝ) else 0) = ∑ l, D.F i l := by
        have : ∀ j, ∑ l, D.F j l * (if j = i then (1 : ℝ) else 0) =
            if j = i then ∑ l, D.F i l else 0 := by
          intro j; by_cases hj : j = i <;> simp [hj]
        rw [Finset.sum_congr rfl (fun j _ => this j)]; simp
      have h2 : ∑ j, ∑ l, D.F j l * (if l = i then (1 : ℝ) else 0) = ∑ j, D.F i j := by
        apply Finset.sum_congr rfl; intro j _
        simp [mul_ite, D.F_symm j i]
      rw [h0, h1, h2]; ring
    rw [Finset.sum_congr rfl (fun i _ => hpt i)]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcn : ∑ _i : V, ∑ j, ∑ l, D.F j l = n * ∑ j, ∑ l, D.F j l := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hcn, hsum_F_all]; field_simp [hn_pos.ne']; ring
  have hE_zero : -2 * ∑ i ∈ (Finset.univ : Finset V), (w i / p i) *
      (((3 - 1) / (3 - 2)) * (∑ j, (D.BTmul 3 p j - 1) * ((if j = i then (1 : ℝ) else 0) - w j)) +
        (1 - ∑ l, p l) * (3 * (∑ j, ((D.inN j).card : ℝ) *
          ((if j = i then (1 : ℝ) else 0) - w j)) / (n - 1))) = 0 := by
    have hconst : ∀ i, w i / p i = L / n := fun _ => by dsimp only [w, p]; field_simp
    have hcancel : ∀ f : V → ℝ, ∑ i, ∑ j, f j * ((if j = i then (1 : ℝ) else 0) - 1 / n) = 0 := by
      intro f; rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ i, f j * (if j = i then (1 : ℝ) else 0) = f j := by simp [mul_ite]
      have h2 : ∑ _i : V, f j * (1 / n) = f j := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [n]; field_simp [hn_pos.ne']
      rw [h1, h2, sub_self]
    simp_rw [hconst, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 := hcancel (fun j => D.BTmul 3 p j - 1)
    have h2 := hcancel (fun j => ((D.inN j).card : ℝ))
    have hc1 : ∑ i, ∑ j, (D.BTmul 3 p j - 1) * ((if j = i then (1 : ℝ) else 0) - w j) = 0 := h1
    have hc2 : ∑ i, 3 * (∑ j, ((D.inN j).card : ℝ) *
        ((if j = i then (1 : ℝ) else 0) - w j)) / (n - 1) = 0 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, h2]; simp
    rw [hc1, hc2]; ring
  have hL_eq : (1 - ∑ i, p i) * (1 + 3 * (∑ i, p i) / (3 - 2)) *
      (∑ i ∈ (Finset.univ : Finset V), (1 - w i) ^ 2 / (p i) ^ 2) =
      (n - 1) ^ 2 * (L - n) * (L + 3 * n) / n := by
    have hsum_p : ∑ i, p i = n / L := by
      dsimp only [p]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hsum_c : ∑ _i ∈ (Finset.univ : Finset V), (1 - (1 / n)) ^ 2 / (1 / L) ^ 2 =
        n * (1 - 1 / n) ^ 2 * L ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp; ring
    rw [hsum_p]; dsimp only [w, p]; rw [hsum_c]; field_simp; ring
  have hJ_nn : 0 ≤ ∑ i ∈ (Finset.univ : Finset V),
      (((1 - (p i / (1 - w i)) * (3 * (∑ j, ((D.inN j).card : ℝ) *
        ((if j = i then (1 : ℝ) else 0) - w j)) / (n - 1)) -
        3 * ∑ l, D.A i l * (p l - (p i / (1 - w i)) * ((if l = i then (1 : ℝ) else 0) - w l))) ^ 2 +
        ∑ j ∈ Finset.univ.erase i, (max 0 (-(1 - (p i / (1 - w i)) *
          (3 * (∑ l, ((D.inN l).card : ℝ) * ((if l = i then (1 : ℝ) else 0) - w l)) / (n - 1)) -
          3 * ∑ l, D.A j l * (p l - (p i / (1 - w i)) *
            ((if l = i then (1 : ℝ) else 0) - w l))))) ^ 2) /
        (p i / (1 - w i)) ^ 2) :=
    Finset.sum_nonneg (fun i _ => div_nonneg
      (add_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun j _ => sq_nonneg _))) (sq_nonneg _))
  have hV_nn : 0 ≤ (3 ^ 2 / (n - 1)) * ∑ i ∈ (Finset.univ : Finset V),
      (∑ j, ((D.inN j).card : ℝ) * ((if j = i then (1 : ℝ) else 0) - w j)) ^ 2 :=
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hbound : (n - 1) ^ 2 * (L - n) * (L + 3 * n) / n ≤
      9 * (d : ℝ) * (n - (d : ℝ)) - 3 * (n - 1 - 2 * (d : ℝ)) := by
    change _ + _ + _ ≤ _ + _ + _ at hI2
    have hE0 := hE_zero
    have hA' : 3 ^ 2 * ∑ i ∈ (Finset.univ : Finset V),
        (∑ j, (∑ l, D.A j l * ((if l = i then (1 : ℝ) else 0) - w l)) ^ 2) =
        9 * (d : ℝ) * (n - (d : ℝ)) := by
      change 3 ^ 2 * ∑ i, (∑ j, (∑ l, D.A j l * ((if l = i then (1 : ℝ) else 0) - 1 / n)) ^ 2) = _
      rw [hsum_A_sq]; field_simp; ring
    have hF' : (3 / (3 - 2)) * ∑ i ∈ (Finset.univ : Finset V),
        D.Fquad (fun l => (if l = i then (1 : ℝ) else 0) - w l) =
        -3 * (n - 1 - 2 * (d : ℝ)) := by
      change (3 / (3 - 2)) * ∑ i, D.Fquad (fun l => (if l = i then (1 : ℝ) else 0) - 1 / n) = _
      rw [hsum_F_z]; ring
    linarith [hI2, hL_eq, hJ_nn, hV_nn, hA', hF', hE0]
  -- Elementary scalar contradiction:
  -- LHS ≥ (n - 1)^2 * (4 n + 1) / n (since L ≥ n + 1)
  -- RHS = 9 d (n - d) - 3 (n - 1 - 2 d) ≤ 9 n^2 / 4 (since 9 d (n - d) ≤ 9 n^2 / 4 and n - 1 ≥ 2 d!)
  -- And for n ≥ 4: (n - 1)^2 * (4 n + 1) / n > 9 n^2 / 4!
  have hd_le : 2 * (d : ℝ) ≤ n - 1 :=
    outreg_two_d_le D d (by omega) hreg
  have hrhs_le : 9 * (d : ℝ) * (n - (d : ℝ)) - 3 * (n - 1 - 2 * (d : ℝ)) ≤ 9 * n ^ 2 / 4 := by
    have h1 : 9 * (d : ℝ) * (n - (d : ℝ)) ≤ 9 * n ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * (d : ℝ) - n)]
    linarith
  have hlhs_ge : (n - 1) ^ 2 * (4 * n + 1) / n ≤
      (n - 1) ^ 2 * (L - n) * (L + 3 * n) / n := by
    apply div_le_div_of_nonneg_right _ hn_pos.le
    have h1 : 1 ≤ L - n := by linarith
    have h2 : 4 * n + 1 ≤ L + 3 * n := by linarith
    have hprod : 4 * n + 1 ≤ (L - n) * (L + 3 * n) := by nlinarith
    nlinarith [sq_nonneg (n - 1)]
  have hcontra : 9 * n ^ 2 / 4 < (n - 1) ^ 2 * (4 * n + 1) / n := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 4) hn_pos]
    -- `9 n^3 < 4 (n - 1)^2 (4 n + 1) = 16 n^3 - 28 n^2 + 8 n + 4`
    -- `⟺ 7 n^3 - 28 n^2 + 8 n + 4 > 0`, which holds for ALL `n ≥ 4` since `7 n^2 (n - 4) + 8 n + 4 > 0`!
    have hpoly : 4 * (n - 1) ^ 2 * (4 * n + 1) - 9 * n ^ 3 =
        7 * n ^ 2 * (n - 4) + 8 * n + 4 := by ring
    have hterm : 0 ≤ 7 * n ^ 2 * (n - 4) :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg n)) (by linarith only [hn_ge4])
    linarith only [hpoly, hterm, hn_ge4]
  linarith

/-! ### Section 6: Branch 2 Zero-Slack Contact Rank Bound (Turn 35 §3.5 `(23a)`) -/

/-- **Turn 35 §3.5 `(23a)` Branch 2 Zero-Slack Contact Rank Bound**:
At a contact-maximizing minimizer `x > 0` (at threshold `b = 1`, value `Y = V_A(x; 1) < 1`,
zero-slack set `E = {i | 1 - q (A x)_i ≥ 0}`), if proper deletions satisfy `V_A ≥ b^2`,
then for every `z ≠ 0` and `c : ℝ` with `(A z)_i = c` on all `i ∈ E`,
`zᵀ F z > q (q - 2) Y c^2`!
(Equivalently, `F` is strictly positive definite on `ker R_E` where `R_E` subtracts one row of
`A_{E,:}` from all others!) -/
theorem branch2_contact_rank_bound {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q : ℝ) (hq : 3 ≤ q)
    (x : V → ℝ) (hx_pos : ∀ i, 0 < x i)
    (hmin : ∀ (x' : V → ℝ) (b' : ℝ), (∀ i, 0 ≤ x' i) → 0 ≤ b' →
      VA D q x 1 * b' ^ 2 ≤ VA D q x' b')
    (hY_pos : 0 < VA D q x 1) (hY_lt : VA D q x 1 < 1)
    (hproper : ∀ i : V, ∀ (x' : V → ℝ) (b' : ℝ), (∀ j, 0 ≤ x' j) → x' i = 0 → 0 ≤ b' →
      b' ^ 2 ≤ VA D q x' b')
    (hmax_E : ∀ (x' : V → ℝ) (b' : ℝ), (∀ i, 0 < x' i) → 0 < b' →
      VA D q x' b' = VA D q x 1 * b' ^ 2 →
      (Finset.univ.filter (fun i => q * ∑ j, D.A i j * x' j ≤ b')).card ≤
      (Finset.univ.filter (fun i => q * ∑ j, D.A i j * x j ≤ 1)).card)
    (z : V → ℝ) (hz_ne : z ≠ 0) (c : ℝ)
    (hAz : ∀ i, q * ∑ j, D.A i j * x j ≤ 1 → ∑ j, D.A i j * z j = c) :
    q * (q - 2) * VA D q x 1 * c ^ 2 < D.Fquad z := by
  set h := q - 2
  set m := q * h
  set Y := VA D q x 1
  set E := Finset.univ.filter (fun i => q * ∑ j, D.A i j * x j ≤ 1)
  have hh_pos : 0 < h := by dsimp only [h]; linarith
  have hq_pos : 0 < q := by linarith
  have hm_pos : 0 < m := mul_pos hq_pos hh_pos
  have hY_nn : 0 ≤ Y := by
    dsimp only [Y, VA]
    exact add_nonneg (Finset.sum_nonneg (fun i _ => sq_nonneg _))
      (mul_nonneg (div_nonneg hq_pos.le hh_pos.le)
        (Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
          mul_nonneg (mul_nonneg (D.F_nonneg i j) (hx_pos i).le) (hx_pos j).le))))
  -- Define the perturbation `g(t) := VA(x + t z, 1 + t q c) - Y * (1 + t q c)^2`.
  -- For small `t`, `x + t z > 0`, `1 + t q c > 0`, every `i ∈ E` has constant residual `r_i(t) = r_i(0)`,
  -- and every `i ∉ E` stays strictly clipped to `0`!
  -- So `g(t) = (q / h) * (zᵀ F z - m Y c^2) * t^2 + lin * t` for all `|t| < ε`!
  let r0 : V → ℝ := fun i => 1 - q * ∑ j, D.A i j * x j
  let diff : V → ℝ := fun i => q * (c - ∑ j, D.A i j * z j)
  let Q := (q / h) * D.Fquad z - q ^ 2 * Y * c ^ 2
  let lin := 2 * (q / h) * (∑ i, ∑ j, D.F i j * x i * z j) - 2 * q * Y * c
  have hg_local : ∃ ε > 0, ∀ t : ℝ, |t| < ε →
      (∀ i, 0 < x i + t * z i) ∧ 0 < 1 + t * (q * c) ∧
      (∀ i, i ∉ E → 1 + t * (q * c) - q * ∑ j, D.A i j * (x j + t * z j) < 0) ∧
      VA D q (fun i => x i + t * z i) (1 + t * (q * c)) - Y * (1 + t * (q * c)) ^ 2 =
        lin * t + Q * t ^ 2 := by
    have hε_x : ∃ ε1 > 0, ∀ t : ℝ, |t| < ε1 → ∀ i, 0 < x i + t * z i := by
      have hx_min : ∃ δ > 0, ∀ i, δ ≤ x i := by
        have hne : (Finset.univ : Finset V).Nonempty := by
          by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
          exact hz_ne (funext fun i => absurd (Finset.mem_univ i) (by simp [h]))
        obtain ⟨i0, _, hi0⟩ := Finset.exists_min_image Finset.univ x hne
        exact ⟨x i0, hx_pos i0, fun i => hi0 i (Finset.mem_univ i)⟩
      rcases hx_min with ⟨δ, hδ, hδ_le⟩
      set M := 1 + ∑ i, |z i|
      have hM_pos : 0 < M := by
        have : 0 ≤ ∑ i, |z i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
        linarith
      refine ⟨δ / M, div_pos hδ hM_pos, fun t ht i => ?_⟩
      have hzi : |z i| < M := by
        have := Finset.single_le_sum (fun j _ => abs_nonneg (z j)) (Finset.mem_univ i)
        linarith
      have : |t * z i| < δ := by
        rw [abs_mul]
        calc |t| * |z i| < (δ / M) * M := by nlinarith [abs_nonneg t, abs_nonneg (z i)]
          _ = δ := div_mul_cancel₀ _ hM_pos.ne'
      linarith [(abs_lt.mp this).1, hδ_le i]
    have hε_b : ∃ ε2 > 0, ∀ t : ℝ, |t| < ε2 → 0 < 1 + t * (q * c) := by
      refine ⟨1 / (1 + |q * c|), div_pos one_pos (by linarith [abs_nonneg (q * c)]), fun t ht => ?_⟩
      have : |t * (q * c)| < 1 := by
        rw [abs_mul]
        have hM_pos : 0 < 1 + |q * c| := by linarith [abs_nonneg (q * c)]
        calc |t| * |q * c| < (1 / (1 + |q * c|)) * (1 + |q * c|) := by
              nlinarith [abs_nonneg t, abs_nonneg (q * c)]
          _ = 1 := div_mul_cancel₀ _ hM_pos.ne'
      linarith [(abs_lt.mp this).1]
    have hε_c : ∃ ε3 > 0, ∀ t : ℝ, |t| < ε3 →
        ∀ i, i ∉ E → 1 + t * (q * c) - q * ∑ j, D.A i j * (x j + t * z j) < 0 := by
      by_cases hne : Eᶜ.Nonempty
      · obtain ⟨i0, hi0_mem, hi0_max⟩ := Finset.exists_max_image Eᶜ r0 hne
        have hi0_lt : r0 i0 < 0 := by
          have hnot : i0 ∉ E := Finset.mem_compl.mp hi0_mem
          have : ¬ q * ∑ j, D.A i0 j * x j ≤ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [r0]; linarith
        set δ := -r0 i0
        have hδ_pos : 0 < δ := by linarith
        set M := 1 + ∑ i, |diff i|
        have hM_pos : 0 < M := by
          have : 0 ≤ ∑ i, |diff i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
          linarith
        refine ⟨δ / M, div_pos hδ_pos hM_pos, fun t ht i hi => ?_⟩
        have hres : 1 + t * (q * c) - q * ∑ j, D.A i j * (x j + t * z j) = r0 i + t * diff i := by
          dsimp only [r0, diff]
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc,
            ← Finset.mul_sum]; ring
        rw [hres]
        have hdi : |diff i| < M := by
          have := Finset.single_le_sum (fun j _ => abs_nonneg (diff j)) (Finset.mem_univ i)
          linarith
        have hbd : |t * diff i| < δ := by
          rw [abs_mul]
          calc |t| * |diff i| < (δ / M) * M := by nlinarith [abs_nonneg t, abs_nonneg (diff i)]
            _ = δ := div_mul_cancel₀ _ hM_pos.ne'
        have hri : r0 i ≤ -δ := by
          have := hi0_max i (Finset.mem_compl.mpr hi); dsimp only [δ]; linarith
        linarith [(abs_lt.mp hbd).2]
      · exact ⟨1, one_pos, fun _ _ i hi =>
          absurd ⟨i, Finset.mem_compl.mpr hi⟩ hne⟩
    rcases hε_x with ⟨ε1, hε1, hx1⟩
    rcases hε_b with ⟨ε2, hε2, hb2⟩
    rcases hε_c with ⟨ε3, hε3, hc3⟩
    refine ⟨min ε1 (min ε2 ε3), lt_min hε1 (lt_min hε2 hε3), fun t ht => ?_⟩
    have ht1 : |t| < ε1 := lt_of_lt_of_le ht (min_le_left _ _)
    have ht2 : |t| < ε2 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : |t| < ε3 := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨hx1 t ht1, hb2 t ht2, hc3 t ht3, ?_⟩
    have hclip_const : ∑ i, (posPart (1 + t * (q * c) - q * ∑ j, D.A i j * (x j + t * z j))) ^ 2 =
        ∑ i, (posPart (r0 i)) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      by_cases hi : i ∈ E
      · have hE_az := hAz i (Finset.mem_filter.mp hi).2
        have hres : 1 + t * (q * c) - q * ∑ j, D.A i j * (x j + t * z j) = r0 i := by
          dsimp only [r0]
          have : ∑ j, D.A i j * (x j + t * z j) =
              (∑ j, D.A i j * x j) + t * (∑ j, D.A i j * z j) := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (D.A i _), ← Finset.mul_sum]
          rw [this, hE_az]; ring
        rw [hres]
      · have hneg1 := hc3 t ht3 i hi
        have hneg2 : r0 i < 0 := by
          have : ¬ q * ∑ j, D.A i j * x j ≤ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          dsimp only [r0]; linarith
        simp [posPart, max_eq_left hneg1.le, max_eq_left hneg2.le]
    have hF_exp : D.Fquad (fun i => x i + t * z i) =
        D.Fquad x + 2 * t * (∑ i, ∑ j, D.F i j * x i * z j) + t ^ 2 * D.Fquad z := by
      unfold OrientedDigraph.Fquad
      have ht' : ∀ i j, D.F i j * (x i + t * z i) * (x j + t * z j) =
          D.F i j * x i * x j +
          t * (D.F i j * x i * z j + D.F i j * z i * x j) +
          t ^ 2 * (D.F i j * z i * z j) := by intro i j; ring
      simp_rw [ht', Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym : ∑ i, ∑ j, D.F i j * z i * x j = ∑ i, ∑ j, D.F i j * x i * z j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _; rw [D.F_symm j i]; ring
      rw [show ∑ i, ∑ j, (D.F i j * x i * z j + D.F i j * z i * x j) =
          2 * ∑ i, ∑ j, D.F i j * x i * z j by
        simp_rw [Finset.sum_add_distrib]; rw [hsym]; ring]; ring
    unfold VA; rw [hclip_const, hF_exp]
    have hY_def : Y = (∑ i, (posPart (r0 i)) ^ 2) + (q / h) * D.Fquad x := rfl
    dsimp only [lin, Q]; linarith
  rcases hg_local with ⟨ε, hε, hloc⟩
  have hge0 : ∀ t : ℝ, |t| < ε → 0 ≤ lin * t + Q * t ^ 2 := by
    intro t ht
    rcases hloc t ht with ⟨hx_t, hb_t, _, heq⟩
    rw [← heq]
    linarith [hmin (fun i => x i + t * z i) (1 + t * (q * c)) (fun i => (hx_t i).le) hb_t.le]
  have hlin0 : lin = 0 := by
    by_contra hne
    by_cases hpos : 0 < lin
    · set t := -min (ε / 2) (lin / (2 * (|Q| + 1)))
      have ht_abs : |t| < ε := by
        dsimp only [t]; rw [abs_neg, abs_of_pos (lt_min (by linarith) (div_pos hpos (by linarith [abs_nonneg Q])))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hval := hge0 t ht_abs
      have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (by linarith) (div_pos hpos (by linarith [abs_nonneg Q])))
      have hQt : Q * t ^ 2 ≤ (|Q| + 1) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self Q]) (sq_nonneg t)
      have hsmall : (|Q| + 1) * (-t) ≤ lin / 2 := by
        have hle : -t ≤ lin / (2 * (|Q| + 1)) := by dsimp only [t]; linarith [min_le_right (ε / 2) (lin / (2 * (|Q| + 1)))]
        have := mul_le_mul_of_nonneg_left hle (by linarith [abs_nonneg Q] : 0 ≤ |Q| + 1)
        have heq : (|Q| + 1) * (lin / (2 * (|Q| + 1))) = lin / 2 := by field_simp
        linarith
      nlinarith
    · push Not at hpos
      have hneg : lin < 0 := lt_of_le_of_ne hpos hne
      set t := min (ε / 2) ((-lin) / (2 * (|Q| + 1)))
      have ht_pos : 0 < t := lt_min (by linarith) (div_pos (by linarith) (by linarith [abs_nonneg Q]))
      have ht_abs : |t| < ε := by
        rw [abs_of_pos ht_pos]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hval := hge0 t ht_abs
      have hQt : Q * t ^ 2 ≤ (|Q| + 1) * t ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self Q]) (sq_nonneg t)
      have hsmall : (|Q| + 1) * t ≤ (-lin) / 2 := by
        have hle : t ≤ (-lin) / (2 * (|Q| + 1)) := min_le_right _ _
        have := mul_le_mul_of_nonneg_left hle (by linarith [abs_nonneg Q] : 0 ≤ |Q| + 1)
        have heq : (|Q| + 1) * ((-lin) / (2 * (|Q| + 1))) = (-lin) / 2 := by field_simp
        linarith
      nlinarith
  have hQ_nn : 0 ≤ Q := by
    have hval := hge0 (ε / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [hlin0, zero_mul, zero_add] at hval
    have : 0 < (ε / 2) ^ 2 := by positivity
    nlinarith
  -- Rule out `Q = 0` by moving along `t ↦ (x + t z, 1 + t q c)` until first zero weight or new contact!
  have hQ_pos : 0 < Q := by
    by_contra hQ0_le
    have hQ0 : Q = 0 := le_antisymm (not_lt.mp hQ0_le) hQ_nn
    -- Choose sign `s ∈ {1, -1}` so that some coordinate `i` has `s * z i < 0`!
    obtain ⟨i0, hi0⟩ : ∃ i0, z i0 ≠ 0 := by
      by_contra hall; push Not at hall; exact hz_ne (funext hall)
    set s : ℝ := if 0 < z i0 then -1 else 1
    have hs_z_neg : s * z i0 < 0 := by
      dsimp only [s]; split_ifs with h
      · linarith
      · have : z i0 < 0 := lt_of_le_of_ne (not_lt.mp h) hi0; linarith
    let d_x : V → ℝ := fun i => s * z i
    let d_c : ℝ := s * c
    have hd_Az : ∀ i ∈ E, ∑ j, D.A i j * d_x j = d_c := by
      intro i hi; dsimp only [d_x, d_c]
      rw [show ∑ j, D.A i j * (s * z j) = s * ∑ j, D.A i j * z j by
        rw [Finset.mul_sum]; congr 1; ext j; ring]
      rw [hAz i (Finset.mem_filter.mp hi).2]
    have hF_dc : D.Fquad d_x = m * Y * d_c ^ 2 := by
      have h1 : D.Fquad d_x = s ^ 2 * D.Fquad z := by
        unfold OrientedDigraph.Fquad; dsimp only [d_x]
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      have h2 : d_c ^ 2 = s ^ 2 * c ^ 2 := by dsimp only [d_c]; ring
      have h3 : D.Fquad z = m * Y * c ^ 2 := by
        dsimp only [Q, m] at hQ0 ⊢
        have hh_ne : h ≠ 0 := hh_pos.ne'
        have : h * ((q / h) * D.Fquad z - q * Y * (q * c ^ 2)) = 0 := by
          have hq0' : (q / h) * D.Fquad z - q * Y * (q * c ^ 2) = 0 := by linarith [hQ0]
          rw [hq0', mul_zero]
        have heq : h * ((q / h) * D.Fquad z - q * Y * (q * c ^ 2)) = q * (D.Fquad z - q * h * Y * c ^ 2) := by
          field_simp [hh_ne]
        rw [heq] at this
        have := (mul_eq_zero.mp this).resolve_left hq_pos.ne'
        linarith
      rw [h1, h2, h3]; ring
    have hlin_s : 2 * (q / h) * (∑ i, ∑ j, D.F i j * x i * d_x j) - 2 * q * Y * d_c = 0 := by
      have h1 : ∑ i, ∑ j, D.F i j * x i * d_x j = s * ∑ i, ∑ j, D.F i j * x i * z j := by
        dsimp only [d_x]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      rw [h1]; dsimp only [d_c]
      have hlin' : s * (2 * (q / h) * (∑ i, ∑ j, D.F i j * x i * z j) - 2 * q * Y * c) = 0 := by
        have hlin0' : 2 * (q / h) * (∑ i, ∑ j, D.F i j * x i * z j) - 2 * q * Y * c = 0 := hlin0
        rw [hlin0', mul_zero]
      linarith [hlin']
    -- Good ray set `S_good = {t ≥ 0 | (∀ i, 0 ≤ x i + t d_x i) ∧ 0 ≤ 1 + t q d_c ∧ ∀ i ∉ E, r_i(t) ≤ 0}`:
    let good : ℝ → Prop := fun t =>
      0 ≤ t ∧ (∀ i, 0 ≤ x i + t * d_x i) ∧ 0 ≤ 1 + t * (q * d_c) ∧
      (∀ i, i ∉ E → 1 + t * (q * d_c) - q * ∑ j, D.A i j * (x j + t * d_x j) ≤ 0)
    -- `good` is nonempty (`t = 0`), bounded above (since `d_x i0 < 0` gives `t ≤ -x i0 / d_x i0`), and closed!
    have hgood0 : good 0 := by
      refine ⟨le_rfl, fun i => by linarith [hx_pos i], by norm_num, fun i hi => ?_⟩
      have : ¬ q * ∑ j, D.A i j * x j ≤ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp; linarith
    have hbdd : BddAbove {t : ℝ | good t} := by
      refine ⟨x i0 / (-d_x i0), fun t ht => ?_⟩
      have h1 := ht.2.1 i0
      rw [le_div_iff₀ (by linarith : 0 < -d_x i0)]; linarith
    set T := sSup {t : ℝ | good t}
    have hT_nn : 0 ≤ T := le_csSup hbdd hgood0
    have hT_pos : 0 < T := by
      have hε' := min (ε / 2) (x i0 / (-d_x i0))
      have hε'_pos : 0 < ε / 2 := by linarith
      have ht_abs : |s * (ε / 2)| < ε := by
        have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
        rw [abs_mul, hs_abs, one_mul, abs_of_pos hε'_pos]; linarith
      rcases hloc (s * (ε / 2)) ht_abs with ⟨hx', hb', hc', _⟩
      have hgt : good (ε / 2) := by
        refine ⟨hε'_pos.le, fun i => ?_, ?_, fun i hi => ?_⟩
        · have := hx' i; dsimp only [d_x]; linarith
        · have := hb' ; dsimp only [d_c]; linarith
        · have := hc' i hi; dsimp only [d_x, d_c]
          have hmul_eq : ∀ j, ε / 2 * (s * z j) = s * (ε / 2) * z j := fun _ => by ring
          simp_rw [hmul_eq]
          rw [show ε / 2 * (q * (s * c)) = s * (ε / 2) * (q * c) by ring]
          exact this.le
      exact lt_of_lt_of_le hε'_pos (le_csSup hbdd hgt)
    have hgood_T : good T := by
      -- Since `{t | good t}` is defined by non-strict linear inequalities, it is closed!
      have hclosed : IsClosed {t : ℝ | good t} := by
        have heq : {t : ℝ | good t} =
            Set.Ici 0 ∩ (⋂ i : V, {t | 0 ≤ x i + t * d_x i}) ∩
            {t | 0 ≤ 1 + t * (q * d_c)} ∩
            (⋂ i ∈ (Eᶜ : Finset V),
              {t | 1 + t * (q * d_c) - q * ∑ j, D.A i j * (x j + t * d_x j) ≤ 0}) := by
          ext t; simp [good]; tauto
        rw [heq]
        refine IsClosed.inter (IsClosed.inter (IsClosed.inter isClosed_Ici ?_) ?_) ?_
        · exact isClosed_iInter fun i => isClosed_le continuous_const
            (continuous_const.add (continuous_id.mul continuous_const))
        · exact isClosed_le continuous_const
            (continuous_const.add (continuous_id.mul continuous_const))
        · exact isClosed_biInter fun i _ => isClosed_le (by fun_prop) continuous_const
      exact hclosed.csSup_mem ⟨0, hgood0⟩ hbdd
    -- At `T`, `VA(x', b') = Y * b'^2`!
    let x' := fun i => x i + T * d_x i
    let b' := 1 + T * (q * d_c)
    have hval_T : VA D q x' b' = Y * b' ^ 2 := by
      have hclip : ∑ i, (posPart (b' - q * ∑ j, D.A i j * x' j)) ^ 2 =
          ∑ i, (posPart (r0 i)) ^ 2 := by
        apply Finset.sum_congr rfl; intro i _
        by_cases hi : i ∈ E
        · have hres : b' - q * ∑ j, D.A i j * x' j = r0 i := by
            dsimp only [b', x', r0]
            have : ∑ j, D.A i j * (x j + T * d_x j) =
                (∑ j, D.A i j * x j) + T * ∑ j, D.A i j * d_x j := by
              simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (D.A i _), ← Finset.mul_sum]
            rw [this, hd_Az i hi]; ring
          rw [hres]
        · have h1 := hgood_T.2.2.2 i hi
          have h2 : r0 i < 0 := by
            have : ¬ q * ∑ j, D.A i j * x j ≤ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            dsimp only [r0]; linarith
          have h1' : b' - q * ∑ j, D.A i j * x' j ≤ 0 := h1
          simp [posPart, max_eq_left h1', max_eq_left h2.le]
      have hF_exp : D.Fquad x' = D.Fquad x +
          2 * T * (∑ i, ∑ j, D.F i j * x i * d_x j) + T ^ 2 * D.Fquad d_x := by
        unfold OrientedDigraph.Fquad; dsimp only [x']
        have ht' : ∀ i j, D.F i j * (x i + T * d_x i) * (x j + T * d_x j) =
            D.F i j * x i * x j +
            T * (D.F i j * x i * d_x j + D.F i j * d_x i * x j) +
            T ^ 2 * (D.F i j * d_x i * d_x j) := by intro i j; ring
        have hmid : ∑ i, ∑ j, (D.F i j * x i * d_x j + D.F i j * d_x i * x j) =
            2 * ∑ i, ∑ j, D.F i j * x i * d_x j := by
          simp_rw [Finset.sum_add_distrib]
          have hsym : ∑ i, ∑ j, D.F i j * d_x i * x j = ∑ i, ∑ j, D.F i j * x i * d_x j := by
            rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro j _; rw [D.F_symm j i]; ring
          rw [hsym]; ring
        simp_rw [ht', Finset.sum_add_distrib, ← Finset.mul_sum]
        have hsym : ∑ i, ∑ j, D.F i j * d_x i * x j = ∑ i, ∑ j, D.F i j * x i * d_x j := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; rw [D.F_symm j i]; ring
        rw [show ∑ i, ∑ j, (D.F i j * x i * d_x j + D.F i j * d_x i * x j) =
            2 * ∑ i, ∑ j, D.F i j * x i * d_x j by exact hmid]; ring
      unfold VA; rw [hclip, hF_exp, hF_dc]
      have hY_def : Y = (∑ i, (posPart (r0 i)) ^ 2) + (q / h) * D.Fquad x := rfl
      have hlin_eq : (q / h) * (∑ i, ∑ j, D.F i j * x i * d_x j) = q * Y * d_c := by
        linarith only [hlin_s]
      have hb_sq : b' ^ 2 = 1 + 2 * T * q * d_c + T ^ 2 * q ^ 2 * d_c ^ 2 := by dsimp only [b']; ring
      rw [hb_sq]
      calc (∑ i, (posPart (r0 i)) ^ 2) +
              (q / h) * (D.Fquad x + 2 * T * (∑ i, ∑ j, D.F i j * x i * d_x j) +
                T ^ 2 * (m * Y * d_c ^ 2))
          = ((∑ i, (posPart (r0 i)) ^ 2) + (q / h) * D.Fquad x) +
              2 * T * ((q / h) * (∑ i, ∑ j, D.F i j * x i * d_x j)) +
              T ^ 2 * ((q / h) * m * Y * d_c ^ 2) := by ring
        _ = Y + 2 * T * (q * Y * d_c) + T ^ 2 * (q ^ 2 * Y * d_c ^ 2) := by
              rw [← hY_def, hlin_eq]
              have hm_eq : (q / h) * m = q ^ 2 := by
                dsimp only [m]; field_simp [hh_pos.ne']
              rw [hm_eq]
        _ = Y * (1 + 2 * T * q * d_c + T ^ 2 * q ^ 2 * d_c ^ 2) := by ring
    -- Rule out `b' = 0`: impossible because `E` is nonempty! (If `E = ∅`, `Y = (q/h) F[x] ≥ 1`?
    -- Actually if `b' = 0` and `VA(x', 0) = 0`, then `F[x'] = 0`. Even simpler: check which constraint
    -- is tight at `T`!)
    -- `∑_i posPart (r0 i) > 0` (since `Y > 0` and if all `r0 i ≤ 0` then at `b = 1/2`, `VA(x, 1/2) = Y ≤ Y/4`, contradicting `Y > 0`!).
    have hsum_r_pos : 0 < ∑ i, posPart (r0 i) := by
      by_contra hle; push Not at hle
      have hzero_r : ∀ i, posPart (r0 i) = 0 := fun i =>
        le_antisymm (le_trans (Finset.single_le_sum (fun j _ => le_max_left 0 (r0 j))
          (Finset.mem_univ i)) hle) (le_max_left 0 (r0 i))
      let n : ℝ := (Fintype.card V : ℝ)
      let ε0 : ℝ := Y / (n + 1)
      have hn1_pos : 0 < n + 1 := by dsimp only [n]; positivity
      have hε0_pos : 0 < ε0 := div_pos hY_pos hn1_pos
      have htest : Y * (1 + ε0) ^ 2 ≤ VA D q x (1 + ε0) :=
        hmin x (1 + ε0) (fun i => (hx_pos i).le) (by linarith)
      have hVA_le : VA D q x (1 + ε0) ≤ n * ε0 ^ 2 + Y := by
        unfold VA
        have hc1 : ∑ i, (posPart (1 + ε0 - q * ∑ j, D.A i j * x j)) ^ 2 ≤ n * ε0 ^ 2 := by
          calc ∑ i, (posPart (1 + ε0 - q * ∑ j, D.A i j * x j)) ^ 2
              ≤ ∑ _i : V, ε0 ^ 2 := Finset.sum_le_sum fun i _ => by
                have hri : r0 i ≤ 0 := by
                  have := hzero_r i; dsimp only [posPart] at this
                  linarith [le_max_right 0 (r0 i)]
                have hle_ε : posPart (1 + ε0 - q * ∑ j, D.A i j * x j) ≤ ε0 :=
                  max_le hε0_pos.le (by dsimp only [r0] at hri; linarith)
                have hnn : 0 ≤ posPart (1 + ε0 - q * ∑ j, D.A i j * x j) := le_max_left 0 _
                nlinarith
            _ = n * ε0 ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc0 : ∑ i, (posPart (r0 i)) ^ 2 = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [hzero_r i]; ring)
        have hY_eq : Y = (q / h) * D.Fquad x := by
          dsimp only [Y, VA]; rw [hc0, zero_add]
        linarith only [hc1, hY_eq]
      have hquad : 2 * Y * ε0 + Y * ε0 ^ 2 ≤ n * ε0 ^ 2 := by nlinarith only [htest, hVA_le]
      have h2Y : 2 * Y ≤ n * ε0 := by
        have h1 : 2 * Y * ε0 ≤ n * ε0 ^ 2 := by nlinarith only [hquad, mul_nonneg hY_pos.le (sq_nonneg ε0)]
        nlinarith only [h1, hε0_pos]
      have hlt : n * ε0 < Y := by
        dsimp only [ε0]
        rw [mul_div_assoc', div_lt_iff₀ hn1_pos]; linarith only [hY_pos]
      linarith only [h2Y, hlt, hY_pos]
    have hb'_pos : 0 < b' := by
      have hex_r : ∃ i2, 0 < posPart (r0 i2) := by
        by_contra hall; push Not at hall
        have : ∑ i, posPart (r0 i) ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith
      rcases hex_r with ⟨i2, hi2⟩
      have hr2_pos : 0 < r0 i2 := by
        dsimp only [posPart] at hi2; by_contra hc; push Not at hc
        rw [max_eq_left hc] at hi2; linarith
      have hi2E : i2 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [r0] at hr2_pos; linarith⟩
      have hres : b' - q * ∑ j, D.A i2 j * x' j = r0 i2 := by
        dsimp only [b', x', r0]
        have : ∑ j, D.A i2 j * (x j + T * d_x j) =
            (∑ j, D.A i2 j * x j) + T * ∑ j, D.A i2 j * d_x j := by
          simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (D.A i2 _), ← Finset.mul_sum]
        rw [this, hd_Az i2 hi2E]; ring
      have : 0 ≤ q * ∑ j, D.A i2 j * x' j := mul_nonneg hq_pos.le
        (Finset.sum_nonneg (fun j _ => mul_nonneg (D.A_nonneg i2 j) (hgood_T.2.1 j)))
      linarith
    by_cases hzero_x : ∃ i, x' i = 0
    · rcases hzero_x with ⟨i1, hi1⟩
      have hprop := hproper i1 x' b' hgood_T.2.1 hi1 hgood_T.2.2.1
      rw [hval_T] at hprop
      nlinarith [sq_pos_of_pos hb'_pos]
    · push Not at hzero_x
      have hx'_pos : ∀ i, 0 < x' i := fun i => lt_of_le_of_ne (hgood_T.2.1 i) (Ne.symm (hzero_x i))
      -- Since `T` is maximal, some `i_new ∉ E` must reach contact `r_{i_new}(T) = 0`!
      have hnew_contact : ∃ i, i ∉ E ∧ b' - q * ∑ j, D.A i j * x' j = 0 := by
        by_contra hno; push Not at hno
        have hstrict : ∀ i ∈ Eᶜ, b' - q * ∑ j, D.A i j * x' j < 0 := fun i hi =>
          lt_of_le_of_ne (hgood_T.2.2.2 i (Finset.mem_compl.mp hi)) (hno i (Finset.mem_compl.mp hi))
        let d_diff : V → ℝ := fun i => q * (d_c - ∑ j, D.A i j * d_x j)
        have hδx : ∃ δ > 0, ∀ i, 0 ≤ x' i + δ * d_x i := by
          obtain ⟨j0, _, hj0⟩ := Finset.exists_min_image Finset.univ x' ⟨i0, Finset.mem_univ _⟩
          set Mx := 1 + ∑ i, |d_x i|
          have hMx_pos : 0 < Mx := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (d_x i))]
          refine ⟨x' j0 / Mx, div_pos (hx'_pos j0) hMx_pos, fun i => ?_⟩
          have h1 : |d_x i| < Mx := by
            linarith [Finset.single_le_sum (fun j _ => abs_nonneg (d_x j)) (Finset.mem_univ i)]
          have h2 : |x' j0 / Mx * d_x i| ≤ x' j0 := by
            rw [abs_mul, abs_of_pos (div_pos (hx'_pos j0) hMx_pos)]
            calc (x' j0 / Mx) * |d_x i| ≤ (x' j0 / Mx) * Mx :=
                  mul_le_mul_of_nonneg_left h1.le (div_pos (hx'_pos j0) hMx_pos).le
              _ = x' j0 := div_mul_cancel₀ _ hMx_pos.ne'
          linarith [(abs_le.mp h2).1, hj0 i (Finset.mem_univ i)]
        have hδb : ∃ δ > 0, 0 ≤ b' + δ * (q * d_c) := by
          set Mb := 1 + |q * d_c|
          have hMb_pos : 0 < Mb := by linarith [abs_nonneg (q * d_c)]
          refine ⟨b' / Mb, div_pos hb'_pos hMb_pos, ?_⟩
          have h2 : |b' / Mb * (q * d_c)| ≤ b' := by
            rw [abs_mul, abs_of_pos (div_pos hb'_pos hMb_pos)]
            calc (b' / Mb) * |q * d_c| ≤ (b' / Mb) * Mb :=
                  mul_le_mul_of_nonneg_left (by linarith) (div_pos hb'_pos hMb_pos).le
              _ = b' := div_mul_cancel₀ _ hMb_pos.ne'
          linarith [(abs_le.mp h2).1]
        have hδc : ∃ δ > 0, ∀ i, i ∉ E → b' - q * ∑ j, D.A i j * x' j + δ * d_diff i ≤ 0 := by
          by_cases hne : Eᶜ.Nonempty
          · obtain ⟨j0, hj0_m, hj0_max⟩ := Finset.exists_max_image Eᶜ
              (fun i => b' - q * ∑ j, D.A i j * x' j) hne
            have hgap_pos : 0 < -(b' - q * ∑ j, D.A j0 j * x' j) := by linarith [hstrict j0 hj0_m]
            set Md := 1 + ∑ i, |d_diff i|
            have hMd_pos : 0 < Md := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => abs_nonneg (d_diff i))]
            refine ⟨(-(b' - q * ∑ j, D.A j0 j * x' j)) / Md, div_pos hgap_pos hMd_pos, fun i hi => ?_⟩
            have h1 : |d_diff i| < Md := by
              linarith [Finset.single_le_sum (fun j _ => abs_nonneg (d_diff j)) (Finset.mem_univ i)]
            have h2 : |(-(b' - q * ∑ j, D.A j0 j * x' j)) / Md * d_diff i| ≤
                -(b' - q * ∑ j, D.A j0 j * x' j) := by
              rw [abs_mul, abs_of_pos (div_pos hgap_pos hMd_pos)]
              calc (-(b' - q * ∑ j, D.A j0 j * x' j) / Md) * |d_diff i|
                  ≤ (-(b' - q * ∑ j, D.A j0 j * x' j) / Md) * Md :=
                      mul_le_mul_of_nonneg_left h1.le (div_pos hgap_pos hMd_pos).le
                _ = -(b' - q * ∑ j, D.A j0 j * x' j) := div_mul_cancel₀ _ hMd_pos.ne'
            have hri := hj0_max i (Finset.mem_compl.mpr hi)
            linarith [(abs_le.mp h2).2, hri]
          · exact ⟨1, one_pos, fun i hi => absurd ⟨i, Finset.mem_compl.mpr hi⟩ hne⟩
        rcases hδx with ⟨δ1, hδ1, hx1⟩
        rcases hδb with ⟨δ2, hδ2, hb2⟩
        rcases hδc with ⟨δ3, hδ3, hc3⟩
        set δ := min δ1 (min δ2 δ3)
        have hδ_pos : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
        have hgood_ext : good (T + δ) := by
          refine ⟨by linarith, fun i => ?_, ?_, fun i hi => ?_⟩
          · have hle : δ ≤ δ1 := min_le_left _ _
            have h0 : 0 ≤ x' i := (hx'_pos i).le
            have h1 := hx1 i
            have heq : x i + (T + δ) * d_x i = x' i + δ * d_x i := by dsimp only [x']; ring
            rw [heq]
            by_cases hd : 0 ≤ d_x i
            · have : δ * d_x i ≤ δ1 * d_x i := mul_le_mul_of_nonneg_right hle hd
              have : 0 ≤ δ * d_x i := mul_nonneg hδ_pos.le hd
              linarith
            · push Not at hd
              have : δ1 * d_x i ≤ δ * d_x i := mul_le_mul_of_nonpos_right hle hd.le
              linarith
          · have hle : δ ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
            have heq : 1 + (T + δ) * (q * d_c) = b' + δ * (q * d_c) := by dsimp only [b']; ring
            rw [heq]
            by_cases hd : 0 ≤ q * d_c
            · have : 0 ≤ δ * (q * d_c) := mul_nonneg hδ_pos.le hd; linarith
            · push Not at hd
              have : δ2 * (q * d_c) ≤ δ * (q * d_c) := mul_le_mul_of_nonpos_right hle hd.le
              linarith
          · have hle : δ ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
            have heq : 1 + (T + δ) * (q * d_c) - q * ∑ j, D.A i j * (x j + (T + δ) * d_x j) =
                (b' - q * ∑ j, D.A i j * x' j) + δ * d_diff i := by
              dsimp only [b', x', d_diff]
              have : ∑ j, D.A i j * (x j + (T + δ) * d_x j) =
                  (∑ j, D.A i j * (x j + T * d_x j)) + δ * ∑ j, D.A i j * d_x j := by
                have hpt : ∀ j, D.A i j * (x j + (T + δ) * d_x j) =
                    D.A i j * (x j + T * d_x j) + δ * (D.A i j * d_x j) := fun j => by ring
                simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
              rw [this]; ring
            rw [heq]
            have h0 := hstrict i (Finset.mem_compl.mpr hi)
            have h1 := hc3 i hi
            by_cases hd : 0 ≤ d_diff i
            · have hmul : δ * d_diff i ≤ δ3 * d_diff i := mul_le_mul_of_nonneg_right hle hd
              linarith
            · push Not at hd
              have : δ * d_diff i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hδ_pos.le hd.le
              linarith
        exact absurd (le_csSup hbdd hgood_ext) (by linarith)
      rcases hnew_contact with ⟨inew, hinew_notE, hinew_eq⟩
      have hE_sub : E ⊆ Finset.univ.filter (fun i => q * ∑ j, D.A i j * x' j ≤ b') := by
        intro i hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hres : b' - q * ∑ j, D.A i j * x' j = r0 i := by
          dsimp only [b', x', r0]
          have : ∑ j, D.A i j * (x j + T * d_x j) =
              (∑ j, D.A i j * x j) + T * ∑ j, D.A i j * d_x j := by
            simp_rw [mul_add, Finset.sum_add_distrib, mul_left_comm (D.A i _), ← Finset.mul_sum]
          rw [this, hd_Az i hi]; ring
        have hr0_nn : 0 ≤ r0 i := by
          dsimp only [r0]; linarith [(Finset.mem_filter.mp hi).2]
        linarith
      have hnew_mem : inew ∈ Finset.univ.filter (fun i => q * ∑ j, D.A i j * x' j ≤ b') :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      have hcard_lt : E.card < (Finset.univ.filter (fun i => q * ∑ j, D.A i j * x' j ≤ b')).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hE_sub, fun heq => hinew_notE (heq ▸ hnew_mem)⟩)
      exact absurd (hmax_E x' b' hx'_pos hb'_pos hval_T) (not_le_of_gt hcard_lt)
  have hmul := mul_lt_mul_of_pos_left hQ_pos hh_pos
  have hL : h * Q = q * (D.Fquad z - m * Y * c ^ 2) := by
    dsimp only [Q, m]; field_simp [hh_pos.ne']
  have hgt : 0 < q * (D.Fquad z - m * Y * c ^ 2) := by linarith
  have := pos_of_mul_pos_right hgt hq_pos.le; linarith

/-- **Turn 35 §3.5 `(23a)` Disjoint-Cliques Corollary (exact centered proof)**:
For any finite set `S` whose induced undirected graph is a disjoint union of cliques
(i.e. non-adjacency is transitive on `S`, equivalently adjacency + equality is an equivalence
relation on `S`), `|S| ≤ |E|`! -/
theorem branch2_disjoint_cliques_le_contacts_exact {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q Y : ℝ) (hq : 3 ≤ q) (hY_nn : 0 ≤ Y)
    (E : Finset V)
    (hrank : ∀ (z : V → ℝ) (c : ℝ), z ≠ 0 → (∀ i ∈ E, ∑ j, D.A i j * z j = c) →
      q * (q - 2) * Y * c ^ 2 < D.Fquad z)
    (S : Finset V)
    (hequiv : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
      (i = j ∨ D.adj i j = true ∨ D.adj j i = true) →
      (j = k ∨ D.adj j k = true ∨ D.adj k j = true) →
      (i = k ∨ D.adj i k = true ∨ D.adj k i = true)) :
    S.card ≤ E.card := by
  by_contra hgt; push Not at hgt
  let ext : (S → ℝ) → (V → ℝ) := fun z j => if h : j ∈ S then z ⟨j, h⟩ else 0
  have hF_nonpos : ∀ zS : S → ℝ, ∑ j : S, zS j = 0 → D.Fquad (ext zS) ≤ 0 := by
    intro zS hsum0
    -- Define the clique relation `u ~ v := u = v ∨ adj u v ∨ adj v u` on `S`.
    let rel : S → S → Prop := fun a b => a.1 = b.1 ∨ D.adj a.1 b.1 = true ∨ D.adj b.1 a.1 = true
    have hrel_refl : ∀ a : S, rel a a := fun _ => Or.inl rfl
    have hrel_symm : ∀ a b : S, rel a b → rel b a := fun _ _ h => by
      rcases h with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hrel_trans : ∀ a b c : S, rel a b → rel b c → rel a c := fun a b c =>
      hequiv a.1 a.2 b.1 b.2 c.1 c.2
    -- `F (a.1) (b.1) = if rel a b then 0 else 1`.
    have hF_eq : ∀ a b : S, D.F a.1 b.1 = 1 - if rel a b then (1 : ℝ) else 0 := by
      intro a b; simp only [OrientedDigraph.F, rel]
      by_cases h1 : a.1 = b.1
      · simp [h1]
      · by_cases h2 : D.adj a.1 b.1 = true
        · simp [h1, h2]
        · simp only [Bool.not_eq_true] at h2
          by_cases h3 : D.adj b.1 a.1 = true
          · simp [h1, h2, h3]
          · simp only [Bool.not_eq_true] at h3
            simp [h1, h2, h3]
    have hFq : D.Fquad (ext zS) =
        (∑ a : S, zS a) ^ 2 - ∑ a : S, ∑ b : S, if rel a b then zS a * zS b else 0 := by
      unfold OrientedDigraph.Fquad
      have hsub' : ∑ i, ∑ j, D.F i j * ext zS i * ext zS j =
          ∑ a : S, ∑ b : S, D.F a.1 b.1 * zS a * zS b := by
        calc ∑ i, ∑ j, D.F i j * ext zS i * ext zS j
            = ∑ i ∈ S, ∑ j, D.F i j * ext zS i * ext zS j := by
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro i _ hi; exact Finset.sum_eq_zero (fun j _ => by simp [ext, hi])
          _ = ∑ i ∈ S, ∑ j ∈ S, D.F i j * ext zS i * ext zS j := by
                apply Finset.sum_congr rfl; intro i _
                symm; apply Finset.sum_subset (Finset.subset_univ _)
                intro j _ hj; simp [ext, hj]
          _ = ∑ a : S, ∑ b : S, D.F a.1 b.1 * zS a * zS b := by
                rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro a _
                rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro b _
                simp [ext, a.2, b.2]
      rw [hsub']
      simp_rw [hF_eq]
      have ht : ∀ a b : S, (1 - if rel a b then (1 : ℝ) else 0) * zS a * zS b =
          zS a * zS b - if rel a b then zS a * zS b else 0 := by
        intro a b; split_ifs <;> ring
      simp_rw [ht, Finset.sum_sub_distrib]
      congr 1; rw [sq, Finset.sum_mul]; congr 1; ext a; rw [Finset.mul_sum]
    rw [hFq, hsum0, zero_pow (by norm_num : 2 ≠ 0), zero_sub]
    -- Show `∑ a, ∑ b, [rel a b] zS a zS b ≥ 0` by grouping by equivalence class!
    have hnn : 0 ≤ ∑ a : S, ∑ b : S, if rel a b then zS a * zS b else 0 := by
      let cls : S → Finset S := fun a => Finset.univ.filter (fun b => rel a b)
      have hcls_eq : ∀ a b : S, rel a b → cls a = cls b := by
        intro a b hab; ext c; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hac => hrel_trans b a c (hrel_symm a b hab) hac,
               fun hbc => hrel_trans a b c hab hbc⟩
      let classes : Finset (Finset S) := Finset.univ.image cls
      have hpart : ∑ a : S, ∑ b : S, (if rel a b then zS a * zS b else 0) =
          ∑ C ∈ classes, (∑ a ∈ C, zS a) ^ 2 := by
        calc ∑ a : S, ∑ b : S, (if rel a b then zS a * zS b else 0)
            = ∑ a : S, zS a * (∑ b ∈ cls a, zS b) := by
                apply Finset.sum_congr rfl; intro a _
                simp only [cls, Finset.sum_filter, Finset.mul_sum]
                congr 1; ext b; split_ifs <;> ring
          _ = ∑ C ∈ classes, ∑ a ∈ Finset.univ.filter (fun a => cls a = C),
                zS a * (∑ b ∈ cls a, zS b) := by
                exact (Finset.sum_fiberwise_of_maps_to
                  (fun a _ => Finset.mem_image_of_mem cls (Finset.mem_univ a))
                  (fun a => zS a * ∑ b ∈ cls a, zS b)).symm
          _ = ∑ C ∈ classes, ∑ a ∈ C, zS a * (∑ b ∈ C, zS b) := by
                apply Finset.sum_congr rfl; intro C hC
                rcases Finset.mem_image.mp hC with ⟨a0, _, rfl⟩
                have hf_eq : Finset.univ.filter (fun a => cls a = cls a0) = cls a0 := by
                  ext a; simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  · intro h; have : a ∈ Finset.univ.filter (fun b => rel a b) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel_refl a⟩
                    rw [h] at this; exact (Finset.mem_filter.mp this).2
                  · intro h; exact (hcls_eq a0 a h).symm
                rw [hf_eq]
                exact Finset.sum_congr rfl (fun a ha => by
                  rw [hcls_eq a0 a (Finset.mem_filter.mp ha).2])
          _ = ∑ C ∈ classes, (∑ a ∈ C, zS a) ^ 2 := by
                apply Finset.sum_congr rfl; intro C _; rw [← Finset.sum_mul, sq]
      rw [hpart]; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    linarith
  -- First handle `E = ∅` directly by taking any nonzero centered `zS`!
  by_cases hE_empty : E = ∅
  · rw [hE_empty, Finset.card_empty] at hgt
    have hcard_ge1 : 1 ≤ S.card := by omega
    by_cases hcard1 : S.card = 1
    · rcases Finset.card_eq_one.mp hcard1 with ⟨s0, hs0⟩
      let z : V → ℝ := fun j => if j = s0 then 1 else 0
      have hz_ne : z ≠ 0 := fun h => by have := congrFun h s0; simp [z] at this
      have hF_gt := hrank z 0 hz_ne (fun i hi => by simp [hE_empty] at hi)
      have hF0 : D.Fquad z = 0 := by
        unfold OrientedDigraph.Fquad
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        by_cases hi : i = s0
        · by_cases hj : j = s0
          · subst hi; subst hj; simp [D.F_self]
          · simp [z, hi, hj]
        · simp [z, hi]
      rw [hF0] at hF_gt; linarith
    · have hcard_ge2 : 2 ≤ S.card := by omega
      rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨s1, hs1, s2, hs2, hne⟩
      let zS : S → ℝ := fun j => if j.1 = s1 then 1 else if j.1 = s2 then -1 else 0
      have hsum0 : ∑ j : S, zS j = 0 := by
        have : ∑ j : S, zS j = ∑ j ∈ S, (if j = s1 then (1 : ℝ) else if j = s2 then -1 else 0) := by
          rw [← Finset.sum_attach S]; rfl
        rw [this]
        have hsum_ite : ∑ j ∈ S, (if j = s1 then (1 : ℝ) else if j = s2 then -1 else 0) =
            (∑ j ∈ S, if j = s1 then (1 : ℝ) else 0) +
            ∑ j ∈ S, if j = s2 then (-1 : ℝ) else 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by by_cases hj : j = s1 <;> simp [hj, hne]
        rw [hsum_ite, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp [hs1, hs2]
      have hz_ne : ext zS ≠ 0 := fun h => by
        have := congrFun h s1; simp [ext, zS, hs1] at this
      have hF_gt := hrank (ext zS) 0 hz_ne (fun i hi => by simp [hE_empty] at hi)
      have hF_le := hF_nonpos zS hsum0
      linarith
  have hE_ne : E.Nonempty := Finset.nonempty_iff_ne_empty.mpr hE_empty
  -- Construct a nonzero `(zS, c)` with `∑ zS = 0` and `A_{E,:} (ext zS) = c • 1` by `finrank`!
  let f : (S → ℝ) × ℝ →ₗ[ℝ] (E → ℝ) × ℝ :=
    { toFun := fun p => (fun i => (∑ j : S, D.A i.1 j.1 * p.1 j) - p.2, ∑ j : S, p.1 j)
      map_add' := fun p1 p2 => by
        apply Prod.ext
        · ext i; dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          simp_rw [mul_add, Finset.sum_add_distrib]; ring
        · dsimp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
          exact Finset.sum_add_distrib
      map_smul' := fun r p => by
        apply Prod.ext
        · ext i; dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          rw [mul_sub, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ => by ring
        · dsimp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          exact (Finset.mul_sum ..).symm }
  have hnot_inj : ¬ Function.Injective f := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_prod, Module.finrank_pi, Fintype.card_coe, Module.finrank_self] at hle
    omega
  have hker : ∃ p : (S → ℝ) × ℝ, p ≠ 0 ∧ f p = 0 := by
    by_contra hall; push Not at hall; apply hnot_inj
    rw [injective_iff_map_eq_zero]
    intro p hp; by_contra hne; exact hall p hne hp
  rcases hker with ⟨⟨zS, c⟩, hp_ne, hfp⟩
  have hsum0 : ∑ j : S, zS j = 0 := congrArg Prod.snd hfp
  have hAz : ∀ i ∈ E, ∑ j, D.A i j * ext zS j = c := by
    intro i hi
    have h := congrFun (congrArg Prod.fst hfp) ⟨i, hi⟩
    change (∑ j : S, D.A i j.1 * zS j) - c = 0 at h
    have heq : ∑ j, D.A i j * ext zS j = ∑ j : S, D.A i j.1 * zS j := by
      calc ∑ j, D.A i j * ext zS j
          = ∑ j ∈ S, D.A i j * ext zS j := by
              symm; apply Finset.sum_subset (Finset.subset_univ _)
              intro j _ hj; simp [ext, hj]
        _ = ∑ j : S, D.A i j.1 * zS j := by
              rw [← Finset.sum_attach S]; apply Finset.sum_congr rfl; intro j _
              simp [ext, j.2]
    linarith
  have hz_ne : ext zS ≠ 0 := by
    intro hz0
    have hc0 : c = 0 := by
      rcases hE_ne with ⟨i0, hi0⟩
      have := hAz i0 hi0; rw [hz0] at this; simpa using this.symm
    have hzS0 : zS = 0 := funext fun j => by
      have := congrFun hz0 j.1; simp [ext, j.2] at this; exact this
    exact hp_ne (Prod.ext hzS0 hc0)
  have hF_gt := hrank (ext zS) c hz_ne hAz
  have hF_le := hF_nonpos zS hsum0
  have hmc_nn : 0 ≤ q * (q - 2) * Y * c ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hY_nn) (sq_nonneg c)
  linarith

/-- **Turn 35 §3.5 Corollary (Independent Set Special Case)**:
Every independent set `S` (no arcs inside `S`) satisfies `|S| ≤ |E|`. -/
theorem branch2_independent_set_le_contacts {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (q Y : ℝ) (hq : 3 ≤ q) (hY_nn : 0 ≤ Y)
    (E : Finset V)
    (hrank : ∀ (z : V → ℝ) (c : ℝ), z ≠ 0 → (∀ i ∈ E, ∑ j, D.A i j * z j = c) →
      q * (q - 2) * Y * c ^ 2 < D.Fquad z)
    (S : Finset V)
    (hind : ∀ i ∈ S, ∀ j ∈ S, D.adj i j = false) :
    S.card ≤ E.card := by
  exact branch2_disjoint_cliques_le_contacts_exact D q Y hq hY_nn E hrank S (by
    intro i hi j hj k hk h1 h2
    rcases h1 with rfl | h1 | h1
    · exact h2
    · rw [hind i hi j hj] at h1; cases h1
    · rw [hind j hj i hi] at h1; cases h1)

end DATG.Batch7.TrackC

import Mathlib

/-!
# DATG Module 3: Cubic Fiber Coalescence Identity (Turn 13 Theorem 7)

Formalizes `dag_turn13_trackB.md` §8 (equations (26)–(28)) for all integers `q ≥ 3`
and specialized cleanly at `q = 3`:
1. `overlap_partition_identity` (eq. (26)):
   `q * P * (P - 1) = q * (E0 - L0) - ∑_{a=1}^{q-2} D_a + ∑_{a=1}^{q-2} V_a`.
2. `cubic_fiber_identity` (eq. (28)):
   exact algebraic decomposition on each selector fiber `S = σ⁻¹(j)`:
   `q * s * (E_S + U_S) - s * D_S = R_S + ∑_{i→k in S} p_i p_k d_{ik} + q ∑_{i∈S} p_i [(e_i - G_i)(s - m'_i) + μ_i(s + m'_i - n'_i)]`.
3. `cubic_fiber_form_nonneg`:
   `R_S ≥ 0` on any triangle-free oriented digraph (all 6 distinct triple types and repeated-label
   pairs are nonnegative for `q ≥ 3`), giving `cubic_fiber_nonneg`: `q * (E0 + U) ≥ D_1`.
4. `coalescence_overlap_lower_bound` (eq. (27)):
   for all `q ≥ 3`: `q * P * (1 - P) + ∑_{a=1}^{q-2} V_a ≤ q * (L0 + U) + ∑_{a=2}^{q-2} D_a`;
   and at `q = 3`, `U ≥ (1 / 2) * P * (1 - P) + (1 / 6) * V_1`.
5. `sink_in_out_neighborhood_CH3`:
   at `q = 3`, if every out-neighborhood contains a sink of itself (`Disjoint (O (σ i)) (O i)`),
   then `P ≥ 1`.
-/

namespace DATG.CubicFiber

open scoped BigOperators
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite loopless oriented triangle-free digraph. -/
structure TriFreeDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v
  no2 : ∀ v u, u ∈ out v → v ∉ out u
  no3 : ∀ v u x, u ∈ out v → x ∈ out u → v ∉ out x

/-- In-neighborhood of `v`. -/
def TriFreeDigraph.inn (D : TriFreeDigraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => v ∈ D.out u

lemma mem_inn {D : TriFreeDigraph V} {u v : V} : u ∈ D.inn v ↔ v ∈ D.out u := by
  simp [TriFreeDigraph.inn]

/-- Undirected gap predicate. -/
def TriFreeDigraph.gap (D : TriFreeDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : TriFreeDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold TriFreeDigraph.gap
  infer_instance

/-- Gap neighborhood of `i`. -/
def TriFreeDigraph.gapSet (D : TriFreeDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.gap i j

/-- Mass of a vertex subset under weight `p`. -/
def smass (p : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, p v

/-- The `(q - 2)`-step selector union `T_i = ⋃_{a=1}^{q-2} O_{σ^a i}`. -/
def reachT (q : ℕ) (D : TriFreeDigraph V) (σ : V → V) (i : V) : Finset V :=
  (Finset.Icc 1 (q - 2)).biUnion fun a => D.out (σ^[a] i)

/-- The overlap mass `μ_i = p(O_i ∩ T_i)`. -/
def overlapMu (q : ℕ) (D : TriFreeDigraph V) (p : V → ℝ) (σ : V → V) (i : V) : ℝ :=
  smass p (D.out i ∩ reachT q D σ i)

/-- The uncovered set `U_i = V \ ({i} ∪ I_i ∪ O_i ∪ T_i)`. -/
def uncovSet (q : ℕ) (D : TriFreeDigraph V) (σ : V → V) (i : V) : Finset V :=
  Finset.univ \ (insert i (D.inn i) ∪ D.out i ∪ reachT q D σ i)

/-- Uncovered mass `e_i = p(U_i)`. -/
def uncovE (q : ℕ) (D : TriFreeDigraph V) (p : V → ℝ) (σ : V → V) (i : V) : ℝ :=
  smass p (uncovSet q D σ i)

/-- Multiplicity excess `L_i = ∑_{a=0}^{q-2} p(O_{σ^a i}) - p(O_i ∪ T_i)`. -/
def multExcess (q : ℕ) (D : TriFreeDigraph V) (p : V → ℝ) (σ : V → V) (i : V) : ℝ :=
  (∑ a ∈ Finset.Icc 0 (q - 2), smass p (D.out (σ^[a] i))) - smass p (D.out i ∪ reachT q D σ i)

/-- Pushforward mass `b_a(j) = ∑_{i : σ^a i = j} p_i`. -/
def pushMass (p : V → ℝ) (σ : V → V) (a : ℕ) (j : V) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => σ^[a] i = j), p i

/-- Collision mass `D_a = (∑ b_a^2 - ∑ p^2) / 2`. -/
noncomputable def collD (p : V → ℝ) (σ : V → V) (a : ℕ) : ℝ :=
  ((∑ j : V, (pushMass p σ a j) ^ 2) - ∑ i : V, (p i) ^ 2) / 2

/-- Pushforward variance `V_a = ∑ (p - b_a)^2 / 2`. -/
noncomputable def varV (p : V → ℝ) (σ : V → V) (a : ℕ) : ℝ :=
  (∑ i : V, (p i - pushMass p σ a i) ^ 2) / 2

/-- Fiber of selector `σ` over head `j`: `S_j = σ⁻¹(j)`. -/
def fiber (σ : V → V) (j : V) : Finset V :=
  Finset.univ.filter fun i => σ i = j

/-- Common `T` set of a fiber over `j`: `⋃_{a=1}^{q-2} O_{σ^{a-1} j}`. -/
def fiberT (q : ℕ) (D : TriFreeDigraph V) (σ : V → V) (j : V) : Finset V :=
  (Finset.Icc 1 (q - 2)).biUnion fun a => D.out (σ^[a - 1] j)

/-- Unordered collision mass inside a subset `S`: `(s^2 - ∑_{i∈S} p_i^2) / 2`. -/
noncomputable def subsetColl (p : V → ℝ) (S : Finset V) : ℝ :=
  ((smass p S) ^ 2 - ∑ i ∈ S, (p i) ^ 2) / 2

/-- Unordered gap pair mass inside a subset `S`: `(∑_{i∈S} p_i * p(F_i ∩ S)) / 2`. -/
noncomputable def subsetGap (D : TriFreeDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  (∑ i ∈ S, p i * smass p (D.gapSet i ∩ S)) / 2

/-- Arc double-count identity `∑ i, p_i * p(I_i) = ∑ i, p_i * p(O_i)`. -/
lemma sum_p_inn_eq_sum_p_out (D : TriFreeDigraph V) (p : V → ℝ) :
    ∑ i : V, p i * smass p (D.inn i) = ∑ i : V, p i * smass p (D.out i) := by
  have h1 : ∑ i : V, ∑ k ∈ D.inn i, p i * p k = ∑ k : V, ∑ i ∈ D.out k, p k * p i := by
    simp_rw [TriFreeDigraph.inn, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun i => i ∈ D.out k) = D.out k := by ext i; simp
    rw [hf]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simpa only [smass, Finset.mul_sum] using h1

/-- `∑ j, b_a(j) = ∑ i, p_i`. -/
lemma sum_pushMass (p : V → ℝ) (σ : V → V) (a : ℕ) :
    ∑ j : V, pushMass p σ a j = ∑ i : V, p i := by
  simp_rw [pushMass, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by simp

/-- Reindexing identity `∑ i, p_i * f(σ^a i) = ∑ j, b_a(j) * f(j)`. -/
lemma sum_mul_push (p f : V → ℝ) (σ : V → V) (a : ℕ) :
    ∑ i : V, p i * f (σ^[a] i) = ∑ j : V, pushMass p σ a j * f j := by
  simp_rw [pushMass, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => by simp

/-- `V_a - D_a = ∑ p^2 - ∑ p * b_a`. -/
lemma varV_sub_collD (p : V → ℝ) (σ : V → V) (a : ℕ) :
    varV p σ a - collD p σ a = (∑ i : V, (p i) ^ 2) - ∑ i : V, p i * pushMass p σ a i := by
  unfold varV collD
  have hexp : ∑ i : V, (p i - pushMass p σ a i) ^ 2 =
      (∑ i : V, (p i) ^ 2) - 2 * (∑ i : V, p i * pushMass p σ a i) +
      ∑ i : V, (pushMass p σ a i) ^ 2 := by
    have hpt : ∀ i : V, (p i - pushMass p σ a i) ^ 2 =
        (p i) ^ 2 - 2 * (p i * pushMass p σ a i) + (pushMass p σ a i) ^ 2 := fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp]
  ring

/-! ### 1. Exact overlap partition identity (Turn 13 eq. (26)) -/

/-- Exact overlap partition identity (Turn 13 eq. (26)):
`q * P * (P - 1) = q * (E0 - L0) - ∑_{a=1}^{q-2} D_a + ∑_{a=1}^{q-2} V_a`. -/
theorem overlap_partition_identity {q : ℕ} (hq : 3 ≤ q) (D : TriFreeDigraph V)
    (p : V → ℝ) (σ : V → V)
    (heq : ∀ i : V, p i + (q : ℝ) * smass p (D.out i) = 1)
    (hT_disj : ∀ i : V, Disjoint (reachT q D σ i) (insert i (D.inn i))) :
    let P := ∑ i : V, p i
    let E0 := ∑ i : V, p i * uncovE q D p σ i
    let L0 := ∑ i : V, p i * multExcess q D p σ i
    (q : ℝ) * P * (P - 1) =
      (q : ℝ) * (E0 - L0) - (∑ a ∈ Finset.Icc 1 (q - 2), collD p σ a) +
      ∑ a ∈ Finset.Icc 1 (q - 2), varV p σ a := by
  intro P E0 L0
  -- Partition of V at each root i: {i}, I_i, O_i ∪ T_i, U_i are pairwise disjoint.
  have hpart : ∀ i : V,
      P = p i + smass p (D.inn i) + smass p (D.out i ∪ reachT q D σ i) + uncovE q D p σ i := by
    intro i
    have d_i_inn : Disjoint ({i} : Finset V) (D.inn i) := by
      rw [Finset.disjoint_singleton_left]; intro h; exact D.loopless i (mem_inn.mp h)
    have d_ins_out : Disjoint (insert i (D.inn i)) (D.out i) := by
      rw [Finset.disjoint_left]; intro v hv hvo
      rcases Finset.mem_insert.mp hv with rfl | hvi
      · exact D.loopless v hvo
      · exact D.no2 i v hvo (mem_inn.mp hvi)
    have d_ins_T : Disjoint (insert i (D.inn i)) (reachT q D σ i) := (hT_disj i).symm
    have d_a_b : Disjoint (insert i (D.inn i)) (D.out i ∪ reachT q D σ i) :=
      Finset.disjoint_union_right.mpr ⟨d_ins_out, d_ins_T⟩
    have hsub : insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_all : smass p (insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i)) +
        uncovE q D p σ i = P := by
      have hdisj_u : Disjoint (insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i))
          (uncovSet q D σ i) := by
        unfold uncovSet
        rw [← Finset.union_assoc]
        exact disjoint_sdiff_self_right
      have hunion_u : (insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i)) ∪ uncovSet q D σ i =
          Finset.univ := by
        unfold uncovSet
        rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      have hsum_u : smass p ((insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i)) ∪ uncovSet q D σ i) =
          smass p (insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i)) + uncovE q D p σ i :=
        Finset.sum_union hdisj_u
      rw [hunion_u] at hsum_u
      exact hsum_u.symm
    have h1 : smass p (insert i (D.inn i) ∪ (D.out i ∪ reachT q D σ i)) =
        smass p (insert i (D.inn i)) + smass p (D.out i ∪ reachT q D σ i) :=
      Finset.sum_union d_a_b
    have h2 : smass p (insert i (D.inn i)) = p i + smass p (D.inn i) := by
      unfold smass
      rw [Finset.sum_insert (by intro h; exact D.loopless i (mem_inn.mp h))]
    linarith only [hsum_all, h1, h2]
  have hpart' : ∀ i : V,
      (q : ℝ) * P =
        (q : ℝ) * p i + (q : ℝ) * smass p (D.inn i) +
        (∑ a ∈ Finset.Icc 0 (q - 2), (q : ℝ) * smass p (D.out (σ^[a] i))) -
        (q : ℝ) * multExcess q D p σ i + (q : ℝ) * uncovE q D p σ i := by
    intro i
    have hp := hpart i
    have hme : multExcess q D p σ i =
        (∑ a ∈ Finset.Icc 0 (q - 2), smass p (D.out (σ^[a] i))) -
        smass p (D.out i ∪ reachT q D σ i) := rfl
    have hms : (∑ a ∈ Finset.Icc 0 (q - 2), (q : ℝ) * smass p (D.out (σ^[a] i))) =
        (q : ℝ) * ∑ a ∈ Finset.Icc 0 (q - 2), smass p (D.out (σ^[a] i)) :=
      (Finset.mul_sum _ _ _).symm
    rw [hms, hme, hp]
    ring
  -- Multiply by p i and sum over i.
  have hsum_eq : (q : ℝ) * P * P =
      (q : ℝ) * (∑ i : V, (p i) ^ 2) +
      (q : ℝ) * (∑ i : V, p i * smass p (D.inn i)) +
      (∑ a ∈ Finset.Icc 0 (q - 2), ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i)))) -
      (q : ℝ) * L0 + (q : ℝ) * E0 := by
    have hpt : ∀ i : V, p i * ((q : ℝ) * P) =
        (q : ℝ) * (p i) ^ 2 + (q : ℝ) * (p i * smass p (D.inn i)) +
        (∑ a ∈ Finset.Icc 0 (q - 2), p i * ((q : ℝ) * smass p (D.out (σ^[a] i)))) -
        (q : ℝ) * (p i * multExcess q D p σ i) + (q : ℝ) * (p i * uncovE q D p σ i) := by
      intro i
      rw [hpart' i, mul_add, mul_sub, mul_add, mul_add, Finset.mul_sum]
      ring
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
    have hlhs : ∑ i : V, p i * ((q : ℝ) * P) = (q : ℝ) * P * P := by
      rw [← Finset.sum_mul]; ring
    rw [hlhs] at hs
    rw [hs]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsw : ∑ x : V, p x * ((q : ℝ) * ∑ i ∈ Finset.Icc 0 (q - 2), smass p (D.out (σ^[i] x))) =
        ∑ a ∈ Finset.Icc 0 (q - 2), ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i))) := by
      calc ∑ x : V, p x * ((q : ℝ) * ∑ i ∈ Finset.Icc 0 (q - 2), smass p (D.out (σ^[i] x)))
          = ∑ x : V, ∑ i ∈ Finset.Icc 0 (q - 2), p x * ((q : ℝ) * smass p (D.out (σ^[i] x))) :=
            Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum, Finset.mul_sum]
        _ = ∑ a ∈ Finset.Icc 0 (q - 2), ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i))) :=
            Finset.sum_comm
    rw [hsw]
  -- Evaluate each q * outSum using heq.
  have hqout : ∀ j : V, (q : ℝ) * smass p (D.out j) = 1 - p j := fun j => by linarith only [heq j]
  have hinn_val : (q : ℝ) * ∑ i : V, p i * smass p (D.inn i) = P - ∑ i : V, (p i) ^ 2 := by
    rw [sum_p_inn_eq_sum_p_out, Finset.mul_sum]
    calc ∑ i : V, (q : ℝ) * (p i * smass p (D.out i))
        = ∑ i : V, p i * (1 - p i) :=
          Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mul_comm (q : ℝ) (p i), mul_assoc, hqout i]
      _ = ∑ i : V, (p i - (p i) ^ 2) := Finset.sum_congr rfl fun i _ => by ring
      _ = P - ∑ i : V, (p i) ^ 2 := by rw [Finset.sum_sub_distrib]
  have ha_val : ∀ a : ℕ,
      ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i))) =
      P - ∑ j : V, p j * pushMass p σ a j := by
    intro a
    rw [sum_mul_push p (fun j => (q : ℝ) * smass p (D.out j)) σ a]
    calc ∑ j : V, pushMass p σ a j * ((q : ℝ) * smass p (D.out j))
        = ∑ j : V, pushMass p σ a j * (1 - p j) :=
          Finset.sum_congr rfl fun j _ => by rw [hqout j]
      _ = (∑ j : V, pushMass p σ a j) - ∑ j : V, p j * pushMass p σ a j := by
          have : ∀ j : V, pushMass p σ a j * (1 - p j) = pushMass p σ a j - p j * pushMass p σ a j :=
            fun j => by ring
          simp_rw [this]
          rw [Finset.sum_sub_distrib]
      _ = P - ∑ j : V, p j * pushMass p σ a j := by rw [sum_pushMass]
  have hsplit_Icc : Finset.Icc 0 (q - 2) = insert 0 (Finset.Icc 1 (q - 2)) := by
    ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsum_a : ∑ a ∈ Finset.Icc 0 (q - 2), ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i))) =
      ((q : ℝ) - 1) * P - (∑ i : V, (p i) ^ 2) -
      ∑ a ∈ Finset.Icc 1 (q - 2), ∑ j : V, p j * pushMass p σ a j := by
    rw [hsplit_Icc, Finset.sum_insert (by simp)]
    have h0 : ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[0] i))) = P - ∑ i : V, (p i) ^ 2 := by
      have := ha_val 0
      have hb0 : ∀ j : V, pushMass p σ 0 j = p j := fun j => by
        unfold pushMass
        rw [Finset.sum_filter]
        exact (Finset.sum_eq_single j (fun a _ ha => by simp [ha])
          (fun hj => (hj (Finset.mem_univ j)).elim)).trans (by simp)
      simp_rw [hb0] at this
      simpa [sq] using this
    have hrest : ∑ a ∈ Finset.Icc 1 (q - 2), ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i))) =
        ((q - 2 : ℕ) : ℝ) * P - ∑ a ∈ Finset.Icc 1 (q - 2), ∑ j : V, p j * pushMass p σ a j := by
      calc ∑ a ∈ Finset.Icc 1 (q - 2), ∑ i : V, p i * ((q : ℝ) * smass p (D.out (σ^[a] i)))
          = ∑ a ∈ Finset.Icc 1 (q - 2), (P - ∑ j : V, p j * pushMass p σ a j) :=
            Finset.sum_congr rfl fun a _ => ha_val a
        _ = ((q - 2 : ℕ) : ℝ) * P - ∑ a ∈ Finset.Icc 1 (q - 2), ∑ j : V, p j * pushMass p σ a j := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
            have hc : q - 2 + 1 - 1 = q - 2 := by omega
            rw [hc, nsmul_eq_mul]
    rw [h0, hrest, Nat.cast_sub (by omega : 2 ≤ q)]
    norm_num
    ring
  have hVD : (∑ a ∈ Finset.Icc 1 (q - 2), varV p σ a) -
      (∑ a ∈ Finset.Icc 1 (q - 2), collD p σ a) =
      ((q : ℝ) - 2) * (∑ i : V, (p i) ^ 2) -
      ∑ a ∈ Finset.Icc 1 (q - 2), ∑ j : V, p j * pushMass p σ a j := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ a ∈ Finset.Icc 1 (q - 2), (varV p σ a - collD p σ a)
        = ∑ a ∈ Finset.Icc 1 (q - 2), ((∑ i : V, (p i) ^ 2) - ∑ j : V, p j * pushMass p σ a j) :=
          Finset.sum_congr rfl fun a _ => varV_sub_collD p σ a
      _ = ((q - 2 : ℕ) : ℝ) * (∑ i : V, (p i) ^ 2) -
          ∑ a ∈ Finset.Icc 1 (q - 2), ∑ j : V, p j * pushMass p σ a j := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
          have hc : q - 2 + 1 - 1 = q - 2 := by omega
          rw [hc, nsmul_eq_mul]
      _ = ((q : ℝ) - 2) * (∑ i : V, (p i) ^ 2) -
          ∑ a ∈ Finset.Icc 1 (q - 2), ∑ j : V, p j * pushMass p σ a j := by
          rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  rw [hinn_val, hsum_a] at hsum_eq
  linarith only [hsum_eq, hVD]

/-! ### 2. The cubic fiber form `R_S` and nonnegativity (Turn 13 eq. (28)) -/

/-- The cubic fiber form `R_S` on a subset `S`. -/
noncomputable def fiberFormR (q : ℕ) (D : TriFreeDigraph V) (p : V → ℝ) (S : Finset V) : ℝ :=
  2 * (q : ℝ) * smass p S * subsetGap D p S -
  smass p S * subsetColl p S +
  ∑ i ∈ S, ∑ k ∈ S, if k ∈ D.out i then
    p i * p k * (p i - p k + (q : ℝ) * (smass p (D.out i ∩ S) - smass p (D.out k ∩ S)))
  else 0

/-- Unsymmetrized triple kernel for `2 * R_S`. -/
def tripleW (q : ℕ) (D : TriFreeDigraph V) (i k l : V) : ℝ :=
  2 * (q : ℝ) * (if D.gap i k then 1 else 0) -
  (if i ≠ k then 1 else 0) +
  2 * (if k ∈ D.out i then 1 else 0) * ((if l = i then 1 else 0) - (if l = k then 1 else 0)) +
  2 * (q : ℝ) * (if k ∈ D.out i then 1 else 0) *
    ((if l ∈ D.out i then 1 else 0) - (if l ∈ D.out k then 1 else 0))

/-- Symmetrized triple kernel over the 6 permutations of `(i, k, l)`. -/
def symTripleW (q : ℕ) (D : TriFreeDigraph V) (i k l : V) : ℝ :=
  tripleW q D i k l + tripleW q D i l k + tripleW q D k i l +
  tripleW q D k l i + tripleW q D l i k + tripleW q D l k i

/-- On any triangle-free oriented digraph with `q ≥ 3`, the symmetrized cubic kernel is
pointwise nonnegative on every triple `(i, k, l) : V × V × V` (including repeated vertices). -/
lemma symTripleW_nonneg {q : ℕ} (hq : 3 ≤ q) (D : TriFreeDigraph V) (i k l : V) :
    0 ≤ symTripleW q D i k l := by
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  -- Helper: clean explicit nonnegativity for distinct triples and pairs.
  unfold symTripleW tripleW TriFreeDigraph.gap
  by_cases hik : i = k
  · subst hik
    by_cases hil : i = l
    · subst hil
      simp [D.loopless i]
    · have hli : l ≠ i := Ne.symm hil
      by_cases h1 : l ∈ D.out i
      · have h2 : i ∉ D.out l := D.no2 i l h1
        simp [hil, hli, h1, h2, D.loopless i]; norm_num
      · by_cases h2 : i ∈ D.out l
        · simp [hil, hli, h1, h2, D.loopless i]
          linarith only [hqR]
        · simp [hil, hli, h1, h2, D.loopless i]
          linarith only [hqR]
  · by_cases hil : i = l
    · subst hil
      have hki : k ≠ i := Ne.symm hik
      by_cases h1 : k ∈ D.out i
      · have h2 : i ∉ D.out k := D.no2 i k h1
        simp [hik, hki, h1, h2, D.loopless i]; norm_num
      · by_cases h2 : i ∈ D.out k
        · simp [hik, hki, h1, h2, D.loopless i]
          linarith only [hqR]
        · simp [hik, hki, h1, h2, D.loopless i]
          linarith only [hqR]
    · by_cases hkl : k = l
      · subst hkl
        have hki : k ≠ i := Ne.symm hik
        by_cases h1 : k ∈ D.out i
        · have h2 : i ∉ D.out k := D.no2 i k h1
          simp [hik, hki, h1, h2, D.loopless k]
          linarith only [hqR]
        · by_cases h2 : i ∈ D.out k
          · simp [hik, hki, h1, h2, D.loopless k]; norm_num
          · simp [hik, hki, h1, h2, D.loopless k]
            linarith only [hqR]
      · -- All three vertices distinct: case split on the 3 oriented pairs.
        have hki : k ≠ i := Ne.symm hik
        have hli : l ≠ i := Ne.symm hil
        have hlk : l ≠ k := Ne.symm hkl
        by_cases h1 : k ∈ D.out i
        · have h1' : i ∉ D.out k := D.no2 i k h1
          by_cases h2 : l ∈ D.out k
          · have h2' : k ∉ D.out l := D.no2 k l h2
            have h3' : i ∉ D.out l := D.no3 i k l h1 h2
            by_cases h3 : l ∈ D.out i
            · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
            · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
          · by_cases h2' : k ∈ D.out l
            · by_cases h3 : l ∈ D.out i
              · have h3' : i ∉ D.out l := D.no2 i l h3
                simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
              · by_cases h3' : i ∈ D.out l
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
            · by_cases h3 : l ∈ D.out i
              · have h3' : i ∉ D.out l := D.no2 i l h3
                simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
              · by_cases h3' : i ∈ D.out l
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
        · by_cases h1' : i ∈ D.out k
          · by_cases h2 : l ∈ D.out k
            · have h2' : k ∉ D.out l := D.no2 k l h2
              by_cases h3 : l ∈ D.out i
              · have h3' : i ∉ D.out l := D.no2 i l h3
                simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
              · by_cases h3' : i ∈ D.out l
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
            · by_cases h2' : k ∈ D.out l
              · have h3 : l ∉ D.out i := fun h => D.no3 l k i h2' h1' h
                by_cases h3' : i ∈ D.out l
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
              · by_cases h3 : l ∈ D.out i
                · have h3' : i ∉ D.out l := D.no2 i l h3
                  simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · by_cases h3' : i ∈ D.out l
                  · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                  · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
          · by_cases h2 : l ∈ D.out k
            · have h2' : k ∉ D.out l := D.no2 k l h2
              by_cases h3 : l ∈ D.out i
              · have h3' : i ∉ D.out l := D.no2 i l h3
                simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
              · by_cases h3' : i ∈ D.out l
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
            · by_cases h2' : k ∈ D.out l
              · by_cases h3 : l ∈ D.out i
                · have h3' : i ∉ D.out l := D.no2 i l h3
                  simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · by_cases h3' : i ∈ D.out l
                  · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                  · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
              · by_cases h3 : l ∈ D.out i
                · have h3' : i ∉ D.out l := D.no2 i l h3
                  simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                · by_cases h3' : i ∈ D.out l
                  · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]
                  · simp [hik, hil, hkl, hki, hli, hlk, h1, h1', h2, h2', h3, h3']; linarith only [hqR]

/-- For every subset `S` and nonnegative weight `p`, the cubic fiber form `R_S` is nonnegative. -/
theorem fiberFormR_nonneg {q : ℕ} (hq : 3 ≤ q) (D : TriFreeDigraph V)
    (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (S : Finset V) :
    0 ≤ fiberFormR q D p S := by
  have h2R : 2 * fiberFormR q D p S =
      ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l := by
    have hgap_exp : 2 * smass p S * subsetGap D p S =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * (if D.gap i k then 1 else 0) := by
      unfold subsetGap
      have h1 : 2 * smass p S * ((∑ i ∈ S, p i * smass p (D.gapSet i ∩ S)) / 2) =
          (∑ i ∈ S, p i * smass p (D.gapSet i ∩ S)) * smass p S := by ring
      rw [h1]
      have hg : ∀ i : V, smass p (D.gapSet i ∩ S) = ∑ k ∈ S, if D.gap i k then p k else 0 := by
        intro i
        unfold smass TriFreeDigraph.gapSet
        rw [← Finset.sum_filter]
        congr 1; ext k; simp [and_comm]
      calc (∑ i ∈ S, p i * smass p (D.gapSet i ∩ S)) * smass p S
          = (∑ i ∈ S, ∑ k ∈ S, if D.gap i k then p i * p k else 0) * ∑ l ∈ S, p l := by
              congr 1
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hg i, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              by_cases h : D.gap i k <;> simp [h]
        _ = ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * (if D.gap i k then 1 else 0) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => ?_
              by_cases h : D.gap i k
              · simp only [h, ↓reduceIte]; ring
              · simp [h]
    have hcoll_exp : 2 * smass p S * subsetColl p S =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * (if i ≠ k then 1 else 0) := by
      unfold subsetColl
      have h1 : 2 * smass p S * (((smass p S) ^ 2 - ∑ i ∈ S, (p i) ^ 2) / 2) =
          ((smass p S) ^ 2 - ∑ i ∈ S, (p i) ^ 2) * smass p S := by ring
      rw [h1]
      have hc : (smass p S) ^ 2 - ∑ i ∈ S, (p i) ^ 2 =
          ∑ i ∈ S, ∑ k ∈ S, p i * p k * (if i ≠ k then 1 else 0) := by
        have hsq : (smass p S) ^ 2 = ∑ i ∈ S, ∑ k ∈ S, p i * p k := by
          unfold smass; rw [sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        have hdiag : ∑ i ∈ S, (p i) ^ 2 = ∑ i ∈ S, ∑ k ∈ S, if i = k then p i * p k else 0 := by
          refine Finset.sum_congr rfl fun i hi => by simp [hi, sq]
        rw [hsq, hdiag, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : i = k <;> simp [h]
      rw [hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hdiag_exp : ∑ i ∈ S, ∑ k ∈ S, (if k ∈ D.out i then p i * p k * (p i - p k) else 0) =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          p i * p k * p l * ((if k ∈ D.out i then 1 else 0) * ((if l = i then 1 else 0) - (if l = k then 1 else 0))) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
      by_cases h : k ∈ D.out i
      · simp only [h, ↓reduceIte, one_mul]
        have hpt : ∀ l ∈ S, p i * p k * p l * ((if l = i then 1 else 0) - (if l = k then 1 else 0)) =
            (if l = i then p i * p k * p l else 0) - (if l = k then p i * p k * p l else 0) := by
          intro l _
          have hik : i ≠ k := fun he => D.loopless i (he ▸ h)
          have hki : k ≠ i := hik.symm
          by_cases h1 : l = i
          · subst h1; simp [hik]
          · by_cases h2 : l = k
            · subst h2; simp [hki]
            · simp [h1, h2]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
        simp [hi, hk]; ring
      · simp [h]
    have hm_exp : ∑ i ∈ S, ∑ k ∈ S,
          (if k ∈ D.out i then p i * p k * (smass p (D.out i ∩ S) - smass p (D.out k ∩ S)) else 0) =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          p i * p k * p l * ((if k ∈ D.out i then 1 else 0) *
            ((if l ∈ D.out i then 1 else 0) - (if l ∈ D.out k then 1 else 0))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ D.out i
      · simp only [h, ↓reduceIte, one_mul]
        have hm1 : smass p (D.out i ∩ S) = ∑ l ∈ S, if l ∈ D.out i then p l else 0 := by
          unfold smass; rw [← Finset.sum_filter]; congr 1; ext l; simp [and_comm]
        have hm2 : smass p (D.out k ∩ S) = ∑ l ∈ S, if l ∈ D.out k then p l else 0 := by
          unfold smass; rw [← Finset.sum_filter]; congr 1; ext l; simp [and_comm]
        rw [hm1, hm2, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h1 : l ∈ D.out i
        · by_cases h2 : l ∈ D.out k
          · simp [h1, h2]
          · simp [h1, h2]
        · by_cases h2 : l ∈ D.out k
          · simp [h1, h2]
          · simp [h1, h2]
      · simp [h]
    unfold fiberFormR
    have hsplit : ∑ i ∈ S, ∑ k ∈ S, (if k ∈ D.out i then
          p i * p k * (p i - p k + (q : ℝ) * (smass p (D.out i ∩ S) - smass p (D.out k ∩ S)))
        else 0) =
        (∑ i ∈ S, ∑ k ∈ S, if k ∈ D.out i then p i * p k * (p i - p k) else 0) +
        (q : ℝ) * ∑ i ∈ S, ∑ k ∈ S,
          if k ∈ D.out i then p i * p k * (smass p (D.out i ∩ S) - smass p (D.out k ∩ S)) else 0 := by
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ D.out i
      · simp only [h, ↓reduceIte]; ring
      · simp [h]
    have hsum_tw : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l =
        (q : ℝ) * (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * (2 * (if D.gap i k then 1 else 0))) -
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * (if i ≠ k then 1 else 0)) +
        2 * (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          p i * p k * p l * ((if k ∈ D.out i then 1 else 0) * ((if l = i then 1 else 0) - (if l = k then 1 else 0)))) +
        2 * (q : ℝ) * (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S,
          p i * p k * p l * ((if k ∈ D.out i then 1 else 0) *
            ((if l ∈ D.out i then 1 else 0) - (if l ∈ D.out k then 1 else 0)))) := by
      simp only [tripleW, Finset.mul_sum]
      simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [hsplit, hsum_tw, ← hdiag_exp, ← hm_exp, ← hcoll_exp]
    have hg2 : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * (2 * (if D.gap i k then 1 else 0)) =
        2 * (2 * smass p S * subsetGap D p S) := by
      rw [hgap_exp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hg2]
    ring
  -- Symmetrize over the 6 permutations of (i, k, l).
  have h12R : 12 * fiberFormR q D p S =
      ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * symTripleW q D i k l := by
    have hperm : ∀ f : V → V → V → ℝ,
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * f i k l =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l →
        True := fun _ _ => trivial
    have s1 : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i l k =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have s2 : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D k i l =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    have s3 : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D k l i =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l := by
      calc ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D k l i
          = ∑ k ∈ S, ∑ i ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D k l i := Finset.sum_comm
        _ = ∑ k ∈ S, ∑ l ∈ S, ∑ i ∈ S, p i * p k * p l * tripleW q D k l i :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => by ring
    have s4 : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D l i k =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l := by
      calc ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D l i k
          = ∑ i ∈ S, ∑ l ∈ S, ∑ k ∈ S, p i * p k * p l * tripleW q D l i k :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l ∈ S, ∑ i ∈ S, ∑ k ∈ S, p i * p k * p l * tripleW q D l i k := Finset.sum_comm
        _ = ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => by ring
    have s5 : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D l k i =
        ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l := by
      calc ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D l k i
          = ∑ i ∈ S, ∑ l ∈ S, ∑ k ∈ S, p i * p k * p l * tripleW q D l k i :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l ∈ S, ∑ i ∈ S, ∑ k ∈ S, p i * p k * p l * tripleW q D l k i := Finset.sum_comm
        _ = ∑ l ∈ S, ∑ k ∈ S, ∑ i ∈ S, p i * p k * p l * tripleW q D l k i :=
            Finset.sum_congr rfl fun l _ => Finset.sum_comm
        _ = ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
              Finset.sum_congr rfl fun l _ => by ring
    have hexp : ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * symTripleW q D i k l =
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i k l) +
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D i l k) +
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D k i l) +
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D k l i) +
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D l i k) +
        (∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * tripleW q D l k i) := by
      simp only [symTripleW, mul_add, Finset.sum_add_distrib]
    rw [hexp, s1, s2, s3, s4, s5, ← h2R]
    ring
  have hnn : 0 ≤ ∑ i ∈ S, ∑ k ∈ S, ∑ l ∈ S, p i * p k * p l * symTripleW q D i k l :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hp i) (hp k)) (hp l)) (symTripleW_nonneg hq D i k l)
  linarith only [h12R, hnn]

/-! ### 3. Theorem 7: Cubic fiber lower bound `q(E0 + U) ≥ D_1` and eq. (27) -/

/-- Exact fiber inequality: on any fiber `S = σ⁻¹(j)` with `Disjoint S (fiberT q D σ j)`
and `Disjoint (fiberT q D σ j) (insert i (inn i))` for `i ∈ S`,
we have `q * (E_S + U_S) ≥ D_S`. -/
theorem fiber_coalescence_bound {q : ℕ} (hq : 3 ≤ q) (D : TriFreeDigraph V)
    (p : V → ℝ) (hp : ∀ i, 0 < p i) (σ : V → V)
    (heq : ∀ i : V, p i + (q : ℝ) * smass p (D.out i) = 1)
    (j : V)
    (hST : Disjoint (fiber σ j) (fiberT q D σ j)) :
    let S := fiber σ j
    subsetColl p S ≤ (q : ℝ) * (∑ i ∈ S, p i * uncovE q D p σ i +
                                 ∑ i ∈ S, p i * overlapMu q D p σ i) := by
  intro S
  by_cases hSne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
    simp [subsetColl, smass]
  set s : ℝ := smass p S with hs_def
  have hs_pos : 0 < s := by
    obtain ⟨i0, hi0⟩ := hSne
    exact lt_of_lt_of_le (hp i0)
      (Finset.single_le_sum (fun i _ => (hp i).le) hi0)
  set T : Finset V := fiberT q D σ j with hT_def
  -- On i ∈ S, reachT q D σ i = T.
  have hreach_eq : ∀ i ∈ S, reachT q D σ i = T := by
    intro i hi
    have hσi : σ i = j := (Finset.mem_filter.mp hi).2
    unfold reachT
    refine Finset.biUnion_congr rfl fun a ha => ?_
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
    have hstep : σ^[a] i = σ^[a - 1] j := by
      have : a = (a - 1) + 1 := by omega
      conv_lhs => rw [this, Function.iterate_succ_apply, hσi]
    rw [hstep]
  let m' : V → ℝ := fun i => smass p (D.out i ∩ S)
  let n' : V → ℝ := fun i => smass p (D.inn i ∩ S)
  let G : V → ℝ := fun i => smass p (D.gapSet i ∩ S)
  let μ : V → ℝ := fun i => overlapMu q D p σ i
  let e : V → ℝ := fun i => uncovE q D p σ i
  let lam : V → ℝ := fun i => p i + (q : ℝ) * (m' i + μ i)
  let Wset : V → Finset V := fun i => D.out i \ (S ∪ T)
  have hW_mass : ∀ i ∈ S, (q : ℝ) * smass p (Wset i) = 1 - lam i := by
    intro i hi
    have hTi := hreach_eq i hi
    have dST : Disjoint (D.out i ∩ S) (D.out i ∩ T) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hST
    have hsplit : smass p (D.out i) = m' i + μ i + smass p (Wset i) := by
      have hunion : (D.out i ∩ S ∪ D.out i ∩ T) ∪ Wset i = D.out i := by
        ext v; simp only [Wset, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint (D.out i ∩ S ∪ D.out i ∩ T) (Wset i) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        simp only [Wset, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at h1 h2
        tauto
      have hs1 : smass p (D.out i) = smass p (D.out i ∩ S ∪ D.out i ∩ T) + smass p (Wset i) := by
        have := Finset.sum_union hdisj (f := p)
        rw [hunion] at this
        exact this
      have hs2 : smass p (D.out i ∩ S ∪ D.out i ∩ T) = m' i + smass p (D.out i ∩ T) :=
        Finset.sum_union dST (f := p)
      have hμ : smass p (D.out i ∩ T) = μ i := by simp [μ, overlapMu, hTi]
      linarith only [hs1, hs2, hμ]
    have hi_eq := heq i
    dsimp only [lam]
    rw [hsplit] at hi_eq
    linarith only [hi_eq]
  have hU_minus_S : ∀ i ∈ S, smass p (uncovSet q D σ i \ S) = e i - G i := by
    intro i hi
    have hTi := hreach_eq i hi
    have hinter : uncovSet q D σ i ∩ S = D.gapSet i ∩ S := by
      ext v
      have h1 : v ∈ uncovSet q D σ i ↔
          v ≠ i ∧ i ∉ D.out v ∧ v ∉ D.out i ∧ v ∉ T := by
        simp [uncovSet, hTi, mem_inn]
      have h2 : v ∈ D.gapSet i ↔ i ≠ v ∧ v ∉ D.out i ∧ i ∉ D.out v := by
        unfold TriFreeDigraph.gapSet
        rw [Finset.mem_filter]
        simp [TriFreeDigraph.gap]
      simp only [Finset.mem_inter, h1, h2]
      constructor
      · rintro ⟨⟨hne, hni, hno, _⟩, hvS⟩
        exact ⟨⟨hne.symm, hno, hni⟩, hvS⟩
      · rintro ⟨⟨hne, hno, hni⟩, hvS⟩
        exact ⟨⟨hne.symm, hni, hno, fun hvT => Finset.disjoint_left.mp hST hvS hvT⟩, hvS⟩
    have hs : smass p (uncovSet q D σ i \ S) + smass p (uncovSet q D σ i ∩ S) =
        smass p (uncovSet q D σ i) := by
      unfold smass
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    rw [hinter] at hs
    change smass p (uncovSet q D σ i \ S) = smass p (uncovSet q D σ i) - smass p (D.gapSet i ∩ S)
    linarith only [hs]
  -- Nonnegativity of residual d_{ik} = q * (e i - G i) - lam i + lam k for i → k in S.
  have hd_nn : ∀ i ∈ S, ∀ k ∈ S, k ∈ D.out i →
      0 ≤ (q : ℝ) * (e i - G i) - lam i + lam k := by
    intro i hi k hk hik
    have hsub : Wset k ⊆ Wset i ∪ (uncovSet q D σ i \ S) := by
      intro v hv
      simp only [Wset, Finset.mem_sdiff, Finset.mem_union] at hv
      obtain ⟨hvk, hvST⟩ := hv
      push Not at hvST
      obtain ⟨hvS, hvT⟩ := hvST
      have hne : v ≠ i := fun h => D.no2 i k hik (h ▸ hvk)
      have hni : v ∉ D.inn i := fun h => D.no3 i k v hik hvk (mem_inn.mp h)
      by_cases hvo : v ∈ D.out i
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hvo, by simp [hvS, hvT]⟩)
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hvS⟩)
        simp only [uncovSet, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_insert, hreach_eq i hi]
        tauto
    have hdisj : Disjoint (Wset i) (uncovSet q D σ i \ S) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Wset, uncovSet, Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and] at h1 h2
      tauto
    have hle : smass p (Wset k) ≤ smass p (Wset i) + smass p (uncovSet q D σ i \ S) := by
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => (hp v).le)
      rw [Finset.sum_union hdisj] at this
      exact this
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hmul := mul_le_mul_of_nonneg_left hle hq_nn
    rw [mul_add, hW_mass k hk, hW_mass i hi, hU_minus_S i hi] at hmul
    linarith only [hmul]
  -- Exact algebraic identity (28).
  have hid : (q : ℝ) * s * (∑ i ∈ S, p i * e i + ∑ i ∈ S, p i * μ i) - s * subsetColl p S =
      fiberFormR q D p S +
      (∑ i ∈ S, ∑ k ∈ S, if k ∈ D.out i then
        p i * p k * ((q : ℝ) * (e i - G i) - lam i + lam k) else 0) +
      (q : ℝ) * ∑ i ∈ S, p i * ((e i - G i) * (s - m' i) + μ i * (s + m' i - n' i)) := by
    have h2Dg : ∑ i ∈ S, p i * G i = 2 * subsetGap D p S := by
      unfold subsetGap; ring
    have hmn_swap : ∑ i ∈ S, ∑ k ∈ S, (if k ∈ D.out i then p i * p k * μ k else 0) =
        ∑ i ∈ S, p i * μ i * n' i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : n' k = ∑ i ∈ S, if k ∈ D.out i then p i else 0 := by
        unfold n' smass TriFreeDigraph.inn
        rw [← Finset.sum_filter]; congr 1; ext i; simp [and_comm]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : k ∈ D.out i
      · simp only [h, ↓reduceIte]; ring
      · simp [h]
    have hm_sum : ∀ f : V → ℝ, ∑ i ∈ S, ∑ k ∈ S, (if k ∈ D.out i then p i * p k * f i else 0) =
        ∑ i ∈ S, p i * f i * m' i := by
      intro f
      refine Finset.sum_congr rfl fun i _ => ?_
      have : m' i = ∑ k ∈ S, if k ∈ D.out i then p k else 0 := by
        unfold m' smass
        rw [← Finset.sum_filter]; congr 1; ext k; simp [and_comm]
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ D.out i
      · simp only [h, ↓reduceIte]; ring
      · simp [h]
    have hd_split : ∑ i ∈ S, ∑ k ∈ S, (if k ∈ D.out i then
          p i * p k * ((q : ℝ) * (e i - G i) - lam i + lam k) else 0) =
        -(∑ i ∈ S, ∑ k ∈ S, if k ∈ D.out i then
            p i * p k * (p i - p k + (q : ℝ) * (m' i - m' k)) else 0) +
        (q : ℝ) * (∑ i ∈ S, p i * (e i - G i) * m' i) -
        (q : ℝ) * (∑ i ∈ S, p i * μ i * m' i) +
        (q : ℝ) * (∑ i ∈ S, p i * μ i * n' i) := by
      have h1 : ∀ i k : V, (if k ∈ D.out i then
            p i * p k * ((q : ℝ) * (e i - G i) - lam i + lam k) else 0) =
          -(if k ∈ D.out i then p i * p k * (p i - p k + (q : ℝ) * (m' i - m' k)) else 0) +
          (q : ℝ) * (if k ∈ D.out i then p i * p k * (e i - G i) else 0) -
          (q : ℝ) * (if k ∈ D.out i then p i * p k * μ i else 0) +
          (q : ℝ) * (if k ∈ D.out i then p i * p k * μ k else 0) := by
        intro i k
        by_cases h : k ∈ D.out i
        · simp only [h, ↓reduceIte, lam]; ring
        · simp [h]
      have hcongr := Finset.sum_congr rfl fun i (_ : i ∈ S) =>
        Finset.sum_congr rfl fun k (_ : k ∈ S) => h1 i k
      rw [hcongr]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      rw [hm_sum (fun i => e i - G i), hm_sum μ, hmn_swap]
    have htail : (q : ℝ) * ∑ i ∈ S, p i * ((e i - G i) * (s - m' i) + μ i * (s + m' i - n' i)) =
        (q : ℝ) * s * (∑ i ∈ S, p i * e i) - (q : ℝ) * s * (∑ i ∈ S, p i * G i) -
        (q : ℝ) * (∑ i ∈ S, p i * (e i - G i) * m' i) +
        (q : ℝ) * s * (∑ i ∈ S, p i * μ i) +
        (q : ℝ) * (∑ i ∈ S, p i * μ i * m' i) -
        (q : ℝ) * (∑ i ∈ S, p i * μ i * n' i) := by
      have hpt : ∀ i ∈ S, p i * ((e i - G i) * (s - m' i) + μ i * (s + m' i - n' i)) =
          s * (p i * e i) - s * (p i * G i) - (p i * (e i - G i) * m' i) +
          s * (p i * μ i) + (p i * μ i * m' i) - (p i * μ i * n' i) := fun i _ => by ring
      rw [Finset.sum_congr rfl hpt]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hd_split, htail, h2Dg]
    unfold fiberFormR
    ring
  -- Every term on the RHS is nonnegative.
  have hR_nn : 0 ≤ fiberFormR q D p S := fiberFormR_nonneg hq D p (fun i => (hp i).le) S
  have hd_sum_nn : 0 ≤ ∑ i ∈ S, ∑ k ∈ S, if k ∈ D.out i then
      p i * p k * ((q : ℝ) * (e i - G i) - lam i + lam k) else 0 := by
    refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk => ?_
    by_cases h : k ∈ D.out i
    · simp only [h, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (hp i).le (hp k).le) (hd_nn i hi k hk h)
    · simp [h]
  have hlast_nn : 0 ≤ (q : ℝ) * ∑ i ∈ S, p i * ((e i - G i) * (s - m' i) + μ i * (s + m' i - n' i)) := by
    refine mul_nonneg (Nat.cast_nonneg q) (Finset.sum_nonneg fun i hi => ?_)
    have heG : 0 ≤ e i - G i := by
      rw [← hU_minus_S i hi]
      exact Finset.sum_nonneg fun v _ => (hp v).le
    have hsm : 0 ≤ s - m' i := by
      have : m' i ≤ s := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun v _ _ => (hp v).le)
      linarith only [this]
    have hsn : 0 ≤ s + m' i - n' i := by
      have h1 : n' i ≤ s := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun v _ _ => (hp v).le)
      have h2 : 0 ≤ m' i := Finset.sum_nonneg fun v _ => (hp v).le
      linarith only [h1, h2]
    have hμ_nn : 0 ≤ μ i := Finset.sum_nonneg fun v _ => (hp v).le
    exact mul_nonneg (hp i).le (add_nonneg (mul_nonneg heG hsm) (mul_nonneg hμ_nn hsn))
  have hfin : s * subsetColl p S ≤ (q : ℝ) * s * (∑ i ∈ S, p i * e i + ∑ i ∈ S, p i * μ i) := by
    linarith only [hid, hR_nn, hd_sum_nn, hlast_nn]
  have hmul : s * subsetColl p S ≤ s * ((q : ℝ) * (∑ i ∈ S, p i * e i + ∑ i ∈ S, p i * μ i)) := by
    linarith only [hfin]
  exact le_of_mul_le_mul_left hmul hs_pos

/-- Summing `fiber_coalescence_bound` over all fibers gives `D_1 ≤ q * (E0 + U)`. -/
theorem cubic_fiber_nonneg {q : ℕ} (hq : 3 ≤ q) (D : TriFreeDigraph V)
    (p : V → ℝ) (hp : ∀ i, 0 < p i) (σ : V → V)
    (heq : ∀ i : V, p i + (q : ℝ) * smass p (D.out i) = 1)
    (hST : ∀ j : V, Disjoint (fiber σ j) (fiberT q D σ j)) :
    collD p σ 1 ≤
      (q : ℝ) * (∑ i : V, p i * uncovE q D p σ i + ∑ i : V, p i * overlapMu q D p σ i) := by
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    fiber_coalescence_bound hq D p hp σ heq j (hST j)
  have hD1 : ∑ j : V, subsetColl p (fiber σ j) = collD p σ 1 := by
    unfold subsetColl collD
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    congr 1
    have h1 : ∀ j : V, smass p (fiber σ j) = pushMass p σ 1 j := fun j => by
      simp [smass, fiber, pushMass]
    simp_rw [h1]
    congr 1
    simp_rw [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hfib_sum : ∀ f : V → ℝ, ∑ j : V, ∑ i ∈ fiber σ j, f i = ∑ i : V, f i := by
    intro f
    simp_rw [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [hD1, ← Finset.mul_sum, Finset.sum_add_distrib, hfib_sum, hfib_sum] at hsum
  exact hsum

/-- General all-`q` coalescence lower bound (Turn 13 eq. (27)). -/
theorem coalescence_overlap_lower_bound {q : ℕ} (hq : 3 ≤ q) (D : TriFreeDigraph V)
    (p : V → ℝ) (hp : ∀ i, 0 < p i) (σ : V → V)
    (heq : ∀ i : V, p i + (q : ℝ) * smass p (D.out i) = 1)
    (hST : ∀ j : V, Disjoint (fiber σ j) (fiberT q D σ j))
    (hT_disj : ∀ i : V, Disjoint (reachT q D σ i) (insert i (D.inn i))) :
    let P := ∑ i : V, p i
    let U := ∑ i : V, p i * overlapMu q D p σ i
    let L0 := ∑ i : V, p i * multExcess q D p σ i
    (q : ℝ) * P * (1 - P) + ∑ a ∈ Finset.Icc 1 (q - 2), varV p σ a ≤
      (q : ℝ) * (L0 + U) + ∑ a ∈ Finset.Icc 2 (q - 2), collD p σ a := by
  intro P U L0
  have hpart := overlap_partition_identity hq D p σ heq hT_disj
  have hfib := cubic_fiber_nonneg hq D p hp σ heq hST
  have hsplit : ∑ a ∈ Finset.Icc 1 (q - 2), collD p σ a =
      collD p σ 1 + ∑ a ∈ Finset.Icc 2 (q - 2), collD p σ a := by
    have hset : Finset.Icc 1 (q - 2) = insert 1 (Finset.Icc 2 (q - 2)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
  dsimp only at hpart
  rw [hsplit] at hpart
  linarith only [hpart, hfib]

/-- Theorem 7 (Turn 13 eq. (27)) specialized at `q = 3`:
for every selector `σ(i) ∈ O_i`, `U ≥ (1 / 2) * P * (1 - P) + (1 / 6) * V_1`. -/
theorem coalescence_overlap_lower_bound_q3 (D : TriFreeDigraph V)
    (p : V → ℝ) (hp : ∀ i, 0 < p i) (σ : V → V)
    (hσ : ∀ i : V, σ i ∈ D.out i)
    (heq : ∀ i : V, p i + (3 : ℝ) * smass p (D.out i) = 1) :
    let P := ∑ i : V, p i
    let U := ∑ i : V, p i * overlapMu 3 D p σ i
    (1 / 2 : ℝ) * P * (1 - P) + (1 / 6 : ℝ) * varV p σ 1 ≤ U := by
  intro P U
  have hT_eq : ∀ i : V, reachT 3 D σ i = D.out (σ i) := by
    intro i; simp [reachT]
  have hT_disj : ∀ i : V, Disjoint (reachT 3 D σ i) (insert i (D.inn i)) := by
    intro i
    rw [hT_eq i, Finset.disjoint_left]
    intro v hv hvi
    rcases Finset.mem_insert.mp hvi with rfl | hvin
    · exact D.no2 v (σ v) (hσ v) hv
    · exact D.no3 i (σ i) v (hσ i) hv (mem_inn.mp hvin)
  have hST : ∀ j : V, Disjoint (fiber σ j) (fiberT 3 D σ j) := by
    intro j
    rw [Finset.disjoint_left]
    intro v hv hvt
    have hσv : σ v = j := (Finset.mem_filter.mp hv).2
    have hvt' : v ∈ D.out j := by simpa [fiberT] using hvt
    exact D.no2 v j (hσv ▸ hσ v) hvt'
  have hpart := overlap_partition_identity (q := 3) le_rfl D p σ (by simpa using heq) hT_disj
  have hfib := cubic_fiber_nonneg (q := 3) le_rfl D p hp σ (by simpa using heq) hST
  have hL0_eq_U : ∑ i : V, p i * multExcess 3 D p σ i = U := by
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    have hIcc : Finset.Icc 0 (3 - 2) = {0, 1} := by decide
    have hsum2 : ∑ a ∈ Finset.Icc 0 (3 - 2), smass p (D.out (σ^[a] i)) =
        smass p (D.out i) + smass p (D.out (σ i)) := by
      rw [hIcc, Finset.sum_pair (by decide)]
      simp
    have hu := Finset.sum_union_inter (s₁ := D.out i) (s₂ := D.out (σ i)) (f := p)
    unfold multExcess overlapMu
    rw [hT_eq i, hsum2]
    change smass p (D.out i) + smass p (D.out (σ i)) - smass p (D.out i ∪ D.out (σ i)) =
      smass p (D.out i ∩ D.out (σ i))
    unfold smass at hu ⊢
    linarith only [hu]
  have hIcc1 : Finset.Icc 1 (3 - 2) = {1} := by decide
  rw [hIcc1, Finset.sum_singleton, Finset.sum_singleton, hL0_eq_U] at hpart
  have hpart' : (3 : ℝ) * P * (P - 1) =
      (3 : ℝ) * (∑ i : V, p i * uncovE 3 D p σ i - U) - collD p σ 1 + varV p σ 1 := by
    simpa [P, U] using hpart
  have hfib' : collD p σ 1 ≤ (3 : ℝ) * (∑ i : V, p i * uncovE 3 D p σ i + U) := by
    simpa [U] using hfib
  linarith only [hpart', hfib']

/-- Corollary: if every out-neighborhood `O_i` has a sink `σ(i) ∈ O_i` (so `O_i ∩ O_{σ(i)} = ∅`),
then the right equalizer mass satisfies `P ≥ 1`. -/
theorem sink_in_out_neighborhood_CH3 (D : TriFreeDigraph V) [Nonempty V]
    (p : V → ℝ) (hp : ∀ i, 0 < p i) (σ : V → V)
    (hσ : ∀ i : V, σ i ∈ D.out i)
    (hsink : ∀ i : V, Disjoint (D.out (σ i)) (D.out i))
    (heq : ∀ i : V, p i + (3 : ℝ) * smass p (D.out i) = 1) :
    1 ≤ ∑ i : V, p i := by
  have h := coalescence_overlap_lower_bound_q3 D p hp σ hσ heq
  have hU0 : ∑ i : V, p i * overlapMu 3 D p σ i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hdisj : D.out i ∩ reachT 3 D σ i = ∅ := by
      have : reachT 3 D σ i = D.out (σ i) := by simp [reachT]
      rw [this, Finset.disjoint_iff_inter_eq_empty.mp (hsink i).symm]
    simp [overlapMu, hdisj, smass]
  have hV_nn : 0 ≤ varV p σ 1 := by
    unfold varV
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hP_pos : 0 < ∑ i : V, p i := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hp i0) (Finset.single_le_sum (fun i _ => (hp i).le) (mem_univ i0))
  dsimp only at h
  rw [hU0] at h
  have hprod : (∑ i : V, p i) * (1 - ∑ i : V, p i) ≤ 0 := by linarith only [h, hV_nn]
  by_contra hlt
  have h1 : 0 < 1 - ∑ i : V, p i := sub_pos.mpr (not_le.mp hlt)
  linarith only [hprod, mul_pos hP_pos h1]

end DATG.CubicFiber

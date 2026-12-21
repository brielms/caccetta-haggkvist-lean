import Mathlib

/-!
# DATG Module 4: Stationary Closer `M ≥ 0`, Weighted A2, and Two-Sided Arakelov–Green `L`

Formalizes over `ℝ` for all integers `q ≥ 3` (`h = q - 2`):
1. `stationary_entropy_identity`, `M_nonneg_implies_CH`, and `D_ent_eq_zero_iff`
   (`dag_turn9_datg.md` §2 Theorem 3 eqs. (9)–(10); `dag_turn11_trackB.md` §1 eq. (1)):
   using `ψ(x) = x - 1 - log x ≥ 0`, proves
   `M = πᵀ m = P - 1 - D_ent` with `D_ent ≥ 0` (and `D_ent = 0 ↔ p = r` on strongly connected
   digraphs), hence `M ≥ 0 → P ≥ 1`.
2. `weighted_A2_identity` and `weighted_A2_implies_M_nonneg`
   (`dag_turn11_trackB.md` §7 Theorem 11 eq. (27)):
   at `x_i = √(p_i * π_i)`, proves `xᵀ Q_p x = M - h * J_{1/2}` with `0 ≤ J_{1/2} ≤ D_ent / 2`,
   hence `Q_p ⪰ 0 → M ≥ 0 → P ≥ 1` (and `P = 1 → p = r` on strong graphs).
3. `two_sided_green_dirichlet`, `two_sided_green_implies_CH`, and `two_sided_green_tight_rigidity`
   (`dag_turn7_dagt.md` §5 eq. (12)):
   proves `L[u, v] = h * ∑ W_{ij} (u_i - v_j)^2 + ∑ r_i D★_i u_i^2 + ∑ p_j D_j v_j^2`,
   hence `L ⪰ 0 → P ≥ 1`, and at `P = 1`, `L ⪰ 0 → D = 0 ∧ D★ = 0 ∧ p = r`.
-/

namespace DATG.StationaryAndGreen

open scoped BigOperators
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite loopless oriented digraph given by out-neighborhoods `out`. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ v, v ∉ out v
  oriented : ∀ v u, u ∈ out v → v ∉ out u

/-- In-neighborhood of `v`. -/
def OrientedDigraph.inn (D : OrientedDigraph V) (v : V) : Finset V :=
  Finset.univ.filter fun u => v ∈ D.out u

lemma mem_inn {D : OrientedDigraph V} {u v : V} : u ∈ D.inn v ↔ v ∈ D.out u := by
  simp [OrientedDigraph.inn]

/-- Undirected gap predicate. -/
def OrientedDigraph.gap (D : OrientedDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold OrientedDigraph.gap
  infer_instance

/-- Gap neighborhood of `i`. -/
def OrientedDigraph.gapSet (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.gap i j

/-- Reachability along directed arcs. -/
def OrientedDigraph.StronglyConnected (D : OrientedDigraph V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun x y => y ∈ D.out x) u v

/-- Weight mass of a subset. -/
def smass (w : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, w v

/-- Exact matrix entry `B_{ij} = δ_{ij} + q * 1_{j ∈ out i}`. -/
def Bentry (q : ℕ) (D : OrientedDigraph V) (i j : V) : ℝ :=
  (if i = j then 1 else 0) + (q : ℝ) * (if j ∈ D.out i then 1 else 0)

/-- Right-equalizer equation `p_i + q * p(O_i) = 1`. -/
def IsRightEqualizer (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) : Prop :=
  ∀ i : V, p i + (q : ℝ) * smass p (D.out i) = 1

/-- Left-equalizer equation `r_j + q * r(I_j) = 1`. -/
def IsLeftEqualizer (q : ℕ) (D : OrientedDigraph V) (r : V → ℝ) : Prop :=
  ∀ j : V, r j + (q : ℝ) * smass r (D.inn j) = 1

/-- Partition of total mass at `i`: `P = w_i + w(O_i) + w(I_i) + w(F_i)`. -/
lemma total_mass_partition (D : OrientedDigraph V) (w : V → ℝ) (i : V) :
    ∑ k : V, w k = w i + smass w (D.out i) + smass w (D.inn i) + smass w (D.gapSet i) := by
  have hpt : ∀ k : V, w k =
      (if k = i then w k else 0) +
      (if k ∈ D.out i then w k else 0) +
      (if k ∈ D.inn i then w k else 0) +
      (if D.gap i k then w k else 0) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp [mem_inn, D.loopless k, OrientedDigraph.gap]
    · by_cases ho : k ∈ D.out i
      · have hi : k ∉ D.inn i := by rw [mem_inn]; exact D.oriented i k ho
        simp [hki, ho, hi, OrientedDigraph.gap]
      · by_cases hi : k ∈ D.inn i
        · have hno : i ∈ D.out k := mem_inn.mp hi
          simp [hki, ho, hi, hno, OrientedDigraph.gap]
        · have hno : i ∉ D.out k := by rwa [mem_inn] at hi
          simp [hki, ho, hi, hno, Ne.symm hki, OrientedDigraph.gap]
  calc ∑ k : V, w k
      = ∑ k : V, ((if k = i then w k else 0) +
                  (if k ∈ D.out i then w k else 0) +
                  (if k ∈ D.inn i then w k else 0) +
                  (if D.gap i k then w k else 0)) := Finset.sum_congr rfl fun k _ => hpt k
    _ = (∑ k : V, if k = i then w k else 0) +
        (∑ k : V, if k ∈ D.out i then w k else 0) +
        (∑ k : V, if k ∈ D.inn i then w k else 0) +
        (∑ k : V, if D.gap i k then w k else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = w i + smass w (D.out i) + smass w (D.inn i) + smass w (D.gapSet i) := by
        have h1 : (∑ k : V, if k = i then w k else 0) = w i := by simp
        have h2 : (∑ k : V, if k ∈ D.out i then w k else 0) = smass w (D.out i) := by
          unfold smass; rw [← Finset.sum_filter]; congr 1; ext k; simp
        have h3 : (∑ k : V, if k ∈ D.inn i then w k else 0) = smass w (D.inn i) := by
          unfold smass; rw [← Finset.sum_filter]; congr 1; ext k; simp
        have h4 : (∑ k : V, if D.gap i k then w k else 0) = smass w (D.gapSet i) := by
          unfold smass OrientedDigraph.gapSet; rw [← Finset.sum_filter]
        rw [h1, h2, h3, h4]

/-- Common total mass `∑ p = ∑ r` for right and left equalizers. -/
lemma sum_right_eq_sum_left {q : ℕ} (D : OrientedDigraph V) {p r : V → ℝ}
    (hp : IsRightEqualizer q D p) (hr : IsLeftEqualizer q D r) :
    ∑ i : V, p i = ∑ i : V, r i := by
  have hswap : ∑ i : V, r i * smass p (D.out i) = ∑ j : V, p j * smass r (D.inn j) := by
    simp only [smass, Finset.mul_sum]
    have h1 : ∀ i : V, ∑ j ∈ D.out i, r i * p j = ∑ j : V, if j ∈ D.out i then r i * p j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    have h2 : ∀ j : V, ∑ i ∈ D.inn j, p j * r i = ∑ i : V, if j ∈ D.out i then r i * p j else 0 := by
      intro j; rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by
        ext i; simp [mem_inn]
      rw [hf]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
  have h1 : ∑ i : V, r i = ∑ i : V, r i * p i + (q : ℝ) * ∑ i : V, r i * smass p (D.out i) := by
    calc ∑ i : V, r i = ∑ i : V, r i * (p i + (q : ℝ) * smass p (D.out i)) :=
          Finset.sum_congr rfl fun i _ => by rw [hp i, mul_one]
      _ = ∑ i : V, r i * p i + (q : ℝ) * ∑ i : V, r i * smass p (D.out i) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (r _) (q : ℝ),
            mul_assoc, ← Finset.mul_sum]
  have h2 : ∑ j : V, p j = ∑ j : V, p j * r j + (q : ℝ) * ∑ j : V, p j * smass r (D.inn j) := by
    calc ∑ j : V, p j = ∑ j : V, p j * (r j + (q : ℝ) * smass r (D.inn j)) :=
          Finset.sum_congr rfl fun j _ => by rw [hr j, mul_one]
      _ = ∑ j : V, p j * r j + (q : ℝ) * ∑ j : V, p j * smass r (D.inn j) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (p _) (q : ℝ),
            mul_assoc, ← Finset.mul_sum]
  have hdiag : ∑ i : V, r i * p i = ∑ j : V, p j * r j :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hswap, hdiag] at h1
  linarith only [h1, h2]

/-! ### 1. Bregman/KL potential `ψ(x) = x - 1 - log x` and stationary closer `M ≥ 0` -/

/-- The scalar KL/Bregman divergence function `ψ(x) = x - 1 - log x`. -/
noncomputable def psi (x : ℝ) : ℝ := x - 1 - Real.log x

lemma psi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ psi x := by
  unfold psi
  linarith only [Real.log_le_sub_one_of_pos hx]

lemma psi_eq_zero_iff {x : ℝ} (hx : 0 < x) : psi x = 0 ↔ x = 1 := by
  constructor
  · intro h0
    by_contra hne
    have hlt := Real.log_lt_sub_one_of_pos hx hne
    unfold psi at h0
    linarith only [h0, hlt]
  · rintro rfl; simp [psi]

lemma psi_sub_two_psi_sqrt {t : ℝ} (ht : 0 < t) :
    psi t - 2 * psi (Real.sqrt t) = (Real.sqrt t - 1) ^ 2 := by
  unfold psi
  rw [Real.log_sqrt ht.le]
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  linarith only [hsq, (by ring : (Real.sqrt t - 1) ^ 2 = Real.sqrt t ^ 2 - 2 * Real.sqrt t + 1)]

/-- Stationarity condition `Rᵀ π = π` for `R = B diag(p)`, equivalently `π_j * o_j = p_j * π(I_j)`. -/
def IsStationaryR (q : ℕ) (D : OrientedDigraph V) (p π : V → ℝ) : Prop :=
  ∀ j : V, ∑ i : V, π i * (Bentry q D i j * p j) = π j

lemma stationary_in_eq_out {q : ℕ} (hq : 1 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π) (j : V) :
    p j * smass π (D.inn j) = π j * smass p (D.out j) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hst := hπ j
  have hexp : ∑ i : V, π i * (Bentry q D i j * p j) =
      π j * p j + (q : ℝ) * (p j * smass π (D.inn j)) := by
    have hpt : ∀ i : V, π i * (Bentry q D i j * p j) =
        (if i = j then π i * p j else 0) +
        (q : ℝ) * (if j ∈ D.out i then π i * p j else 0) := by
      intro i
      unfold Bentry
      by_cases h1 : i = j
      · subst h1; simp [D.loopless i]
      · by_cases h2 : j ∈ D.out i
        · simp [h1, h2]; ring
        · simp [h1, h2]
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ i : V, if i = j then π i * p j else 0) = π j * p j := by simp
    have h2 : (∑ i : V, if j ∈ D.out i then π i * p j else 0) = p j * smass π (D.inn j) := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by
        ext i; simp [mem_inn]
      rw [hf, smass, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1, h2]
  have hpj := hp j
  rw [hexp] at hst
  have hmul : (q : ℝ) * (p j * smass π (D.inn j)) = (q : ℝ) * (π j * smass p (D.out j)) := by
    have : (q : ℝ) * (π j * smass p (D.out j)) = π j * (1 - p j) := by
      have : (q : ℝ) * smass p (D.out j) = 1 - p j := by linarith only [hpj]
      rw [← mul_assoc, mul_comm (q : ℝ) (π j), mul_assoc, this]
    linarith only [hst, this]
  exact mul_left_cancel₀ hqpos.ne' hmul

/-- Marginal identity for any function `f`: `∑_{i→j} π_i p_j f_i = ∑_{i→j} π_i p_j f_j`. -/
lemma jump_flow_marginal {q : ℕ} (hq : 1 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π) (f : V → ℝ) :
    ∑ i : V, ∑ j ∈ D.out i, π i * p j * f i = ∑ i : V, ∑ j ∈ D.out i, π i * p j * f j := by
  have hlhs : ∑ i : V, ∑ j ∈ D.out i, π i * p j * f i =
      ∑ i : V, π i * smass p (D.out i) * f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold smass
    rw [Finset.mul_sum, Finset.sum_mul]
  have hrhs : ∑ i : V, ∑ j ∈ D.out i, π i * p j * f j =
      ∑ j : V, p j * smass π (D.inn j) * f j := by
    have h1 : ∀ i : V, ∑ j ∈ D.out i, π i * p j * f j =
        ∑ j : V, if j ∈ D.out i then π i * p j * f j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by
      ext i; simp [mem_inn]
    rw [hf, smass, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlhs, hrhs]
  exact Finset.sum_congr rfl fun i _ => by rw [stationary_in_eq_out hq D hp hπ i]

/-- Stationary cost `m_i = g_i - (q - 2) * o_i`. -/
noncomputable def statCostM (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (i : V) : ℝ :=
  smass p (D.gapSet i) - ((q : ℝ) - 2) * smass p (D.out i)

/-- Stationary mean `M = πᵀ m`. -/
noncomputable def meanM (q : ℕ) (D : OrientedDigraph V) (p π : V → ℝ) : ℝ :=
  ∑ i : V, π i * statCostM q D p i

/-- Stationary entropy divergence `D_ent = ∑_{i→j} π_i p_j ψ((π_j / p_j) / (π_i / p_i))`. -/
noncomputable def dent (D : OrientedDigraph V) (p π : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ D.out i, π i * p j * psi ((π j / p j) / (π i / p i))

/-- `D_ent ≥ 0` whenever `p > 0` and `π > 0`. -/
lemma dent_nonneg (D : OrientedDigraph V) {p π : V → ℝ}
    (hp : ∀ i, 0 < p i) (hπ : ∀ i, 0 < π i) :
    0 ≤ dent D p π := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  have hr : 0 < (π j / p j) / (π i / p i) :=
    div_pos (div_pos (hπ j) (hp j)) (div_pos (hπ i) (hp i))
  exact mul_nonneg (mul_nonneg (hπ i).le (hp j).le) (psi_nonneg hr)

/-- Exact formula `D_ent = ∑ i, π_i * (ι_i - o_i)` (rational identity!). -/
lemma dent_eq_rational {q : ℕ} (hq : 1 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hπ_pos : ∀ i, 0 < π i)
    (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π) :
    dent D p π = ∑ i : V, π i * (smass p (D.inn i) - smass p (D.out i)) := by
  let a : V → ℝ := fun i => π i / p i
  have ha_pos : ∀ i, 0 < a i := fun i => div_pos (hπ_pos i) (hp_pos i)
  have hpt : ∀ i j : V,
      π i * p j * psi (a j / a i) =
      π j * p i - π i * p j + π i * p j * Real.log (a i) - π i * p j * Real.log (a j) := by
    intro i j
    unfold psi
    rw [Real.log_div (ha_pos j).ne' (ha_pos i).ne']
    have h1 : π i * p j * (a j / a i) = π j * p i := by
      dsimp only [a]
      field_simp [(hp_pos i).ne', (hp_pos j).ne', (hπ_pos i).ne']
    linarith only [h1, (by ring : π i * p j * (a j / a i - 1 - (Real.log (a j) - Real.log (a i))) =
      π i * p j * (a j / a i) - π i * p j + π i * p j * Real.log (a i) - π i * p j * Real.log (a j))]
  have hlog : ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a i) =
      ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a j) :=
    jump_flow_marginal hq D hp hπ (fun i => Real.log (a i))
  have hsum_pi : ∑ i : V, ∑ j ∈ D.out i, π j * p i = ∑ j : V, π j * smass p (D.inn j) := by
    have h1 : ∀ i : V, ∑ j ∈ D.out i, π j * p i = ∑ j : V, if j ∈ D.out i then π j * p i else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
    rw [hf, smass, Finset.mul_sum]
  have hsum_oi : ∑ i : V, ∑ j ∈ D.out i, π i * p j = ∑ i : V, π i * smass p (D.out i) :=
    Finset.sum_congr rfl fun i _ => by rw [smass, Finset.mul_sum]
  unfold dent
  calc ∑ i : V, ∑ j ∈ D.out i, π i * p j * psi (a j / a i)
      = ∑ i : V, ∑ j ∈ D.out i,
          (π j * p i - π i * p j + π i * p j * Real.log (a i) - π i * p j * Real.log (a j)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
    _ = (∑ i : V, ∑ j ∈ D.out i, π j * p i) - (∑ i : V, ∑ j ∈ D.out i, π i * p j) +
        (∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a i)) -
        (∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a j)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = ∑ i : V, π i * (smass p (D.inn i) - smass p (D.out i)) := by
        rw [hlog, add_sub_cancel_right, hsum_pi, hsum_oi, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

/-- Exact stationary entropy identity (Turn 9 eq. (9), Turn 11 eq. (1)):
`M = πᵀ m = P - 1 - D_ent`. -/
theorem stationary_entropy_identity {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hπ_pos : ∀ i, 0 < π i)
    (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π)
    (hπ_sum : ∑ i : V, π i = 1) :
    meanM q D p π = (∑ i : V, p i) - 1 - dent D p π := by
  have hm_eq : ∀ i : V,
      statCostM q D p i = (∑ k : V, p k) - 1 - (smass p (D.inn i) - smass p (D.out i)) := by
    intro i
    have hpart := total_mass_partition D p i
    have hpi := hp i
    unfold statCostM
    linarith only [hpart, hpi]
  unfold meanM
  calc ∑ i : V, π i * statCostM q D p i
      = ∑ i : V, π i * ((∑ k : V, p k) - 1 - (smass p (D.inn i) - smass p (D.out i))) :=
        Finset.sum_congr rfl fun i _ => by rw [hm_eq i]
    _ = ((∑ k : V, p k) - 1) * (∑ i : V, π i) -
        ∑ i : V, π i * (smass p (D.inn i) - smass p (D.out i)) := by
        have hpt : ∀ i : V, π i * ((∑ k : V, p k) - 1 - (smass p (D.inn i) - smass p (D.out i))) =
            ((∑ k : V, p k) - 1) * π i - π i * (smass p (D.inn i) - smass p (D.out i)) :=
          fun i => by ring
        simp_rw [hpt]
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ k : V, p k) - 1 - dent D p π := by
        rw [hπ_sum, mul_one, dent_eq_rational (by omega) D hp_pos hπ_pos hp hπ]

/-- `M ≥ 0` implies `P ≥ 1` (Turn 9 eq. (10), Turn 11 eq. (1)). -/
theorem M_nonneg_implies_CH {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hπ_pos : ∀ i, 0 < π i)
    (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π)
    (hπ_sum : ∑ i : V, π i = 1) (hM : 0 ≤ meanM q D p π) :
    1 ≤ ∑ i : V, p i := by
  have hid := stationary_entropy_identity hq D hp_pos hπ_pos hp hπ hπ_sum
  have hd := dent_nonneg D hp_pos hπ_pos
  linarith only [hid, hd, hM]

/-- Equality characterization on strongly connected digraphs: `D_ent = 0 ↔ p = r`. -/
theorem D_ent_eq_zero_iff {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    (hstrong : D.StronglyConnected)
    {p r π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hπ_pos : ∀ i, 0 < π i)
    (hp : IsRightEqualizer q D p) (hr : IsLeftEqualizer q D r)
    (hπ : IsStationaryR q D p π)
    (huniq_r : ∀ u : V → ℝ, IsLeftEqualizer q D u → u = r) :
    dent D p π = 0 ↔ p = r := by
  constructor
  · intro h0
    let a : V → ℝ := fun i => π i / p i
    have ha_pos : ∀ i, 0 < a i := fun i => div_pos (hπ_pos i) (hp_pos i)
    -- Every arc has a_j = a_i.
    have hterm_nn : ∀ i j : V, 0 ≤ π i * p j * psi (a j / a i) := fun i j =>
      mul_nonneg (mul_nonneg (hπ_pos i).le (hp_pos j).le)
        (psi_nonneg (div_pos (ha_pos j) (ha_pos i)))
    have hrow0 : ∀ i : V, ∑ j ∈ D.out i, π i * p j * psi (a j / a i) = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        Finset.sum_nonneg fun j _ => hterm_nn k j).mp h0 i (mem_univ i)
    have harc : ∀ i j : V, j ∈ D.out i → a j = a i := by
      intro i j hij
      have htj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm_nn i k).mp (hrow0 i) j hij
      have hpos : 0 < π i * p j := mul_pos (hπ_pos i) (hp_pos j)
      have hpsi0 : psi (a j / a i) = 0 := by
        rcases mul_eq_zero.mp htj with h | h
        · linarith only [hpos, h]
        · exact h
      have hratio1 : a j / a i = 1 := (psi_eq_zero_iff (div_pos (ha_pos j) (ha_pos i))).mp hpsi0
      exact (div_eq_one_iff_eq (ha_pos i).ne').mp hratio1
    -- Strong connectivity implies a is constant.
    obtain ⟨i0⟩ := ‹Nonempty V›
    have hconst : ∀ v : V, a v = a i0 := by
      intro v
      have hpath := hstrong i0 v
      induction hpath with
      | refl => rfl
      | tail _ hstep ih => exact (harc _ _ hstep).trans ih
    set c : ℝ := a i0 with hc_def
    have hc_pos : 0 < c := ha_pos i0
    have hπ_eq : ∀ v : V, π v = c * p v := by
      intro v
      have := hconst v
      dsimp only [a] at this
      exact (div_eq_iff (hp_pos v).ne').mp this
    -- Substitute π = c * p into stationarity to obtain IsLeftEqualizer q D p.
    have hp_left : IsLeftEqualizer q D p := by
      intro j
      have hst := stationary_in_eq_out (by omega) D hp hπ j
      have h1 : smass π (D.inn j) = c * smass p (D.inn j) := by
        unfold smass; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hπ_eq i
      rw [h1, hπ_eq j] at hst
      have hcp_pos : 0 < c * p j := mul_pos hc_pos (hp_pos j)
      have hin_eq_out : smass p (D.inn j) = smass p (D.out j) := by
        have h' : c * p j * smass p (D.inn j) = c * p j * smass p (D.out j) := by
          linarith only [hst]
        exact mul_left_cancel₀ hcp_pos.ne' h'
      rw [hin_eq_out]
      exact hp j
    exact huniq_r p hp_left
  · intro hpr
    rw [dent_eq_rational (by omega) D hp_pos hπ_pos hp hπ]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 := hp i
    have h2 : p i + (q : ℝ) * smass p (D.inn i) = 1 := hpr ▸ hr i
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hio : smass p (D.inn i) = smass p (D.out i) :=
      mul_left_cancel₀ hqpos.ne' (by linarith only [h1, h2])
    rw [hio, sub_self, mul_zero]

/-! ### 2. Weighted A2 quadratic form `Q_p` (Turn 11 Theorem 11, eq. (27)) -/

/-- Weighted A2 quadratic form `xᵀ Q_p x = ∑ (g_i / p_i) x_i^2 - (q - 2) ∑_{i→j} x_i x_j`. -/
noncomputable def quadQp (q : ℕ) (D : OrientedDigraph V) (p x : V → ℝ) : ℝ :=
  (∑ i : V, (smass p (D.gapSet i) / p i) * (x i) ^ 2) -
  ((q : ℝ) - 2) * ∑ i : V, ∑ j ∈ D.out i, x i * x j

/-- Half-step divergence `J_{1/2} = ∑_{i→j} π_i p_j ψ(√(a_j / a_i))`. -/
noncomputable def Jhalf (D : OrientedDigraph V) (p π : V → ℝ) : ℝ :=
  ∑ i : V, ∑ j ∈ D.out i, π i * p j * psi (Real.sqrt ((π j / p j) / (π i / p i)))

/-- Turn 11 Theorem 11 (eq. (27)): at `x_i = √(p_i * π_i)`,
`xᵀ Q_p x = M - (q - 2) * J_{1/2}` with `0 ≤ J_{1/2} ≤ D_ent / 2`. -/
theorem weighted_A2_identity {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hπ_pos : ∀ i, 0 < π i)
    (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π) :
    let x : V → ℝ := fun i => Real.sqrt (p i * π i)
    quadQp q D p x = meanM q D p π - ((q : ℝ) - 2) * Jhalf D p π ∧
    0 ≤ Jhalf D p π ∧
    Jhalf D p π ≤ dent D p π / 2 := by
  intro x
  let a : V → ℝ := fun i => π i / p i
  have ha_pos : ∀ i, 0 < a i := fun i => div_pos (hπ_pos i) (hp_pos i)
  have h1 : ∀ i : V, (smass p (D.gapSet i) / p i) * (x i) ^ 2 = π i * smass p (D.gapSet i) := by
    intro i
    dsimp only [x]
    rw [Real.sq_sqrt (mul_pos (hp_pos i) (hπ_pos i)).le]
    field_simp [(hp_pos i).ne']
  have h2 : ∀ i j : V, x i * x j = π i * p j * Real.sqrt (a j / a i) := by
    intro i j
    dsimp only [x, a]
    rw [← Real.sqrt_mul (mul_pos (hp_pos i) (hπ_pos i)).le]
    have heq : (p i * π i) * (p j * π j) = (π i * p j) ^ 2 * ((π j / p j) / (π i / p i)) := by
      field_simp [(hp_pos i).ne', (hp_pos j).ne', (hπ_pos i).ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_pos (hπ_pos i) (hp_pos j)).le]
  have hJ_eq : Jhalf D p π =
      (∑ i : V, ∑ j ∈ D.out i, x i * x j) - ∑ i : V, π i * smass p (D.out i) := by
    have hlog : ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a i) =
        ∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a j) :=
      jump_flow_marginal (by omega) D hp hπ (fun i => Real.log (a i))
    have hpt : ∀ i j : V,
        π i * p j * psi (Real.sqrt (a j / a i)) =
        x i * x j - π i * p j +
        (1 / 2 : ℝ) * (π i * p j * Real.log (a i) - π i * p j * Real.log (a j)) := by
      intro i j
      unfold psi
      rw [Real.log_sqrt (div_pos (ha_pos j) (ha_pos i)).le,
          Real.log_div (ha_pos j).ne' (ha_pos i).ne', h2 i j]
      ring
    unfold Jhalf
    calc ∑ i : V, ∑ j ∈ D.out i, π i * p j * psi (Real.sqrt (a j / a i))
        = ∑ i : V, ∑ j ∈ D.out i, (x i * x j - π i * p j +
            (1 / 2 : ℝ) * (π i * p j * Real.log (a i) - π i * p j * Real.log (a j))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hpt i j
      _ = (∑ i : V, ∑ j ∈ D.out i, x i * x j) -
          (∑ i : V, ∑ j ∈ D.out i, π i * p j) +
          (1 / 2 : ℝ) * ((∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a i)) -
                         (∑ i : V, ∑ j ∈ D.out i, π i * p j * Real.log (a j))) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : V, ∑ j ∈ D.out i, x i * x j) - ∑ i : V, π i * smass p (D.out i) := by
          rw [hlog, sub_self, mul_zero, add_zero]
          congr 1
          exact Finset.sum_congr rfl fun i _ => by rw [smass, Finset.mul_sum]
  have hid : quadQp q D p x = meanM q D p π - ((q : ℝ) - 2) * Jhalf D p π := by
    unfold quadQp meanM statCostM
    have hM_exp : ∑ i : V, π i * (smass p (D.gapSet i) - ((q : ℝ) - 2) * smass p (D.out i)) =
        (∑ i : V, π i * smass p (D.gapSet i)) -
        ((q : ℝ) - 2) * ∑ i : V, π i * smass p (D.out i) := by
      have hpt : ∀ i : V,
          π i * (smass p (D.gapSet i) - ((q : ℝ) - 2) * smass p (D.out i)) =
          π i * smass p (D.gapSet i) - ((q : ℝ) - 2) * (π i * smass p (D.out i)) :=
        fun i => by ring
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hM_exp, hJ_eq]
    have hs1 : ∑ i : V, (smass p (D.gapSet i) / p i) * (x i) ^ 2 =
        ∑ i : V, π i * smass p (D.gapSet i) := Finset.sum_congr rfl fun i _ => h1 i
    rw [hs1]
    ring
  have hJ_nn : 0 ≤ Jhalf D p π := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (hπ_pos i).le (hp_pos j).le)
      (psi_nonneg (Real.sqrt_pos.mpr (div_pos (ha_pos j) (ha_pos i))))
  have hJ_le : Jhalf D p π ≤ dent D p π / 2 := by
    have hdiff : 0 ≤ dent D p π - 2 * Jhalf D p π := by
      unfold dent Jhalf
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonneg fun j _ => ?_
      have ht : 0 < a j / a i := div_pos (ha_pos j) (ha_pos i)
      have heq : π i * p j * psi (a j / a i) - 2 * (π i * p j * psi (Real.sqrt (a j / a i))) =
          π i * p j * (Real.sqrt (a j / a i) - 1) ^ 2 := by
        rw [← psi_sub_two_psi_sqrt ht]; ring
      rw [heq]
      exact mul_nonneg (mul_nonneg (hπ_pos i).le (hp_pos j).le) (sq_nonneg _)
    linarith only [hdiff]
  exact ⟨hid, hJ_nn, hJ_le⟩

/-- Corollary: `Q_p ⪰ 0` implies `M ≥ 0` and `P ≥ 1`. -/
theorem weighted_A2_implies_M_nonneg {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {p π : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hπ_pos : ∀ i, 0 < π i)
    (hp : IsRightEqualizer q D p) (hπ : IsStationaryR q D p π)
    (hπ_sum : ∑ i : V, π i = 1)
    (hQp : ∀ x : V → ℝ, 0 ≤ quadQp q D p x) :
    0 ≤ meanM q D p π ∧ 1 ≤ ∑ i : V, p i := by
  obtain ⟨hid, hJ_nn, _⟩ := weighted_A2_identity hq D hp_pos hπ_pos hp hπ
  have hq2 : (0 : ℝ) ≤ (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith only [this]
  have hx := hQp (fun i => Real.sqrt (p i * π i))
  have hM : 0 ≤ meanM q D p π := by linarith only [hid, hx, mul_nonneg hq2 hJ_nn]
  exact ⟨hM, M_nonneg_implies_CH hq D hp_pos hπ_pos hp hπ hπ_sum hM⟩

/-! ### 3. Two-sided Arakelov–Green form `L[u, v]` (Turn 7 §5, eq. (12)) -/

/-- Coupling weight `W_{ij} = r_i * B_{ij} * p_j`. -/
def Wmat (q : ℕ) (D : OrientedDigraph V) (r p : V → ℝ) (i j : V) : ℝ :=
  r i * Bentry q D i j * p j

/-- Right height `z_j = (q - 2) * p_j + q * p(F_j)`. -/
def heightRight (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (j : V) : ℝ :=
  ((q : ℝ) - 2) * p j + (q : ℝ) * smass p (D.gapSet j)

/-- Left height `z★_i = (q - 2) * r_i + q * r(F_i)`. -/
def heightLeft (q : ℕ) (D : OrientedDigraph V) (r : V → ℝ) (i : V) : ℝ :=
  ((q : ℝ) - 2) * r i + (q : ℝ) * smass r (D.gapSet i)

/-- Right deviation `D_j = z_j - (q - 2)`. -/
def devRight (q : ℕ) (D : OrientedDigraph V) (p : V → ℝ) (j : V) : ℝ :=
  heightRight q D p j - ((q : ℝ) - 2)

/-- Left deviation `D★_i = z★_i - (q - 2)`. -/
def devLeft (q : ℕ) (D : OrientedDigraph V) (r : V → ℝ) (i : V) : ℝ :=
  heightLeft q D r i - ((q : ℝ) - 2)

/-- Two-sided Arakelov–Green quadratic form
`L[u, v] = ∑ r_i z★_i u_i^2 + ∑ p_j z_j v_j^2 - 2 (q - 2) ∑ W_{ij} u_i v_j`. -/
def greenL (q : ℕ) (D : OrientedDigraph V) (r p u v : V → ℝ) : ℝ :=
  (∑ i : V, r i * heightLeft q D r i * (u i) ^ 2) +
  (∑ j : V, p j * heightRight q D p j * (v j) ^ 2) -
  2 * ((q : ℝ) - 2) * ∑ i : V, ∑ j : V, Wmat q D r p i j * u i * v j

lemma Wmat_row_sum {q : ℕ} (D : OrientedDigraph V) {r p : V → ℝ}
    (hp : IsRightEqualizer q D p) (i : V) :
    ∑ j : V, Wmat q D r p i j = r i := by
  have hpt : ∀ j : V, Wmat q D r p i j =
      r i * ((if i = j then p j else 0) + (q : ℝ) * (if j ∈ D.out i then p j else 0)) := by
    intro j; unfold Wmat Bentry
    by_cases h1 : i = j
    · subst h1; simp [D.loopless i]
    · by_cases h2 : j ∈ D.out i
      · simp [h1, h2]; ring
      · simp [h1, h2]
  simp_rw [hpt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ j : V, if i = j then p j else 0) = p i := by simp
  have h2 : (∑ j : V, if j ∈ D.out i then p j else 0) = smass p (D.out i) := by
    unfold smass; rw [← Finset.sum_filter]; congr 1; ext j; simp
  rw [h1, h2, hp i, mul_one]

lemma Wmat_col_sum {q : ℕ} (D : OrientedDigraph V) {r p : V → ℝ}
    (hr : IsLeftEqualizer q D r) (j : V) :
    ∑ i : V, Wmat q D r p i j = p j := by
  have hpt : ∀ i : V, Wmat q D r p i j =
      p j * ((if i = j then r i else 0) + (q : ℝ) * (if j ∈ D.out i then r i else 0)) := by
    intro i; unfold Wmat Bentry
    by_cases h1 : i = j
    · subst h1; simp [D.loopless i]; ring
    · by_cases h2 : j ∈ D.out i
      · simp [h1, h2]; ring
      · simp [h1, h2]
  simp_rw [hpt]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i : V, if i = j then r i else 0) = r j := by simp
  have h2 : (∑ i : V, if j ∈ D.out i then r i else 0) = smass r (D.inn j) := by
    unfold smass; rw [← Finset.sum_filter]; congr 1
  rw [h1, h2, hr j, mul_one]

/-- Exact Dirichlet representation (Turn 7 §5, eq. (12)):
`L[u, v] = (q - 2) ∑ W_{ij} (u_i - v_j)^2 + ∑ r_i D★_i u_i^2 + ∑ p_j D_j v_j^2`. -/
theorem two_sided_green_dirichlet {q : ℕ} (D : OrientedDigraph V)
    {r p : V → ℝ} (hp : IsRightEqualizer q D p) (hr : IsLeftEqualizer q D r)
    (u v : V → ℝ) :
    greenL q D r p u v =
      ((q : ℝ) - 2) * (∑ i : V, ∑ j : V, Wmat q D r p i j * (u i - v j) ^ 2) +
      (∑ i : V, r i * devLeft q D r i * (u i) ^ 2) +
      (∑ j : V, p j * devRight q D p j * (v j) ^ 2) := by
  have hexp : ∑ i : V, ∑ j : V, Wmat q D r p i j * (u i - v j) ^ 2 =
      (∑ i : V, r i * (u i) ^ 2) + (∑ j : V, p j * (v j) ^ 2) -
      2 * ∑ i : V, ∑ j : V, Wmat q D r p i j * u i * v j := by
    have hpt : ∀ i j : V, Wmat q D r p i j * (u i - v j) ^ 2 =
        Wmat q D r p i j * (u i) ^ 2 + Wmat q D r p i j * (v j) ^ 2 -
        2 * (Wmat q D r p i j * u i * v j) := fun i j => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs1 : ∑ i : V, ∑ j : V, Wmat q D r p i j * (u i) ^ 2 = ∑ i : V, r i * (u i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, Wmat_row_sum D hp i]
    have hs2 : ∑ i : V, ∑ j : V, Wmat q D r p i j * (v j) ^ 2 = ∑ j : V, p j * (v j) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, Wmat_col_sum D hr j]
    rw [hs1, hs2]
  rw [hexp]
  unfold greenL devLeft devRight
  have hu : ∑ i : V, r i * (heightLeft q D r i - ((q : ℝ) - 2)) * (u i) ^ 2 =
      (∑ i : V, r i * heightLeft q D r i * (u i) ^ 2) -
      ((q : ℝ) - 2) * ∑ i : V, r i * (u i) ^ 2 := by
    have hpt : ∀ i : V, r i * (heightLeft q D r i - ((q : ℝ) - 2)) * (u i) ^ 2 =
        r i * heightLeft q D r i * (u i) ^ 2 - ((q : ℝ) - 2) * (r i * (u i) ^ 2) :=
      fun i => by ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hv : ∑ j : V, p j * (heightRight q D p j - ((q : ℝ) - 2)) * (v j) ^ 2 =
      (∑ j : V, p j * heightRight q D p j * (v j) ^ 2) -
      ((q : ℝ) - 2) * ∑ j : V, p j * (v j) ^ 2 := by
    have hpt : ∀ j : V, p j * (heightRight q D p j - ((q : ℝ) - 2)) * (v j) ^ 2 =
        p j * heightRight q D p j * (v j) ^ 2 - ((q : ℝ) - 2) * (p j * (v j) ^ 2) :=
      fun j => by ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hu, hv]
  ring

/-- `devRight_i = q * (P - 1) + (1 - (Bᵀ p)_i)` and `p ⬝ᵥ devRight = q * P * (P - 1)`. -/
lemma dot_devRight {q : ℕ} (D : OrientedDigraph V) {p : V → ℝ}
    (hp : IsRightEqualizer q D p) :
    let P := ∑ i : V, p i
    ∑ j : V, p j * devRight q D p j = (q : ℝ) * P * (P - 1) := by
  intro P
  have hd : ∀ j : V, devRight q D p j =
      (q : ℝ) * (P - 1) + (1 - (p j + (q : ℝ) * smass p (D.inn j))) := by
    intro j
    have hpart := total_mass_partition D p j
    have hqP : (q : ℝ) * P =
        (q : ℝ) * (p j + smass p (D.out j) + smass p (D.inn j) + smass p (D.gapSet j)) :=
      congrArg ((q : ℝ) * ·) hpart
    have hpj := hp j
    unfold devRight heightRight
    linarith only [hqP, hpj]
  have hswap : ∑ j : V, p j * smass p (D.inn j) = ∑ j : V, p j * smass p (D.out j) := by
    simp only [smass, Finset.mul_sum]
    have h1 : ∀ j : V, ∑ i ∈ D.inn j, p j * p i = ∑ i : V, if j ∈ D.out i then p i * p j else 0 := by
      intro j; rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
      rw [hf]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h2 : ∀ i : V, ∑ j ∈ D.out i, p i * p j = ∑ j : V, if j ∈ D.out i then p i * p j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
  have hpp : ∑ j : V, p j * (p j + (q : ℝ) * smass p (D.inn j)) = P := by
    calc ∑ j : V, p j * (p j + (q : ℝ) * smass p (D.inn j))
        = (∑ j : V, p j * p j) + (q : ℝ) * ∑ j : V, p j * smass p (D.inn j) := by
          have hpt : ∀ j : V, p j * (p j + (q : ℝ) * smass p (D.inn j)) =
              p j * p j + (q : ℝ) * (p j * smass p (D.inn j)) := fun j => by ring
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ j : V, p j * p j) + (q : ℝ) * ∑ j : V, p j * smass p (D.out j) := by rw [hswap]
      _ = ∑ j : V, p j * (p j + (q : ℝ) * smass p (D.out j)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = P := Finset.sum_congr rfl fun j _ => by rw [hp j, mul_one]
  calc ∑ j : V, p j * devRight q D p j
      = ∑ j : V, ((q : ℝ) * (P - 1) * p j + p j -
          p j * (p j + (q : ℝ) * smass p (D.inn j))) :=
        Finset.sum_congr rfl fun j _ => by rw [hd j]; ring
    _ = (q : ℝ) * (P - 1) * P + P - P := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hpp]
    _ = (q : ℝ) * P * (P - 1) := by ring

lemma dot_devLeft {q : ℕ} (D : OrientedDigraph V) {r : V → ℝ}
    (hr : IsLeftEqualizer q D r) :
    let P := ∑ i : V, r i
    ∑ i : V, r i * devLeft q D r i = (q : ℝ) * P * (P - 1) := by
  intro P
  have hd : ∀ i : V, devLeft q D r i =
      (q : ℝ) * (P - 1) + (1 - (r i + (q : ℝ) * smass r (D.out i))) := by
    intro i
    have hpart := total_mass_partition D r i
    have hqP : (q : ℝ) * P =
        (q : ℝ) * (r i + smass r (D.out i) + smass r (D.inn i) + smass r (D.gapSet i)) :=
      congrArg ((q : ℝ) * ·) hpart
    have hri := hr i
    unfold devLeft heightLeft
    linarith only [hqP, hri]
  have hswap : ∑ i : V, r i * smass r (D.out i) = ∑ i : V, r i * smass r (D.inn i) := by
    simp only [smass, Finset.mul_sum]
    have h1 : ∀ i : V, ∑ j ∈ D.out i, r i * r j = ∑ j : V, if j ∈ D.out i then r i * r j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext j; simp
    have h2 : ∀ j : V, ∑ i ∈ D.inn j, r j * r i = ∑ i : V, if j ∈ D.out i then r i * r j else 0 := by
      intro j; rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
      rw [hf]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
  have hrr : ∑ i : V, r i * (r i + (q : ℝ) * smass r (D.out i)) = P := by
    calc ∑ i : V, r i * (r i + (q : ℝ) * smass r (D.out i))
        = (∑ i : V, r i * r i) + (q : ℝ) * ∑ i : V, r i * smass r (D.out i) := by
          have hpt : ∀ i : V, r i * (r i + (q : ℝ) * smass r (D.out i)) =
              r i * r i + (q : ℝ) * (r i * smass r (D.out i)) := fun i => by ring
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ i : V, r i * r i) + (q : ℝ) * ∑ i : V, r i * smass r (D.inn i) := by rw [hswap]
      _ = ∑ i : V, r i * (r i + (q : ℝ) * smass r (D.inn i)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = P := Finset.sum_congr rfl fun i _ => by rw [hr i, mul_one]
  calc ∑ i : V, r i * devLeft q D r i
      = ∑ i : V, ((q : ℝ) * (P - 1) * r i + r i -
          r i * (r i + (q : ℝ) * smass r (D.out i))) :=
        Finset.sum_congr rfl fun i _ => by rw [hd i]; ring
    _ = (q : ℝ) * (P - 1) * P + P - P := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hrr]
    _ = (q : ℝ) * P * (P - 1) := by ring

/-- Positive semidefiniteness of `L` implies `P ≥ 1` (Turn 7 §5). -/
theorem two_sided_green_implies_CH {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V) [Nonempty V]
    {r p : V → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp : IsRightEqualizer q D p) (hr : IsLeftEqualizer q D r)
    (hL : ∀ u v : V → ℝ, 0 ≤ greenL q D r p u v) :
    1 ≤ ∑ i : V, p i := by
  have h1 := hL (fun _ => 1) (fun _ => 1)
  rw [two_sided_green_dirichlet D hp hr] at h1
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero, zero_add, one_pow, mul_one] at h1
  rw [dot_devLeft D hr, dot_devRight D hp, ← sum_right_eq_sum_left D hp hr] at h1
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hP_pos : 0 < ∑ i : V, p i := by
    obtain ⟨i0⟩ := ‹Nonempty V›
    exact lt_of_lt_of_le (hp_pos i0) (Finset.single_le_sum (fun i _ => (hp_pos i).le) (mem_univ i0))
  have h2qP : 0 < 2 * (q : ℝ) * ∑ i : V, p i := by
    exact mul_pos (mul_pos (by norm_num) hqpos) hP_pos
  have hprod : 0 ≤ (2 * (q : ℝ) * ∑ i : V, p i) * ((∑ i : V, p i) - 1) := by linarith only [h1]
  have := nonneg_of_mul_nonneg_right hprod h2qP
  linarith only [this]

/-- Rigidity at tightness `P = 1`: if `L ⪰ 0` and `P = 1`, then `D = 0`, `D★ = 0`, and `p = r`. -/
theorem two_sided_green_tight_rigidity {q : ℕ} (D : OrientedDigraph V)
    {r p : V → ℝ} (hp_pos : ∀ i, 0 < p i) (hr_pos : ∀ i, 0 < r i)
    (hp : IsRightEqualizer q D p) (hr : IsLeftEqualizer q D r)
    (hL : ∀ u v : V → ℝ, 0 ≤ greenL q D r p u v)
    (hP1 : ∑ i : V, p i = 1)
    (huniq_r : ∀ u : V → ℝ, IsLeftEqualizer q D u → u = r) :
    (∀ i, devLeft q D r i = 0) ∧ (∀ j, devRight q D p j = 0) ∧ p = r := by
  have hP1r : ∑ i : V, r i = 1 := (sum_right_eq_sum_left D hp hr).symm.trans hP1
  -- Quadratic expansion around (1, 1):
  -- L[1 + t*u, 1 + t*v] = 2*t*(∑ r_i D★_i u_i + ∑ p_j D_j v_j) + t^2 * L[u, v].
  have hquad_exp : ∀ (u v : V → ℝ) (t : ℝ),
      greenL q D r p (fun i => 1 + t * u i) (fun j => 1 + t * v j) =
      2 * t * ((∑ i : V, r i * devLeft q D r i * u i) +
               (∑ j : V, p j * devRight q D p j * v j)) +
      t ^ 2 * greenL q D r p u v := by
    intro u v t
    rw [two_sided_green_dirichlet D hp hr, two_sided_green_dirichlet D hp hr]
    have hdir : ∑ i : V, ∑ j : V, Wmat q D r p i j * ((1 + t * u i) - (1 + t * v j)) ^ 2 =
        t ^ 2 * ∑ i : V, ∑ j : V, Wmat q D r p i j * (u i - v j) ^ 2 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hu : ∑ i : V, r i * devLeft q D r i * (1 + t * u i) ^ 2 =
        (∑ i : V, r i * devLeft q D r i) +
        2 * t * (∑ i : V, r i * devLeft q D r i * u i) +
        t ^ 2 * ∑ i : V, r i * devLeft q D r i * (u i) ^ 2 := by
      have hpt : ∀ i : V, r i * devLeft q D r i * (1 + t * u i) ^ 2 =
          r i * devLeft q D r i + 2 * t * (r i * devLeft q D r i * u i) +
          t ^ 2 * (r i * devLeft q D r i * (u i) ^ 2) := fun i => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hv : ∑ j : V, p j * devRight q D p j * (1 + t * v j) ^ 2 =
        (∑ j : V, p j * devRight q D p j) +
        2 * t * (∑ j : V, p j * devRight q D p j * v j) +
        t ^ 2 * ∑ j : V, p j * devRight q D p j * (v j) ^ 2 := by
      have hpt : ∀ j : V, p j * devRight q D p j * (1 + t * v j) ^ 2 =
          p j * devRight q D p j + 2 * t * (p j * devRight q D p j * v j) +
          t ^ 2 * (p j * devRight q D p j * (v j) ^ 2) := fun j => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdir, hu, hv, dot_devLeft D hr, dot_devRight D hp, hP1, hP1r]
    ring
  -- Helper: if 0 ≤ 2 * t * a + t^2 * b for all t : ℝ with b ≥ 0, then a = 0.
  have hlin_zero : ∀ a b : ℝ, 0 ≤ b → (∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b) → a = 0 := by
    intro a b hb h
    by_contra hne
    have hpos : 0 < b + 1 := by linarith only [hb]
    let t : ℝ := -a / (b + 1)
    have ht := h t
    have hcalc : 2 * t * a + t ^ 2 * b = -a ^ 2 * (b + 2) / (b + 1) ^ 2 := by
      dsimp only [t]; field_simp [hpos.ne']; ring
    rw [hcalc] at ht
    have hnum : 0 < a ^ 2 * (b + 2) := mul_pos (sq_pos_of_ne_zero hne) (by linarith only [hb])
    have hden : 0 < (b + 1) ^ 2 := sq_pos_of_pos hpos
    have hneg : -a ^ 2 * (b + 2) / (b + 1) ^ 2 < 0 := by
      have : -a ^ 2 * (b + 2) = -(a ^ 2 * (b + 2)) := by ring
      rw [this, neg_div]
      exact neg_lt_zero.mpr (div_pos hnum hden)
    linarith only [ht, hneg]
  have hDL : ∀ i : V, devLeft q D r i = 0 := by
    intro i
    let u : V → ℝ := Pi.single i 1
    have hsum : (∑ k : V, r k * devLeft q D r k * u k) +
        (∑ j : V, p j * devRight q D p j * (0 : V → ℝ) j) = r i * devLeft q D r i := by
      simp [u, Pi.single_apply]
    have hzero : r i * devLeft q D r i = 0 := hlin_zero _ (greenL q D r p u 0) (hL u 0) fun t => by
      have := hL (fun k => 1 + t * u k) (fun j => 1 + t * (0 : V → ℝ) j)
      rwa [hquad_exp u 0 t, hsum] at this
    exact (mul_eq_zero.mp hzero).resolve_left (hr_pos i).ne'
  have hDR : ∀ j : V, devRight q D p j = 0 := by
    intro j
    let v : V → ℝ := Pi.single j 1
    have hsum : (∑ i : V, r i * devLeft q D r i * (0 : V → ℝ) i) +
        (∑ k : V, p k * devRight q D p k * v k) = p j * devRight q D p j := by
      simp [v, Pi.single_apply]
    have hzero : p j * devRight q D p j = 0 := hlin_zero _ (greenL q D r p 0 v) (hL 0 v) fun t => by
      have := hL (fun i => 1 + t * (0 : V → ℝ) i) (fun k => 1 + t * v k)
      rwa [hquad_exp 0 v t, hsum] at this
    exact (mul_eq_zero.mp hzero).resolve_left (hp_pos j).ne'
  have hpr : p = r := by
    refine huniq_r p fun j => ?_
    have hpart := total_mass_partition D p j
    rw [hP1] at hpart
    have hqP : (q : ℝ) * 1 =
        (q : ℝ) * (p j + smass p (D.out j) + smass p (D.inn j) + smass p (D.gapSet j)) :=
      congrArg ((q : ℝ) * ·) hpart
    have hpj := hp j
    have hdj := hDR j
    unfold devRight heightRight at hdj
    linarith only [hqP, hpj, hdj]
  exact ⟨hDL, hDR, hpr⟩

end DATG.StationaryAndGreen

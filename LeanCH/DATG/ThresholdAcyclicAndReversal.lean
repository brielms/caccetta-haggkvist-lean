import Mathlib

/-!
# DATG Turn 17: Weight Transfer, Acyclic Out-Neighborhoods (All Weights),
# Ordinary Local Sinks, and Exact All-`q` Reversal Identity

Standalone Lean 4.35 formalization of `research/dag_ch/dag_turn17_trackA.md` §§1, 3, 4:

1. **Weight Transfer Lemma (§1):**
   If `f : V → W`, `emb : W → V` satisfies `f (emb w) = w`, `A_B Pᵀ ≥ A_D[V(B), :]`, and
   `P F_B Pᵀ ≤ F_D`, then `V_B(Pᵀ x; b) ≤ V_D(x; b)` for all `q ≥ 3, x ≥ 0, b ≥ 0`.
   Corollary: a smallest failure cannot contain an arc `z → u` with `I_z ⊆ I_u` and `F_u ⊆ F_z`.
2. **Strong Local-Minima Inequality & Theorem 1 (§3, `(3)–(8)`):**
   At `q = 3`, for `x ≥ 0` with `∑ x = 1` and arbitrary `y ≥ 0`:
   `r_i = 3 (A x)_i + y_i`, `L_i = min_{k ∈ {i} ∪ O_i} r_k`, `D(x, y) = 3 xᵀ F x + ‖y‖² - (xᵀ L)²`.
   - `strongD_nonneg_implies_threshold`: `D ≥ 0` implies `SatisfiesThreshold 3`.
   - `strongD_of_recursive_sinks` (**Theorem 1**): recursive local sink-selection on fibers
     implies `D(x, y) ≥ 0` and hence `SatisfiesThreshold 3` for ALL weights!
   - Corollaries: `threshold_of_out_acyclic_q3` (every `O_i` induces a DAG — allowing arbitrarily
     large transitive cliques!) and `threshold_of_in_acyclic_local_sinks_q3` (every nonempty `O_i`
     has a sink and every `I_j` induces a DAG).
3. **Ordinary Local Sinks at a Smallest Threshold Failure (§3, `(9)`):**
   Every violating point `x ≥ 0` at threshold `1` has `W = ∑ x < 1` and `1 - V_D(x; 1) ≤ (1 - W)²`.
4. **Exact All-`q` Reversal Identity (§4, `(10)`):**
   At any positive stationary point (`x > 0, F x = h Aᵀ y, y = (1 - qAx)_+, s = (qAx - 1)_+, δ = 1 - Y > 0`),
   with `a = x + h y` and `B = q W - 1 > 0`:
   `V_{Dᵀ}(a; B) - B² = -δ (1 + q h Y) + ‖s‖² - ‖(y - q x)_+‖²`.
   Corollaries: `all_active_failure_reverses` and `two_sided_local_sinks_excludes_all_active_q3`.
-/

noncomputable section

namespace DATG.Turn17

open Finset BigOperators

/-! ### 0. Core digraph and threshold functional -/

section Core

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite loopless oriented digraph via outgoing neighborhoods. -/
structure OrientedDigraph (V : Type*) [Fintype V] [DecidableEq V] where
  out : V → Finset V
  loopless : ∀ i, i ∉ out i
  oriented : ∀ i j, j ∈ out i → i ∉ out j

/-- Incoming neighborhood. -/
def OrientedDigraph.inn (D : OrientedDigraph V) (j : V) : Finset V :=
  Finset.univ.filter fun i => j ∈ D.out i

lemma mem_inn {D : OrientedDigraph V} {i j : V} : i ∈ D.inn j ↔ j ∈ D.out i := by
  simp [OrientedDigraph.inn]

/-- Gap relation: distinct non-adjacent pair. -/
def OrientedDigraph.gap (D : OrientedDigraph V) (i j : V) : Prop :=
  i ≠ j ∧ j ∉ D.out i ∧ i ∉ D.out j

instance (D : OrientedDigraph V) (i j : V) : Decidable (D.gap i j) := by
  unfold OrientedDigraph.gap; infer_instance

lemma OrientedDigraph.gap_symm {D : OrientedDigraph V} {i j : V} (h : D.gap i j) : D.gap j i :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Gap neighborhood `F_i`. -/
def OrientedDigraph.gapSet (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.gap i j

lemma mem_gapSet {D : OrientedDigraph V} {i j : V} : j ∈ D.gapSet i ↔ D.gap i j := by
  simp [OrientedDigraph.gapSet]

/-- Reverse orientation `Dᵀ`. -/
def OrientedDigraph.rev (D : OrientedDigraph V) : OrientedDigraph V where
  out := D.inn
  loopless i hi := D.loopless i (mem_inn.mp hi)
  oriented i j hij hji := D.oriented i j (mem_inn.mp hji) (mem_inn.mp hij)

lemma rev_gap (D : OrientedDigraph V) (i j : V) : D.rev.gap i j ↔ D.gap i j := by
  simp [OrientedDigraph.rev, OrientedDigraph.gap, mem_inn, and_comm]

lemma rev_gapSet (D : OrientedDigraph V) (i : V) : D.rev.gapSet i = D.gapSet i := by
  ext j; simp [mem_gapSet, rev_gap]

/-- Induced subdigraph on `S : Finset V`. -/
def OrientedDigraph.induced (D : OrientedDigraph V) (S : Finset V) : OrientedDigraph S where
  out i := Finset.univ.filter fun j : S => j.1 ∈ D.out i.1
  loopless i := by simp [D.loopless i.1]
  oriented i j hij hji := D.oriented i.1 j.1 (Finset.mem_filter.mp hij).2 (Finset.mem_filter.mp hji).2

lemma induced_gap {D : OrientedDigraph V} {S : Finset V} {i j : S} :
    (D.induced S).gap i j ↔ D.gap i.1 j.1 := by
  simp only [OrientedDigraph.gap, OrientedDigraph.induced, Finset.mem_filter, Finset.mem_univ,
    true_and, ne_eq, Subtype.ext_iff]

lemma outSum_induced {D : OrientedDigraph V} (S : Finset V) (x : V → ℝ) (i : S) :
    ∑ k ∈ (D.induced S).out i, x k.1 = ∑ u ∈ D.out i.1 ∩ S, x u := by
  rw [← Finset.sum_coe_sort (D.out i.1 ∩ S) x]
  refine Finset.sum_bij
    (fun (a : ↥S) ha => (⟨a.1, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, a.2⟩⟩ : ↥(D.out i.1 ∩ S)))
    (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : ↥(D.out i.1 ∩ S) => p.1) h))
    (fun c _ => ⟨⟨c.1, (Finset.mem_inter.mp c.2).2⟩,
      Finset.mem_filter.mpr ⟨mem_univ _, (Finset.mem_inter.mp c.2).1⟩, Subtype.ext rfl⟩)
    (fun _ _ => rfl)

lemma gapSum_induced {D : OrientedDigraph V} (S : Finset V) (x : V → ℝ) (i : S) :
    ∑ k ∈ (D.induced S).gapSet i, x k.1 = ∑ u ∈ D.gapSet i.1 ∩ S, x u := by
  rw [← Finset.sum_coe_sort (D.gapSet i.1 ∩ S) x]
  refine Finset.sum_bij
    (fun (a : ↥S) ha => (⟨a.1, Finset.mem_inter.mpr ⟨mem_gapSet.mpr (induced_gap.mp (mem_gapSet.mp ha)), a.2⟩⟩ : ↥(D.gapSet i.1 ∩ S)))
    (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (congrArg (fun p : ↥(D.gapSet i.1 ∩ S) => p.1) h))
    (fun c _ => ⟨⟨c.1, (Finset.mem_inter.mp c.2).2⟩,
      mem_gapSet.mpr (induced_gap.mpr (mem_gapSet.mp (Finset.mem_inter.mp c.2).1)), Subtype.ext rfl⟩)
    (fun _ _ => rfl)

/-- Directed walk of length `k`. -/
inductive DirWalk (D : OrientedDigraph V) : ℕ → V → V → Prop
  | nil (u : V) : DirWalk D 0 u u
  | cons {k : ℕ} {u w v : V} : w ∈ D.out u → DirWalk D k w v → DirWalk D (k + 1) u v

/-- `q`-free digraph: no closed directed walk of length `1 ≤ k ≤ q`. -/
def OrientedDigraph.QFree (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ u, ¬ DirWalk D k u u

lemma QFree.induced {q : ℕ} {D : OrientedDigraph V} (hQF : D.QFree q) (S : Finset V) :
    (D.induced S).QFree q := by
  have hwalk : ∀ k (u v : S), DirWalk (D.induced S) k u v → DirWalk D k u.1 v.1 := by
    intro k u v hw; induction hw with
    | nil a => exact DirWalk.nil a.1
    | cons hs _ ih => exact DirWalk.cons (Finset.mem_filter.mp hs).2 ih
  exact fun k h1 h2 u hw => hQF k h1 h2 u.1 (hwalk k u u hw)

/-- Acyclic subset (DAG): admits a strict topological ordering `ord : V → ℕ`. -/
def IsDAGOn (D : OrientedDigraph V) (S : Finset V) : Prop :=
  ∃ ord : V → ℕ, ∀ u ∈ S, ∀ v ∈ S, v ∈ D.out u → ord u < ord v

lemma IsDAGOn.exists_sink {D : OrientedDigraph V} {S : Finset V}
    (hDAG : IsDAGOn D S) (hSne : S.Nonempty) : ∃ z ∈ S, D.out z ∩ S = ∅ := by
  obtain ⟨ord, hord⟩ := hDAG
  obtain ⟨z, hzS, hzmax⟩ := Finset.exists_max_image S ord hSne
  refine ⟨z, hzS, Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_⟩
  have h1 := hord z hzS w (Finset.mem_inter.mp hw).2 (Finset.mem_inter.mp hw).1
  have h2 := hzmax w (Finset.mem_inter.mp hw).2
  omega

lemma IsDAGOn.subset {D : OrientedDigraph V} {S T : Finset V}
    (hDAG : IsDAGOn D S) (hsub : T ⊆ S) : IsDAGOn D T :=
  let ⟨ord, hord⟩ := hDAG
  ⟨ord, fun u hu v hv => hord u (hsub hu) v (hsub hv)⟩

/-- Threshold functional `V_D(x; b) = ∑_i (max(0, b - q (Ax)_i))^2 + (q / (q - 2)) xᵀ F x`. -/
def outSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.out i, x j
def inSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.inn i, x j
def gapSum (D : OrientedDigraph V) (x : V → ℝ) (i : V) : ℝ := ∑ j ∈ D.gapSet i, x j
def gapQuad (D : OrientedDigraph V) (x : V → ℝ) : ℝ := ∑ i : V, x i * gapSum D x i

def thresholdV (q : ℕ) (D : OrientedDigraph V) (x : V → ℝ) (b : ℝ) : ℝ :=
  (∑ i : V, (max 0 (b - (q : ℝ) * outSum D x i)) ^ 2) +
  ((q : ℝ) / ((q : ℝ) - 2)) * gapQuad D x

/-- Digraph satisfies the all-weight threshold inequality at cutoff `q`. -/
def SatisfiesThreshold (q : ℕ) (D : OrientedDigraph V) : Prop :=
  ∀ (x : V → ℝ) (b : ℝ), (∀ i, 0 ≤ x i) → 0 ≤ b → b ^ 2 ≤ thresholdV q D x b

lemma sum_partition_vertex (D : OrientedDigraph V) (w : V → ℝ) (i : V) :
    ∑ j : V, w j = w i + outSum D w i + inSum D w i + gapSum D w i := by
  have hpt : ∀ j : V, w j =
      (if j = i then w j else 0) + (if j ∈ D.out i then w j else 0) +
      (if j ∈ D.inn i then w j else 0) + (if D.gap i j then w j else 0) := fun j => by
    by_cases hji : j = i
    · subst hji; simp [mem_inn, D.loopless j, OrientedDigraph.gap]
    · by_cases ho : j ∈ D.out i
      · have hi : j ∉ D.inn i := by rw [mem_inn]; exact D.oriented i j ho
        simp [hji, ho, hi, OrientedDigraph.gap]
      · by_cases hi : j ∈ D.inn i
        · simp [hji, ho, hi, mem_inn.mp hi, OrientedDigraph.gap]
        · have ho' : i ∉ D.out j := by rwa [mem_inn] at hi
          simp [hji, ho, hi, ho', Ne.symm hji, OrientedDigraph.gap]
  rw [Finset.sum_congr rfl fun j _ => hpt j]
  simp only [Finset.sum_add_distrib]
  have h0 : ∑ j : V, (if j = i then w j else 0) = w i := by simp
  have h1 : ∑ j : V, (if j ∈ D.out i then w j else 0) = outSum D w i := by
    unfold outSum; rw [← Finset.sum_filter]; congr 1; ext j; simp
  have h2 : ∑ j : V, (if j ∈ D.inn i then w j else 0) = inSum D w i := by
    unfold inSum; rw [← Finset.sum_filter]; congr 1; ext j; simp
  have h3 : ∑ j : V, (if D.gap i j then w j else 0) = gapSum D w i := by
    unfold gapSum OrientedDigraph.gapSet; rw [← Finset.sum_filter]
  rw [h0, h1, h2, h3]

lemma sum_p_inSum_eq_outSum (D : OrientedDigraph V) (x y : V → ℝ) :
    ∑ i : V, x i * outSum D y i = ∑ j : V, y j * inSum D x j := by
  unfold outSum inSum
  have h1 : ∀ i : V, x i * ∑ j ∈ D.out i, y j = ∑ j : V, if j ∈ D.out i then x i * y j else 0 := fun i => by
    rw [Finset.mul_sum, ← Finset.sum_filter]; congr 1; ext j; simp
  have h2 : ∀ j : V, y j * ∑ i ∈ D.inn j, x i = ∑ i : V, if j ∈ D.out i then x i * y j else 0 := fun j => by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hf : (Finset.univ.filter fun i => j ∈ D.out i) = D.inn j := by ext i; simp [mem_inn]
    rw [hf]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp_rw [h1, h2]; rw [Finset.sum_comm]

lemma gapQuad_eq_sq_sub (D : OrientedDigraph V) (x : V → ℝ) :
    gapQuad D x = (∑ i : V, x i) ^ 2 - (∑ i : V, (x i) ^ 2) - 2 * ∑ i : V, x i * outSum D x i := by
  have hpt : ∀ i : V, x i * gapSum D x i =
      x i * (∑ j : V, x j) - (x i) ^ 2 - x i * outSum D x i - x i * inSum D x i := fun i => by
    rw [sum_partition_vertex D x i]; ring
  unfold gapQuad
  rw [Finset.sum_congr rfl fun i _ => hpt i]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_p_inSum_eq_outSum D x x]
  ring

end Core

/-! ### 1. Weight Transfer Lemma (Turn 17 §1) -/

section WeightTransfer

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- **Turn 17 §1 Weight Transfer Lemma:**
Let `P_{v, w} = [f v = w]` have one unit entry per row fixing `emb : W → V` (`f (emb w) = w`).
If `A_B Pᵀ ≥ A_D[V(B), :]` (`v ∈ O_D(emb w) → f v ∈ O_B(w)`) and
`P F_B Pᵀ ≤ F_D` (`gap_B(f u, f v) → gap_D(u, v)`), then
`V_B(Pᵀ x; b) ≤ V_D(x; b)` for every `q ≥ 3, x ≥ 0, b ≥ 0`! -/
theorem weight_transfer {q : ℕ} (hq : 3 ≤ q)
    (D : OrientedDigraph V) (B : OrientedDigraph W)
    (f : V → W) (emb : W → V) (hfe : ∀ w, f (emb w) = w)
    (hA : ∀ w v, v ∈ D.out (emb w) → f v ∈ B.out w)
    (hF : ∀ u v, B.gap (f u) (f v) → D.gap u v)
    {x : V → ℝ} {b : ℝ} (hx_nn : ∀ v, 0 ≤ x v) :
    let y : W → ℝ := fun w => ∑ v ∈ Finset.univ.filter fun v => f v = w, x v
    thresholdV q B y b ≤ thresholdV q D x b := by
  intro y
  have hqh_nn : (0 : ℝ) ≤ (q : ℝ) / ((q : ℝ) - 2) := by
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    exact div_nonneg (by linarith) (by linarith)
  have hemb_inj : Function.Injective emb := fun w₁ w₂ heq => by
    have := congrArg f heq; rwa [hfe, hfe] at this
  have hsq_le : ∑ w : W, (max 0 (b - (q : ℝ) * outSum B y w)) ^ 2 ≤
      ∑ v : V, (max 0 (b - (q : ℝ) * outSum D x v)) ^ 2 := by
    have hpt : ∀ w : W, outSum D x (emb w) ≤ outSum B y w := fun w => by
      unfold outSum
      have hy_eq : ∑ w' ∈ B.out w, y w' =
          ∑ v ∈ Finset.univ.filter fun v => f v ∈ B.out w, x v := by
        dsimp only [y]
        have hdisj : (B.out w : Set W).PairwiseDisjoint (fun w' => Finset.univ.filter fun v => f v = w') := by
          intro w₁ _ w₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro v h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hbu : (B.out w).biUnion (fun w' => Finset.univ.filter fun v => f v = w') =
            Finset.univ.filter fun v => f v ∈ B.out w := by
          ext v; simp
        rw [← hbu, Finset.sum_biUnion hdisj]
      rw [hy_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (f := x)
        (fun v hv => Finset.mem_filter.mpr ⟨mem_univ v, hA w v hv⟩) fun _ _ _ => hx_nn _
    have hterm : ∀ w : W, (max 0 (b - (q : ℝ) * outSum B y w)) ^ 2 ≤
        (max 0 (b - (q : ℝ) * outSum D x (emb w))) ^ 2 := fun w =>
      pow_le_pow_left₀ (le_max_left _ _)
        (max_le_max_left 0 (by
          have := mul_le_mul_of_nonneg_left (hpt w) (Nat.cast_nonneg q)
          linarith only [this])) 2
    calc ∑ w : W, (max 0 (b - (q : ℝ) * outSum B y w)) ^ 2
        ≤ ∑ w : W, (max 0 (b - (q : ℝ) * outSum D x (emb w))) ^ 2 := Finset.sum_le_sum fun w _ => hterm w
      _ = ∑ v ∈ Finset.univ.image emb, (max 0 (b - (q : ℝ) * outSum D x v)) ^ 2 :=
          (Finset.sum_image (f := fun v => (max 0 (b - (q : ℝ) * outSum D x v)) ^ 2)
            fun _ _ _ _ h => hemb_inj h).symm
      _ ≤ ∑ v : V, (max 0 (b - (q : ℝ) * outSum D x v)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hgap_le : gapQuad B y ≤ gapQuad D x := by
    have hBy : gapQuad B y = ∑ u : V, ∑ v : V, if B.gap (f u) (f v) then x u * x v else 0 := by
      unfold gapQuad gapSum
      calc ∑ w₁ : W, y w₁ * ∑ w₂ ∈ B.gapSet w₁, y w₂
          = ∑ w₁ : W, ∑ w₂ : W, if B.gap w₁ w₂ then y w₁ * y w₂ else 0 :=
            Finset.sum_congr rfl fun w₁ _ => by
              rw [Finset.mul_sum, ← Finset.sum_filter]
              exact Finset.sum_congr (by ext a; simp [mem_gapSet]) fun _ _ => rfl
        _ = ∑ u : V, ∑ v : V, if B.gap (f u) (f v) then x u * x v else 0 := by
            have hy_prod : ∀ w₁ w₂ : W, (if B.gap w₁ w₂ then y w₁ * y w₂ else 0) =
                ∑ u : V, ∑ v : V, if f u = w₁ ∧ f v = w₂ ∧ B.gap (f u) (f v) then x u * x v else 0 := by
              intro w₁ w₂; by_cases hg : B.gap w₁ w₂
              · rw [ite_eq_left hg]; dsimp only [y]
                rw [Finset.sum_mul]
                have h1 : ∀ u ∈ Finset.univ.filter (fun u => f u = w₁),
                    x u * ∑ v ∈ Finset.univ.filter (fun v => f v = w₂), x v =
                    ∑ v : V, if f u = w₁ ∧ f v = w₂ ∧ B.gap (f u) (f v) then x u * x v else 0 := by
                  intro u hu; have hfu := (Finset.mem_filter.mp hu).2
                  rw [Finset.mul_sum, ← Finset.sum_filter]
                  refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfu]
                  exact ⟨fun hv => ⟨hv, by rw [hv]; exact hg⟩, fun ⟨hv, _⟩ => hv⟩
                rw [Finset.sum_congr rfl h1]
                refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hu => ?_
                have hne : f u ≠ w₁ := fun h => hu (Finset.mem_filter.mpr ⟨mem_univ u, h⟩)
                exact Finset.sum_eq_zero fun v _ => by simp [hne]
              · rw [ite_eq_right hg]; symm
                exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
                  rw [ite_eq_right]; rintro ⟨rfl, rfl, h⟩; exact hg h
            simp_rw [hy_prod]
            calc ∑ w₁ : W, ∑ w₂ : W, ∑ u : V, ∑ v : V,
                    (if f u = w₁ ∧ f v = w₂ ∧ B.gap (f u) (f v) then x u * x v else 0)
                = ∑ w₁ : W, ∑ u : V, ∑ w₂ : W, ∑ v : V,
                    (if f u = w₁ ∧ f v = w₂ ∧ B.gap (f u) (f v) then x u * x v else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : V, ∑ w₁ : W, ∑ v : V, ∑ w₂ : W,
                    (if f u = w₁ ∧ f v = w₂ ∧ B.gap (f u) (f v) then x u * x v else 0) := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : V, ∑ v : V, ∑ w₁ : W, ∑ w₂ : W,
                    (if f u = w₁ ∧ f v = w₂ ∧ B.gap (f u) (f v) then x u * x v else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ u : V, ∑ v : V, if B.gap (f u) (f v) then x u * x v else 0 :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                    by_cases hg : B.gap (f u) (f v)
                    · simp only [hg, and_true, ite_true]
                      have hpt : ∀ w₁ w₂ : W, (if f u = w₁ ∧ f v = w₂ then x u * x v else 0) =
                          if w₁ = f u then (if w₂ = f v then x u * x v else 0) else 0 := fun w₁ w₂ => by
                        by_cases h1 : w₁ = f u <;> by_cases h2 : w₂ = f v <;> simp [h1, h2, eq_comm]
                      simp_rw [hpt]; simp
                    · simp [hg]
    have hDx : gapQuad D x = ∑ u : V, ∑ v : V, if D.gap u v then x u * x v else 0 := by
      unfold gapQuad gapSum
      exact Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext a; simp [mem_gapSet]) fun _ _ => rfl
    rw [hBy, hDx]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hF u v h1) h2
    · exact mul_nonneg (hx_nn u) (hx_nn v)
    · exact le_rfl
  unfold thresholdV
  linarith only [hsq_le, mul_le_mul_of_nonneg_left hgap_le hqh_nn]

/-- **Corollary (Turn 17 §1):** if `D` has an arc `z → u` with `I_z ⊆ I_u` and `F_u ⊆ F_z`,
deleting `z` and transferring its mass to `u` never increases `V_D`. -/
theorem dominated_arc_transfer {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {z u : V} (hzu : u ∈ D.out z) (hI : D.inn z ⊆ D.inn u) (hFsub : D.gapSet u ⊆ D.gapSet z)
    {x : V → ℝ} {b : ℝ} (hx_nn : ∀ v, 0 ≤ x v) :
    let S : Finset V := Finset.univ.erase z
    let uS : S := ⟨u, Finset.mem_erase.mpr ⟨fun h => D.loopless z (h ▸ hzu), mem_univ u⟩⟩
    let f : V → S := fun v => if h : v = z then uS else ⟨v, Finset.mem_erase.mpr ⟨h, mem_univ v⟩⟩
    let y : S → ℝ := fun w => ∑ v ∈ Finset.univ.filter fun v => f v = w, x v
    thresholdV q (D.induced S) y b ≤ thresholdV q D x b := by
  intro S uS f y
  refine weight_transfer hq D (D.induced S) f Subtype.val ?_ ?_ ?_ hx_nn
  · intro w; dsimp only [f]; rw [dite_eq_right (Finset.ne_of_mem_erase w.2)]
  · intro w v hv
    refine Finset.mem_filter.mpr ⟨mem_univ (f v), ?_⟩
    dsimp only [f]; split_ifs with hvz
    · subst hvz
      -- `z ∈ O(w)` and `u ∈ O(z)` implies `u ∈ O(w)`? No, wait: `I_z ⊆ I_u` means `w ∈ I_z → w ∈ I_u`!
      exact mem_inn.mp (hI (mem_inn.mpr hv))
    · exact hv
  · intro a c hg
    rw [induced_gap] at hg
    dsimp only [f] at hg
    by_cases ha : a = z <;> by_cases hc : c = z
    · subst ha hc; simp [uS, OrientedDigraph.gap] at hg
    · subst ha; simp only [↓reduceDIte, hc, uS] at hg
      exact mem_gapSet.mp (hFsub (mem_gapSet.mpr hg))
    · subst hc; simp only [ha, ↓reduceDIte, uS] at hg
      exact OrientedDigraph.gap_symm (mem_gapSet.mp (hFsub (mem_gapSet.mpr (OrientedDigraph.gap_symm hg))))
    · simpa [ha, hc] using hg

end WeightTransfer

/-! ### 2. Turn 17 §3: Strong Local-Minima Functional & Theorem 1 (`q = 3`) -/

section StrongLocalMin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Local minimum `L_i = min_{k ∈ {i} ∪ O_i} (3 (A x)_k + y_k)`. -/
def localMinR (D : OrientedDigraph V) (x y : V → ℝ) (i : V) : ℝ :=
  Finset.inf' (insert i (D.out i)) (Finset.insert_nonempty _ _) fun k => 3 * outSum D x k + y k

/-- Stronger Turn 17 functional `(3)`:
`D(x, y) = 3 xᵀ F x + ‖y‖² - (xᵀ L)²`. -/
def strongD (D : OrientedDigraph V) (x y : V → ℝ) : ℝ :=
  3 * gapQuad D x + (∑ i : V, (y i) ^ 2) - (∑ i : V, x i * localMinR D x y i) ^ 2

/-- Universal assertion `(3)`: `D(x, y) ≥ 0` for all `x ≥ 0` of mass `1` and all `y ≥ 0`. -/
def SatisfiesStrongD (D : OrientedDigraph V) : Prop :=
  ∀ (x y : V → ℝ), (∀ i, 0 ≤ x i) → ∑ i : V, x i = 1 → (∀ i, 0 ≤ y i) → 0 ≤ strongD D x y

/-- Unnormalized form of `SatisfiesStrongD`: for any `x ≥ 0` and `y ≥ 0`,
`(xᵀ L)² ≤ (∑ x)² * (3 xᵀ F x + ‖y‖²)`. -/
lemma SatisfiesStrongD.unnorm {D : OrientedDigraph V} (hD : SatisfiesStrongD D)
    {x y : V → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    (∑ i : V, x i * localMinR D x y i) ^ 2 ≤
      (∑ i : V, x i) ^ 2 * (3 * gapQuad D x + ∑ i : V, (y i) ^ 2) := by
  set W := ∑ i : V, x i
  have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => hx i
  by_cases hW0 : W = 0
  · have hx0 : ∀ i, x i = 0 := fun i => by
      by_contra hne
      have := Finset.sum_pos' (fun j _ => hx j) ⟨i, mem_univ i, lt_of_le_of_ne (hx i) (Ne.symm hne)⟩
      linarith only [this, hW0]
    simp [hx0, hW0]
  have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
  let x' : V → ℝ := fun i => x i / W
  let y' : V → ℝ := fun i => y i / W
  have hx'_sum : ∑ i : V, x' i = 1 := by
    dsimp only [x']; rw [← Finset.sum_div]; exact div_self hW_pos.ne'
  have h0 := hD x' y' (fun i => div_nonneg (hx i) hW_pos.le) hx'_sum
    (fun i => div_nonneg (hy i) hW_pos.le)
  have hL_scale : ∀ i, localMinR D x' y' i = localMinR D x y i / W := fun i => by
    unfold localMinR
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty i (D.out i))
      (fun k => 3 * outSum D x k + y k)
    refine le_antisymm ?_ ?_
    · calc Finset.inf' (insert i (D.out i)) _ (fun k => 3 * outSum D x' k + y' k)
          ≤ 3 * outSum D x' k + y' k := Finset.inf'_le _ hk
        _ = (3 * outSum D x k + y k) / W := by unfold outSum; simp only [x', y', ← Finset.sum_div]; ring
        _ = _ := by rw [← hkeq]
    · refine Finset.le_inf' _ _ fun j hj => ?_
      have h1 : localMinR D x y i ≤ 3 * outSum D x j + y j := Finset.inf'_le _ hj
      have heq : 3 * outSum D x' j + y' j = (3 * outSum D x j + y j) / W := by
        unfold outSum; simp only [x', y', ← Finset.sum_div]; ring
      rw [heq]; exact div_le_div_of_nonneg_right h1 hW_pos.le
  have hG_scale : gapQuad D x' = gapQuad D x / W ^ 2 := by
    unfold gapQuad gapSum; simp only [x', ← Finset.sum_div]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hy_scale : ∑ i : V, (y' i) ^ 2 = (∑ i : V, (y i) ^ 2) / W ^ 2 := by
    simp only [y', div_pow, ← Finset.sum_div]
  have hb_scale : ∑ i : V, x' i * localMinR D x' y' i = (∑ i : V, x i * localMinR D x y i) / W ^ 2 := by
    simp_rw [hL_scale]; dsimp only [x']; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold strongD at h0
  rw [hG_scale, hy_scale, hb_scale] at h0
  have hmul := mul_le_mul_of_nonneg_right h0 (pow_nonneg hW_pos.le 4)
  have hWne : W ≠ 0 := hW_pos.ne'
  have hEq : (3 * (gapQuad D x / W ^ 2) + (∑ i : V, (y i) ^ 2) / W ^ 2 -
      ((∑ i : V, x i * localMinR D x y i) / W ^ 2) ^ 2) * W ^ 4 =
      W ^ 2 * (3 * gapQuad D x + ∑ i : V, (y i) ^ 2) - (∑ i : V, x i * localMinR D x y i) ^ 2 := by
    field_simp [hWne]
  linarith only [hmul, hEq]

/-- **Turn 17 §3:** `SatisfiesStrongD D` implies `SatisfiesThreshold 3 D`! -/
theorem strongD_nonneg_implies_threshold [Nonempty V] {D : OrientedDigraph V}
    (hD : SatisfiesStrongD D) : SatisfiesThreshold 3 D := by
  intro x b hx_nn hb_nn
  set W := ∑ i : V, x i
  by_cases hW0 : W = 0
  · have hx0 : ∀ i, x i = 0 := fun i => by
      by_contra hne
      have := Finset.sum_pos' (fun j _ => hx_nn j) ⟨i, mem_univ i, lt_of_le_of_ne (hx_nn i) (Ne.symm hne)⟩
      linarith only [this, hW0]
    unfold thresholdV
    have h0 : ∑ i : V, (max 0 (b - ((3 : ℕ) : ℝ) * outSum D x i)) ^ 2 = (Fintype.card V : ℝ) * b ^ 2 := by
      simp [outSum, hx0, max_eq_right hb_nn]
    have hg0 : gapQuad D x = 0 := by simp [gapQuad, hx0]
    rw [h0, hg0, mul_zero, add_zero]
    have : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    nlinarith [sq_nonneg b]
  have hW_pos : 0 < W := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx_nn i) (Ne.symm hW0)
  let y : V → ℝ := fun i => max 0 (b - 3 * outSum D x i)
  have hy_nn : ∀ i, 0 ≤ y i := fun _ => le_max_left _ _
  have hL_ge : ∀ i, b ≤ localMinR D x y i := fun i =>
    Finset.le_inf' _ _ fun k _ => by dsimp only [y]; linarith only [le_max_right 0 (b - 3 * outSum D x k)]
  have hb_le : W * b ≤ ∑ i : V, x i * localMinR D x y i := by
    calc W * b = ∑ i : V, x i * b := Finset.sum_mul _ _ _
      _ ≤ ∑ i : V, x i * localMinR D x y i := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hL_ge i) (hx_nn i)
  have hsq := pow_le_pow_left₀ (mul_nonneg hW_pos.le hb_nn) hb_le 2
  have hun := hD.unnorm hx_nn hy_nn
  have hdiv : b ^ 2 ≤ 3 * gapQuad D x + ∑ i : V, (y i) ^ 2 := by
    have : W ^ 2 * b ^ 2 ≤ W ^ 2 * (3 * gapQuad D x + ∑ i : V, (y i) ^ 2) := by
      linarith only [hsq, hun, show (W * b) ^ 2 = W ^ 2 * b ^ 2 by ring]
    exact le_of_mul_le_mul_left this (sq_pos_of_pos hW_pos)
  unfold thresholdV
  have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
  rw [h3]
  have hy_eq : ∑ i : V, (max 0 (b - ((3 : ℕ) : ℝ) * outSum D x i)) ^ 2 = ∑ i : V, (y i) ^ 2 := rfl
  rw [hy_eq]; linarith only [hdiv]

/-- Recursive local sink-selection hypothesis from Turn 17 Theorem 1. -/
inductive HasRecursiveSinks.{u} : ∀ {U : Type u} [Fintype U] [DecidableEq U], OrientedDigraph U → Prop
  | singleton {U : Type u} [Fintype U] [DecidableEq U] (D : OrientedDigraph U)
      (hcard : Fintype.card U ≤ 1) : HasRecursiveSinks D
  | step {U : Type u} [Fintype U] [DecidableEq U] (D : OrientedDigraph U)
      (σ : U → U)
      (hσ_mem : ∀ i, (D.out i).Nonempty → σ i ∈ D.out i)
      (hσ_sink : ∀ i, (D.out i).Nonempty → D.out (σ i) ∩ D.out i = ∅)
      (hσ_held : ∀ i, D.out i = ∅ → σ i = i)
      (hfib : ∀ j : U,
        let Sj := Finset.univ.filter fun i => σ i = j
        Sj.Nonempty → Sj ≠ Finset.univ → HasRecursiveSinks (D.induced Sj)) :
      HasRecursiveSinks D

/-- **Every `3`-free digraph whose outgoing neighborhoods all induce DAGs has recursive sinks!** -/
theorem hasRecursiveSinks_of_out_acyclic.{u} {U : Type u} [Fintype U] [DecidableEq U]
    (D : OrientedDigraph U) (hacyc : ∀ i, IsDAGOn D (D.out i)) : HasRecursiveSinks.{u} D := by
  have hmain : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] (G : OrientedDigraph W),
      Fintype.card W ≤ n → (∀ i, IsDAGOn G (G.out i)) → HasRecursiveSinks.{u} G := by
    intro n
    induction n with
    | zero => intro W _ _ G hc _; exact .singleton G (by omega)
    | succ n ih =>
      intro W _ _ G hc hacyc
      by_cases h1 : Fintype.card W ≤ 1
      · exact .singleton G h1
      have hex : ∀ i : W, (G.out i).Nonempty → ∃ z ∈ G.out i, G.out z ∩ G.out i = ∅ :=
        fun i hi => (hacyc i).exists_sink hi
      let σ : W → W := fun i => if h : (G.out i).Nonempty then (hex i h).choose else i
      refine .step G σ
        (fun i h => by dsimp only [σ]; rw [dite_eq_left h]; exact (hex i h).choose_spec.1)
        (fun i h => by dsimp only [σ]; rw [dite_eq_left h]; exact (hex i h).choose_spec.2)
        (fun i h => by
          have : ¬ (G.out i).Nonempty := by simp [h]
          dsimp only [σ]; rw [dite_eq_right this])
        (fun j _ hprop => ?_)
      set Sj := Finset.univ.filter fun i => σ i = j
      have hcard_lt : Fintype.card Sj < Fintype.card W := by
        rw [Fintype.card_coe]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hprop⟩)
      refine ih Sj (G.induced Sj) (by omega) fun i => ?_
      obtain ⟨ord, hord⟩ := hacyc i.1
      refine ⟨fun u => ord u.1, fun u hu v hv huv => ?_⟩
      exact hord u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2
        (Finset.mem_filter.mp huv).2
  exact hmain (Fintype.card U) U D le_rfl hacyc

/-- First-order optimality condition `(4)` at a negative minimizer of `strongD D x ·`:
there exists `π : V → ℝ` with `y = b * π`, `∑ π = 1`, `π ≥ 0`, and `π_j ≤ x_j + x(I_j)`. -/
private lemma strongD_minimizer_opt (D : OrientedDigraph V) {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i : V, x i = 1)
    (hneg : ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ strongD D x y < 0) :
    ∃ y : V → ℝ, (∀ i, 0 ≤ y i) ∧ strongD D x y < 0 ∧
      let b := ∑ i : V, x i * localMinR D x y i
      0 < b ∧ (∑ i : V, y i) = b ∧ (∑ i : V, (y i) ^ 2) < b ^ 2 ∧
      (∀ j, y j ≤ b * (x j + inSum D x j)) := by
  classical
  -- First, `x` cannot be supported on a single sink.
  have hnot_sink : ¬ ∃ j, D.out j = ∅ ∧ x j = 1 := by
    rintro ⟨j, hj_out, hxj⟩
    obtain ⟨y, hy_nn, hy_neg⟩ := hneg
    have hother : ∀ i, i ≠ j → x i = 0 := fun i hij => by
      have : ∑ k ∈ Finset.univ.erase j, x k = 0 := by
        linarith only [Finset.add_sum_erase Finset.univ x (mem_univ j), hx_sum, hxj]
      by_contra hne
      have := Finset.sum_pos' (fun k _ => hx_nn k)
        ⟨i, Finset.mem_erase.mpr ⟨hij, mem_univ i⟩, lt_of_le_of_ne (hx_nn i) (Ne.symm hne)⟩
      linarith only [this, ‹∑ k ∈ Finset.univ.erase j, x k = 0›]
    have hb_eq : ∑ i : V, x i * localMinR D x y i = y j := by
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ j)]
      have h0 : ∑ i ∈ Finset.univ.erase j, x i * localMinR D x y i = 0 :=
        Finset.sum_eq_zero fun i hi => by simp [hother i (Finset.ne_of_mem_erase hi)]
      rw [h0, add_zero, hxj, one_mul]
      simp [localMinR, hj_out, outSum]
    have hG_nn : 0 ≤ gapQuad D x := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
    have hysq : (y j) ^ 2 ≤ ∑ i : V, (y i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
    unfold strongD at hy_neg; rw [hb_eq] at hy_neg; linarith only [hy_neg, hG_nn, hysq]
  -- Construct a distribution `π0` with `‖π0‖₂ < 1` dominating `localMinR`!
  have hpi0 : ∃ π0 : V → ℝ, (∀ k, 0 ≤ π0 k) ∧ (∑ k : V, π0 k = 1) ∧
      (∑ k : V, (π0 k) ^ 2) < 1 ∧
      ∀ y : V → ℝ, ∑ i : V, x i * localMinR D x y i ≤ ∑ k : V, π0 k * (3 * outSum D x k + y k) := by
    -- Build `π0` directly handling BOTH `|supp x| = 1` (non-sink) and `|supp x| ≥ 2`!
    by_cases hcard1 : (Finset.univ.filter fun i => 0 < x i).card = 1
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
      have hxj : x j = 1 := by
        have : ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), x i = ∑ i : V, x i :=
          Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
            by_contra hne; exact hi (Finset.mem_filter.mpr ⟨mem_univ i, lt_of_le_of_ne (hx_nn i) (Ne.symm hne)⟩)
        rw [hj, Finset.sum_singleton] at this; linarith only [this, hx_sum]
      have hne_out : (D.out j).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        exact hnot_sink ⟨j, hemp, hxj⟩
      obtain ⟨w, hw⟩ := hne_out
      have hwj : w ≠ j := fun h => D.loopless j (h ▸ hw)
      let π0 : V → ℝ := fun k => if k = j then 1 / 2 else if k = w then 1 / 2 else 0
      refine ⟨π0, fun k => by dsimp only [π0]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hwj, mem_univ w⟩)]
        have h0 : ∑ k ∈ (Finset.univ.erase j).erase w, π0 k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp [π0, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
        rw [h0]; simp [π0, hwj]; norm_num
      · rw [← Finset.add_sum_erase Finset.univ _ (mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hwj, mem_univ w⟩)]
        have h0 : ∑ k ∈ (Finset.univ.erase j).erase w, (π0 k) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k hk => by
            simp [π0, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
        rw [h0]; simp [π0, hwj]; norm_num
      · intro y
        have hother : ∀ i, i ≠ j → x i = 0 := fun i hij => by
          by_contra hne
          have hp : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hne)
          have hmem : i ∈ Finset.univ.filter (fun i => 0 < x i) := Finset.mem_filter.mpr ⟨mem_univ i, hp⟩
          rw [hj, Finset.mem_singleton] at hmem; exact hij hmem
        have hlhs : ∑ i : V, x i * localMinR D x y i = localMinR D x y j := by
          rw [← Finset.add_sum_erase Finset.univ _ (mem_univ j),
              Finset.sum_eq_zero fun i hi => by simp [hother i (Finset.ne_of_mem_erase hi)],
              add_zero, hxj, one_mul]
        have hrhs : ∑ k : V, π0 k * (3 * outSum D x k + y k) =
            (3 * outSum D x j + y j + (3 * outSum D x w + y w)) / 2 := by
          rw [← Finset.add_sum_erase Finset.univ _ (mem_univ j),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hwj, mem_univ w⟩),
              Finset.sum_eq_zero fun k hk => by
                simp [π0, Finset.ne_of_mem_erase hk, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]]
          simp [π0, hwj]; ring
        rw [hlhs, hrhs]; unfold localMinR
        linarith only [
          Finset.inf'_le (s := insert j (D.out j)) (fun k => 3 * outSum D x k + y k) (Finset.mem_insert_self j (D.out j)),
          Finset.inf'_le (s := insert j (D.out j)) (fun k => 3 * outSum D x k + y k) (Finset.mem_insert_of_mem hw)]
    · have hsupp_ge2 : 2 ≤ (Finset.univ.filter fun i => 0 < x i).card := by
        have hpos : 0 < (Finset.univ.filter fun i => 0 < x i).card := by
          by_contra h0; have hcz : (Finset.univ.filter fun i => 0 < x i).card = 0 := by omega
          have hemp := Finset.card_eq_zero.mp hcz
          have : ∑ i : V, x i = 0 := Finset.sum_eq_zero fun i _ => by
            by_contra hne
            have hp : 0 < x i := lt_of_le_of_ne (hx_nn i) (Ne.symm hne)
            exact Finset.notMem_empty i (hemp ▸ Finset.mem_filter.mpr ⟨mem_univ i, hp⟩)
          linarith only [this, hx_sum]
        omega
      obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hsupp_ge2
      have h1_pos : 0 < x i₁ := (Finset.mem_filter.mp hi₁).2
      have h2_pos : 0 < x i₂ := (Finset.mem_filter.mp hi₂).2
      refine ⟨x, hx_nn, hx_sum, ?_, ?_⟩
      · have hle1 : ∀ k, x k ≤ 1 := fun k => by
          have := Finset.single_le_sum (f := x) (fun i _ => hx_nn i) (mem_univ k)
          linarith only [this, hx_sum]
        have hlt1 : x i₁ < 1 := by
          have hpair : x i₁ + x i₂ ≤ ∑ k : V, x k := by
            calc x i₁ + x i₂ = ∑ k ∈ ({i₁, i₂} : Finset V), x k := (Finset.sum_pair hne).symm
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx_nn _
          linarith only [hpair, hx_sum, h2_pos]
        have hsq_lt : (x i₁) ^ 2 < x i₁ := by nlinarith
        calc ∑ k : V, (x k) ^ 2
            < ∑ k : V, x k := Finset.sum_lt_sum (fun k _ => by nlinarith [hx_nn k, hle1 k]) ⟨i₁, mem_univ i₁, hsq_lt⟩
          _ = 1 := hx_sum
      · intro y; exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (Finset.inf'_le (fun k => 3 * outSum D x k + y k) (Finset.mem_insert_self i (D.out i)))
            (hx_nn i)
  -- Coercivity: `strongD D x y ≥ 0` outside a closed ball `‖y‖₂ ≤ R`!
  obtain ⟨π0, hπ0_nn, hπ0_sum, hπ0_sq, hπ0_le⟩ := hpi0
  set α0 := Real.sqrt (∑ k : V, (π0 k) ^ 2)
  have hα0_nn : 0 ≤ α0 := Real.sqrt_nonneg _
  have hα0_lt1 : α0 < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hπ0_sq
  have hG_nn : 0 ≤ gapQuad D x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
  let R : ℝ := (6 + 9 / (1 - α0)) / (1 - α0)
  have hR_pos : 0 < R := div_pos (by linarith [div_pos (by norm_num : (0 : ℝ) < 9) (by linarith : 0 < 1 - α0)])
    (by linarith)
  have hcoerc : ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → R < Real.sqrt (∑ i : V, (y i) ^ 2) → 0 ≤ strongD D x y := by
    intro y hy_nn hnorm
    set ny := Real.sqrt (∑ i : V, (y i) ^ 2)
    have hny_pos : 0 < ny := lt_trans hR_pos hnorm
    have hb_nn : 0 ≤ ∑ i : V, x i * localMinR D x y i := Finset.sum_nonneg fun i _ =>
      mul_nonneg (hx_nn i) (Finset.le_inf' _ _ fun k _ => by
        unfold outSum; linarith only [hy_nn k, mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Finset.sum_nonneg fun j (_ : j ∈ D.out k) => hx_nn j)])
    have hcs : ∑ k : V, π0 k * y k ≤ α0 * ny := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ π0 y
      have hny2 : ny ^ 2 = ∑ i : V, (y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hα2 : α0 ^ 2 = ∑ k : V, (π0 k) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hnn : 0 ≤ ∑ k : V, π0 k * y k := Finset.sum_nonneg fun k _ => mul_nonneg (hπ0_nn k) (hy_nn k)
      nlinarith [mul_nonneg hα0_nn hny_pos.le]
    have ho_le : ∀ k, outSum D x k ≤ 1 := fun k => by
      calc outSum D x k ≤ ∑ i : V, x i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx_nn _
        _ = 1 := hx_sum
    have hb_ub : ∑ i : V, x i * localMinR D x y i ≤ 3 + α0 * ny := by
      have h1 := hπ0_le y
      have h2 : ∑ k : V, π0 k * (3 * outSum D x k + y k) ≤ 3 + ∑ k : V, π0 k * y k := by
        have h3 : ∑ k : V, π0 k * (3 * outSum D x k) ≤ ∑ k : V, π0 k * 3 :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by linarith only [ho_le k]) (hπ0_nn k)
        have h4 : ∑ k : V, π0 k * 3 = 3 := by rw [← Finset.sum_mul, hπ0_sum, one_mul]
        simp_rw [mul_add, Finset.sum_add_distrib]; linarith only [h3, h4]
      linarith only [h1, h2, hcs]
    have hsq : (∑ i : V, x i * localMinR D x y i) ^ 2 ≤ (3 + α0 * ny) ^ 2 :=
      pow_le_pow_left₀ hb_nn hb_ub 2
    have hny2 : ny ^ 2 = ∑ i : V, (y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    unfold strongD
    have h1m : 0 < 1 - α0 := by linarith
    have hR1 : (1 - α0) * ny > 6 + 9 / (1 - α0) := by
      have h1 := mul_lt_mul_of_pos_left hnorm h1m
      have h2 : (1 - α0) * R = 6 + 9 / (1 - α0) := by dsimp only [R]; field_simp [h1m.ne']
      linarith only [h1, h2]
    have hquad : 0 ≤ (1 - α0 ^ 2) * ny ^ 2 - 6 * α0 * ny - 9 := by
      have h1p : 1 - α0 ≤ 1 - α0 ^ 2 := by nlinarith
      have hny_ge1 : 1 ≤ ny := by
        have : 6 ≤ (1 - α0) * ny := by linarith [div_pos (by norm_num : (0 : ℝ) < 9) h1m]
        nlinarith
      have h1 : (1 - α0) * ny ^ 2 ≤ (1 - α0 ^ 2) * ny ^ 2 := by nlinarith [sq_nonneg ny]
      have h2 : 6 * ny + 9 * ny / (1 - α0) ≤ (1 - α0) * ny ^ 2 := by
        have hmul : 6 * ny + 9 * ny / (1 - α0) = ny * (6 + 9 / (1 - α0)) := by ring
        rw [hmul]; nlinarith only [hR1, hny_ge1]
      have h3 : 9 ≤ 9 * ny / (1 - α0) := by
        rw [le_div_iff₀ h1m]; nlinarith
      nlinarith
    linarith only [hG_nn, hsq, hny2, hquad, show (3 + α0 * ny) ^ 2 = 9 + 6 * α0 * ny + α0 ^ 2 * ny ^ 2 by ring]
  -- Minimize `strongD D x ·` over the compact set `K_box = {y | (∀ i, 0 ≤ y i) ∧ ∀ i, y i ≤ R}`.
  let K_box : Set (V → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∀ i, y i ≤ R}
  have hK_comp : IsCompact K_box := by
    have : K_box = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) R) := by
      ext y; exact ⟨fun ⟨h1, h2⟩ i _ => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i (Set.mem_univ i)).1, fun i => (h i (Set.mem_univ i)).2⟩⟩
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hK_ne : K_box.Nonempty := ⟨0, fun _ => le_rfl, fun _ => hR_pos.le⟩
  have hcont : Continuous (strongD D x) := by
    unfold strongD
    have hcont_inf : ∀ (s : Finset V) (hs : s.Nonempty),
        Continuous (fun y : V → ℝ => s.inf' hs fun k => 3 * outSum D x k + y k) := fun s hs => by
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simp only [Finset.inf'_singleton]; fun_prop
      | cons a t ha ht ih =>
        have heq : (fun y : V → ℝ => (Finset.cons a t ha).inf' (Finset.cons_nonempty ha) fun k => 3 * outSum D x k + y k) =
            fun y => min (3 * outSum D x a + y a) (t.inf' ht fun k => 3 * outSum D x k + y k) := by
          ext y; exact Finset.inf'_cons ht _
        rw [heq]; exact Continuous.min (by fun_prop) ih
    have hcont_L : ∀ i : V, Continuous (fun y : V → ℝ => localMinR D x y i) := fun i =>
      hcont_inf (insert i (D.out i)) (Finset.insert_nonempty _ _)
    exact ((continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).sub
      ((continuous_finsetSum _ fun i _ => continuous_const.mul (hcont_L i)).pow 2))
  obtain ⟨y, hyK, hy_min⟩ := hK_comp.exists_isMinOn hK_ne hcont.continuousOn
  have hy_nn : ∀ i, 0 ≤ y i := hyK.1
  have hy_glob : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → strongD D x y ≤ strongD D x z := fun z hz => by
    by_cases hball : Real.sqrt (∑ i : V, (z i) ^ 2) ≤ R
    · apply hy_min; refine ⟨hz, fun i => ?_⟩
      have h1 : (z i) ^ 2 ≤ ∑ j : V, (z j) ^ 2 :=
        Finset.single_le_sum (f := fun j => (z j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      calc z i = Real.sqrt ((z i) ^ 2) := (Real.sqrt_sq (hz i)).symm
        _ ≤ Real.sqrt (∑ j : V, (z j) ^ 2) := Real.sqrt_le_sqrt h1
        _ ≤ R := hball
    · obtain ⟨y0, hy0_nn, hy0_neg⟩ := hneg
      have hy0_le : Real.sqrt (∑ i : V, (y0 i) ^ 2) ≤ R := by
        by_contra hgt; push Not at hgt
        linarith only [hcoerc y0 hy0_nn hgt, hy0_neg]
      have hy0_mem : y0 ∈ K_box := ⟨hy0_nn, fun i => by
        have h1 : (y0 i) ^ 2 ≤ ∑ j : V, (y0 j) ^ 2 :=
          Finset.single_le_sum (f := fun j => (y0 j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
        calc y0 i = Real.sqrt ((y0 i) ^ 2) := (Real.sqrt_sq (hy0_nn i)).symm
          _ ≤ Real.sqrt (∑ j : V, (y0 j) ^ 2) := Real.sqrt_le_sqrt h1
          _ ≤ R := hy0_le⟩
      exact le_trans (hy_min hy0_mem) (le_trans hy0_neg.le (hcoerc z hz (not_le.mp hball)))
  have hy_neg : strongD D x y < 0 := by
    obtain ⟨y0, hy0_nn, hy0_neg⟩ := hneg
    exact lt_of_le_of_lt (hy_glob y0 hy0_nn) hy0_neg
  set b := ∑ i : V, x i * localMinR D x y i
  have hb_nn : 0 ≤ b := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx_nn i) (Finset.le_inf' _ _ fun k _ => by
      unfold outSum; linarith only [hy_nn k, mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Finset.sum_nonneg fun j (_ : j ∈ D.out k) => hx_nn j)])
  have hy_lt_b2 : ∑ i : V, (y i) ^ 2 < b ^ 2 := by
    unfold strongD at hy_neg; linarith only [hy_neg, hG_nn]
  have hb_pos : 0 < b := by
    have : 0 ≤ ∑ i : V, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  -- First-order condition via `geometric_hahn_banach_compact_closed`:
  -- there exists a mixture `π` supported on `Active_i` with `b * π ≤ y` and equality where `y > 0`!
  let Active : V → Finset V := fun i =>
    (insert i (D.out i)).filter fun k => 3 * outSum D x k + y k = localMinR D x y i
  have hAct_ne : ∀ i : V, (Active i).Nonempty := fun i => by
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (Finset.insert_nonempty i (D.out i))
      (fun k => 3 * outSum D x k + y k)
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hkeq.symm⟩⟩
  -- First-order condition: for any feasible direction `h` (`h_k ≥ 0` when `y_k = 0`),
  -- `∑_k y_k * h_k ≥ b * ∑_i x_i * min_{k ∈ Active_i} h_k`.
  have hfoc : ∀ h : V → ℝ, (∀ k, y k = 0 → 0 ≤ h k) →
      b * (∑ i : V, x i * Finset.inf' (Active i) (hAct_ne i) h) ≤ ∑ k : V, y k * h k := by
    intro h hh_nn
    set m : V → ℝ := fun i => Finset.inf' (Active i) (hAct_ne i) h
    have hε_y : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ k, 0 ≤ y k + ε₁ * h k := by
      let bad := Finset.univ.filter fun k => 0 < y k ∧ h k < 0
      by_cases hne : bad.Nonempty
      · let ε₁ := bad.inf' hne fun k => y k / (-h k)
        have hε₁_pos : 0 < ε₁ := by
          obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' hne (fun k => y k / (-h k))
          have hcond := (Finset.mem_filter.mp hk).2
          rw [show ε₁ = y k / (-h k) from hkeq]
          exact div_pos hcond.1 (by linarith only [hcond.2])
        refine ⟨ε₁, hε₁_pos, fun k => ?_⟩
        by_cases hy0 : y k = 0
        · rw [hy0, zero_add]; exact mul_nonneg hε₁_pos.le (hh_nn k hy0)
        · have hyk_pos : 0 < y k := lt_of_le_of_ne (hy_nn k) (Ne.symm hy0)
          by_cases hhk : h k < 0
          · have hk_in : k ∈ bad := Finset.mem_filter.mpr ⟨mem_univ k, hyk_pos, hhk⟩
            have hle : ε₁ ≤ y k / (-h k) := Finset.inf'_le _ hk_in
            have hmul := mul_le_mul_of_nonneg_right hle (by linarith only [hhk] : 0 ≤ -h k)
            rw [div_mul_cancel₀ _ (by linarith only [hhk] : -h k ≠ 0)] at hmul
            linarith only [hmul]
          · linarith only [hyk_pos, mul_nonneg hε₁_pos.le (not_lt.mp hhk)]
      · refine ⟨1, one_pos, fun k => ?_⟩
        by_cases hy0 : y k = 0
        · rw [hy0, zero_add, one_mul]; exact hh_nn k hy0
        · have hyk_pos : 0 < y k := lt_of_le_of_ne (hy_nn k) (Ne.symm hy0)
          have hhk : 0 ≤ h k := by
            by_contra hlt; push Not at hlt
            exact hne ⟨k, Finset.mem_filter.mpr ⟨mem_univ k, hyk_pos, hlt⟩⟩
          linarith only [hyk_pos, hhk]
    obtain ⟨ε₁, hε₁_pos, hyε₁_nn⟩ := hε_y
    have hε_inact : ∃ ε₂ : ℝ, 0 < ε₂ ∧ ∀ i, ∀ k ∈ insert i (D.out i), k ∉ Active i →
        localMinR D x y i + ε₂ * m i ≤ (3 * outSum D x k + y k) + ε₂ * h k := by
      let pairs : Finset (V × V) := Finset.univ.filter fun p =>
        p.2 ∈ insert p.1 (D.out p.1) ∧ p.2 ∉ Active p.1 ∧ h p.2 < m p.1
      by_cases hne : pairs.Nonempty
      · let gap : V × V → ℝ := fun p =>
          ((3 * outSum D x p.2 + y p.2) - localMinR D x y p.1) / (m p.1 - h p.2)
        let ε₂ := pairs.inf' hne gap
        have hε₂_pos : 0 < ε₂ := by
          obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hne gap
          have ⟨hp_in, hp_nact, hp_lt⟩ := (Finset.mem_filter.mp hp).2
          have hle_L : localMinR D x y p.1 ≤ 3 * outSum D x p.2 + y p.2 := Finset.inf'_le _ hp_in
          have hne_L : 3 * outSum D x p.2 + y p.2 ≠ localMinR D x y p.1 := fun heq =>
            hp_nact (Finset.mem_filter.mpr ⟨hp_in, heq⟩)
          have hnum : 0 < (3 * outSum D x p.2 + y p.2) - localMinR D x y p.1 :=
            sub_pos.mpr (lt_of_le_of_ne hle_L (Ne.symm hne_L))
          rw [show ε₂ = gap p from hpeq]
          exact div_pos hnum (sub_pos.mpr hp_lt)
        refine ⟨ε₂, hε₂_pos, fun i k hk hkn => ?_⟩
        have hle_L : localMinR D x y i ≤ 3 * outSum D x k + y k := Finset.inf'_le _ hk
        by_cases hlt : h k < m i
        · have hp_in : (i, k) ∈ pairs := Finset.mem_filter.mpr ⟨mem_univ _, hk, hkn, hlt⟩
          have hle : ε₂ ≤ gap (i, k) := Finset.inf'_le _ hp_in
          have hden : 0 < m i - h k := sub_pos.mpr hlt
          have hmul := mul_le_mul_of_nonneg_right hle hden.le
          dsimp only [gap] at hmul; rw [div_mul_cancel₀ _ hden.ne'] at hmul
          linarith only [hmul]
        · linarith only [hle_L, mul_le_mul_of_nonneg_left (not_lt.mp hlt) hε₂_pos.le]
      · refine ⟨1, one_pos, fun i k hk hkn => ?_⟩
        have hle_L : localMinR D x y i ≤ 3 * outSum D x k + y k := Finset.inf'_le _ hk
        have hge : m i ≤ h k := by
          by_contra hlt; push Not at hlt
          exact hne ⟨(i, k), Finset.mem_filter.mpr ⟨mem_univ _, hk, hkn, hlt⟩⟩
        linarith only [hle_L, hge]
    obtain ⟨ε₂, hε₂_pos, hε₂_le⟩ := hε_inact
    let ε₀ : ℝ := min ε₁ ε₂
    have hε₀_pos : 0 < ε₀ := lt_min hε₁_pos hε₂_pos
    have hderiv : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        0 ≤ 2 * (∑ k : V, y k * h k) - 2 * b * (∑ i : V, x i * m i) +
            ε * ((∑ k : V, (h k) ^ 2) - (∑ i : V, x i * m i) ^ 2) := by
      intro ε hε_pos hε_le
      have hyε_nn : ∀ k, 0 ≤ y k + ε * h k := fun k => by
        have h1 : ε ≤ ε₁ := le_trans hε_le (min_le_left _ _)
        by_cases hhk : 0 ≤ h k
        · linarith only [hy_nn k, mul_nonneg hε_pos.le hhk]
        · have := mul_le_mul_of_nonpos_right h1 (not_le.mp hhk).le
          linarith only [hyε₁_nn k, this]
      have hLε : ∀ i, localMinR D x (fun k => y k + ε * h k) i = localMinR D x y i + ε * m i := fun i => by
        unfold localMinR
        refine le_antisymm ?_ ?_
        · obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_inf' (hAct_ne i) h
          have hk_in : k ∈ insert i (D.out i) := (Finset.mem_filter.mp hk).1
          have hk_val : 3 * outSum D x k + y k = localMinR D x y i := (Finset.mem_filter.mp hk).2
          calc Finset.inf' (insert i (D.out i)) _ (fun j => 3 * outSum D x j + (y j + ε * h j))
              ≤ 3 * outSum D x k + (y k + ε * h k) := Finset.inf'_le _ hk_in
            _ = localMinR D x y i + ε * m i := by
                have hmeq : m i = h k := hkeq
                rw [hmeq]; linarith only [hk_val]
        · refine Finset.le_inf' _ _ fun k hk => ?_
          by_cases hact : k ∈ Active i
          · have hk_val : 3 * outSum D x k + y k = localMinR D x y i := (Finset.mem_filter.mp hact).2
            have hm_le : m i ≤ h k := Finset.inf'_le _ hact
            dsimp only [localMinR] at hk_val
            linarith only [hk_val, mul_le_mul_of_nonneg_left hm_le hε_pos.le]
          · have h1 : ε ≤ ε₂ := le_trans hε_le (min_le_right _ _)
            have h2 := hε₂_le i k hk hact
            have hle_L : localMinR D x y i ≤ 3 * outSum D x k + y k := Finset.inf'_le _ hk
            have hcomb := add_le_add
              (mul_le_mul_of_nonneg_left hle_L (sub_nonneg.mpr ((div_le_one hε₂_pos).mpr h1)))
              (mul_le_mul_of_nonneg_left h2 (div_nonneg hε_pos.le hε₂_pos.le))
            have hl : (1 - ε / ε₂) * localMinR D x y i + (ε / ε₂) * (localMinR D x y i + ε₂ * m i) =
                localMinR D x y i + ε * m i := by field_simp [hε₂_pos.ne']; ring
            have hr : (1 - ε / ε₂) * (3 * outSum D x k + y k) +
                (ε / ε₂) * ((3 * outSum D x k + y k) + ε₂ * h k) =
                3 * outSum D x k + (y k + ε * h k) := by field_simp [hε₂_pos.ne']; ring
            change localMinR D x y i + ε * m i ≤ 3 * outSum D x k + (y k + ε * h k)
            linarith only [hcomb, hl, hr]
      have hge := hy_glob (fun k => y k + ε * h k) hyε_nn
      unfold strongD at hge
      have hbε : ∑ i : V, x i * localMinR D x (fun k => y k + ε * h k) i =
          b + ε * ∑ i : V, x i * m i := by
        calc ∑ i : V, x i * localMinR D x (fun k => y k + ε * h k) i
            = ∑ i : V, (x i * localMinR D x y i + ε * (x i * m i)) :=
              Finset.sum_congr rfl fun i _ => by rw [hLε i]; ring
          _ = b + ε * ∑ i : V, x i * m i := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hysq : ∑ k : V, (y k + ε * h k) ^ 2 =
          (∑ k : V, (y k) ^ 2) + 2 * ε * (∑ k : V, y k * h k) + ε ^ 2 * (∑ k : V, (h k) ^ 2) := by
        calc ∑ k : V, (y k + ε * h k) ^ 2
            = ∑ k : V, ((y k) ^ 2 + 2 * ε * (y k * h k) + ε ^ 2 * (h k) ^ 2) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hbε, hysq] at hge
      have hcancel : 0 ≤ ε * (2 * (∑ k : V, y k * h k) - 2 * b * (∑ i : V, x i * m i) +
          ε * ((∑ k : V, (h k) ^ 2) - (∑ i : V, x i * m i) ^ 2)) := by
        linarith only [hge, show (b + ε * ∑ i : V, x i * m i) ^ 2 =
          b ^ 2 + 2 * ε * b * (∑ i : V, x i * m i) + ε ^ 2 * (∑ i : V, x i * m i) ^ 2 by ring]
      exact nonneg_of_mul_nonneg_right hcancel hε_pos
    by_contra hlt; push Not at hlt
    set A := 2 * b * (∑ i : V, x i * m i) - 2 * (∑ k : V, y k * h k)
    set B := (∑ k : V, (h k) ^ 2) - (∑ i : V, x i * m i) ^ 2
    have hA_pos : 0 < A := by linarith only [hlt]
    by_cases hB : B ≤ 0
    · have := hderiv ε₀ hε₀_pos le_rfl
      nlinarith only [this, hA_pos, hε₀_pos, hB]
    · have hB_pos : 0 < B := not_le.mp hB
      let ε := min ε₀ (A / (2 * B))
      have hε_pos : 0 < ε := lt_min hε₀_pos (div_pos hA_pos (by linarith only [hB_pos]))
      have h1 := hderiv ε hε_pos (min_le_left _ _)
      have h2 : ε * B ≤ A / 2 := by
        have := mul_le_mul_of_nonneg_right (min_le_right ε₀ (A / (2 * B))) hB_pos.le
        field_simp [hB_pos.ne'] at this; linarith only [this]
      linarith only [h1, h2, hA_pos]
  let K_act : Set (V → ℝ) := {z | ∃ P : V → V → ℝ,
    (∀ i k, 0 ≤ P i k) ∧ (∀ i, ∑ k : V, P i k = 1) ∧
    (∀ i k, k ∉ Active i → P i k = 0) ∧
    ∀ k, z k = b * ∑ i : V, x i * P i k}
  let C_cone : Set (V → ℝ) := {z | (∀ k, z k ≤ y k) ∧ ∀ k, 0 < y k → z k = y k}
  have hK_ne : K_act.Nonempty := by
    let P : V → V → ℝ := fun i k => if k = (hAct_ne i).choose then 1 else 0
    refine ⟨fun k => b * ∑ i : V, x i * P i k, P,
      fun i k => by dsimp only [P]; split_ifs <;> norm_num,
      fun i => by simp [P],
      fun i k hk => by
        dsimp only [P]; rw [ite_eq_right]; rintro rfl; exact hk (hAct_ne i).choose_spec,
      fun _ => rfl⟩
  have hK_conv : Convex ℝ K_act := by
    rintro z₁ ⟨P₁, h1n, h1s, h1z, h1e⟩ z₂ ⟨P₂, h2n, h2s, h2z, h2e⟩ a c ha hc hac
    refine ⟨fun i k => a * P₁ i k + c * P₂ i k,
      fun i k => add_nonneg (mul_nonneg ha (h1n i k)) (mul_nonneg hc (h2n i k)),
      fun i => by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1s i, h2s i, mul_one]; exact hac,
      fun i k hk => by simp [h1z i k hk, h2z i k hk],
      fun k => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1e k, h2e k]
    calc a * (b * ∑ i : V, x i * P₁ i k) + c * (b * ∑ i : V, x i * P₂ i k)
        = b * ∑ i : V, (a * (x i * P₁ i k) + c * (x i * P₂ i k)) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = b * ∑ i : V, x i * (a * P₁ i k + c * P₂ i k) := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  have hK_comp : IsCompact K_act := by
    let P_set : Set (V → V → ℝ) := {P | (∀ i k, 0 ≤ P i k) ∧ (∀ i, ∑ k : V, P i k = 1) ∧
      ∀ i k, k ∉ Active i → P i k = 0}
    have hP_comp : IsCompact P_set := by
      have hsub : P_set ⊆ Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1 := by
        rintro P ⟨hn, hs, _⟩ i _ k _
        exact ⟨hn i k, by
          have := Finset.single_le_sum (f := P i) (fun j _ => hn i j) (mem_univ k)
          linarith only [this, hs i]⟩
      have hbox : IsCompact (Set.pi Set.univ fun _ : V => Set.pi Set.univ fun _ : V => Set.Icc (0 : ℝ) 1) :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
      have hcl : IsClosed P_set := by
        have h1 : IsClosed {P : V → V → ℝ | ∀ i k, 0 ≤ P i k} := by
          rw [show {P : V → V → ℝ | ∀ i k, 0 ≤ P i k} = ⋂ i, ⋂ k, {P | 0 ≤ P i k} by ext; simp]
          exact isClosed_iInter fun i => isClosed_iInter fun k =>
            isClosed_le continuous_const ((continuous_apply k).comp (continuous_apply i))
        have h2 : IsClosed {P : V → V → ℝ | ∀ i, ∑ k : V, P i k = 1} := by
          rw [show {P : V → V → ℝ | ∀ i, ∑ k : V, P i k = 1} = ⋂ i, {P | ∑ k : V, P i k = 1} by ext; simp]
          exact isClosed_iInter fun i =>
            isClosed_eq (continuous_finsetSum _ fun k _ => (continuous_apply k).comp (continuous_apply i)) continuous_const
        have h3 : IsClosed {P : V → V → ℝ | ∀ i k, k ∉ Active i → P i k = 0} := by
          rw [show {P : V → V → ℝ | ∀ i k, k ∉ Active i → P i k = 0} =
            ⋂ i, ⋂ k, ⋂ (_ : k ∉ Active i), {P | P i k = 0} by ext; simp]
          exact isClosed_iInter fun i => isClosed_iInter fun k => isClosed_iInter fun _ =>
            isClosed_eq ((continuous_apply k).comp (continuous_apply i)) continuous_const
        exact h1.inter (h2.inter h3)
      exact hbox.of_isClosed_subset hcl hsub
    let Φ : (V → V → ℝ) → (V → ℝ) := fun P k => b * ∑ i : V, x i * P i k
    have hΦ_cont : Continuous Φ := continuous_pi fun k =>
      continuous_const.mul (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_apply k).comp (continuous_apply i)))
    have hEq : K_act = Φ '' P_set := by
      ext z; constructor
      · rintro ⟨P, h1, h2, h3, h4⟩; exact ⟨P, ⟨h1, h2, h3⟩, (funext h4).symm⟩
      · rintro ⟨P, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨P, h1, h2, h3, fun _ => rfl⟩
    rw [hEq]; exact hP_comp.image hΦ_cont
  have hC_conv : Convex ℝ C_cone := by
    rintro z₁ ⟨h1l, h1e⟩ z₂ ⟨h2l, h2e⟩ a c ha hc hac
    refine ⟨fun k => ?_, fun k hk => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * z₁ k + c * z₂ k ≤ a * y k + c * y k :=
            add_le_add (mul_le_mul_of_nonneg_left (h1l k) ha) (mul_le_mul_of_nonneg_left (h2l k) hc)
        _ = y k := by rw [← add_mul, hac, one_mul]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1e k hk, h2e k hk]
      rw [← add_mul, hac, one_mul]
  have hC_cl : IsClosed C_cone := by
    have h1 : IsClosed {z : V → ℝ | ∀ k, z k ≤ y k} := by
      rw [show {z : V → ℝ | ∀ k, z k ≤ y k} = ⋂ k, {z | z k ≤ y k} by ext; simp]
      exact isClosed_iInter fun k => isClosed_le (continuous_apply k) continuous_const
    have h2 : IsClosed {z : V → ℝ | ∀ k, 0 < y k → z k = y k} := by
      rw [show {z : V → ℝ | ∀ k, 0 < y k → z k = y k} = ⋂ k, ⋂ (_ : 0 < y k), {z | z k = y k} by ext; simp]
      exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq (continuous_apply k) continuous_const
    exact h1.inter h2
  have hmeet : (K_act ∩ C_cone).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint K_act C_cone := Set.disjoint_iff_inter_eq_empty.mpr hemp
    obtain ⟨f, u, v, hfu, huv, hvf⟩ :=
      geometric_hahn_banach_compact_closed hK_conv hK_comp hC_conv hC_cl hdisj
    let h : V → ℝ := fun k => -f (Pi.single k 1)
    have hf_eq : ∀ z : V → ℝ, f z = -∑ k : V, h k * z k := fun z => by
      have hz : z = ∑ k : V, z k • Pi.single k (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]; simp only [map_smul, smul_eq_mul, h]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hh_nn : ∀ k, y k = 0 → 0 ≤ h k := fun k hy0 => by
      by_contra hlt; push Not at hlt
      have ht_mem : ∀ t : ℝ, 0 ≤ t → (fun j => y j - t * (if j = k then 1 else 0)) ∈ C_cone := fun t ht => by
        refine ⟨fun j => by by_cases hjk : j = k <;> simp [hjk, ht], fun j hj => ?_⟩
        have hjk : j ≠ k := fun heq => by subst heq; linarith only [hj, hy0]
        simp [hjk]
      have hbd : ∀ t : ℝ, 0 ≤ t → v < f (fun j => y j - t * (if j = k then 1 else 0)) := fun t ht =>
        hvf _ (ht_mem t ht)
      have heval : ∀ t : ℝ, f (fun j => y j - t * (if j = k then 1 else 0)) =
          f y + t * h k := fun t => by
        rw [hf_eq, hf_eq]
        have : ∑ j : V, h j * (y j - t * if j = k then 1 else 0) =
            (∑ j : V, h j * y j) - t * h k := by
          have hpt : ∀ j : V, h j * (y j - t * if j = k then 1 else 0) =
              h j * y j - if j = k then t * h j else 0 := fun j => by
            split_ifs <;> ring
          simp_rw [hpt, Finset.sum_sub_distrib]; simp
        rw [this]; ring
      let t : ℝ := max 0 ((f y - v + 1) / (-h k))
      have h1 := hbd t (le_max_left _ _)
      rw [heval t] at h1
      have h2 : (f y - v + 1) / (-h k) ≤ t := le_max_right _ _
      have h3 := mul_le_mul_of_nonneg_right h2 (by linarith only [hlt] : 0 ≤ -h k)
      rw [div_mul_cancel₀ _ (by linarith only [hlt] : -h k ≠ 0)] at h3
      linarith only [h1, h3]
    let P_min : V → V → ℝ := fun i k =>
      if k = (Finset.exists_mem_eq_inf' (hAct_ne i) h).choose then 1 else 0
    let z_min : V → ℝ := fun k => b * ∑ i : V, x i * P_min i k
    have hz_in_K : z_min ∈ K_act := ⟨P_min,
      fun i k => by dsimp only [P_min]; split_ifs <;> norm_num,
      fun i => by simp [P_min],
      fun i k hk => by
        dsimp only [P_min]; rw [ite_eq_right]; rintro rfl
        exact hk (Finset.exists_mem_eq_inf' (hAct_ne i) h).choose_spec.1,
      fun _ => rfl⟩
    have hfz : f z_min = -b * ∑ i : V, x i * Finset.inf' (Active i) (hAct_ne i) h := by
      rw [hf_eq]; dsimp only [z_min]
      have hsw : ∑ k : V, h k * (b * ∑ i : V, x i * P_min i k) =
          b * ∑ i : V, x i * ∑ k : V, h k * P_min i k := by
        calc ∑ k : V, h k * (b * ∑ i : V, x i * P_min i k)
            = ∑ k : V, ∑ i : V, b * x i * (h k * P_min i k) :=
              Finset.sum_congr rfl fun k _ => by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ i : V, ∑ k : V, b * x i * (h k * P_min i k) := Finset.sum_comm
          _ = _ := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsw]
      have hrow : ∀ i : V, ∑ k : V, h k * P_min i k = Finset.inf' (Active i) (hAct_ne i) h := fun i => by
        simp [P_min, (Finset.exists_mem_eq_inf' (hAct_ne i) h).choose_spec.2.symm]
      simp_rw [hrow]; ring
    have hy_in_C : y ∈ C_cone := ⟨fun _ => le_rfl, fun _ _ => rfl⟩
    have h1 := hfu z_min hz_in_K
    have h2 := hvf y hy_in_C
    rw [hfz] at h1; rw [hf_eq y] at h2
    have h3 := hfoc h hh_nn
    have hcomm_y : ∑ k : V, h k * y k = ∑ k : V, y k * h k := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hneg_b : -b * ∑ i : V, x i * Finset.inf' (Active i) (hAct_ne i) h =
        -(b * ∑ i : V, x i * Finset.inf' (Active i) (hAct_ne i) h) := by ring
    rw [hcomm_y] at h2
    linarith only [h1, h2, h3, huv, hneg_b]
  obtain ⟨z, ⟨P, hPn, hPs, hPz, hPe⟩, ⟨hz_le, hz_eq⟩⟩ := hmeet
  have hz_nn : ∀ k, 0 ≤ z k := fun k => by
    rw [hPe k]; exact mul_nonneg hb_pos.le (Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (hPn i k))
  have hzy : ∀ k, z k = y k := fun k => by
    by_cases hy0 : y k = 0
    · linarith only [hz_le k, hz_nn k, hy0]
    · exact hz_eq k (lt_of_le_of_ne (hy_nn k) (Ne.symm hy0))
  have hy_sum : ∑ k : V, y k = b := by
    calc ∑ k : V, y k = ∑ k : V, z k := Finset.sum_congr rfl fun k _ => (hzy k).symm
      _ = ∑ k : V, b * ∑ i : V, x i * P i k := Finset.sum_congr rfl fun k _ => hPe k
      _ = b * ∑ i : V, x i * ∑ k : V, P i k := by
          rw [← Finset.mul_sum]; congr 1
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      _ = b := by simp_rw [hPs, mul_one]; rw [hx_sum, mul_one]
  have hy_ub : ∀ j, y j ≤ b * (x j + inSum D x j) := fun j => by
    rw [← hzy j, hPe j]
    refine mul_le_mul_of_nonneg_left ?_ hb_pos.le
    calc ∑ i : V, x i * P i j
        ≤ ∑ i : V, if j ∈ insert i (D.out i) then x i else 0 :=
          Finset.sum_le_sum fun i _ => by
            by_cases hm : j ∈ insert i (D.out i)
            · rw [ite_eq_left hm]
              have hP1 : P i j ≤ 1 := by
                have := Finset.single_le_sum (f := P i) (fun k _ => hPn i k) (mem_univ j)
                linarith only [this, hPs i]
              exact mul_le_of_le_one_right (hx_nn i) hP1
            · rw [ite_eq_right hm]
              have hna : j ∉ Active i := fun h => hm (Finset.mem_filter.mp h).1
              simp [hPz i j hna]
      _ = x j + inSum D x j := by
          have hpt : ∀ i : V, (if j ∈ insert i (D.out i) then x i else 0) =
              (if i = j then x i else 0) + (if j ∈ D.out i then x i else 0) := fun i => by
            by_cases hij : i = j
            · subst hij; simp [D.loopless i]
            · simp [hij, Ne.symm hij]
          simp_rw [hpt, Finset.sum_add_distrib]
          congr 1
          · simp
          · unfold inSum; rw [← Finset.sum_filter]
            exact Finset.sum_congr (by ext a; simp [mem_inn]) fun _ _ => rfl
  exact ⟨y, hy_nn, hy_neg, hb_pos, hy_sum, hy_lt_b2, hy_ub⟩

private lemma oriented_pair_sum_le {U : Type*} [Fintype U] [DecidableEq U]
    (D : OrientedDigraph U) (σ : U → U) (v : U → ℝ)
    (hv_nn : ∀ i, 0 ≤ v i) (hv_sum : ∑ i : U, v i = 1)
    (hσ_mem : ∀ i, (D.out i).Nonempty → σ i ∈ D.out i) :
    ∑ k ∈ Finset.univ.filter (fun k : U => (D.out k).Nonempty), v k * v (σ k) ≤
      (1 - ∑ j : U, (v j) ^ 2) / 2 := by
  let Aset : Finset U := Finset.univ.filter fun k : U => (D.out k).Nonempty
  let f : U × U → ℝ := fun p => v p.1 * v p.2
  let E1 : Finset (U × U) := Aset.image fun k => (k, σ k)
  let E2 : Finset (U × U) := Aset.image fun k => (σ k, k)
  let Diag : Finset (U × U) := Finset.univ.image fun k => (k, k)
  have hD_E1 : Disjoint Diag E1 := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, hk, heq⟩
    have hkeq := Prod.mk.inj heq
    have hmem : k ∈ D.out k := by
      have h := hσ_mem k (Finset.mem_filter.mp hk).2
      rw [hkeq.2, ← hkeq.1] at h; exact h
    exact D.loopless k hmem
  have hD_E2 : Disjoint Diag E2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨k, hk, heq⟩
    have hkeq := Prod.mk.inj heq
    have hmem : k ∈ D.out k := by
      have h := hσ_mem k (Finset.mem_filter.mp hk).2
      rw [hkeq.1, ← hkeq.2] at h; exact h
    exact D.loopless k hmem
  have h12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨k1, hk1, heq1⟩
    rcases Finset.mem_image.mp h2 with ⟨k2, hk2, heq2⟩
    have heq := Prod.mk.inj (heq1.trans heq2.symm)
    have ha : k2 ∈ D.out k1 := heq.2.symm ▸ hσ_mem k1 (Finset.mem_filter.mp hk1).2
    have hb : k1 ∈ D.out k2 := heq.1 ▸ hσ_mem k2 (Finset.mem_filter.mp hk2).2
    exact D.oriented k1 k2 ha hb
  have hsum_E1 : ∑ p ∈ E1, f p = ∑ k ∈ Aset, v k * v (σ k) :=
    Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1
  have hsum_E2 : ∑ p ∈ E2, f p = ∑ k ∈ Aset, v k * v (σ k) := by
    rw [Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).2]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hsum_Diag : ∑ p ∈ Diag, f p = ∑ k : U, (v k) ^ 2 := by
    rw [Finset.sum_image fun a _ b _ h => (Prod.mk.inj h).1]
    exact Finset.sum_congr rfl fun k _ => (sq (v k)).symm
  have hsum_all : ∑ p : U × U, f p = 1 := by
    have : ∑ p : U × U, f p = (∑ u : U, v u) * (∑ k : U, v k) := by
      rw [Fintype.sum_prod_type]
      simp_rw [f, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [this, hv_sum, mul_one]
  have hle : ∑ p ∈ Diag ∪ E1 ∪ E2, f p ≤ ∑ p : U × U, f p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ =>
      mul_nonneg (hv_nn p.1) (hv_nn p.2)
  rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hD_E2, h12⟩),
      Finset.sum_union hD_E1, hsum_Diag, hsum_E1, hsum_E2, hsum_all] at hle
  linarith

private lemma sqrt_le_mul_of_sq_le {s c a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : s ≤ c * a ^ 2) : Real.sqrt s ≤ Real.sqrt c * a := by
  have h1 : Real.sqrt s ≤ Real.sqrt (c * a ^ 2) := Real.sqrt_le_sqrt h
  have h2 : Real.sqrt (c * a ^ 2) = Real.sqrt c * a := by
    rw [Real.sqrt_mul hc (a ^ 2), Real.sqrt_sq ha]
  linarith

private lemma sqrt_le_add_sqrt_of_le_add {w a b : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : w ≤ a + b) : Real.sqrt w ≤ Real.sqrt a + Real.sqrt b := by
  have hsq : w ≤ (Real.sqrt a + Real.sqrt b) ^ 2 := by
    calc w ≤ a + b := h
      _ ≤ a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
          linarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
      _ = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 + 2 * (Real.sqrt a * Real.sqrt b) := by
          rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
      _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring
  nlinarith only [hsq, Real.sq_sqrt hw, Real.sqrt_nonneg w,
    add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_sum_sq_le_add_sqrt_sub {U : Type*} [DecidableEq U] (s : Finset U) (v y : U → ℝ) :
    Real.sqrt (∑ i ∈ s, (y i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, (v i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i - y i) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s v (fun i => v i - y i)
  have hnn1 : 0 ≤ ∑ i ∈ s, (v i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn2 : 0 ≤ ∑ i ∈ s, (v i - y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnny : 0 ≤ ∑ i ∈ s, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq1 : (Real.sqrt (∑ i ∈ s, (v i) ^ 2)) ^ 2 = ∑ i ∈ s, (v i) ^ 2 := Real.sq_sqrt hnn1
  have hsq2 : (Real.sqrt (∑ i ∈ s, (v i - y i) ^ 2)) ^ 2 = ∑ i ∈ s, (v i - y i) ^ 2 := Real.sq_sqrt hnn2
  have hexp : ∑ i ∈ s, (y i) ^ 2 =
      (∑ i ∈ s, (v i) ^ 2) + (∑ i ∈ s, (v i - y i) ^ 2) - 2 * ∑ i ∈ s, v i * (v i - y i) := by
    have : ∀ i : U, (y i) ^ 2 = (v i) ^ 2 + (v i - y i) ^ 2 - 2 * (v i * (v i - y i)) := fun i => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hprod_nn := mul_nonneg (Real.sqrt_nonneg (∑ i ∈ s, (v i) ^ 2))
    (Real.sqrt_nonneg (∑ i ∈ s, (v i - y i) ^ 2))
  have hcs' : -(∑ i ∈ s, v i * (v i - y i)) ≤
      Real.sqrt (∑ i ∈ s, (v i) ^ 2) * Real.sqrt (∑ i ∈ s, (v i - y i) ^ 2) := by
    nlinarith only [hcs, hprod_nn, hsq1, hsq2]
  have htri : ∑ i ∈ s, (y i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, (v i) ^ 2) + Real.sqrt (∑ i ∈ s, (v i - y i) ^ 2)) ^ 2 := by
    nlinarith only [hexp, hcs', hsq1, hsq2]
  nlinarith only [htri, Real.sq_sqrt hnny, Real.sqrt_nonneg (∑ i ∈ s, (y i) ^ 2),
    add_nonneg (Real.sqrt_nonneg (∑ i ∈ s, (v i) ^ 2)) (Real.sqrt_nonneg (∑ i ∈ s, (v i - y i) ^ 2))]

private lemma final_M_le_rhs {U : Type*} [Fintype U] [DecidableEq U]
    (jm : U) (s : Finset U) (hj_not_s : jm ∉ s)
    (v y w x g : U → ℝ) (M ρ a E G0 wsq_jm : ℝ)
    (hM_eq : M = v jm)
    (hρ_eq : ρ = 1 - M)
    (hρ_nn : 0 ≤ ρ)
    (ha_nn : 0 ≤ a)
    (hE_nn : 0 ≤ E)
    (hE_le : E ≤ a ^ 2 / 2)
    (hG0_le_E : G0 ≤ E)
    (hG0_eq : G0 = ∑ i : U, x i * g i)
    (hx_nn : ∀ i, 0 ≤ x i)
    (hg_nn : ∀ i, 0 ≤ g i)
    (hv_nn : ∀ i, 0 ≤ v i)
    (hv_sum : ∑ i : U, v i = 1)
    (hwsq_eq : wsq_jm = ∑ i ∈ s, ((y i) ^ 2 + 3 * x i * g i))
    (hw_eq : w jm = Real.sqrt wsq_jm)
    (hvw_norm : Real.sqrt (∑ j : U, (v j - w j) ^ 2) ≤ Real.sqrt 3 * a)
    (hvy_norm : Real.sqrt (∑ j : U, (v j - y j) ^ 2) ≤ Real.sqrt (3 / 2) * a) :
    M ≤ ρ + (Real.sqrt 3 + 2 * Real.sqrt (3 / 2)) * a := by
  have hwsq_nn : 0 ≤ wsq_jm := by
    rw [hwsq_eq]; exact Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by norm_num) (hx_nn i)) (hg_nn i))
  have h1 : M - w jm ≤ Real.sqrt (∑ j : U, (v j - w j) ^ 2) := by
    have hsq : (v jm - w jm) ^ 2 ≤ ∑ j : U, (v j - w j) ^ 2 :=
      Finset.single_le_sum (f := fun j => (v j - w j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ jm)
    rw [hM_eq]
    calc v jm - w jm ≤ |v jm - w jm| := le_abs_self _
      _ = Real.sqrt ((v jm - w jm) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ j : U, (v j - w j) ^ 2) := Real.sqrt_le_sqrt hsq
  have hwj_le : w jm ≤ Real.sqrt (∑ i ∈ s, (y i) ^ 2) + Real.sqrt (3 * E) := by
    have hG0_j : ∑ i ∈ s, 3 * x i * g i ≤ 3 * E := by
      have : ∑ i ∈ s, 3 * x i * g i ≤ 3 * G0 := by
        calc ∑ i ∈ s, 3 * x i * g i
            = ∑ i ∈ s, 3 * (x i * g i) := Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ i : U, 3 * (x i * g i) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
                mul_nonneg (by norm_num) (mul_nonneg (hx_nn i) (hg_nn i))
          _ = 3 * G0 := by rw [← Finset.mul_sum, hG0_eq]
      linarith
    have hsum_w : wsq_jm ≤ (∑ i ∈ s, (y i) ^ 2) + 3 * E := by
      rw [hwsq_eq, Finset.sum_add_distrib]; linarith
    rw [hw_eq]
    exact sqrt_le_add_sqrt_of_le_add hwsq_nn (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by linarith) hsum_w
  have hyS_le : Real.sqrt (∑ i ∈ s, (y i) ^ 2) ≤ ρ + Real.sqrt (∑ j : U, (v j - y j) ^ 2) := by
    have hnorm_y_S := sqrt_sum_sq_le_add_sqrt_sub s v y
    have hvS_le_ρ : Real.sqrt (∑ i ∈ s, (v i) ^ 2) ≤ ρ := by
      have hsq_le : ∑ i ∈ s, (v i) ^ 2 ≤ (∑ i ∈ s, v i) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hv_nn i
      have hsum_le : ∑ i ∈ s, v i ≤ ρ := by
        calc ∑ i ∈ s, v i ≤ ∑ i ∈ Finset.univ.erase jm, v i :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun i hi => Finset.mem_erase.mpr ⟨fun h => hj_not_s (h ▸ hi), mem_univ i⟩)
                fun _ _ _ => hv_nn _
          _ = ρ := by
              have hadd := Finset.add_sum_erase Finset.univ v (mem_univ jm)
              linarith
      calc Real.sqrt (∑ i ∈ s, (v i) ^ 2) ≤ Real.sqrt (ρ ^ 2) :=
            Real.sqrt_le_sqrt (le_trans hsq_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hv_nn _) hsum_le 2))
        _ = ρ := Real.sqrt_sq hρ_nn
    have hvy_S_le : Real.sqrt (∑ i ∈ s, (v i - y i) ^ 2) ≤ Real.sqrt (∑ j : U, (v j - y j) ^ 2) :=
      Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)
    linarith
  have h3E_le : Real.sqrt (3 * E) ≤ Real.sqrt (3 / 2) * a :=
    sqrt_le_mul_of_sq_le (by norm_num) ha_nn (by linarith)
  linarith

private lemma sqrt3_final_contra {M ρ a : ℝ}
    (hM_gt : 3 / 4 < M) (hρ_lt : ρ < 1 / 4) (ha_pos : 0 < a) (ha_lt10 : a < 1 / 10)
    (hM_le_rhs : M ≤ ρ + (Real.sqrt 3 + 2 * Real.sqrt (3 / 2)) * a) : False := by
  have hsqrt3_lt : Real.sqrt 3 < 18 / 10 := by
    have : (3 : ℝ) < (18 / 10) ^ 2 := by norm_num
    nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hsqrt32_lt : Real.sqrt (3 / 2) < 13 / 10 := by
    have : (3 / 2 : ℝ) < (13 / 10) ^ 2 := by norm_num
    nlinarith only [this, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2), Real.sqrt_nonneg (3 / 2)]
  nlinarith only [hM_gt, hM_le_rhs, hρ_lt, ha_pos, ha_lt10, hsqrt3_lt, hsqrt32_lt]

/-- **Turn 17 Theorem 1 (`dag_turn17_trackA.md` §3):**
Any `3`-free oriented digraph admitting recursive local sink-selection satisfies
`SatisfiesStrongD` (eq. `(3)`), and hence `SatisfiesThreshold 3` for ALL nonnegative weights! -/
theorem strongD_of_recursive_sinks.{u} {U : Type u} [Fintype U] [DecidableEq U]
    (D : OrientedDigraph U) (hQF : D.QFree 3) (hrec : HasRecursiveSinks.{u} D) :
    SatisfiesStrongD D := by
  induction hrec with
  | @singleton U _ _ D hcard =>
    intro x y hx_nn hx_sum hy_nn
    have hcard_le : Fintype.card U ≤ 1 := hcard
    unfold strongD
    by_cases h0 : Fintype.card U = 0
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
      simp at hx_sum
    · have h1 : Fintype.card U = 1 := by omega
      obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
      have hxu : x u = 1 := by
        have : ∑ i : U, x i = x u := by
          rw [← Finset.add_sum_erase _ _ (mem_univ u)]
          have : Finset.univ.erase u = ∅ := by
            ext v; simp [hu v]
          simp [this]
        linarith only [this, hx_sum]
      have hout : D.out u = ∅ := by
        ext v; simp only [Finset.notMem_empty, iff_false]
        rw [hu v]; exact D.loopless u
      have hG : gapQuad D x = 0 := by
        unfold gapQuad gapSum
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hu i]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j hj => ?_)
        have := (mem_gapSet.mp hj).1; rw [hu j] at this; exact absurd rfl this
      have hb : ∑ i : U, x i * localMinR D x y i = y u := by
        have : ∑ i : U, x i * localMinR D x y i = x u * localMinR D x y u := by
          rw [← Finset.add_sum_erase _ _ (mem_univ u)]
          have : Finset.univ.erase u = ∅ := by ext v; simp [hu v]
          simp [this]
        rw [this, hxu, one_mul]; simp [localMinR, hout, outSum]
      have hy2 : ∑ i : U, (y i) ^ 2 = (y u) ^ 2 := by
        rw [← Finset.add_sum_erase _ _ (mem_univ u)]
        have : Finset.univ.erase u = ∅ := by ext v; simp [hu v]
        simp [this]
      rw [hG, hy2, hb]; ring_nf; exact le_rfl
  | @step U _ _ D σ hσ_mem hσ_sink hσ_held hfib ih =>
    intro x y0 hx_nn hx_sum hy0_nn
    classical
    by_contra hneg0; push Not at hneg0
    obtain ⟨y, hy_nn, hy_neg, hb_pos, hy_sum, hy_lt_b2, hy_ub⟩ :=
      strongD_minimizer_opt D hx_nn hx_sum ⟨y0, hy0_nn, hneg0⟩
    set b := ∑ i : U, x i * localMinR D x y i
    let r : U → ℝ := fun k => 3 * outSum D x k + y k
    let L : U → ℝ := localMinR D x y
    let S : U → Finset U := fun j => Finset.univ.filter fun i => σ i = j
    -- `D` is oriented and triangle-free (`QFree 3`).
    have htri : ∀ a c e : U, c ∈ D.out a → e ∈ D.out c → a ∉ D.out e := fun a c e h1 h2 h3 =>
      hQF 3 (by omega) le_rfl a (DirWalk.cons h1 (DirWalk.cons h2 (DirWalk.cons h3 (DirWalk.nil a))))
    have hσ_out_gap : ∀ i : U, D.out (σ i) ⊆ D.gapSet i := fun i w hw => by
      by_cases hi : (D.out i).Nonempty
      · have hsi : σ i ∈ D.out i := hσ_mem i hi
        have hsnk : D.out (σ i) ∩ D.out i = ∅ := hσ_sink i hi
        refine mem_gapSet.mpr ⟨?_, ?_, ?_⟩
        · intro heq
          exact hQF 2 (by omega) (by omega) w (DirWalk.cons (heq ▸ hsi) (DirWalk.cons hw (DirWalk.nil w)))
        · intro hiw; exact Finset.notMem_empty w (hsnk ▸ Finset.mem_inter.mpr ⟨hw, hiw⟩)
        · exact htri i (σ i) w hsi hw
      · rw [Finset.not_nonempty_iff_eq_empty] at hi
        have heq := hσ_held i hi; rw [heq, hi] at hw; exact absurd hw (Finset.notMem_empty w)
    have hσ_disj_out : ∀ i : U, Disjoint (D.out i) (D.out (σ i)) := fun i =>
      Finset.disjoint_left.mpr fun w h1 h2 => (mem_gapSet.mp (hσ_out_gap i h2)).2.1 h1
    -- Sink value: at any sink `j`, `outSum D x j = 0`, so `r j = y j`.
    have hr_sink : ∀ j : U, D.out j = ∅ → r j = y j := fun j hj => by
      simp [r, outSum, hj]
    have hL_le_r : ∀ i k : U, k ∈ insert i (D.out i) → L i ≤ r k := fun i k hk =>
      Finset.inf'_le (fun m => 3 * outSum D x m + y m) hk
    -- No fiber `S j` can be all of `univ` (else `j` is a sink and `L i ≤ y j` everywhere).
    have hS_prop : ∀ j : U, S j ≠ Finset.univ := fun j heq => by
      have hj_mem : j ∈ S j := heq ▸ mem_univ j
      have hσj : σ j = j := (Finset.mem_filter.mp hj_mem).2
      have hj_sink : D.out j = ∅ := by
        by_contra hne
        have hmem : j ∈ D.out j := (show j ∈ D.out j ↔ σ j ∈ D.out j by rw [hσj]).mpr
          (hσ_mem j (Finset.nonempty_iff_ne_empty.mpr hne))
        exact D.loopless j hmem
      have hL_le : ∀ i : U, L i ≤ y j := fun i => by
        have hσi : σ i = j := (Finset.mem_filter.mp (show i ∈ S j by rw [heq]; exact mem_univ i)).2
        by_cases hi : (D.out i).Nonempty
        · have hjO : j ∈ D.out i := by rw [← hσi]; exact hσ_mem i hi
          linarith only [hL_le_r i j (Finset.mem_insert_of_mem hjO), hr_sink j hj_sink]
        · rw [Finset.not_nonempty_iff_eq_empty] at hi
          have hij : i = j := by rw [← hσi, hσ_held i hi]
          subst hij
          linarith only [hL_le_r i i (Finset.mem_insert_self i _), hr_sink i hj_sink]
      have hb_le : b ≤ y j := by
        calc b = ∑ i : U, x i * L i := rfl
          _ ≤ ∑ i : U, x i * y j := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL_le i) (hx_nn i)
          _ = y j := by rw [← Finset.sum_mul, hx_sum, one_mul]
      have hysq : (y j) ^ 2 ≤ ∑ i : U, (y i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
      have : b ^ 2 ≤ (y j) ^ 2 := pow_le_pow_left₀ hb_pos.le hb_le 2
      linarith only [this, hysq, hy_lt_b2]
    -- Fiber quantities: `v_j, A0, e_i, E, K, G0, w_j`.
    let v : U → ℝ := fun j => ∑ i ∈ S j, x i
    let A0 : ℝ := ∑ j : U, (v j) ^ 2
    let e : U → ℝ := fun i => ∑ u ∈ D.gapSet i \ D.out (σ i), x u
    let E : ℝ := ∑ i : U, x i * e i
    let K : ℝ := (∑ j : U, v j * r j) - b
    let g : U → ℝ := fun i => ∑ u ∈ D.gapSet i ∩ S (σ i), x u
    let G0 : ℝ := ∑ i : U, x i * g i
    let Wf : U → Finset U := fun i => D.out i \ S (σ i)
    let wsq : U → ℝ := fun j => ∑ i ∈ S j, ((y i) ^ 2 + 3 * x i * g i)
    let w : U → ℝ := fun j => Real.sqrt (wsq j)
    let G : ℝ := gapQuad D x
    -- Basic identities and nonnegativities.
    have hv_nn : ∀ j, 0 ≤ v j := fun _ => Finset.sum_nonneg fun _ _ => hx_nn _
    have hv_sum : ∑ j : U, v j = 1 := by
      dsimp only [v]
      calc ∑ j : U, ∑ i ∈ S j, x i
          = ∑ j : U, ∑ i : U, if σ i = j then x i else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
        _ = ∑ i : U, ∑ j : U, if σ i = j then x i else 0 := Finset.sum_comm
        _ = ∑ i : U, x i := Finset.sum_congr rfl fun i _ => by simp
        _ = 1 := hx_sum
    have hsum_fib : ∀ f : U → ℝ, ∑ j : U, ∑ i ∈ S j, f i = ∑ i : U, f i := fun f => by
      calc ∑ j : U, ∑ i ∈ S j, f i
          = ∑ j : U, ∑ i : U, if σ i = j then f i else 0 :=
            Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
        _ = ∑ i : U, ∑ j : U, if σ i = j then f i else 0 := Finset.sum_comm
        _ = ∑ i : U, f i := Finset.sum_congr rfl fun i _ => by simp
    have hK_nn : 0 ≤ K := by
      have hv_r : ∑ j : U, v j * r j = ∑ i : U, x i * r (σ i) := by
        dsimp only [v]
        calc ∑ j : U, (∑ i ∈ S j, x i) * r j
            = ∑ j : U, ∑ i ∈ S j, x i * r (σ i) :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ i : U, x i * r (σ i) := hsum_fib _
      dsimp only [K]; rw [hv_r]
      have : b ≤ ∑ i : U, x i * r (σ i) := Finset.sum_le_sum fun i _ => by
        refine mul_le_mul_of_nonneg_left (hL_le_r i (σ i) ?_) (hx_nn i)
        by_cases hi : (D.out i).Nonempty
        · exact Finset.mem_insert_of_mem (hσ_mem i hi)
        · rw [Finset.not_nonempty_iff_eq_empty] at hi
          rw [hσ_held i hi]; exact Finset.mem_insert_self i _
      linarith only [this]
    have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
    have hG0_nn : 0 ≤ G0 := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
    have hS_disj_out_σ : ∀ i : U, Disjoint (S (σ i)) (D.out (σ i)) := fun i =>
      Finset.disjoint_left.mpr fun u huS huO => by
        have hσu : σ u = σ i := (Finset.mem_filter.mp huS).2
        by_cases hu : (D.out u).Nonempty
        · have hmem : σ i ∈ D.out u := hσu ▸ hσ_mem u hu
          exact D.oriented u (σ i) hmem huO
        · rw [Finset.not_nonempty_iff_eq_empty] at hu
          have hEq : u = σ i := by rw [← hσu, hσ_held u hu]
          exact D.loopless (σ i) (hEq ▸ huO)
    have hg_le_e : ∀ i : U, g i ≤ e i := fun i =>
      Finset.sum_le_sum_of_subset_of_nonneg (f := x)
        (fun u hu => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
          Finset.disjoint_left.mp (hS_disj_out_σ i) (Finset.mem_inter.mp hu).2⟩)
        fun _ _ _ => hx_nn _
    have hG0_le_E : G0 ≤ E := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg_le_e i) (hx_nn i)
    have hE_le_G : E ≤ G := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (f := x) Finset.sdiff_subset fun _ _ _ => hx_nn _)
        (hx_nn i)
    have hwsq_nn : ∀ j, 0 ≤ wsq j := fun j =>
      Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hx_nn i]) (Finset.sum_nonneg fun _ _ => hx_nn _))
    have hw_nn : ∀ j, 0 ≤ w j := fun _ => Real.sqrt_nonneg _
    have hw_sq_sum : ∑ j : U, (w j) ^ 2 = (∑ i : U, (y i) ^ 2) + 3 * G0 := by
      calc ∑ j : U, (w j) ^ 2 = ∑ j : U, wsq j :=
            Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hwsq_nn j)
        _ = ∑ i : U, ((y i) ^ 2 + 3 * x i * g i) := hsum_fib _
        _ = (∑ i : U, (y i) ^ 2) + 3 * G0 := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    -- Exterior containment and fiber inequality `(5)`:
    --   `R := ∑ i, x i * (L i - 3 * x(Wf i)) ≤ vᵀ w + 3 * (E - G0)`.
    let Rval : ℝ := ∑ i : U, x i * (L i - 3 * ∑ u ∈ Wf i, x u)
    have h5 : Rval ≤ (∑ j : U, v j * w j) + 3 * (E - G0) := by
      have hfib_bd : ∀ j : U,
          ∑ i ∈ S j, x i * (L i - 3 * ∑ u ∈ Wf i, x u) ≤
            v j * w j + 3 * ∑ i ∈ S j, x i * (e i - g i) := fun j => by
        by_cases hSne : (S j).Nonempty
        · have hrec_j := ih j hSne (hS_prop j) (QFree.induced hQF (S j))
          let Dj := D.induced (S j)
          let xj : S j → ℝ := fun i => x i.1
          let yj : S j → ℝ := fun i => y i.1
          have hxj_nn : ∀ i : S j, 0 ≤ xj i := fun i => hx_nn i.1
          have hyj_nn : ∀ i : S j, 0 ≤ yj i := fun i => hy_nn i.1
          have hun := SatisfiesStrongD.unnorm hrec_j hxj_nn hyj_nn
          have hsum_xj : ∑ i : S j, xj i = v j := by
            dsimp only [xj, v]; rw [Finset.sum_coe_sort]
          -- Exterior containment: for `i → k` inside `S j`, `W_k ⊆ W_i ∪ ((F_i \ O_j) \ S_j)`.
          have hcont : ∀ (i k : S j), k ∈ Dj.out i →
              Wf k.1 ⊆ Wf i.1 ∪ ((D.gapSet i.1 \ D.out j) \ S j) := fun i k hik u hu => by
            have hik' : k.1 ∈ D.out i.1 := (Finset.mem_filter.mp hik).2
            have hσi : σ i.1 = j := (Finset.mem_filter.mp i.2).2
            have hσk : σ k.1 = j := (Finset.mem_filter.mp k.2).2
            obtain ⟨hku, hunS⟩ := Finset.mem_sdiff.mp hu
            rw [hσk] at hunS
            by_cases hui : u ∈ D.out i.1
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hui, by rwa [hσi]⟩)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, hunS⟩)
              · refine mem_gapSet.mpr ⟨?_, hui, htri i.1 k.1 u hik' hku⟩
                intro heq; exact D.oriented i.1 k.1 hik' (heq ▸ hku)
              · intro huOj
                by_cases hk_ne : (D.out k.1).Nonempty
                · have hmem : u ∈ D.out (σ k.1) ∩ D.out k.1 := by
                    rw [hσk]; exact Finset.mem_inter.mpr ⟨huOj, hku⟩
                  exact Finset.notMem_empty u (hσ_sink k.1 hk_ne ▸ hmem)
                · rw [Finset.not_nonempty_iff_eq_empty] at hk_ne
                  exact Finset.notMem_empty u (hk_ne ▸ hku)
          -- Internal local minimum bound.
          have hL_int : ∀ i : S j,
              L i.1 - 3 * ∑ u ∈ Wf i.1, x u - 3 * (e i.1 - g i.1) ≤ localMinR Dj xj yj i := fun i => by
            refine Finset.le_inf' _ _ fun k hk => ?_
            have hσi : σ i.1 = j := (Finset.mem_filter.mp i.2).2
            have hσk : σ k.1 = j := (Finset.mem_filter.mp k.2).2
            have hdisj_i : Disjoint (Wf i.1) ((D.gapSet i.1 \ D.out j) \ S j) :=
              Finset.disjoint_left.mpr fun u h1 h2 =>
                (mem_gapSet.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2.1
                  (Finset.mem_sdiff.mp h1).1
            have hF_eq : ∑ u ∈ (D.gapSet i.1 \ D.out j) \ S j, x u = e i.1 - g i.1 := by
              have hsub : D.gapSet i.1 ∩ S j ⊆ D.gapSet i.1 \ D.out j := fun u hu =>
                Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
                  Finset.disjoint_left.mp (hσi ▸ hS_disj_out_σ i.1) (Finset.mem_inter.mp hu).2⟩
              have hset : (D.gapSet i.1 \ D.out j) \ S j =
                  (D.gapSet i.1 \ D.out j) \ (D.gapSet i.1 ∩ S j) := by
                ext u; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
              have hsd := Finset.sum_sdiff hsub (f := x)
              dsimp only [e, g]; rw [hσi, hset]; linarith only [hsd]
            have hout_split_gen : ∀ (m : S j), outSum D x m.1 = outSum Dj xj m + ∑ u ∈ Wf m.1, x u := fun m => by
              have hσm : σ m.1 = j := (Finset.mem_filter.mp m.2).2
              have h1 : outSum Dj xj m = ∑ u ∈ D.out m.1 ∩ S j, x u := outSum_induced (S j) x m
              rw [h1]; dsimp only [outSum, Wf]; rw [hσm]
              have hdisj : Disjoint (D.out m.1 ∩ S j) (D.out m.1 \ S j) :=
                Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
              have hu := Finset.sum_union hdisj (f := x)
              have hset : D.out m.1 ∩ S j ∪ (D.out m.1 \ S j) = D.out m.1 := by
                ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
              rw [hset] at hu; exact hu
            rcases Finset.mem_insert.mp hk with hki | hik
            · rw [hki]
              have hout_split := hout_split_gen i
              have hLr := hL_le_r i.1 i.1 (Finset.mem_insert_self _ _)
              have hneg_eg : 0 ≤ e i.1 - g i.1 := sub_nonneg.mpr (hg_le_e i.1)
              dsimp only [r, yj] at hLr ⊢; linarith only [hLr, hout_split, hneg_eg]
            · have hik' : k.1 ∈ D.out i.1 := (Finset.mem_filter.mp hik).2
              have hout_split := hout_split_gen k
              have hWk_le : ∑ u ∈ Wf k.1, x u ≤ (∑ u ∈ Wf i.1, x u) + (e i.1 - g i.1) := by
                calc ∑ u ∈ Wf k.1, x u
                    ≤ ∑ u ∈ Wf i.1 ∪ ((D.gapSet i.1 \ D.out j) \ S j), x u :=
                      Finset.sum_le_sum_of_subset_of_nonneg (hcont i k hik) fun _ _ _ => hx_nn _
                  _ = (∑ u ∈ Wf i.1, x u) + ∑ u ∈ (D.gapSet i.1 \ D.out j) \ S j, x u :=
                      Finset.sum_union hdisj_i
                  _ = (∑ u ∈ Wf i.1, x u) + (e i.1 - g i.1) := by rw [hF_eq]
              have hLr := hL_le_r i.1 k.1 (Finset.mem_insert_of_mem hik')
              dsimp only [r, yj] at hLr ⊢; linarith only [hLr, hout_split, hWk_le]
          -- Exact fiber norm identity: `3 * gapQuad Dj xj + ∑ (yj)^2 = wsq j`!
          have hnorm_j : 3 * gapQuad Dj xj + ∑ i : S j, (yj i) ^ 2 = wsq j := by
            have hG_eq : gapQuad Dj xj = ∑ i ∈ S j, x i * g i := by
              unfold gapQuad gapSum
              rw [← Finset.sum_coe_sort (S j) (fun i => x i * g i)]
              refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only [xj, g]; rw [(Finset.mem_filter.mp i.2).2]; congr 1
              exact gapSum_induced (S j) x i
            have hy_eq : ∑ i : S j, (yj i) ^ 2 = ∑ i ∈ S j, (y i) ^ 2 := by
              dsimp only [yj]; rw [Finset.sum_coe_sort (S j) (fun i => (y i) ^ 2)]
            rw [hG_eq, hy_eq]; dsimp only [wsq]
            rw [Finset.sum_add_distrib, Finset.mul_sum, add_comm]
            exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ => by ring)
          have hsqrt : ∑ i : S j, xj i * localMinR Dj xj yj i ≤ v j * w j := by
            rw [hsum_xj, hnorm_j] at hun
            have h2 : (w j) ^ 2 = wsq j := Real.sq_sqrt (hwsq_nn j)
            have h1 : (∑ i : S j, xj i * localMinR Dj xj yj i) ^ 2 ≤ (v j * w j) ^ 2 := by
              rw [mul_pow, h2]; exact hun
            have hnn_rhs : 0 ≤ v j * w j := mul_nonneg (hv_nn j) (hw_nn j)
            nlinarith only [h1, hnn_rhs]
          have hlhs : (∑ i ∈ S j, x i * (L i - 3 * ∑ u ∈ Wf i, x u)) -
              3 * ∑ i ∈ S j, x i * (e i - g i) ≤ ∑ i : S j, xj i * localMinR Dj xj yj i := by
            calc (∑ i ∈ S j, x i * (L i - 3 * ∑ u ∈ Wf i, x u)) - 3 * ∑ i ∈ S j, x i * (e i - g i)
                = ∑ i ∈ S j, x i * (L i - 3 * ∑ u ∈ Wf i, x u - 3 * (e i - g i)) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun _ _ => by ring
              _ = ∑ i : S j, xj i * (L i.1 - 3 * ∑ u ∈ Wf i.1, x u - 3 * (e i.1 - g i.1)) := by
                  rw [← Finset.sum_coe_sort (S j) (fun i => x i * (L i - 3 * ∑ u ∈ Wf i, x u - 3 * (e i - g i)))]
              _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL_int i) (hxj_nn i)
          linarith only [hlhs, hsqrt]
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          simp [hSne, v]
      calc Rval = ∑ j : U, ∑ i ∈ S j, x i * (L i - 3 * ∑ u ∈ Wf i, x u) := (hsum_fib _).symm
        _ ≤ ∑ j : U, (v j * w j + 3 * ∑ i ∈ S j, x i * (e i - g i)) := Finset.sum_le_sum fun j _ => hfib_bd j
        _ = (∑ j : U, v j * w j) + 3 * (E - G0) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fib]
            congr 1; simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    -- Exact algebraic identities `(6)`:
    --   `D = b * d + ‖y‖² - vᵀ y + K + 3 * E`
    --   `3 * d = 3 * A0 - 2 * Rval - 3 * G0 - vᵀ y + K + 3 * E`
    set d : ℝ := 1 - b
    have hDval : strongD D x y = 3 * G + (∑ i : U, (y i) ^ 2) - b ^ 2 := rfl
    have hG_sub_E : ∑ j : U, v j * outSum D x j = G - E := by
      have hv_out : ∑ j : U, v j * outSum D x j = ∑ i : U, x i * outSum D x (σ i) := by
        dsimp only [v]
        calc ∑ j : U, (∑ i ∈ S j, x i) * outSum D x j
            = ∑ j : U, ∑ i ∈ S j, x i * outSum D x (σ i) :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          _ = ∑ i : U, x i * outSum D x (σ i) := hsum_fib _
      rw [hv_out]
      have hpt : ∀ i : U, outSum D x (σ i) = gapSum D x i - e i := fun i => by
        dsimp only [outSum, gapSum, e]
        have := Finset.sum_sdiff (hσ_out_gap i) (f := x)
        linarith only [this]
      simp_rw [hpt, mul_sub, Finset.sum_sub_distrib]; rfl
    have h6_1 : strongD D x y =
        b * d + (∑ i : U, (y i) ^ 2) - (∑ j : U, v j * y j) + K + 3 * E := by
      have hvr : ∑ j : U, v j * r j = 3 * (G - E) + ∑ j : U, v j * y j := by
        dsimp only [r]; simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1; rw [← hG_sub_E, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      dsimp only [K, d] at hDval hvr ⊢; linarith only [hDval, hvr]
    have h6_2 : 3 * d =
        3 * A0 - 2 * Rval - 3 * G0 - (∑ j : U, v j * y j) + K + 3 * E := by
      have hsum_m : 2 * ∑ i : U, x i * ∑ u ∈ D.out i ∩ S (σ i), x u =
          A0 - (∑ i : U, (x i) ^ 2) - G0 := by
        have hfib_m : ∀ j : U, (v j) ^ 2 = (∑ i ∈ S j, (x i) ^ 2) +
            (∑ i ∈ S j, x i * g i) + 2 * ∑ i ∈ S j, x i * ∑ u ∈ D.out i ∩ S j, x u := fun j => by
          let Dj := D.induced (S j)
          let xj : S j → ℝ := fun i => x i.1
          have hgp := gapQuad_eq_sq_sub Dj xj
          have hvj : ∑ i : S j, xj i = v j := by dsimp only [xj, v]; rw [Finset.sum_coe_sort]
          have hx2 : ∑ i : S j, (xj i) ^ 2 = ∑ i ∈ S j, (x i) ^ 2 := by
            dsimp only [xj]; rw [Finset.sum_coe_sort (S j) (fun i => (x i) ^ 2)]
          have hgq : gapQuad Dj xj = ∑ i ∈ S j, x i * g i := by
            unfold gapQuad gapSum
            rw [← Finset.sum_coe_sort (S j) (fun i => x i * g i)]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [xj, g]; rw [(Finset.mem_filter.mp i.2).2]; congr 1
            exact gapSum_induced (S j) x i
          have hmo : ∑ i : S j, xj i * outSum Dj xj i =
              ∑ i ∈ S j, x i * ∑ u ∈ D.out i ∩ S j, x u := by
            rw [← Finset.sum_coe_sort (S j)]
            refine Finset.sum_congr rfl fun i _ => ?_
            dsimp only [xj]; congr 1; exact outSum_induced (S j) x i
          have hgp' := hgp; rw [hvj, hx2, hgq, hmo] at hgp'
          linarith only [hgp']
        have htot := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hfib_m j
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fib] at htot
        have hmeq : ∑ j : U, ∑ i ∈ S j, x i * ∑ u ∈ D.out i ∩ S j, x u =
            ∑ i : U, x i * ∑ u ∈ D.out i ∩ S (σ i), x u := by
          rw [← hsum_fib (fun i => x i * ∑ u ∈ D.out i ∩ S (σ i), x u)]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
            rw [(Finset.mem_filter.mp hi).2]
        dsimp only [A0, G0] at htot ⊢; linarith only [htot, hmeq]
      have hsum_W : ∑ i : U, x i * ∑ u ∈ Wf i, x u =
          (∑ i : U, x i * outSum D x i) - ∑ i : U, x i * ∑ u ∈ D.out i ∩ S (σ i), x u := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub]; congr 1
        dsimp only [outSum, Wf]
        have hdisj : Disjoint (D.out i ∩ S (σ i)) (D.out i \ S (σ i)) :=
          Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
        have hu := Finset.sum_union hdisj (f := x)
        have hset : D.out i ∩ S (σ i) ∪ (D.out i \ S (σ i)) = D.out i := by
          ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
        rw [hset] at hu; linarith only [hu]
      have hG_id : G = 1 - (∑ i : U, (x i) ^ 2) - 2 * ∑ i : U, x i * outSum D x i := by
        have := gapQuad_eq_sq_sub D x; rw [hx_sum, one_pow] at this; exact this
      have hR_eq : Rval = b - 3 * ∑ i : U, x i * ∑ u ∈ Wf i, x u := by
        dsimp only [Rval, b, L]; simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith only [h6_1, hDval, hsum_m, hsum_W, hG_id, hR_eq, show d = 1 - b from rfl]
    -- Two master inequalities `(7)` and `(8)`.
    have h7 : 3 * strongD D x y + 3 * d ^ 2 ≥
        (∑ j : U, (v j - w j) ^ 2) + 2 * (∑ j : U, (v j - y j) ^ 2) + 6 * E + 4 * K := by
      have hvw : ∑ j : U, (v j - w j) ^ 2 = A0 - 2 * (∑ j : U, v j * w j) + (∑ i : U, (y i) ^ 2) + 3 * G0 := by
        have : ∑ j : U, (v j - w j) ^ 2 = A0 - 2 * (∑ j : U, v j * w j) + ∑ j : U, (w j) ^ 2 := by
          simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        linarith only [this, hw_sq_sum]
      have hvy : ∑ j : U, (v j - y j) ^ 2 = A0 - 2 * (∑ j : U, v j * y j) + ∑ i : U, (y i) ^ 2 := by
        simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      have hd_eq : 3 * b * d + 3 * d ^ 2 = 3 * d := by dsimp only [d]; ring
      linarith only [h6_1, h6_2, h5, hvw, hvy, hd_eq]
    have h8 : 3 * (b - 1) + 3 * A0 ≤
        2 * (∑ j : U, v j * w j) + (∑ j : U, v j * y j) + 3 * (E - G0) - K := by
      linarith only [h6_2, h5, show d = 1 - b from rfl]
    -- **Case 1: `d ≥ 0` (`b ≤ 1`).**
    by_cases hd_nn : 0 ≤ d
    · have hy_norm_pos : 0 < Real.sqrt (∑ i : U, (y i) ^ 2) := by
        have hpos : 0 < ∑ i : U, (y i) ^ 2 := by
          by_contra hle; push Not at hle
          have hy20 : ∑ i : U, (y i) ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have hy0 : ∀ i, y i = 0 := fun i => by
            by_contra hne
            have := Finset.sum_pos' (fun k _ => sq_nonneg (y k)) ⟨i, mem_univ i, sq_pos_of_ne_zero hne⟩
            linarith only [this, hy20]
          simp [hy0] at h6_1
          linarith only [h6_1, hy_neg, mul_nonneg hb_pos.le hd_nn, hK_nn, hE_nn]
        exact Real.sqrt_pos.mpr hpos
      set ny := Real.sqrt (∑ i : U, (y i) ^ 2)
      set nv := Real.sqrt A0
      set nw := Real.sqrt (∑ j : U, (w j) ^ 2)
      have hny2 : ny ^ 2 = ∑ i : U, (y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hnv2 : nv ^ 2 = A0 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hnw2 : nw ^ 2 = ∑ j : U, (w j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hny_lt_b : ny < b := by
        have : ny ^ 2 < b ^ 2 := by linarith only [hny2, hy_lt_b2]
        nlinarith only [this, hy_norm_pos, hb_pos]
      have hvy_cs : ∑ j : U, v j * y j ≤ nv * ny := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
        have hnn : 0 ≤ nv * ny := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith only [h, hnv2, hny2, hnn]
      have hnv_gt : ny + (b * d + 3 * E) / ny < nv := by
        have h1 : b * d + ny ^ 2 + 3 * E < ∑ j : U, v j * y j := by
          linarith only [h6_1, hy_neg, hK_nn, hny2]
        have h2 : ny * (ny + (b * d + 3 * E) / ny) < ny * nv := by
          have : ny * (ny + (b * d + 3 * E) / ny) = ny ^ 2 + b * d + 3 * E := by
            field_simp [hy_norm_pos.ne']; ring
          linarith only [this, h1, hvy_cs]
        exact lt_of_mul_lt_mul_left h2 hy_norm_pos.le
      have hnv_w : nv - nw > d := by
        have hwd : nw - ny ≤ 3 * E / (2 * ny) := by
          have h1 : (nw - ny) * (nw + ny) ≤ 3 * E := by
            linarith only [hnw2, hny2, hw_sq_sum, hG0_le_E]
          have h2 : 2 * ny ≤ nw + ny := by
            have : ny ≤ nw := by
              have : ny ^ 2 ≤ nw ^ 2 := by linarith only [hny2, hnw2, hw_sq_sum, hG0_nn]
              nlinarith only [this, hy_norm_pos, Real.sqrt_nonneg (∑ j : U, (w j) ^ 2)]
            linarith
          nlinarith only [h1, h2, show 2 * ny * (3 * E / (2 * ny)) = 3 * E by field_simp [hy_norm_pos.ne'],
            hE_nn, hy_norm_pos]
        have hbd_ny : d ≤ b * d / ny := by
          rw [le_div_iff₀ hy_norm_pos]; nlinarith only [hd_nn, hny_lt_b]
        have h3E_split : 3 * E / (2 * ny) ≤ 3 * E / ny := by
          exact div_le_div_of_nonneg_left (by linarith only [hE_nn]) hy_norm_pos (by linarith only [hy_norm_pos])
        have hsum_div : (b * d + 3 * E) / ny = b * d / ny + 3 * E / ny := by ring
        linarith only [hnv_gt, hwd, hbd_ny, h3E_split, hsum_div]
      have hnorm_vy : (nv - ny) ^ 2 ≤ ∑ j : U, (v j - y j) ^ 2 := by
        have h : ∑ j : U, (v j - y j) ^ 2 = A0 - 2 * (∑ j : U, v j * y j) + ∑ i : U, (y i) ^ 2 := by
          simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        linarith only [h, hvy_cs, hnv2, hny2, show (nv - ny) ^ 2 = nv ^ 2 - 2 * (nv * ny) + ny ^ 2 by ring]
      have hvw_cs : ∑ j : U, v j * w j ≤ nv * nw := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
        have hnn : 0 ≤ nv * nw := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith only [h, hnv2, hnw2, hnn]
      have hnorm_vw : (nv - nw) ^ 2 ≤ ∑ j : U, (v j - w j) ^ 2 := by
        have h : ∑ j : U, (v j - w j) ^ 2 = A0 - 2 * (∑ j : U, v j * w j) + ∑ j : U, (w j) ^ 2 := by
          simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
        linarith only [h, hvw_cs, hnv2, hnw2, show (nv - nw) ^ 2 = nv ^ 2 - 2 * (nv * nw) + nw ^ 2 by ring]
      have hny_w : ny ≤ nw := by
        have : ny ^ 2 ≤ nw ^ 2 := by linarith only [hny2, hnw2, hw_sq_sum, hG0_nn]
        nlinarith only [this, hy_norm_pos, Real.sqrt_nonneg (∑ j : U, (w j) ^ 2)]
      have hsq1 : d ^ 2 < (nv - nw) ^ 2 := by nlinarith only [hnv_w, hd_nn]
      have hsq2 : d ^ 2 < (nv - ny) ^ 2 := by nlinarith only [hnv_w, hny_w, hd_nn]
      linarith only [h7, hy_neg, hE_nn, hK_nn, hnorm_vw, hnorm_vy, hsq1, hsq2]
    -- **Case 2: `d < 0`, so `a := b - 1 > 0`.**
    push Not at hd_nn
    set a : ℝ := b - 1
    have ha_pos : 0 < a := by dsimp only [a, d] at hd_nn ⊢; linarith
    have hb_gt1 : 1 < b := by linarith only [ha_pos]
    -- Step 2a: Prove `b < 19 / 10`.
    have hb_lt19 : b < 19 / 10 := by
      by_contra hge; push Not at hge
      have hUne : (Finset.univ : Finset U).Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        simp [hemp] at hx_sum
      obtain ⟨im, _, hxm_max⟩ := Finset.exists_max_image Finset.univ x hUne
      set m := x im
      have hm_nn : 0 ≤ m := hx_nn im
      have hm_le1 : m ≤ 1 := by
        have := Finset.single_le_sum (f := x) (fun i _ => hx_nn i) (mem_univ im)
        linarith only [this, hx_sum]
      -- Some row `i0` has `L i0 ≥ b` (since `∑ x = 1, ∑ x L = b`).
      have hex_i0 : ∃ i0 : U, b ≤ L i0 := by
        by_contra hall; push Not at hall
        have : ∑ i : U, x i * L i < ∑ i : U, x i * b :=
          Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hall i).le (hx_nn i)) (by
            obtain ⟨i1, _, hpos⟩ : ∃ i1 ∈ (Finset.univ : Finset U), 0 < x i1 := by
              by_contra hno; push Not at hno
              have : ∑ i : U, x i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hno i hi) (hx_nn i)
              linarith only [this, hx_sum]
            exact ⟨i1, mem_univ i1, mul_lt_mul_of_pos_left (hall i1) hpos⟩)
        rw [← Finset.sum_mul, hx_sum, one_mul] at this; exact lt_irrefl b this
      obtain ⟨i0, hi0_ge⟩ := hex_i0
      -- For every actual sink `j`, `y j ≤ (11 / 19) * b`.
      have hsink_y : ∀ j : U, D.out j = ∅ → y j ≤ (11 / 19) * b := fun j hj_sink => by
        have hyj_lt_b : y j < b := by
          have h1 : (y j) ^ 2 ≤ ∑ i : U, (y i) ^ 2 :=
            Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
          nlinarith only [h1, hy_lt_b2, hy_nn j, hb_pos]
        have hi0_ne : (D.out i0).Nonempty := by
          by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h1 := hL_le_r i0 i0 (Finset.mem_insert_self _ _)
          have h2 : y i0 < b := by
            have := Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i0)
            nlinarith only [this, hy_lt_b2, hy_nn i0, hb_pos]
          linarith only [hi0_ge, h1, hr_sink i0 hemp, h2]
        have hi0_not_j : j ∉ D.out i0 := fun hjO => by
          have h1 := hL_le_r i0 j (Finset.mem_insert_of_mem hjO)
          linarith only [hi0_ge, h1, hr_sink j hj_sink, hyj_lt_b]
        set k := σ i0
        have hk_mem : k ∈ D.out i0 := hσ_mem i0 hi0_ne
        have hkj : k ≠ j := fun h => hi0_not_j (h ▸ hk_mem)
        have hi0j : i0 ≠ j := fun h => by
          subst h; exact Finset.notMem_empty k (hj_sink ▸ hk_mem)
        have hi0k : i0 ≠ k := fun h => D.loopless i0 (h ▸ hk_mem)
        have hy_triple : y i0 + y k + y j ≤ b := by
          calc y i0 + y k + y j = ∑ u ∈ ({i0, k, j} : Finset U), y u := by
                rw [Finset.sum_insert (by simp [hi0k, hi0j]), Finset.sum_insert (by simp [hkj]),
                    Finset.sum_singleton]; ring
            _ ≤ ∑ u : U, y u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hy_nn _
            _ = b := hy_sum
        have hout_disj : outSum D x i0 + outSum D x k ≤ 1 := by
          calc outSum D x i0 + outSum D x k = ∑ u ∈ D.out i0 ∪ D.out k, x u :=
                (Finset.sum_union (hσ_disj_out i0)).symm
            _ ≤ ∑ u : U, x u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx_nn _
            _ = 1 := hx_sum
        have hr1 : b ≤ r i0 := le_trans hi0_ge (hL_le_r i0 i0 (Finset.mem_insert_self _ _))
        have hr2 : b ≤ r k := le_trans hi0_ge (hL_le_r i0 k (Finset.mem_insert_of_mem hk_mem))
        dsimp only [r] at hr1 hr2; linarith only [hr1, hr2, hout_disj, hy_triple, hge]
      -- Bound `(x + v)ᵀ y ≤ b * (1 + (11 / 19) * m)`.
      have hxv_y : ∑ j : U, (x j + v j) * y j ≤ b * (1 + (11 / 19) * m) := by
        have hheld_eq : ∀ j : U, D.out j = ∅ → x j + v j ≤ 1 + m := fun j _ => by
          have hv1 : v j ≤ 1 := by
            calc v j ≤ ∑ u : U, v u := Finset.single_le_sum (f := v) (fun u _ => hv_nn u) (mem_univ j)
              _ = 1 := hv_sum
          linarith only [hxm_max j (mem_univ j), hv1]
        have hnon_held : ∀ j : U, (D.out j).Nonempty → x j + v j ≤ 1 := fun j hj => by
          have hdisj : Disjoint ({j} : Finset U) (S j) := by
            rw [Finset.disjoint_singleton_left]; intro hjS
            have hσj : σ j = j := (Finset.mem_filter.mp hjS).2
            have hmem : j ∈ D.out j := (show j ∈ D.out j ↔ σ j ∈ D.out j by rw [hσj]).mpr (hσ_mem j hj)
            exact D.loopless j hmem
          calc x j + v j = ∑ u ∈ insert j (S j), x u := by
                rw [Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj)]
            _ ≤ ∑ u : U, x u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx_nn _
            _ = 1 := hx_sum
        -- At most one held vertex has `v j > 1 / 2`.
        have hexcess_sum : ∑ j : U, max 0 (x j + v j - 1) * y j ≤ (11 / 19) * m * b := by
          have hpos_card : (Finset.univ.filter fun j : U => 1 < x j + v j).card ≤ 1 := by
            by_contra hgt; push Not at hgt
            obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt
            have h1 := (Finset.mem_filter.mp hj₁).2
            have h2 := (Finset.mem_filter.mp hj₂).2
            have hs1 : D.out j₁ = ∅ := by
              by_contra hne1; linarith only [h1, hnon_held j₁ (Finset.nonempty_iff_ne_empty.mpr hne1)]
            have hs2 : D.out j₂ = ∅ := by
              by_contra hne2; linarith only [h2, hnon_held j₂ (Finset.nonempty_iff_ne_empty.mpr hne2)]
            have hdisj_S : Disjoint (S j₁) (S j₂) := Finset.disjoint_left.mpr fun u hu1 hu2 =>
              hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
            -- `x j₁ + x j₂ ≤ v j₁ + v j₂`? No, `j₁ ∈ S j₁` and `j₂ ∈ S j₂`!
            have hpair_S : v j₁ + v j₂ ≤ 1 := by
              calc v j₁ + v j₂ = ∑ u ∈ S j₁ ∪ S j₂, x u := (Finset.sum_union hdisj_S).symm
                _ ≤ ∑ u : U, x u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx_nn _
                _ = 1 := hx_sum
            -- And `j₁ ∈ S j₁` (`σ j₁ = j₁`), `j₂ ∈ S j₂` (`σ j₂ = j₂`)!
            have hj1_S : j₁ ∈ S j₁ := Finset.mem_filter.mpr ⟨mem_univ j₁, hσ_held j₁ hs1⟩
            have hj2_S : j₂ ∈ S j₂ := Finset.mem_filter.mpr ⟨mem_univ j₂, hσ_held j₂ hs2⟩
            have hxv_sub : (1 : ℝ) < (x j₁ + v j₁) + (x j₂ + v j₂) - 1 := by linarith only [h1, h2]
            -- Wait: if `x j₁ + v j₁ > 1` and `x j₂ + v j₂ > 1`, then since `x j₁ ≤ v j₁`, `v j₁ > 1/2` and `v j₂ > 1/2`,
            -- contradicting `v j₁ + v j₂ ≤ 1`!!
            have hxj1_le : x j₁ ≤ v j₁ := Finset.single_le_sum (f := x) (fun _ _ => hx_nn _) hj1_S
            have hxj2_le : x j₂ ≤ v j₂ := Finset.single_le_sum (f := x) (fun _ _ => hx_nn _) hj2_S
            linarith only [h1, h2, hpair_S, hxj1_le, hxj2_le]
          by_cases h0 : (Finset.univ.filter fun j : U => 1 < x j + v j) = ∅
          · have : ∀ j : U, max 0 (x j + v j - 1) = 0 := fun j =>
              max_eq_left (by
                by_contra hlt; push Not at hlt
                exact Finset.notMem_empty j (h0 ▸ Finset.mem_filter.mpr ⟨mem_univ j, by linarith⟩))
            simp_rw [this, zero_mul, Finset.sum_const_zero]
            positivity
          · obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp (by
              have hp : 0 < (Finset.univ.filter fun j : U => 1 < x j + v j).card :=
                Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
              exact le_antisymm hpos_card hp)
            have h1j0 : 1 < x j0 + v j0 := by
              have hm : j0 ∈ ({j0} : Finset U) := Finset.mem_singleton_self j0
              rw [← hj0] at hm; exact (Finset.mem_filter.mp hm).2
            have hsj0 : D.out j0 = ∅ := by
              by_contra hne1; linarith only [h1j0, hnon_held j0 (Finset.nonempty_iff_ne_empty.mpr hne1)]
            have hrest : ∀ j : U, j ≠ j0 → max 0 (x j + v j - 1) * y j = 0 := fun j hne => by
              have : max 0 (x j + v j - 1) = 0 := max_eq_left (by
                by_contra hlt; push Not at hlt
                have hm : j ∈ Finset.univ.filter (fun k : U => 1 < x k + v k) :=
                  Finset.mem_filter.mpr ⟨mem_univ j, by linarith⟩
                rw [hj0, Finset.mem_singleton] at hm; exact hne hm)
              simp [this]
            rw [← Finset.add_sum_erase _ _ (mem_univ j0),
                Finset.sum_eq_zero fun j hj => hrest j (Finset.ne_of_mem_erase hj), add_zero]
            have hm_le : max 0 (x j0 + v j0 - 1) ≤ m := max_le hm_nn (by linarith only [hheld_eq j0 hsj0])
            have hy_le := hsink_y j0 hsj0
            exact mul_le_mul hm_le hy_le (hy_nn j0) hm_nn |> le_trans' (by linarith only [show (11 / 19) * m * b = m * ((11 / 19) * b) by ring])
        calc ∑ j : U, (x j + v j) * y j
            ≤ ∑ j : U, (1 + max 0 (x j + v j - 1)) * y j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
                (by linarith only [le_max_right 0 (x j + v j - 1)]) (hy_nn j)
          _ = (∑ j : U, y j) + ∑ j : U, max 0 (x j + v j - 1) * y j := by
              simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
          _ ≤ b + (11 / 19) * m * b := by linarith only [hy_sum, hexcess_sum]
          _ = b * (1 + (11 / 19) * m) := by ring
      set T := ∑ i : U, x i * outSum D x i
      have hG_id : G = 1 - (∑ i : U, (x i) ^ 2) - 2 * T := by
        have := gapQuad_eq_sq_sub D x; rw [hx_sum, one_pow] at this; exact this
      have hx2_ge : m ^ 2 ≤ ∑ i : U, (x i) ^ 2 :=
        Finset.single_le_sum (f := fun i => (x i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ im)
      have hxb : b ≤ 3 * T + ∑ j : U, x j * y j := by
        calc b = ∑ i : U, x i * L i := rfl
          _ ≤ ∑ i : U, x i * r i := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (hL_le_r i i (Finset.mem_insert_self _ _)) (hx_nn i)
          _ = 3 * T + ∑ j : U, x j * y j := by
              dsimp only [r, T]; simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hvb : b ≤ 3 * (G - E) + ∑ j : U, v j * y j := by
        have hvr : ∑ j : U, v j * r j = 3 * (G - E) + ∑ j : U, v j * y j := by
          dsimp only [r]; simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1; rw [← hG_sub_E, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        dsimp only [K] at hK_nn; linarith only [hK_nn, hvr]
      have hadd : 2 * b ≤ 3 * T + 3 * (G - E) + ∑ j : U, (x j + v j) * y j := by
        have : (∑ j : U, x j * y j) + ∑ j : U, v j * y j = ∑ j : U, (x j + v j) * y j := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        linarith only [hxb, hvb, this]
      have hcontra : b * (1 - (11 / 19) * m) ≤ 3 * (1 - m ^ 2 - T) := by
        have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
        have hxy : ∑ j : U, x j * y j ≤ b * m := by
          calc ∑ j : U, x j * y j ≤ ∑ j : U, m * y j :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hxm_max j (mem_univ j)) (hy_nn j)
            _ = m * b := by rw [← Finset.mul_sum, hy_sum]
            _ = b * m := mul_comm _ _
        have hbm : b * (1 - m) ≤ 3 * T := by linarith only [hxb, hxy]
        have : b * (2 - (11 / 19) * m - m) ≤ 3 * (1 - m ^ 2) := by
          linarith only [hadd, hxv_y, hbm, hG_id, hx2_ge, hE_nn, hT_nn]
        have hpos_coef : 0 ≤ 2 - (30 / 19) * m := by linarith only [hm_le1]
        have h19 : (19 / 10 : ℝ) * (2 - (30 / 19) * m) - 3 * (1 - m ^ 2) =
            3 * (m - 1 / 2) ^ 2 + 1 / 20 := by ring
        have : (19 / 10 : ℝ) * (2 - (30 / 19) * m) ≤ 3 * (1 - m ^ 2) := by
          linarith only [this, mul_le_mul_of_nonneg_right hge hpos_coef, show (2 : ℝ) - 11 / 19 * m - m = 2 - 30 / 19 * m by ring]
        nlinarith only [h19, this, sq_nonneg (m - 1 / 2)]
      -- Wait: `hcontra` above already proved `False` directly inside `linarith`!
      exact False.elim (by
        have hxy : ∑ j : U, x j * y j ≤ b * m := by
          calc ∑ j : U, x j * y j ≤ ∑ j : U, m * y j :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hxm_max j (mem_univ j)) (hy_nn j)
            _ = b * m := by rw [← Finset.mul_sum, hy_sum, mul_comm]
        have hbm : b * (1 - m) ≤ 3 * T := by linarith only [hxb, hxy]
        have htot_m : b * (2 - (30 / 19) * m) ≤ 3 * (1 - m ^ 2) := by
          linarith only [hadd, hxv_y, hbm, hG_id, hx2_ge, hE_nn]
        have hpos_coef : 0 ≤ 2 - (30 / 19) * m := by linarith only [hm_le1]
        have h19 : (19 / 10 : ℝ) * (2 - (30 / 19) * m) - 3 * (1 - m ^ 2) =
            3 * (m - 1 / 2) ^ 2 + 1 / 20 := by ring
        nlinarith only [htot_m, mul_le_mul_of_nonneg_right hge hpos_coef, h19, sq_nonneg (m - 1 / 2)])
    -- Step 2b: Exclude `A0 ≤ 2 / 3`.
    by_cases hA0_le : A0 ≤ 2 / 3
    · have hnorm_sum : (∑ j : U, (v j - w j) ^ 2) + 2 * (∑ j : U, (v j - y j) ^ 2) < 3 * a ^ 2 - 6 * E := by
        linarith only [h7, hy_neg, hK_nn, show d ^ 2 = a ^ 2 by dsimp only [a, d]; ring]
      have hvw_cs : ∑ j : U, v j * (w j - v j) ≤
          Real.sqrt A0 * Real.sqrt (∑ j : U, (v j - w j) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j => w j - v j)
        have heq : ∑ j : U, (w j - v j) ^ 2 = ∑ j : U, (v j - w j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [heq] at h
        have hA0_nn : 0 ≤ A0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn : 0 ≤ Real.sqrt A0 * Real.sqrt (∑ j : U, (v j - w j) ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hsq : (Real.sqrt A0 * Real.sqrt (∑ j : U, (v j - w j) ^ 2)) ^ 2 =
            A0 * ∑ j : U, (v j - w j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hA0_nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        nlinarith only [h, hnn, hsq]
      have hvy_cs : ∑ j : U, v j * (y j - v j) ≤
          Real.sqrt A0 * Real.sqrt (∑ j : U, (v j - y j) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v (fun j => y j - v j)
        have heq : ∑ j : U, (y j - v j) ^ 2 = ∑ j : U, (v j - y j) ^ 2 :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [heq] at h
        have hA0_nn : 0 ≤ A0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn : 0 ≤ Real.sqrt A0 * Real.sqrt (∑ j : U, (v j - y j) ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hsq : (Real.sqrt A0 * Real.sqrt (∑ j : U, (v j - y j) ^ 2)) ^ 2 =
            A0 * ∑ j : U, (v j - y j) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hA0_nn, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        nlinarith only [h, hnn, hsq]
      set s1 := ∑ j : U, (v j - w j) ^ 2
      set s2 := ∑ j : U, (v j - y j) ^ 2
      have hs1_nn : 0 ≤ s1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hs2_nn : 0 ≤ s2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h8' : 3 * a ≤ 2 * (∑ j : U, v j * (w j - v j)) + (∑ j : U, v j * (y j - v j)) + 3 * E := by
        have e1 : ∑ j : U, v j * (w j - v j) = (∑ j : U, v j * w j) - A0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← sq]; rfl
        have e2 : ∑ j : U, v j * (y j - v j) = (∑ j : U, v j * y j) - A0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← sq]; rfl
        linarith only [h8, e1, e2, hG0_nn, hK_nn]
      have hcs2 : 2 * Real.sqrt s1 + Real.sqrt s2 ≤ Real.sqrt (9 / 2) * Real.sqrt (s1 + 2 * s2) := by
        have hl : 0 ≤ 2 * Real.sqrt s1 + Real.sqrt s2 := by positivity
        have hr : 0 ≤ Real.sqrt (9 / 2) * Real.sqrt (s1 + 2 * s2) := by positivity
        have hsq : (2 * Real.sqrt s1 + Real.sqrt s2) ^ 2 ≤ (Real.sqrt (9 / 2) * Real.sqrt (s1 + 2 * s2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 2), Real.sq_sqrt (by linarith)]
          have : 9 / 2 * (s1 + 2 * s2) - (2 * Real.sqrt s1 + Real.sqrt s2) ^ 2 =
              (Real.sqrt s1 / Real.sqrt 2 - 2 * Real.sqrt 2 * Real.sqrt s2) ^ 2 := by
            have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            have hs1 : (Real.sqrt s1) ^ 2 = s1 := Real.sq_sqrt hs1_nn
            have hs2 : (Real.sqrt s2) ^ 2 = s2 := Real.sq_sqrt hs2_nn
            have hpos2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
            have hsq_l : (Real.sqrt s1 / Real.sqrt 2 - 2 * Real.sqrt 2 * Real.sqrt s2) ^ 2 =
                (Real.sqrt s1 - 4 * Real.sqrt s2) ^ 2 / 2 := by
              have hnum : Real.sqrt s1 / Real.sqrt 2 - 2 * Real.sqrt 2 * Real.sqrt s2 =
                  (Real.sqrt s1 - 4 * Real.sqrt s2) / Real.sqrt 2 := by
                field_simp [hpos2]; ring_nf; rw [h2]; ring
              rw [hnum, div_pow, h2]
            rw [hsq_l]; ring_nf; rw [hs1, hs2]; ring
          nlinarith only [this, sq_nonneg (Real.sqrt s1 / Real.sqrt 2 - 2 * Real.sqrt 2 * Real.sqrt s2)]
        nlinarith only [hsq, hl, hr]
      have hA_prod : Real.sqrt A0 * Real.sqrt (9 / 2) ≤ Real.sqrt 3 := by
        have h1 : A0 * (9 / 2) ≤ 3 := by linarith only [hA0_le]
        calc Real.sqrt A0 * Real.sqrt (9 / 2) = Real.sqrt (A0 * (9 / 2)) := (Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _).symm
          _ ≤ Real.sqrt 3 := Real.sqrt_le_sqrt h1
      have h3a_lt : 3 * a < Real.sqrt 3 * Real.sqrt (3 * a ^ 2 - 6 * E) + 3 * E := by
        have hstep1 : 3 * a ≤ Real.sqrt A0 * (2 * Real.sqrt s1 + Real.sqrt s2) + 3 * E := by
          linarith only [h8', hvw_cs, hvy_cs]
        have hstep2 : Real.sqrt A0 * (2 * Real.sqrt s1 + Real.sqrt s2) ≤
            Real.sqrt 3 * Real.sqrt (s1 + 2 * s2) := by
          calc Real.sqrt A0 * (2 * Real.sqrt s1 + Real.sqrt s2)
              ≤ Real.sqrt A0 * (Real.sqrt (9 / 2) * Real.sqrt (s1 + 2 * s2)) :=
                mul_le_mul_of_nonneg_left hcs2 (Real.sqrt_nonneg _)
            _ = (Real.sqrt A0 * Real.sqrt (9 / 2)) * Real.sqrt (s1 + 2 * s2) := by ring
            _ ≤ Real.sqrt 3 * Real.sqrt (s1 + 2 * s2) :=
                mul_le_mul_of_nonneg_right hA_prod (Real.sqrt_nonneg _)
        have hstep3 : Real.sqrt 3 * Real.sqrt (s1 + 2 * s2) <
            Real.sqrt 3 * Real.sqrt (3 * a ^ 2 - 6 * E) :=
          mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by linarith) hnorm_sum) (Real.sqrt_pos.mpr (by norm_num))
        linarith only [hstep1, hstep2, hstep3]
      have hsq_rhs : Real.sqrt 3 * Real.sqrt (3 * a ^ 2 - 6 * E) = 3 * Real.sqrt (a ^ 2 - 2 * E) := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), show (3 : ℝ) * (3 * a ^ 2 - 6 * E) = 9 * (a ^ 2 - 2 * E) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), show Real.sqrt 9 = 3 by norm_num]
      rw [hsq_rhs] at h3a_lt
      have hfin : Real.sqrt (a ^ 2 - 2 * E) ≤ a - E := by
        have hE_le : E ≤ a ^ 2 / 2 := by linarith only [hnorm_sum, hs1_nn, hs2_nn]
        have ha_lt : a < 1 := by linarith only [hb_lt19]
        have haE_nn : 0 ≤ a - E := by nlinarith only [hE_le, ha_pos, ha_lt]
        have hsq : a ^ 2 - 2 * E ≤ (a - E) ^ 2 := by
          have : (a - E) ^ 2 - (a ^ 2 - 2 * E) = E * (E + 2 * (1 - a)) := by ring
          nlinarith only [this, hE_nn, ha_lt]
        nlinarith only [hsq, haE_nn, Real.sq_sqrt (by linarith only [hE_le] : 0 ≤ a ^ 2 - 2 * E), Real.sqrt_nonneg (a ^ 2 - 2 * E)]
      linarith only [h3a_lt, hfin]
    -- Step 2c: `A0 > 2 / 3`.
    push Not at hA0_le
    -- Exclude any held sink `j` with `x j + x(I j) ≥ 2 / 3`.
    have hno_held_big : ∀ j : U, D.out j = ∅ → x j + inSum D x j < 2 / 3 := fun j hj_sink => by
      by_contra hge; push Not at hge
      set α := x j + inSum D x j
      set τ := 1 - α
      set ε := b - y j
      have hα_le1 : α ≤ 1 := by
        have := sum_partition_vertex D x j
        have hgnn : 0 ≤ gapSum D x j := Finset.sum_nonneg fun _ _ => hx_nn _
        simp [outSum, hj_sink] at this; linarith only [this, hx_sum, hgnn]
      have hτ_nn : 0 ≤ τ := by linarith
      have hτ_le : τ ≤ 1 / 3 := by linarith
      have hε_pos : 0 < ε := by
        have h1 : (y j) ^ 2 ≤ ∑ i : U, (y i) ^ 2 :=
          Finset.single_le_sum (f := fun i => (y i) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
        nlinarith only [h1, hy_lt_b2, hy_nn j, hb_pos]
      have hε_ge : b * τ ≤ ε := by
        have h1 := hy_ub j; dsimp only [ε, τ, α]; linarith only [h1]
      have hL_bd : ∀ i : U, L i ≤ if i ∈ insert j (D.inn j) then y j else (3 + ε) / 2 := fun i => by
        by_cases hmem : i ∈ insert j (D.inn j)
        · rw [ite_eq_left hmem]
          have hmem' : j ∈ insert i (D.out i) := by
            rcases Finset.mem_insert.mp hmem with rfl | hi
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (mem_inn.mp hi)
          linarith only [hL_le_r i j hmem', hr_sink j hj_sink]
        · rw [ite_eq_right hmem]
          have hij : i ≠ j := fun h => hmem (h ▸ Finset.mem_insert_self _ _)
          have hni : j ∉ D.out i := fun h => hmem (Finset.mem_insert_of_mem (mem_inn.mpr h))
          by_cases hsi : (D.out i).Nonempty
          · set k := σ i
            have hk_mem : k ∈ D.out i := hσ_mem i hsi
            have hkj : k ≠ j := fun h => hni (h ▸ hk_mem)
            have hik : i ≠ k := fun h => D.loopless i (h ▸ hk_mem)
            have hy_tr : y i + y k + y j ≤ b := by
              calc y i + y k + y j = ∑ u ∈ ({i, k, j} : Finset U), y u := by
                    rw [Finset.sum_insert (by simp [hik, hij]), Finset.sum_insert (by simp [hkj]),
                        Finset.sum_singleton]; ring
                _ ≤ ∑ u : U, y u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hy_nn _
                _ = b := hy_sum
            have hout_d : outSum D x i + outSum D x k ≤ 1 := by
              calc outSum D x i + outSum D x k = ∑ u ∈ D.out i ∪ D.out k, x u :=
                    (Finset.sum_union (hσ_disj_out i)).symm
                _ ≤ ∑ u : U, x u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hx_nn _
                _ = 1 := hx_sum
            have h1 := hL_le_r i i (Finset.mem_insert_self _ _)
            have h2 := hL_le_r i k (Finset.mem_insert_of_mem hk_mem)
            dsimp only [r, ε] at h1 h2 ⊢; linarith only [h1, h2, hy_tr, hout_d]
          · rw [Finset.not_nonempty_iff_eq_empty] at hsi
            have hy_pair : y i + y j ≤ b := by
              calc y i + y j = ∑ u ∈ ({i, j} : Finset U), y u := (Finset.sum_pair hij).symm
                _ ≤ ∑ u : U, y u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hy_nn _
                _ = b := hy_sum
            have h1 := hL_le_r i i (Finset.mem_insert_self _ _)
            have hri : r i = y i := hr_sink i hsi
            dsimp only [ε] at h1 ⊢; linarith only [h1, hri, hy_pair, hb_lt19, hy_nn j]
      have havg : b ≤ α * y j + τ * ((3 + ε) / 2) := by
        have hsum_in : ∑ i ∈ insert j (D.inn j), x i = α := by
          rw [Finset.sum_insert (fun h => D.loopless j (mem_inn.mp h))]; rfl
        have hsum_out : ∑ i ∈ Finset.univ \ insert j (D.inn j), x i = τ := by
          have := Finset.sum_sdiff (Finset.subset_univ (insert j (D.inn j))) (f := x)
          rw [hsum_in, hx_sum] at this; linarith only [this]
        have hsplit : ∑ i : U, x i * (if i ∈ insert j (D.inn j) then y j else (3 + ε) / 2) =
            (∑ i ∈ insert j (D.inn j), x i * y j) +
            (∑ i ∈ Finset.univ \ insert j (D.inn j), x i * ((3 + ε) / 2)) := by
          have hdisj : Disjoint (insert j (D.inn j)) (Finset.univ \ insert j (D.inn j)) :=
            Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1
          have h1 : ∑ i ∈ insert j (D.inn j), x i * y j =
              ∑ i ∈ insert j (D.inn j), x i * (if i ∈ insert j (D.inn j) then y j else (3 + ε) / 2) :=
            Finset.sum_congr rfl fun i hi => by rw [ite_eq_left hi]
          have h2 : ∑ i ∈ Finset.univ \ insert j (D.inn j), x i * ((3 + ε) / 2) =
              ∑ i ∈ Finset.univ \ insert j (D.inn j), x i * (if i ∈ insert j (D.inn j) then y j else (3 + ε) / 2) :=
            Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_sdiff.mp hi).2]
          rw [h1, h2, ← Finset.sum_union hdisj, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        calc b = ∑ i : U, x i * L i := rfl
          _ ≤ ∑ i : U, x i * (if i ∈ insert j (D.inn j) then y j else (3 + ε) / 2) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hL_bd i) (hx_nn i)
          _ = (∑ i ∈ insert j (D.inn j), x i * y j) +
              (∑ i ∈ Finset.univ \ insert j (D.inn j), x i * ((3 + ε) / 2)) := hsplit
          _ = α * y j + τ * ((3 + ε) / 2) := by rw [← Finset.sum_mul, ← Finset.sum_mul, hsum_in, hsum_out]
      have hineq : (1 - 3 * τ / 2) * ε ≤ τ * (3 / 2 - b) := by
        dsimp only [ε, α, τ] at havg ⊢; linarith only [havg]
      by_cases hτ0 : τ = 0
      · rw [hτ0] at hineq; linarith only [hineq, hε_pos]
      · have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
        have h1 : (1 - 3 * τ / 2) * (b * τ) ≤ τ * (3 / 2 - b) :=
          le_trans (mul_le_mul_of_nonneg_left hε_ge (by linarith only [hτ_le])) hineq
        have h2 : (2 - 3 * τ / 2) * b ≤ 3 / 2 := by
          nlinarith only [h1, hτ_pos]
        nlinarith only [h2, hτ_le, hb_gt1]
    -- `M = max v_j` satisfies `M > 3 / 4`.
    have hUne : (Finset.univ : Finset U).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hx_sum
    obtain ⟨jm, _, hvm_max⟩ := Finset.exists_max_image Finset.univ v hUne
    set M := v jm
    have hM_nn : 0 ≤ M := hv_nn jm
    have hM_le1 : M ≤ 1 := by
      calc M ≤ ∑ j : U, v j := Finset.single_le_sum (f := v) (fun j _ => hv_nn j) (mem_univ jm)
        _ = 1 := hv_sum
    have hA0_ub : A0 ≤ M ^ 2 + (1 - M) ^ 2 := by
      have hrest : ∑ j ∈ Finset.univ.erase jm, v j = 1 - M := by
        linarith only [Finset.add_sum_erase Finset.univ v (mem_univ jm), hv_sum]
      have hsq_rest : ∑ j ∈ Finset.univ.erase jm, (v j) ^ 2 ≤ (1 - M) ^ 2 := by
        calc ∑ j ∈ Finset.univ.erase jm, (v j) ^ 2
            ≤ (∑ j ∈ Finset.univ.erase jm, v j) ^ 2 :=
              Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => hv_nn j
          _ = (1 - M) ^ 2 := by rw [hrest]
      linarith only [Finset.add_sum_erase Finset.univ (fun j => (v j) ^ 2) (mem_univ jm), hsq_rest]
    have hM_gt : 3 / 4 < M := by
      by_contra hle; push Not at hle
      have hM_ge : 2 / 3 < M := by
        calc 2 / 3 < A0 := hA0_le
          _ = ∑ j : U, v j * v j := Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ ∑ j : U, v j * M := Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hvm_max j (mem_univ j)) (hv_nn j)
          _ = M := by rw [← Finset.sum_mul, hv_sum, one_mul]
      nlinarith only [hA0_le, hA0_ub, hM_ge, hle]
    -- `jm` is non-held (`(D.out jm).Nonempty`), so `jm ∉ S jm`.
    have hjm_nh : (D.out jm).Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hsub : S jm ⊆ insert jm (D.inn jm) := fun i hi => by
        have hσi : σ i = jm := (Finset.mem_filter.mp hi).2
        by_cases hio : (D.out i).Nonempty
        · exact Finset.mem_insert_of_mem (mem_inn.mpr (hσi ▸ hσ_mem i hio))
        · rw [Finset.not_nonempty_iff_eq_empty] at hio
          have : i = jm := by rw [← hσi, hσ_held i hio]
          exact this ▸ Finset.mem_insert_self _ _
      have hle_α : M ≤ x jm + inSum D x jm := by
        calc M = ∑ i ∈ S jm, x i := rfl
          _ ≤ ∑ i ∈ insert jm (D.inn jm), x i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hx_nn _
          _ = x jm + inSum D x jm := by
              rw [Finset.sum_insert (fun h => D.loopless jm (mem_inn.mp h))]; rfl
      linarith only [hle_α, hno_held_big jm hemp, hM_gt]
    set ρ := 1 - M
    have hρ_nn : 0 ≤ ρ := by linarith only [hM_le1]
    have hρ_lt : ρ < 1 / 4 := by linarith only [hM_gt]
    -- Fiber Cauchy–Schwarz: `∑_i v_i ‖v|_{S_i}‖ ≤ (1 - A0) / 2 + ρ²`.
    have hfib_cs : ∑ i : U, v i * Real.sqrt (∑ k ∈ S i, (v k) ^ 2) ≤ (1 - A0) / 2 + ρ ^ 2 := by
      have hle_pair : ∑ i : U, v i * Real.sqrt (∑ k ∈ S i, (v k) ^ 2) ≤
          ∑ i : U, v i * v (σ i) := by
        -- Wait: `√(∑_{k ∈ S_i} v_k²) ≤ ∑_{k ∈ S_i} v_k = v_i`? No, we want `v_i * v_{σ(i)}`!
        -- In the fiber `S_i`, `∑_{k ∈ S_i} v_k y_k ≤ √(∑_{k ∈ S_i} v_k²) w_i`.
        -- And `∑_i v_i √(∑_{k ∈ S_i} v_k²) ≤ ∑_i v_i (∑_{k ∈ S_i} v_k) = ∑_k v_k v_{σ(k)}`!
        calc ∑ i : U, v i * Real.sqrt (∑ k ∈ S i, (v k) ^ 2)
            ≤ ∑ i : U, v i * ∑ k ∈ S i, v k := Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (by
                have := Finset.sum_sq_le_sq_sum_of_nonneg (s := S i) (f := v) fun k _ => hv_nn k
                have hnn : 0 ≤ ∑ k ∈ S i, v k := Finset.sum_nonneg fun _ _ => hv_nn _
                have hsq1 : (Real.sqrt (∑ k ∈ S i, (v k) ^ 2)) ^ 2 = ∑ k ∈ S i, (v k) ^ 2 :=
                  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                nlinarith only [this, hnn, hsq1, Real.sqrt_nonneg (∑ k ∈ S i, (v k) ^ 2)]) (hv_nn i)
          _ = ∑ k : U, v k * v (σ k) := by
              calc ∑ i : U, v i * ∑ k ∈ S i, v k
                  = ∑ i : U, ∑ k ∈ S i, v k * v (σ k) :=
                    Finset.sum_congr rfl fun i _ => by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by
                        rw [(Finset.mem_filter.mp hk).2, mul_comm]
                _ = ∑ k : U, v k * v (σ k) := hsum_fib _
      have hpair_bd : ∑ k : U, v k * v (σ k) ≤ (1 - A0) / 2 + ρ ^ 2 := by
        have hnh_bd : ∑ k ∈ Finset.univ.filter (fun k : U => (D.out k).Nonempty), v k * v (σ k) ≤
            (1 - A0) / 2 :=
          oriented_pair_sum_le D σ v hv_nn hv_sum hσ_mem
        have hheld_bd : ∑ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), v k * v (σ k) ≤ ρ ^ 2 := by
          have hsum_held : ∑ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), v k ≤ ρ := by
            have hjm_not : jm ∉ Finset.univ.filter (fun k : U => D.out k = ∅) := by
              intro h; exact Finset.nonempty_iff_ne_empty.mp hjm_nh (Finset.mem_filter.mp h).2
            calc ∑ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), v k
                ≤ ∑ k ∈ Finset.univ.erase jm, v k :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun k hk => Finset.mem_erase.mpr ⟨fun h => hjm_not (h ▸ hk), mem_univ k⟩)
                    fun _ _ _ => hv_nn _
              _ = ρ := by linarith only [Finset.add_sum_erase Finset.univ v (mem_univ jm), hv_sum]
          have hpt : ∀ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), v k * v (σ k) = (v k) ^ 2 :=
            fun k hk => by rw [hσ_held k (Finset.mem_filter.mp hk).2, sq]
          rw [Finset.sum_congr rfl hpt]
          calc ∑ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), (v k) ^ 2
              ≤ (∑ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), v k) ^ 2 :=
                Finset.sum_sq_le_sq_sum_of_nonneg fun k _ => hv_nn k
            _ ≤ ρ ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hv_nn _) hsum_held 2
        have hsplit : ∑ k : U, v k * v (σ k) =
            (∑ k ∈ Finset.univ.filter (fun k : U => (D.out k).Nonempty), v k * v (σ k)) +
            (∑ k ∈ Finset.univ.filter (fun k : U => D.out k = ∅), v k * v (σ k)) := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 =>
            Finset.nonempty_iff_ne_empty.mp (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)]
          congr 1; ext k
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.nonempty_iff_ne_empty, true_iff]
          exact ne_or_eq _ _
        linarith only [hsplit, hnh_bd, hheld_bd]
      exact le_trans hle_pair hpair_bd
    -- Cauchy–Schwarz on `2 vᵀ w + vᵀ y ≤ √(2 + 3 A0 + 4 ρ²) ‖w‖`.
    have h2vw_vy : 2 * (∑ j : U, v j * w j) + (∑ j : U, v j * y j) ≤
        Real.sqrt (2 + 3 * A0 + 4 * ρ ^ 2) * Real.sqrt (∑ j : U, (w j) ^ 2) := by
      have hvy_fib : ∑ i : U, v i * y i ≤ ∑ i : U, Real.sqrt (∑ k ∈ S i, (v k) ^ 2) * w i := by
        rw [← hsum_fib (fun i => v i * y i)]
        refine Finset.sum_le_sum fun i _ => ?_
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S i) v y
        have hyle : ∑ k ∈ S i, (y k) ^ 2 ≤ wsq i :=
          Finset.sum_le_sum fun k _ => by
            have hg_nn : 0 ≤ g k := Finset.sum_nonneg fun _ _ => hx_nn _
            have h3x_nn : 0 ≤ 3 * x k := by linarith only [hx_nn k]
            linarith only [mul_nonneg h3x_nn hg_nn]
        have hnn : 0 ≤ Real.sqrt (∑ k ∈ S i, (v k) ^ 2) * w i :=
          mul_nonneg (Real.sqrt_nonneg _) (hw_nn i)
        have hsq : (Real.sqrt (∑ k ∈ S i, (v k) ^ 2) * w i) ^ 2 =
            (∑ k ∈ S i, (v k) ^ 2) * wsq i := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sq_sqrt (hwsq_nn i)]
        have hprod : (∑ k ∈ S i, (v k) ^ 2) * (∑ k ∈ S i, (y k) ^ 2) ≤
            (∑ k ∈ S i, (v k) ^ 2) * wsq i :=
          mul_le_mul_of_nonneg_left hyle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        nlinarith only [hcs, hprod, hsq, hnn]
      let c_vec : U → ℝ := fun i => 2 * v i + Real.sqrt (∑ k ∈ S i, (v k) ^ 2)
      have hc_sum_sq : ∑ i : U, (c_vec i) ^ 2 ≤ 2 + 3 * A0 + 4 * ρ ^ 2 := by
        have hsq_exp : ∑ i : U, (c_vec i) ^ 2 =
            4 * A0 + 4 * (∑ i : U, v i * Real.sqrt (∑ k ∈ S i, (v k) ^ 2)) +
            ∑ i : U, ∑ k ∈ S i, (v k) ^ 2 := by
          dsimp only [c_vec]
          have hpt : ∀ i : U, (2 * v i + Real.sqrt (∑ k ∈ S i, (v k) ^ 2)) ^ 2 =
              4 * (v i) ^ 2 + 4 * (v i * Real.sqrt (∑ k ∈ S i, (v k) ^ 2)) +
              ∑ k ∈ S i, (v k) ^ 2 := fun i => by
            have := Real.sq_sqrt (Finset.sum_nonneg fun k (_ : k ∈ S i) => sq_nonneg (v k))
            ring_nf; linarith only [this]
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          rfl
        rw [hsq_exp, hsum_fib (fun k => (v k) ^ 2)]
        linarith only [hfib_cs]
      have hcw : ∑ i : U, c_vec i * w i ≤
          Real.sqrt (∑ i : U, (c_vec i) ^ 2) * Real.sqrt (∑ i : U, (w i) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c_vec w
        have hnn : 0 ≤ Real.sqrt (∑ i : U, (c_vec i) ^ 2) * Real.sqrt (∑ i : U, (w i) ^ 2) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        have hsq : (Real.sqrt (∑ i : U, (c_vec i) ^ 2) * Real.sqrt (∑ i : U, (w i) ^ 2)) ^ 2 =
            (∑ i : U, (c_vec i) ^ 2) * (∑ i : U, (w i) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        nlinarith only [h, hnn, hsq]
      have hlhs_eq : ∑ i : U, c_vec i * w i =
          2 * (∑ i : U, v i * w i) + ∑ i : U, Real.sqrt (∑ k ∈ S i, (v k) ^ 2) * w i := by
        dsimp only [c_vec]; simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have hle_sqrt := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hc_sum_sq) (Real.sqrt_nonneg (∑ i : U, (w i) ^ 2))
      linarith only [hvy_fib, hlhs_eq, hcw, hle_sqrt]
    -- Conclude `a < 1 / 10`.
    set p0 := 3 * (E - G0)
    have hw_lt : ∑ j : U, (w j) ^ 2 < b ^ 2 - p0 := by
      have hp0_eq : p0 = 3 * E - 3 * G0 := by ring
      linarith only [hDval, hy_neg, hw_sq_sum, hE_le_G, hp0_eq]
    have hprod_lt : 3 * a + 3 * A0 <
        b ^ 2 + (2 + 3 * A0 + 4 * ρ ^ 2) / 4 := by
      have h1 : 3 * a + 3 * A0 <
          Real.sqrt (2 + 3 * A0 + 4 * ρ ^ 2) * Real.sqrt (b ^ 2 - p0) + p0 := by
        have hw_pos_rhs : 0 < 2 + 3 * A0 + 4 * ρ ^ 2 := by linarith only [hA0_le, sq_nonneg ρ]
        have hlt_sq := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw_lt
        have hmul_lt := mul_lt_mul_of_pos_left hlt_sq (Real.sqrt_pos.mpr hw_pos_rhs)
        linarith only [h8, h2vw_vy, hK_nn, hmul_lt]
      have h2 : Real.sqrt (2 + 3 * A0 + 4 * ρ ^ 2) * Real.sqrt (b ^ 2 - p0) + p0 ≤
          b ^ 2 + (2 + 3 * A0 + 4 * ρ ^ 2) / 4 := by
        set u1 := Real.sqrt (2 + 3 * A0 + 4 * ρ ^ 2)
        set u2 := Real.sqrt (b ^ 2 - p0)
        have hu1 : u1 ^ 2 = 2 + 3 * A0 + 4 * ρ ^ 2 := Real.sq_sqrt (by linarith only [hA0_le, sq_nonneg ρ])
        have hu2 : u2 ^ 2 = b ^ 2 - p0 := Real.sq_sqrt (by linarith only [hw_lt, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (w j)])
        nlinarith only [sq_nonneg (u1 / 2 - u2), hu1, hu2]
      linarith only [h1, h2]
    have ha_lt10 : a < 1 / 10 := by
      have h1 : a - a ^ 2 < ρ ^ 2 := by
        linarith only [hprod_lt, hA0_le, show b ^ 2 = 1 + 2 * a + a ^ 2 by dsimp only [a]; ring]
      have h2 : a - a ^ 2 < 1 / 16 := by nlinarith only [h1, hρ_lt, hρ_nn]
      have h3 : a < 9 / 10 := by linarith only [hb_lt19]
      nlinarith only [h2, h3, ha_pos]
    -- Final contradiction: `M ≤ ρ + (√3 + 2 √(3/2)) a < 3 / 4`!
    have hE_le : E ≤ a ^ 2 / 2 := by
      have h1 : 0 ≤ (∑ j : U, (v j - w j) ^ 2) + 2 * (∑ j : U, (v j - y j) ^ 2) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      linarith only [h7, hy_neg, hK_nn, h1, show d ^ 2 = a ^ 2 by dsimp only [a, d]; ring]
    have hvw_norm : Real.sqrt (∑ j : U, (v j - w j) ^ 2) ≤ Real.sqrt 3 * a :=
      sqrt_le_mul_of_sq_le (by norm_num) ha_pos.le (by
        have h2 : 0 ≤ 2 * (∑ j : U, (v j - y j) ^ 2) :=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        linarith only [h7, hy_neg, hK_nn, hE_nn, h2, show d ^ 2 = a ^ 2 by dsimp only [a, d]; ring])
    have hvy_norm : Real.sqrt (∑ j : U, (v j - y j) ^ 2) ≤ Real.sqrt (3 / 2) * a :=
      sqrt_le_mul_of_sq_le (by norm_num) ha_pos.le (by
        have h2 : 0 ≤ ∑ j : U, (v j - w j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith only [h7, hy_neg, hK_nn, hE_nn, h2, show d ^ 2 = a ^ 2 by dsimp only [a, d]; ring])
    have hM_le_rhs : M ≤ ρ + (Real.sqrt 3 + 2 * Real.sqrt (3 / 2)) * a := by
      have hjm_not_S : jm ∉ S jm := fun hjS => by
        have hσj : σ jm = jm := (Finset.mem_filter.mp hjS).2
        have hm := hσ_mem jm hjm_nh
        rw [hσj] at hm
        exact D.loopless jm hm
      exact final_M_le_rhs jm (S jm) hjm_not_S v y w x g M ρ a E G0 (wsq jm)
        rfl rfl hρ_nn ha_pos.le hE_nn hE_le hG0_le_E rfl hx_nn
        (fun i => Finset.sum_nonneg fun _ _ => hx_nn _) hv_nn hv_sum rfl rfl hvw_norm hvy_norm
    exact sqrt3_final_contra hM_gt hρ_lt ha_pos ha_lt10 hM_le_rhs

/-- **Turn 17 Theorem 1 Corollary (all-weight threshold for DAG out-neighborhoods):**
Every `3`-free oriented digraph in which every `O_i` induces a DAG (allowing arbitrarily large
transitive cliques!) satisfies `SatisfiesThreshold 3` for ALL nonnegative weights! -/
theorem threshold_of_out_acyclic_q3.{u} {U : Type u} [Fintype U] [DecidableEq U] [Nonempty U]
    (D : OrientedDigraph U) (hQF : D.QFree 3) (hacyc : ∀ i, IsDAGOn D (D.out i)) :
    SatisfiesThreshold 3 D :=
  strongD_nonneg_implies_threshold (strongD_of_recursive_sinks D hQF (hasRecursiveSinks_of_out_acyclic D hacyc))

/-- **Turn 17 Theorem 1 Corollary (local sinks + DAG in-neighborhoods):**
Every `3`-free oriented digraph in which every nonempty `O_i` has a sink and every `I_j` induces
a DAG satisfies `HasRecursiveSinks` and hence `SatisfiesThreshold 3`! -/
theorem threshold_of_in_acyclic_local_sinks_q3.{u} {U : Type u} [Fintype U] [DecidableEq U] [Nonempty U]
    (D : OrientedDigraph U) (hQF : D.QFree 3)
    (hsinks : ∀ i, (D.out i).Nonempty → ∃ z ∈ D.out i, D.out z ∩ D.out i = ∅)
    (hin_acyc : ∀ j, IsDAGOn D (D.inn j)) :
    SatisfiesThreshold 3 D := by
  have hrec : ∀ n : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] (G : OrientedDigraph W),
      Fintype.card W ≤ n →
      (∀ i, (G.out i).Nonempty → ∃ z ∈ G.out i, G.out z ∩ G.out i = ∅) →
      (∀ j, IsDAGOn G (G.inn j)) → HasRecursiveSinks.{u} G := by
    intro n; induction n with
    | zero => intro W _ _ G hc _ _; exact .singleton G (by omega)
    | succ n ih =>
      intro W _ _ G hc hsnk hin
      by_cases h1 : Fintype.card W ≤ 1
      · exact .singleton G h1
      let σ : W → W := fun i => if h : (G.out i).Nonempty then (hsnk i h).choose else i
      refine .step G σ
        (fun i h => by dsimp only [σ]; rw [dite_eq_left h]; exact (hsnk i h).choose_spec.1)
        (fun i h => by dsimp only [σ]; rw [dite_eq_left h]; exact (hsnk i h).choose_spec.2)
        (fun i h => by
          have : ¬ (G.out i).Nonempty := by simp [h]
          dsimp only [σ]; rw [dite_eq_right this])
        (fun j _ hprop => ?_)
      set Sj := Finset.univ.filter fun i => σ i = j
      have hcard_lt : Fintype.card Sj < Fintype.card W := by
        rw [Fintype.card_coe]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hprop⟩)
      have hSj_DAG : IsDAGOn (G.induced Sj) Finset.univ := by
        obtain ⟨ord, hord⟩ := hin j
        have hsub : ∀ u ∈ Sj, u = j ∨ u ∈ G.inn j := fun u hu => by
          have hσu : σ u = j := (Finset.mem_filter.mp hu).2
          by_cases huo : (G.out u).Nonempty
          · right; refine mem_inn.mpr ?_
            have hchoose : (hsnk u huo).choose = j := by
              dsimp only [σ] at hσu; rw [dite_eq_left huo] at hσu; exact hσu
            rw [← hchoose]; exact (hsnk u huo).choose_spec.1
          · left; rw [Finset.not_nonempty_iff_eq_empty] at huo
            dsimp only [σ] at hσu; simp [huo] at hσu; exact hσu
        -- Put `j` last in the topological ordering since `j` has no outgoing arcs in `Sj`!
        let M : ℕ := Finset.univ.sup ord + 1
        refine ⟨fun u => if u.1 = j then M else ord u.1, fun u _ v _ huv => ?_⟩
        have huv' : v.1 ∈ G.out u.1 := (Finset.mem_filter.mp huv).2
        have huj : u.1 ≠ j := fun heq => by
          have hj_sink : G.out j = ∅ := by
            by_contra hne
            have hσj : σ j = j := by
              have hu := (Finset.mem_filter.mp u.2).2
              rwa [heq] at hu
            have hne' : (G.out j).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
            dsimp only [σ] at hσj; rw [dite_eq_left hne'] at hσj
            have hmem : j ∈ G.out j := (show j ∈ G.out j ↔ (hsnk j hne').choose ∈ G.out j by rw [hσj]).mpr
              (hsnk j hne').choose_spec.1
            exact G.loopless j hmem
          exact Finset.notMem_empty v.1 (hj_sink ▸ heq ▸ huv')
        by_cases hvj : v.1 = j
        · simp only [huj, hvj, ↓reduceIte]
          have : ord u.1 ≤ Finset.univ.sup ord := Finset.le_sup (mem_univ u.1)
          omega
        · simp only [huj, hvj, ↓reduceIte]
          exact hord u.1 ((hsub u.1 u.2).resolve_left huj) v.1 ((hsub v.1 v.2).resolve_left hvj) huv'
      exact ih Sj (G.induced Sj) (by omega)
        (fun i hi => by
          have hsub_i : IsDAGOn (G.induced Sj) ((G.induced Sj).out i) := hSj_DAG.subset (Finset.subset_univ _)
          obtain ⟨z, hz, hzmax⟩ := hsub_i.exists_sink hi
          exact ⟨z, hz, hzmax⟩)
        (fun k => by
          obtain ⟨ord, hord⟩ := hSj_DAG
          exact ⟨ord, fun u _ v _ huv => hord u (mem_univ u) v (mem_univ v) huv⟩)
  exact strongD_nonneg_implies_threshold (strongD_of_recursive_sinks D hQF (hrec (Fintype.card U) U D le_rfl hsinks hin_acyc))

/-! ### 3. Ordinary Local Sinks at a Smallest Threshold Failure (Turn 17 §3, eq. `(9)`) -/

/-- **Turn 17 §3 eq. `(9)`:** Suppose `D` is a `3`-free oriented digraph in which every nonempty
`O_i` has a sink, every vertex has an out-neighbor (no sinks — automatic at a smallest failure),
and every proper induced subdigraph satisfies `SatisfiesThreshold 3`. Then EVERY violating weight
vector `x ≥ 0` at threshold `1` satisfies `W = ∑ x < 1` and `1 - V_D(x; 1) ≤ (1 - W)²`! -/
theorem ordinary_local_sinks_min_failure_q3 {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (D : OrientedDigraph U) (hQF : D.QFree 3)
    (_hno_sink : ∀ i : U, (D.out i).Nonempty)
    (hsinks : ∀ i : U, ∃ z ∈ D.out i, D.out z ∩ D.out i = ∅)
    (hproper : ∀ S : Finset U, S.Nonempty → S ≠ Finset.univ → SatisfiesThreshold 3 (D.induced S))
    {x0 : U → ℝ} (hx0_nn : ∀ i, 0 ≤ x0 i) (hviol : thresholdV 3 D x0 1 < 1) :
    let W := ∑ i : U, x0 i
    W < 1 ∧ 1 - thresholdV 3 D x0 1 ≤ (1 - W) ^ 2 := by
  classical
  intro W
  have hW_pos : 0 < W := by
    by_contra hle; push Not at hle
    have hx0z : ∀ i, x0 i = 0 := fun i => by
      by_contra hne
      have := Finset.sum_pos' (fun j _ => hx0_nn j) ⟨i, mem_univ i, lt_of_le_of_ne (hx0_nn i) (Ne.symm hne)⟩
      linarith only [this, hle]
    unfold thresholdV at hviol
    have h1 : (1 : ℝ) ≤ (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos (α := U)
    simp [outSum, gapQuad, hx0z] at hviol
  -- Normalize mass to `1` and scale threshold to `b = 1 / W`.
  let x : U → ℝ := fun i => x0 i / W
  let b : ℝ := 1 / W
  let y : U → ℝ := fun i => max 0 (b - 3 * outSum D x i)
  have hx_nn : ∀ i, 0 ≤ x i := fun i => div_nonneg (hx0_nn i) hW_pos.le
  have hx_sum : ∑ i : U, x i = 1 := by dsimp only [x]; rw [← Finset.sum_div]; exact div_self hW_pos.ne'
  have hb_pos : 0 < b := div_pos one_pos hW_pos
  have hy_nn : ∀ i, 0 ≤ y i := fun _ => le_max_left _ _
  have hV_scale : thresholdV 3 D x b = thresholdV 3 D x0 1 / W ^ 2 := by
    unfold thresholdV
    have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
    rw [h3]
    have hy_sc : ∀ i, max 0 (b - 3 * outSum D x i) = max 0 (1 - 3 * outSum D x0 i) / W := fun i => by
      have ho : outSum D x i = outSum D x0 i / W := by unfold outSum; dsimp only [x]; rw [← Finset.sum_div]
      rw [ho, show b - 3 * (outSum D x0 i / W) = (1 - 3 * outSum D x0 i) / W by dsimp only [b]; ring]
      by_cases h : 0 ≤ 1 - 3 * outSum D x0 i
      · rw [max_eq_right h, max_eq_right (div_nonneg h hW_pos.le)]
      · push Not at h; rw [max_eq_left h.le, max_eq_left (div_nonpos_of_nonpos_of_nonneg h.le hW_pos.le), zero_div]
    have hsum_y : ∑ i : U, (max 0 (b - ((3 : ℕ) : ℝ) * outSum D x i)) ^ 2 =
        (∑ i : U, (max 0 (1 - ((3 : ℕ) : ℝ) * outSum D x0 i)) ^ 2) / W ^ 2 := by
      simp_rw [Nat.cast_ofNat, hy_sc, div_pow, ← Finset.sum_div]
    have hG_sc : gapQuad D x = gapQuad D x0 / W ^ 2 := by
      unfold gapQuad gapSum; simp only [x, ← Finset.sum_div]; rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_y, hG_sc]; ring
  set G := gapQuad D x
  set Dval := 3 * G + (∑ i : U, (y i) ^ 2) - b ^ 2
  have hD_neg : Dval < 0 := by
    have hV : thresholdV 3 D x b < b ^ 2 := by
      rw [hV_scale, show b ^ 2 = 1 / W ^ 2 by dsimp only [b]; ring]
      exact div_lt_div_of_pos_right hviol (sq_pos_of_pos hW_pos)
    unfold thresholdV at hV
    have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
    rw [h3] at hV
    have hV_eq : ∑ i : U, (max 0 (b - ((3 : ℕ) : ℝ) * outSum D x i)) ^ 2 = ∑ i : U, (y i) ^ 2 := rfl
    rw [hV_eq] at hV; dsimp only [Dval, G]; linarith only [hV]
  have hy_lt_b2 : ∑ i : U, (y i) ^ 2 < b ^ 2 := by
    have hG_nn : 0 ≤ G := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
    linarith only [hD_neg, hG_nn]
  -- Pick a sink `σ(i) ∈ O_i` for every `i`.
  let σ : U → U := fun i => (hsinks i).choose
  have hσ_mem : ∀ i, σ i ∈ D.out i := fun i => (hsinks i).choose_spec.1
  have hσ_sink : ∀ i, D.out (σ i) ∩ D.out i = ∅ := fun i => (hsinks i).choose_spec.2
  have htri : ∀ a c e : U, c ∈ D.out a → e ∈ D.out c → a ∉ D.out e := fun a c e h1 h2 h3 =>
    hQF 3 (by omega) le_rfl a (DirWalk.cons h1 (DirWalk.cons h2 (DirWalk.cons h3 (DirWalk.nil a))))
  have hσ_out_gap : ∀ i : U, D.out (σ i) ⊆ D.gapSet i := fun i w hw => by
    refine mem_gapSet.mpr ⟨?_, ?_, ?_⟩
    · intro heq; exact hQF 2 (by omega) (by omega) w (DirWalk.cons (heq ▸ hσ_mem i) (DirWalk.cons hw (DirWalk.nil w)))
    · intro hiw; exact Finset.notMem_empty w (hσ_sink i ▸ Finset.mem_inter.mpr ⟨hw, hiw⟩)
    · exact htri i (σ i) w (hσ_mem i) hw
  let S : U → Finset U := fun j => Finset.univ.filter fun i => σ i = j
  let v : U → ℝ := fun j => ∑ i ∈ S j, x i
  let A0 : ℝ := ∑ j : U, (v j) ^ 2
  let r : U → ℝ := fun k => 3 * outSum D x k + y k
  let e : U → ℝ := fun i => ∑ u ∈ D.gapSet i \ D.out (σ i), x u
  let E : ℝ := ∑ i : U, x i * e i
  let g : U → ℝ := fun i => ∑ u ∈ D.gapSet i ∩ S (σ i), x u
  let G0 : ℝ := ∑ i : U, x i * g i
  let Wf : U → Finset U := fun i => D.out i \ S (σ i)
  let K : ℝ := (∑ j : U, v j * r j) - b
  let wsq : U → ℝ := fun j => ∑ i ∈ S j, ((y i) ^ 2 + 3 * x i * g i)
  let w : U → ℝ := fun j => Real.sqrt (wsq j)
  have hsum_fib : ∀ f : U → ℝ, ∑ j : U, ∑ i ∈ S j, f i = ∑ i : U, f i := fun f => by
    calc ∑ j : U, ∑ i ∈ S j, f i
        = ∑ j : U, ∑ i : U, if σ i = j then f i else 0 :=
          Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_filter]
      _ = ∑ i : U, ∑ j : U, if σ i = j then f i else 0 := Finset.sum_comm
      _ = ∑ i : U, f i := Finset.sum_congr rfl fun i _ => by simp
  have hv_nn : ∀ j, 0 ≤ v j := fun _ => Finset.sum_nonneg fun _ _ => hx_nn _
  have hv_sum : ∑ j : U, v j = 1 := by dsimp only [v]; rw [hsum_fib, hx_sum]
  have hK_nn : 0 ≤ K := by
    have hr_ge : ∀ k, b ≤ r k := fun k => by dsimp only [r, y]; linarith only [le_max_right 0 (b - 3 * outSum D x k)]
    dsimp only [K]; calc 0 = (∑ j : U, v j * b) - b := by rw [← Finset.sum_mul, hv_sum, one_mul, sub_self]
      _ ≤ (∑ j : U, v j * r j) - b := sub_le_sub_right
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr_ge j) (hv_nn j)) b
  have hE_nn : 0 ≤ E := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
  have hG0_nn : 0 ≤ G0 := Finset.sum_nonneg fun i _ => mul_nonneg (hx_nn i) (Finset.sum_nonneg fun _ _ => hx_nn _)
  have hS_disj_out_σ : ∀ i : U, Disjoint (S (σ i)) (D.out (σ i)) := fun i =>
    Finset.disjoint_left.mpr fun u huS huO =>
      D.oriented u (σ i) ((Finset.mem_filter.mp huS).2 ▸ hσ_mem u) huO
  have hG0_le_E : G0 ≤ E := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (f := x)
        (fun u hu => Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu).1,
          Finset.disjoint_left.mp (hS_disj_out_σ i) (Finset.mem_inter.mp hu).2⟩)
        fun _ _ _ => hx_nn _) (hx_nn i)
  have hE_le_G : E ≤ G := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (f := x) Finset.sdiff_subset fun _ _ _ => hx_nn _) (hx_nn i)
  have hwsq_nn : ∀ j, 0 ≤ wsq j := fun j =>
    Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (mul_nonneg (by linarith only [hx_nn i]) (Finset.sum_nonneg fun _ _ => hx_nn _))
  have hw_sq_sum : ∑ j : U, (w j) ^ 2 = (∑ i : U, (y i) ^ 2) + 3 * G0 := by
    calc ∑ j : U, (w j) ^ 2 = ∑ j : U, wsq j := Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hwsq_nn j)
      _ = ∑ i : U, ((y i) ^ 2 + 3 * x i * g i) := hsum_fib _
      _ = (∑ i : U, (y i) ^ 2) + 3 * G0 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
  -- Threshold on `T_i = {i} ∪ (O_i ∩ S_j)` gives `R := ∑ x_i (b - 3 x(W_i)) ≤ vᵀ w + 3 E`!
  let Rval : ℝ := ∑ i : U, x i * (b - 3 * ∑ u ∈ Wf i, x u)
  have hR_bd : Rval ≤ (∑ j : U, v j * w j) + 3 * E := by
    have hpt_bd : ∀ i : U, b - 3 * ∑ u ∈ Wf i, x u ≤ w (σ i) + 3 * e i := fun i => by
      set j := σ i
      let Ti : Finset U := insert i (D.out i ∩ S j)
      have hTi_ne : Ti.Nonempty := Finset.insert_nonempty _ _
      have hTi_prop : Ti ≠ Finset.univ := fun heq => by
        have hjTi : j ∈ Ti := heq ▸ mem_univ j
        rcases Finset.mem_insert.mp hjTi with h | h
        · have hji : j = i := h
          have hmem : i ∈ D.out i := (show i ∈ D.out i ↔ j ∈ D.out i by rw [hji]).mpr (hσ_mem i)
          exact D.loopless i hmem
        · have hσj : σ j = j := (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
          have hmem : j ∈ D.out j := (show j ∈ D.out j ↔ σ j ∈ D.out j by rw [hσj]).mpr (hσ_mem j)
          exact D.loopless j hmem
      let xT : Ti → ℝ := fun k => x k.1
      let bT : ℝ := max 0 (b - 3 * ∑ u ∈ Wf i, x u - 3 * e i)
      have hthr := hproper Ti hTi_ne hTi_prop xT bT (fun k => hx_nn k.1) (le_max_left _ _)
      unfold thresholdV at hthr
      have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
      rw [h3] at hthr
      have hTi_sub_S : Ti ⊆ S j := fun k hk => by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨mem_univ k, rfl⟩
        · exact (Finset.mem_inter.mp hk').2
      -- Every `k ∈ Ti` has `D.out k \ Ti ⊆ Wf i ∪ (D.gapSet i \ D.out j)`.
      have hres_le : ∀ k : Ti, max 0 (bT - 3 * outSum (D.induced Ti) xT k) ≤ y k.1 := fun k => by
        have hexit : D.out k.1 \ Ti ⊆ Wf i ∪ (D.gapSet i \ D.out j) := fun u hu => by
          obtain ⟨hku, hunT⟩ := Finset.mem_sdiff.mp hu
          by_cases hki : k.1 = i
          · have hu_out_i : u ∈ D.out i := hki ▸ hku
            have huS : u ∉ S j := fun h => hunT (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hu_out_i, h⟩))
            exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu_out_i, huS⟩)
          · have hki' : k.1 ∈ D.out i := (Finset.mem_inter.mp ((Finset.mem_insert.mp k.2).resolve_left hki)).1
            have hσk : σ k.1 = j := (Finset.mem_filter.mp (hTi_sub_S k.2)).2
            by_cases hui : u ∈ D.out i
            · by_cases huS : u ∈ S j
              · exact absurd (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hui, huS⟩)) hunT
              · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hui, huS⟩)
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, ?_⟩)
              · refine mem_gapSet.mpr ⟨fun heq => D.oriented i k.1 hki' (heq ▸ hku),
                  hui, htri i k.1 u hki' hku⟩
              · intro huOj
                have hmem : u ∈ D.out (σ k.1) ∩ D.out k.1 := by
                  rw [hσk]; exact Finset.mem_inter.mpr ⟨huOj, hku⟩
                exact Finset.notMem_empty u (hσ_sink k.1 ▸ hmem)
        have hdisj : Disjoint (Wf i) (D.gapSet i \ D.out j) :=
          Finset.disjoint_left.mpr fun u h1 h2 =>
            (mem_gapSet.mp (Finset.mem_sdiff.mp h2).1).2.1 (Finset.mem_sdiff.mp h1).1
        have hout_split : outSum D x k.1 = outSum (D.induced Ti) xT k + ∑ u ∈ D.out k.1 \ Ti, x u := by
          have h1 : outSum (D.induced Ti) xT k = ∑ u ∈ D.out k.1 ∩ Ti, x u :=
            outSum_induced Ti x k
          rw [h1]; dsimp only [outSum]
          have hdisj : Disjoint (D.out k.1 ∩ Ti) (D.out k.1 \ Ti) :=
            Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          have hu := Finset.sum_union hdisj (f := x)
          have hset : D.out k.1 ∩ Ti ∪ (D.out k.1 \ Ti) = D.out k.1 := by
            ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
          rw [hset] at hu; exact hu
        have hexit_le : ∑ u ∈ D.out k.1 \ Ti, x u ≤ (∑ u ∈ Wf i, x u) + e i := by
          calc ∑ u ∈ D.out k.1 \ Ti, x u
              ≤ ∑ u ∈ Wf i ∪ (D.gapSet i \ D.out j), x u :=
                Finset.sum_le_sum_of_subset_of_nonneg hexit fun _ _ _ => hx_nn _
            _ = (∑ u ∈ Wf i, x u) + e i := Finset.sum_union hdisj
        by_cases hbt0 : bT = 0
        · rw [hbt0]; exact max_le (hy_nn k.1) (by
            have : 0 ≤ outSum (D.induced Ti) xT k := Finset.sum_nonneg fun _ _ => hx_nn _
            linarith only [this, hy_nn k.1])
        · have hbTeq : bT = b - 3 * ∑ u ∈ Wf i, x u - 3 * e i := by
            dsimp only [bT] at hbt0 ⊢
            by_contra hne; exact hbt0 (max_eq_left (le_of_not_gt fun h => hne (max_eq_right h.le)))
          exact max_le (hy_nn k.1) (by
            have := le_max_right 0 (b - 3 * outSum D x k.1)
            dsimp only [y]; linarith only [this, hout_split, hexit_le, hbTeq])
      have hsq_le : ∑ k : Ti, (max 0 (bT - ((3 : ℕ) : ℝ) * outSum (D.induced Ti) xT k)) ^ 2 ≤
          ∑ k ∈ S j, (y k) ^ 2 := by
        calc ∑ k : Ti, (max 0 (bT - ((3 : ℕ) : ℝ) * outSum (D.induced Ti) xT k)) ^ 2
            ≤ ∑ k : Ti, (y k.1) ^ 2 := Finset.sum_le_sum fun k _ =>
              pow_le_pow_left₀ (le_max_left _ _) (hres_le k) 2
          _ = ∑ k ∈ Ti, (y k) ^ 2 := Finset.sum_coe_sort Ti (fun k => (y k) ^ 2)
          _ ≤ ∑ k ∈ S j, (y k) ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hTi_sub_S fun _ _ _ => sq_nonneg _
      have hG_le : gapQuad (D.induced Ti) xT ≤ ∑ k ∈ S j, x k * g k := by
        calc gapQuad (D.induced Ti) xT
            = ∑ k : Ti, x k.1 * ∑ u ∈ D.gapSet k.1 ∩ Ti, x u := by
              unfold gapQuad gapSum; refine Finset.sum_congr rfl fun k _ => ?_
              dsimp only [xT]; congr 1; exact gapSum_induced Ti x k
          _ ≤ ∑ k : Ti, x k.1 * g k.1 := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (f := x)
                  (Finset.inter_subset_inter Subset.rfl ((Finset.mem_filter.mp (hTi_sub_S k.2)).2.symm ▸ hTi_sub_S))
                  fun _ _ _ => hx_nn _) (hx_nn k.1)
          _ = ∑ k ∈ Ti, x k * g k := Finset.sum_coe_sort Ti (fun k => x k * g k)
          _ ≤ ∑ k ∈ S j, x k * g k := Finset.sum_le_sum_of_subset_of_nonneg hTi_sub_S fun k _ _ =>
              mul_nonneg (hx_nn k) (Finset.sum_nonneg fun _ _ => hx_nn _)
      have hbT_sq : bT ^ 2 ≤ (w j) ^ 2 := by
        have hw_eq : (w j) ^ 2 = (∑ k ∈ S j, (y k) ^ 2) + 3 * ∑ k ∈ S j, x k * g k := by
          rw [Real.sq_sqrt (hwsq_nn j)]; dsimp only [wsq]
          rw [Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun _ _ => by ring
        linarith only [hthr, hsq_le, hG_le, hw_eq]
      have hbT_le : bT ≤ w j := by nlinarith only [hbT_sq, le_max_left 0 (b - 3 * ∑ u ∈ Wf i, x u - 3 * e i), Real.sqrt_nonneg (wsq j)]
      linarith only [hbT_le, le_max_right 0 (b - 3 * ∑ u ∈ Wf i, x u - 3 * e i)]
    calc Rval ≤ ∑ i : U, x i * (w (σ i) + 3 * e i) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt_bd i) (hx_nn i)
      _ = (∑ j : U, v j * w j) + 3 * E := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [← hsum_fib (fun i => x i * w (σ i))]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [v]; rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  -- Identities `(6)` with `b` in place of `L_i`.
  set d : ℝ := 1 - b
  have hG_sub_E : ∑ j : U, v j * outSum D x j = G - E := by
    have hv_out : ∑ j : U, v j * outSum D x j = ∑ i : U, x i * outSum D x (σ i) := by
      dsimp only [v]; rw [← hsum_fib (fun i => x i * outSum D x (σ i))]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
    rw [hv_out]
    have hpt : ∀ i : U, outSum D x (σ i) = gapSum D x i - e i := fun i => by
      dsimp only [outSum, gapSum, e]
      have := Finset.sum_sdiff (hσ_out_gap i) (f := x)
      linarith only [this]
    simp_rw [hpt, mul_sub, Finset.sum_sub_distrib]; rfl
  have h6_1 : Dval = b * d + (∑ i : U, (y i) ^ 2) - (∑ j : U, v j * y j) + K + 3 * E := by
    have hvr : ∑ j : U, v j * r j = 3 * (G - E) + ∑ j : U, v j * y j := by
      dsimp only [r]; simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1; rw [← hG_sub_E, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [Dval, K, d] at hvr ⊢; linarith only [hvr]
  have h6_2 : 3 * d = 3 * A0 - 2 * Rval - 3 * G0 - (∑ j : U, v j * y j) + K + 3 * E := by
    have hsum_m : 2 * ∑ i : U, x i * ∑ u ∈ D.out i ∩ S (σ i), x u =
        A0 - (∑ i : U, (x i) ^ 2) - G0 := by
      have hfib_m : ∀ j : U, (v j) ^ 2 = (∑ i ∈ S j, (x i) ^ 2) +
          (∑ i ∈ S j, x i * g i) + 2 * ∑ i ∈ S j, x i * ∑ u ∈ D.out i ∩ S j, x u := fun j => by
        let Dj := D.induced (S j)
        let xj : S j → ℝ := fun i => x i.1
        have hgp := gapQuad_eq_sq_sub Dj xj
        have hvj : ∑ i : S j, xj i = v j := by dsimp only [xj, v]; rw [Finset.sum_coe_sort]
        have hx2 : ∑ i : S j, (xj i) ^ 2 = ∑ i ∈ S j, (x i) ^ 2 := by
          dsimp only [xj]; rw [Finset.sum_coe_sort (S j) (fun i => (x i) ^ 2)]
        have hgq : gapQuad Dj xj = ∑ i ∈ S j, x i * g i := by
          unfold gapQuad gapSum; rw [← Finset.sum_coe_sort (S j) (fun i => x i * g i)]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [xj, g]; rw [(Finset.mem_filter.mp i.2).2]; congr 1
          exact gapSum_induced (S j) x i
        have hmo : ∑ i : S j, xj i * outSum Dj xj i =
            ∑ i ∈ S j, x i * ∑ u ∈ D.out i ∩ S j, x u := by
          rw [← Finset.sum_coe_sort (S j)]; refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [xj]; congr 1; exact outSum_induced (S j) x i
        have hgp' := hgp; rw [hvj, hx2, hgq, hmo] at hgp'
        linarith only [hgp']
      have htot := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hfib_m j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum_fib] at htot
      have hmeq : ∑ j : U, ∑ i ∈ S j, x i * ∑ u ∈ D.out i ∩ S j, x u =
          ∑ i : U, x i * ∑ u ∈ D.out i ∩ S (σ i), x u := by
        rw [← hsum_fib (fun i => x i * ∑ u ∈ D.out i ∩ S (σ i), x u)]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.mp hi).2]
      dsimp only [A0, G0] at htot ⊢; linarith only [htot, hmeq]
    have hsum_W : ∑ i : U, x i * ∑ u ∈ Wf i, x u =
        (∑ i : U, x i * outSum D x i) - ∑ i : U, x i * ∑ u ∈ D.out i ∩ S (σ i), x u := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub]; congr 1; dsimp only [outSum, Wf]
      have hdisj : Disjoint (D.out i ∩ S (σ i)) (D.out i \ S (σ i)) :=
        Finset.disjoint_left.mpr fun u h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hu := Finset.sum_union hdisj (f := x)
      have hset : D.out i ∩ S (σ i) ∪ (D.out i \ S (σ i)) = D.out i := by
        ext u; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [hset] at hu; linarith only [hu]
    have hG_id : G = 1 - (∑ i : U, (x i) ^ 2) - 2 * ∑ i : U, x i * outSum D x i := by
      have := gapQuad_eq_sq_sub D x; rw [hx_sum, one_pow] at this; exact this
    have hR_eq : Rval = b - 3 * ∑ i : U, x i * ∑ u ∈ Wf i, x u := by
      dsimp only [Rval]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1; · rw [← Finset.sum_mul, hx_sum, one_mul]
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    dsimp only [Dval] at h6_1; linarith only [h6_1, hsum_m, hsum_W, hG_id, hR_eq, show d = 1 - b from rfl]
  -- Eq. `(7)` with `6 * (E - G0)` in place of `6 * E`!
  have h7 : 3 * Dval + 3 * d ^ 2 ≥
      (∑ j : U, (v j - w j) ^ 2) + 2 * (∑ j : U, (v j - y j) ^ 2) + 6 * (E - G0) + 4 * K := by
    have hvw : ∑ j : U, (v j - w j) ^ 2 = A0 - 2 * (∑ j : U, v j * w j) + (∑ i : U, (y i) ^ 2) + 3 * G0 := by
      have : ∑ j : U, (v j - w j) ^ 2 = A0 - 2 * (∑ j : U, v j * w j) + ∑ j : U, (w j) ^ 2 := by
        simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      linarith only [this, hw_sq_sum]
    have hvy : ∑ j : U, (v j - y j) ^ 2 = A0 - 2 * (∑ j : U, v j * y j) + ∑ i : U, (y i) ^ 2 := by
      simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
    have hd_eq : 3 * b * d + 3 * d ^ 2 = 3 * d := by dsimp only [d]; ring
    linarith only [h6_1, h6_2, hR_bd, hvw, hvy, hd_eq]
  -- Exclude `d ≥ 0` by the exact same norm contradiction!
  have hd_neg : d < 0 := by
    by_contra hge; push Not at hge
    have hy_norm_pos : 0 < Real.sqrt (∑ i : U, (y i) ^ 2) := by
      refine Real.sqrt_pos.mpr ?_
      by_contra hle; push Not at hle
      have hy20 : ∑ i : U, (y i) ^ 2 = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have hy0 : ∀ i, y i = 0 := fun i => by
        by_contra hne
        have := Finset.sum_pos' (fun k _ => sq_nonneg (y k)) ⟨i, mem_univ i, sq_pos_of_ne_zero hne⟩
        linarith only [this, hy20]
      simp [hy0] at h6_1
      linarith only [h6_1, hD_neg, mul_nonneg hb_pos.le hge, hK_nn, hE_nn]
    set ny := Real.sqrt (∑ i : U, (y i) ^ 2)
    set nv := Real.sqrt A0
    set nw := Real.sqrt (∑ j : U, (w j) ^ 2)
    have hny2 : ny ^ 2 = ∑ i : U, (y i) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnv2 : nv ^ 2 = A0 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hnw2 : nw ^ 2 = ∑ j : U, (w j) ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hny_lt_b : ny < b := by nlinarith only [hny2, hy_lt_b2, hy_norm_pos, hb_pos]
    have hvy_cs : ∑ j : U, v j * y j ≤ nv * ny := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v y
      nlinarith only [h, hnv2, hny2, mul_nonneg (Real.sqrt_nonneg A0) (Real.sqrt_nonneg (∑ i : U, (y i) ^ 2))]
    have hnv_gt : ny + (b * d + 3 * E) / ny < nv := by
      have h1 : b * d + ny ^ 2 + 3 * E < ∑ j : U, v j * y j := by
        linarith only [h6_1, hD_neg, hK_nn, hny2]
      have h2 : ny * (ny + (b * d + 3 * E) / ny) < ny * nv := by
        have : ny * (ny + (b * d + 3 * E) / ny) = ny ^ 2 + b * d + 3 * E := by
          field_simp [hy_norm_pos.ne']; ring
        linarith only [this, h1, hvy_cs]
      exact lt_of_mul_lt_mul_left h2 hy_norm_pos.le
    have hny_w : ny ≤ nw := by
      nlinarith only [hny2, hnw2, hw_sq_sum, hG0_nn, hy_norm_pos, Real.sqrt_nonneg (∑ j : U, (w j) ^ 2)]
    have hnv_w : d < nv - nw := by
      have hwd : nw - ny ≤ 3 * E / (2 * ny) := by
        have h1 : (nw - ny) * (nw + ny) ≤ 3 * E := by
          linarith only [hnw2, hny2, hw_sq_sum, hG0_le_E]
        nlinarith only [h1, hny_w, show 2 * ny * (3 * E / (2 * ny)) = 3 * E by field_simp [hy_norm_pos.ne'],
          hE_nn, hy_norm_pos]
      have hbd_ny : d ≤ b * d / ny := by rw [le_div_iff₀ hy_norm_pos]; nlinarith only [hge, hny_lt_b]
      have h3E_split : 3 * E / (2 * ny) ≤ 3 * E / ny :=
        div_le_div_of_nonneg_left (by linarith only [hE_nn]) hy_norm_pos (by linarith only [hy_norm_pos])
      linarith only [hnv_gt, hwd, hbd_ny, h3E_split, show (b * d + 3 * E) / ny = b * d / ny + 3 * E / ny by ring]
    have hvw_cs : ∑ j : U, v j * w j ≤ nv * nw := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w
      nlinarith only [h, hnv2, hnw2, mul_nonneg (Real.sqrt_nonneg A0) (Real.sqrt_nonneg (∑ j : U, (w j) ^ 2))]
    have hnorm_vw : (nv - nw) ^ 2 ≤ ∑ j : U, (v j - w j) ^ 2 := by
      have h : ∑ j : U, (v j - w j) ^ 2 = A0 - 2 * (∑ j : U, v j * w j) + ∑ j : U, (w j) ^ 2 := by
        simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      linarith only [h, hvw_cs, hnv2, hnw2, show (nv - nw) ^ 2 = nv ^ 2 - 2 * (nv * nw) + nw ^ 2 by ring]
    have hnorm_vy : (nv - ny) ^ 2 ≤ ∑ j : U, (v j - y j) ^ 2 := by
      have h : ∑ j : U, (v j - y j) ^ 2 = A0 - 2 * (∑ j : U, v j * y j) + ∑ i : U, (y i) ^ 2 := by
        simp_rw [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
      linarith only [h, hvy_cs, hnv2, hny2, show (nv - ny) ^ 2 = nv ^ 2 - 2 * (nv * ny) + ny ^ 2 by ring]
    have hsq1 : d ^ 2 < (nv - nw) ^ 2 := by nlinarith only [hnv_w, hge]
    have hsq2 : d ^ 2 < (nv - ny) ^ 2 := by nlinarith only [hnv_w, hny_w, hge]
    linarith only [h7, hD_neg, hG0_le_E, hK_nn, hnorm_vw, hnorm_vy, hsq1, hsq2]
  -- Undo normalization!
  have hW_lt1 : W < 1 := by
    have : 1 < b := by dsimp only [d] at hd_neg; linarith
    dsimp only [b] at this; rw [one_lt_div hW_pos] at this; exact this
  refine ⟨hW_lt1, ?_⟩
  have hD_ge : -d ^ 2 ≤ Dval := by
    have h1 : 0 ≤ (∑ j : U, (v j - w j) ^ 2) + 2 * (∑ j : U, (v j - y j) ^ 2) := by positivity
    linarith only [h7, h1, hG0_le_E, hK_nn]
  have hmul := mul_le_mul_of_nonneg_right hD_ge (sq_nonneg W)
  have hlhs : -d ^ 2 * W ^ 2 = -(1 - W) ^ 2 := by
    dsimp only [d, b]; field_simp [hW_pos.ne']; ring
  have hrhs : Dval * W ^ 2 = thresholdV 3 D x0 1 - 1 := by
    have hV : Dval = thresholdV 3 D x b - b ^ 2 := by
      unfold thresholdV; have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
      rw [h3]; dsimp only [Dval, G, y]; ring
    rw [hV, hV_scale]; dsimp only [b]; field_simp [hW_pos.ne']
  linarith only [hmul, hlhs, hrhs]

/-! ### 4. Exact All-`q` Reversal Identity & Two-Sided Local Sinks (Turn 17 §4, eq. `(10)`) -/

section Reversal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Turn 17 §4 eq. `(10)` (Exact All-`q` Reversal Identity):**
For any `q ≥ 3` (`h = q - 2`), oriented digraph `D`, and positive stationary point
`x ≥ 0, y = (1 - qAx)_+, s = (qAx - 1)_+, Fx = h Aᵀ y, Y = ∑ y, δ = 1 - Y`:
setting `a = x + h y` and `B = q W - 1`, we have the exact identity
`V_{Dᵀ}(a; B) - B² = -δ (1 + q h Y) + ‖s‖² - ‖(y - q x)_+‖²`! -/
theorem exact_reversal_identity {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hstat : ∀ i, gapSum D x i = ((q : ℝ) - 2) * inSum D (fun k => max 0 (1 - (q : ℝ) * outSum D x k)) i) :
    let h : ℝ := (q : ℝ) - 2
    let y : V → ℝ := fun i => max 0 (1 - (q : ℝ) * outSum D x i)
    let s : V → ℝ := fun i => max 0 ((q : ℝ) * outSum D x i - 1)
    let W : ℝ := ∑ i : V, x i
    let Y : ℝ := ∑ i : V, y i
    let δ : ℝ := 1 - Y
    let a : V → ℝ := fun i => x i + h * y i
    let B : ℝ := (q : ℝ) * W - 1
    thresholdV q D.rev a B - B ^ 2 =
      -δ * (1 + (q : ℝ) * h * Y) + (∑ i : V, (s i) ^ 2) - (∑ i : V, (max 0 (y i - (q : ℝ) * x i)) ^ 2) := by
  intro h y s W Y δ a B
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hh_ne : h ≠ 0 := by dsimp only [h]; linarith
  -- Pointwise: `y i - s i = 1 - q * outSum D x i` and `y i * s i = 0`.
  have hys_sub : ∀ i, y i - s i = 1 - (q : ℝ) * outSum D x i := fun i => by
    dsimp only [y, s]
    by_cases hc : 0 ≤ 1 - (q : ℝ) * outSum D x i
    · rw [max_eq_right hc, max_eq_left (by linarith)]; ring
    · push Not at hc; rw [max_eq_left hc.le, max_eq_right (by linarith)]; ring
  have hys_mul : ∀ i, y i * s i = 0 := fun i => by
    dsimp only [y, s]
    by_cases hc : 0 ≤ 1 - (q : ℝ) * outSum D x i
    · rw [max_eq_left (by linarith : (q : ℝ) * outSum D x i - 1 ≤ 0), mul_zero]
    · push Not at hc; rw [max_eq_left hc.le, zero_mul]
  let u : V → ℝ := fun i => (q : ℝ) * x i - y i + s i
  -- Identity 1: `B - q * (Aᵀ a)_i = u i`.
  have hId1 : ∀ i, B - (q : ℝ) * outSum D.rev a i = u i := fun i => by
    have hpart := sum_partition_vertex D x i
    have hout_rev : outSum D.rev a i = inSum D x i + h * inSum D y i := by
      dsimp only [outSum, OrientedDigraph.rev, inSum, a]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hFi : gapSum D x i = h * inSum D y i := hstat i
    have hq_eq : (q : ℝ) = h + 2 := by dsimp only [h]; ring
    have h1 := hys_sub i
    dsimp only [B, W, u]
    have hpart_q : (q : ℝ) * ∑ j : V, x j =
        (q : ℝ) * x i + (q : ℝ) * outSum D x i + (q : ℝ) * inSum D x i + (q : ℝ) * gapSum D x i := by
      rw [hpart]; ring
    have hFi_mul : (q : ℝ) * gapSum D x i = (q : ℝ) * (h * inSum D y i) := by rw [hFi]
    rw [hout_rev, hpart_q]
    have : (q : ℝ) * inSum D x i + (q : ℝ) * gapSum D x i = (q : ℝ) * inSum D x i + (q : ℝ) * (h * inSum D y i) := by
      rw [hFi]
    linarith only [h1, hq_eq, this]
  -- Identity 2: `(F a)_i - h * (A u)_i = -h * (δ + s i + (A s)_i)`.
  have hId2 : ∀ i, gapSum D.rev a i - h * outSum D u i = -h * (δ + s i + outSum D s i) := fun i => by
    have hF_rev : gapSum D.rev a i = gapSum D x i + h * gapSum D y i := by
      dsimp only [gapSum]; rw [rev_gapSet]; dsimp only [a]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hpart_y := sum_partition_vertex D y i
    have hAu : outSum D u i = (q : ℝ) * outSum D x i - outSum D y i + outSum D s i := by
      dsimp only [outSum, u]
      simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have h1 := hys_sub i
    have hFi : gapSum D x i = h * inSum D y i := hstat i
    have hY_eq : h * Y = h * y i + h * outSum D y i + h * inSum D y i + h * gapSum D y i := by
      dsimp only [Y]; rw [hpart_y]; ring
    rw [hF_rev, hAu, hFi]; dsimp only [δ]
    nlinarith only [h1, hY_eq]
  -- Ordinary unclipped excess: `∑ u² + (q / h) aᵀ F a - B² = B (∑ u - B) + (q / h) aᵀ (F a - h A u)`.
  have hclip : ∀ i, (max 0 (u i)) ^ 2 = (u i) ^ 2 - (max 0 (y i - (q : ℝ) * x i)) ^ 2 := fun i => by
    dsimp only [u]
    by_cases hsi : s i = 0
    · rw [hsi, add_zero]
      by_cases hc : 0 ≤ (q : ℝ) * x i - y i
      · rw [max_eq_right hc, max_eq_left (by linarith)]; ring
      · push Not at hc; rw [max_eq_left hc.le, max_eq_right (by linarith)]; ring
    · have hyi : y i = 0 := by
        have := hys_mul i; rcases mul_eq_zero.mp this with h1 | h2
        · exact h1
        · exact absurd h2 hsi
      have hpos : 0 ≤ (q : ℝ) * x i - y i + s i := by
        rw [hyi, sub_zero]
        have hx_le : (0 : ℝ) ≤ (q : ℝ) * x i := mul_nonneg (by linarith only [hq3]) (hx_nn i)
        linarith only [hx_le, le_max_left 0 ((q : ℝ) * outSum D x i - 1)]
      have hneg_qx : y i - (q : ℝ) * x i ≤ 0 := by
        rw [hyi, zero_sub]; linarith only [mul_nonneg (by linarith only [hq3]) (hx_nn i)]
      rw [max_eq_right hpos, max_eq_left hneg_qx]; ring
  have ha_u : ∑ i : V, a i * outSum D u i = ∑ i : V, u i * outSum D.rev a i :=
    sum_p_inSum_eq_outSum D a u
  have hq_sum_u : (q : ℝ) * ∑ i : V, u i * outSum D.rev a i = B * (∑ i : V, u i) - ∑ i : V, (u i) ^ 2 := by
    have hpt : ∀ i : V, B * u i - (q : ℝ) * (u i * outSum D.rev a i) = (u i) ^ 2 := fun i => by
      have h1 : u i * (B - (q : ℝ) * outSum D.rev a i) = u i * u i := by rw [hId1 i]
      linarith only [h1, show u i * (B - (q : ℝ) * outSum D.rev a i) = B * u i - (q : ℝ) * (u i * outSum D.rev a i) by ring,
        show u i * u i = (u i) ^ 2 by ring]
    have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    linarith only [this]
  have hsum_u : ∑ i : V, u i - B = δ + ∑ i : V, s i := by
    dsimp only [u, B, W, δ, Y]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hq_a_s : (q : ℝ) * ∑ i : V, a i * (s i + outSum D s i) = B * (∑ i : V, s i) - ∑ i : V, (s i) ^ 2 := by
    have hpt : ∀ i : V, B * s i - (q : ℝ) * (s i * outSum D.rev a i) = s i * u i := fun i => by
      have h1 : s i * (B - (q : ℝ) * outSum D.rev a i) = s i * u i := by rw [hId1 i]
      linarith only [h1, show s i * (B - (q : ℝ) * outSum D.rev a i) = B * s i - (q : ℝ) * (s i * outSum D.rev a i) by ring]
    have hsu : ∑ i : V, s i * u i = (q : ℝ) * (∑ i : V, x i * s i) + ∑ i : V, (s i) ^ 2 := by
      dsimp only [u]; simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h0 : ∑ i : V, s i * y i = 0 := Finset.sum_eq_zero fun i _ => by rw [mul_comm, hys_mul i]
      rw [h0, sub_zero]; congr 1
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      · exact Finset.sum_congr rfl fun _ _ => by ring
    have hxs : ∑ i : V, x i * s i = ∑ i : V, a i * s i := by
      dsimp only [a]; simp_rw [add_mul, Finset.sum_add_distrib]
      have h0 : ∑ i : V, h * y i * s i = 0 := Finset.sum_eq_zero fun i _ => by
        rw [mul_assoc, hys_mul i, mul_zero]
      rw [h0, add_zero]
    have hsw : ∑ i : V, s i * outSum D.rev a i = ∑ i : V, a i * outSum D s i :=
      (sum_p_inSum_eq_outSum D a s).symm
    have htot := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at htot
    rw [hsw] at htot
    have hsplit : ∑ i : V, a i * (s i + outSum D s i) = (∑ i : V, a i * s i) + ∑ i : V, a i * outSum D s i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, mul_add, ← hxs]
    linarith only [htot, hsu]
  have hsum_a : ∑ i : V, a i = W + h * Y := by
    dsimp only [a, W, Y]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hord : (∑ i : V, (u i) ^ 2) + ((q : ℝ) / h) * gapQuad D.rev a - B ^ 2 =
      -δ * (1 + (q : ℝ) * h * Y) + ∑ i : V, (s i) ^ 2 := by
    have hF_split : gapQuad D.rev a - h * ∑ i : V, a i * outSum D u i =
        -h * (δ * ∑ i : V, a i + ∑ i : V, a i * (s i + outSum D s i)) := by
      unfold gapQuad
      calc ∑ i : V, a i * gapSum D.rev a i - h * ∑ i : V, a i * outSum D u i
          = ∑ i : V, a i * (gapSum D.rev a i - h * outSum D u i) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ i : V, a i * (-h * (δ + s i + outSum D s i)) :=
            Finset.sum_congr rfl fun i _ => by rw [hId2 i]
        _ = -h * (δ * ∑ i : V, a i + ∑ i : V, a i * (s i + outSum D s i)) := by
            simp_rw [show ∀ i : V, a i * (-h * (δ + s i + outSum D s i)) =
              -h * (a i * δ + a i * (s i + outSum D s i)) from fun _ => by ring,
              ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
            ring
    have hdiv : ((q : ℝ) / h) * (gapQuad D.rev a - h * ∑ i : V, a i * outSum D u i) =
        -(q : ℝ) * δ * ∑ i : V, a i - (q : ℝ) * ∑ i : V, a i * (s i + outSum D s i) := by
      rw [hF_split]; field_simp [hh_ne]; ring
    have hdiv_lhs : ((q : ℝ) / h) * (gapQuad D.rev a - h * ∑ i : V, a i * outSum D u i) =
        ((q : ℝ) / h) * gapQuad D.rev a - (q : ℝ) * ∑ i : V, u i * outSum D.rev a i := by
      rw [ha_u]; field_simp [hh_ne]
    have hB_sum : B * (∑ i : V, u i) - B ^ 2 = B * δ + B * ∑ i : V, s i := by
      rw [show ∑ i : V, u i = B + δ + ∑ i : V, s i by linarith only [hsum_u]]; ring
    have hδ_term : B * δ - (q : ℝ) * δ * ∑ i : V, a i = -δ * (1 + (q : ℝ) * h * Y) := by
      rw [hsum_a]; dsimp only [B]; ring
    linarith only [hdiv, hdiv_lhs, hq_sum_u, hq_a_s, hB_sum, hδ_term]
  unfold thresholdV
  have hsum_clip : ∑ i : V, (max 0 (B - (q : ℝ) * outSum D.rev a i)) ^ 2 =
      (∑ i : V, (u i) ^ 2) - ∑ i : V, (max 0 (y i - (q : ℝ) * x i)) ^ 2 := by
    simp_rw [hId1, hclip, Finset.sum_sub_distrib]
  rw [hsum_clip]; dsimp only [h] at hord; linarith only [hord]

/-- **Corollary (Turn 17 §4):** Every all-active (`s = 0`) stationary point with `δ > 0`
reverses to a STRICT failure of the threshold inequality on `Dᵀ`! -/
theorem all_active_failure_reverses {q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph V)
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hactive : ∀ i, (q : ℝ) * outSum D x i ≤ 1)
    (hstat : ∀ i, gapSum D x i = ((q : ℝ) - 2) * inSum D (fun k => max 0 (1 - (q : ℝ) * outSum D x k)) i)
    (hδ_pos : 0 < 1 - ∑ i : V, max 0 (1 - (q : ℝ) * outSum D x i)) :
    let h : ℝ := (q : ℝ) - 2
    let y : V → ℝ := fun i => max 0 (1 - (q : ℝ) * outSum D x i)
    let a : V → ℝ := fun i => x i + h * y i
    let B : ℝ := (q : ℝ) * (∑ i : V, x i) - 1
    thresholdV q D.rev a B < B ^ 2 := by
  intro h y a B
  have hid := exact_reversal_identity hq D hx_nn hstat
  have hs0 : ∀ i, max 0 ((q : ℝ) * outSum D x i - 1) = 0 := fun i =>
    max_eq_left (by linarith only [hactive i])
  dsimp only at hid
  have hsum_s0 : ∑ i : V, (max 0 ((q : ℝ) * outSum D x i - 1)) ^ 2 = 0 := by simp [hs0]
  have hY_nn : 0 ≤ ∑ i : V, y i := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqhY_nn : 0 ≤ (q : ℝ) * h * ∑ i : V, y i :=
    mul_nonneg (mul_nonneg (by linarith) (by dsimp only [h]; linarith)) hY_nn
  have hneg_term : -(1 - ∑ i : V, y i) * (1 + (q : ℝ) * h * ∑ i : V, y i) < 0 := by
    nlinarith only [hδ_pos, hqhY_nn]
  have hclip_nn : 0 ≤ ∑ i : V, (max 0 (y i - (q : ℝ) * x i)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hid, hsum_s0, hneg_term, hclip_nn]

/-- **Turn 17 §4 Corollary (Two-sided local sinks exclude all-active failures at `q = 3`):**
If `D` is a smallest threshold failure at `q = 3` and both `D` and `Dᵀ` have a sink in every
outgoing neighborhood (no recursive assumption!), then no all-active stationary point can exist! -/
theorem two_sided_local_sinks_excludes_all_active_q3 [Nonempty V]
    (D : OrientedDigraph V) (hQF : D.QFree 3)
    (hno_sink : ∀ i : V, (D.out i).Nonempty)
    (hno_source : ∀ i : V, (D.rev.out i).Nonempty)
    (hsinks : ∀ i : V, ∃ z ∈ D.out i, D.out z ∩ D.out i = ∅)
    (hsinks_rev : ∀ i : V, ∃ z ∈ D.rev.out i, D.rev.out z ∩ D.rev.out i = ∅)
    (hproper : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → SatisfiesThreshold 3 (D.induced S))
    (hproper_rev : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → SatisfiesThreshold 3 (D.rev.induced S))
    {x : V → ℝ} (hx_nn : ∀ i, 0 ≤ x i)
    (hactive : ∀ i, (3 : ℝ) * outSum D x i ≤ 1)
    (hstat : ∀ i, gapSum D x i = inSum D (fun k => max 0 (1 - (3 : ℝ) * outSum D x k)) i)
    (hviol : thresholdV 3 D x 1 < 1) : False := by
  have hrev_QF : D.rev.QFree 3 := fun k h1 h2 u hw => by
    have hrev_walk : ∀ l (a b : V), DirWalk D.rev l a b → DirWalk D l b a := by
      intro l a b hwl
      have hsnoc : ∀ {m : ℕ} {p q r : V}, DirWalk D m p q → r ∈ D.out q → DirWalk D (m + 1) p r := by
        intro m p q r hpq hqr; induction hpq with
        | nil _ => exact DirWalk.cons hqr (DirWalk.nil r)
        | cons h _ ih => exact DirWalk.cons h (ih hqr)
      induction hwl with
      | nil a => exact DirWalk.nil a
      | cons h _ ih => exact hsnoc ih (mem_inn.mp h)
    exact hQF k h1 h2 u (hrev_walk k u u hw)
  have ⟨hW_lt1, hδ_le⟩ := ordinary_local_sinks_min_failure_q3 D hQF hno_sink hsinks hproper hx_nn hviol
  set W := ∑ i : V, x i
  let y : V → ℝ := fun i => max 0 (1 - (3 : ℝ) * outSum D x i)
  set Y := ∑ i : V, y i
  set δ := 1 - Y
  have hstat' : ∀ i, gapSum D x i = (((3 : ℕ) : ℝ) - 2) * inSum D (fun k => max 0 (1 - ((3 : ℕ) : ℝ) * outSum D x k)) i :=
    fun i => by norm_num; exact hstat i
  have hV_eq : thresholdV 3 D x 1 = Y := by
    unfold thresholdV
    have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
    rw [h3]
    have hG_eq : 3 * gapQuad D x = ∑ i : V, (3 * outSum D x i) * y i := by
      unfold gapQuad; simp_rw [hstat]
      calc 3 * ∑ i : V, x i * inSum D y i
          = 3 * ∑ j : V, y j * outSum D x j := by
            congr 1; rw [sum_p_inSum_eq_outSum D y x]
        _ = ∑ j : V, (3 * outSum D x j) * y j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hY_sq : ∑ i : V, (y i) ^ 2 + ∑ i : V, (3 * outSum D x i) * y i = Y := by
      dsimp only [Y]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hy_eq : y i = 1 - 3 * outSum D x i := max_eq_right (by linarith only [hactive i])
      rw [sq, ← add_mul, hy_eq]; ring
    have hy_cast : ∑ i : V, (max 0 (1 - ((3 : ℕ) : ℝ) * outSum D x i)) ^ 2 = ∑ i : V, (y i) ^ 2 := rfl
    rw [hy_cast]; linarith only [hG_eq, hY_sq]
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith only [hV_eq, hviol]
  have hrev_fail : thresholdV 3 D.rev (fun i => x i + (((3 : ℕ) : ℝ) - 2) * y i) (((3 : ℕ) : ℝ) * W - 1) <
      (((3 : ℕ) : ℝ) * W - 1) ^ 2 :=
    all_active_failure_reverses (q := 3) le_rfl D hx_nn (by simpa using hactive) hstat' hδ_pos
  have hB_pos : 0 < (3 : ℝ) * W - 1 := by
    by_contra hle; push Not at hle
    have hW_le : W ≤ 1 / 3 := by linarith
    have hY_ge : 1 ≤ Y := by
      have : ∑ i : V, (1 - 3 * outSum D x i) ≤ Y :=
        Finset.sum_le_sum fun i _ => le_max_right _ _
      have hcard : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
        obtain ⟨u0⟩ := (inferInstance : Nonempty V)
        obtain ⟨w0, hw0⟩ := hno_sink u0
        have : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u0, w0, fun h => D.loopless u0 (h ▸ hw0)⟩
        exact_mod_cast this
      have hsum_out : ∑ i : V, outSum D x i ≤ (Fintype.card V - 1 : ℝ) * W := by
        calc ∑ i : V, outSum D x i ≤ ∑ i : V, (W - x i) := Finset.sum_le_sum fun i _ => by
              have := sum_partition_vertex D x i
              have hi : 0 ≤ inSum D x i := Finset.sum_nonneg fun _ _ => hx_nn _
              have hg : 0 ≤ gapSum D x i := Finset.sum_nonneg fun _ _ => hx_nn _
              linarith only [this, hi, hg]
          _ = (Fintype.card V - 1 : ℝ) * W := by rw [Finset.sum_sub_distrib]; simp [W]; ring
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
      have hn : ∑ _i : V, (1 : ℝ) = (Fintype.card V : ℝ) := by simp
      rw [hn] at this; nlinarith only [this, hsum_out, hW_le, hcard]
    linarith only [hδ_pos, hY_ge]
  let a : V → ℝ := fun i => x i + y i
  let B : ℝ := 3 * W - 1
  have hrev_fail' : thresholdV 3 D.rev (fun i => a i / B) 1 < 1 := by
    have hV_sc : thresholdV 3 D.rev (fun i => a i / B) 1 = thresholdV 3 D.rev a B / B ^ 2 := by
      unfold thresholdV
      have h3 : ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 2) = 3 := by norm_num
      rw [h3]
      have hy_sc : ∀ i, max 0 (1 - 3 * outSum D.rev (fun j => a j / B) i) =
          max 0 (B - 3 * outSum D.rev a i) / B := fun i => by
        have ho : outSum D.rev (fun j => a j / B) i = outSum D.rev a i / B := by
          unfold outSum; rw [← Finset.sum_div]
        rw [ho, show 1 - 3 * (outSum D.rev a i / B) = (B - 3 * outSum D.rev a i) / B by
          rw [sub_div, div_self hB_pos.ne']; ring]
        by_cases hc : 0 ≤ B - 3 * outSum D.rev a i
        · rw [max_eq_right hc, max_eq_right (div_nonneg hc hB_pos.le)]
        · push Not at hc; rw [max_eq_left hc.le, max_eq_left (div_nonpos_of_nonpos_of_nonneg hc.le hB_pos.le), zero_div]
      have hsum_y : ∑ i : V, (max 0 (1 - ((3 : ℕ) : ℝ) * outSum D.rev (fun j => a j / B) i)) ^ 2 =
          (∑ i : V, (max 0 (B - ((3 : ℕ) : ℝ) * outSum D.rev a i)) ^ 2) / B ^ 2 := by
        simp_rw [Nat.cast_ofNat, hy_sc, div_pow, ← Finset.sum_div]
      have hG_sc : gapQuad D.rev (fun j => a j / B) = gapQuad D.rev a / B ^ 2 := by
        unfold gapQuad gapSum; simp only [← Finset.sum_div]; rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hsum_y, hG_sc]; ring
    rw [hV_sc, div_lt_one (sq_pos_of_pos hB_pos)]
    have hEq_a : (fun i => x i + (((3 : ℕ) : ℝ) - 2) * y i) = a := by ext i; dsimp only [a]; norm_num
    have hEq_B : ((3 : ℕ) : ℝ) * W - 1 = B := by dsimp only [B]; norm_num
    rw [hEq_a, hEq_B] at hrev_fail; exact hrev_fail
  have hrev_W_lt1 := (ordinary_local_sinks_min_failure_q3 D.rev hrev_QF hno_source hsinks_rev hproper_rev
    (fun i => div_nonneg (add_nonneg (hx_nn i) (le_max_left _ _)) hB_pos.le) hrev_fail').1
  have hsum_a_gt : B < ∑ i : V, a i := by
    have hdiff : ∑ i : V, a i - B = 2 * (1 - W) - δ := by
      dsimp only [a, B, W, δ, Y]; rw [Finset.sum_add_distrib]; ring
    have hδ_bound : δ ≤ (1 - W) ^ 2 := by dsimp only [δ]; linarith only [hδ_le, hV_eq]
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun i _ => hx_nn i
    nlinarith only [hdiff, hδ_bound, hW_lt1, hW_nn]
  have hsum_div : ∑ i : V, a i / B ≤ 1 := by linarith only [hrev_W_lt1]
  rw [← Finset.sum_div, div_le_one hB_pos] at hsum_div
  linarith only [hsum_a_gt, hsum_div]

end Reversal

end StrongLocalMin

end DATG.Turn17

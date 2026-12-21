import Mathlib

/-!
# Interval Conditioning, Adaptive Radius Shipments, and Escape Bounds (DATG Batch 8 · Track A)

Standalone Lean 4.35 formalization of the headline universal theorems from:
* `research/dag_ch/dag_turn45_trackA.md` (§7.2 `(C3)`),
* `research/dag_ch/dag_turn47_trackA.md` (§2.3 `(S47)`, §4.1 `(E1)`),
* `research/dag_ch/dag_turn49_trackA.md` (§2.1 `(49P)`, §2.3 `(H, T)`,
  §3.1–3.2 `(49C1)–(49C2)`, §3.4 `(49C3)`, §4.1–4.2 `(49E)–(49I)`, §4.4 `(49K)`).

All results are completely self-contained (`import Mathlib`), use zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms, and depend strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace DATG.Batch8.TrackA

/-! ## Core Digraph, Matrix, and Quadratic Definitions -/

/-- Finite loopless oriented digraph on `V`. -/
structure OrientedDigraph (V : Type*) where
  adj : V → V → Prop
  [decAdj : DecidableRel adj]
  loopless : ∀ i, ¬ adj i i
  oriented : ∀ i j, adj i j → ¬ adj j i

attribute [instance] OrientedDigraph.decAdj

namespace OrientedDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real adjacency indicator matrix `A_{ij}`. -/
def A (D : OrientedDigraph V) (i j : V) : ℝ :=
  if D.adj i j then 1 else 0

/-- Real gap indicator matrix `F_{ij} = 1_{i ≠ j, ¬(i→j), ¬(j→i)}`. -/
def F (D : OrientedDigraph V) (i j : V) : ℝ :=
  if i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i then 1 else 0

/-- Out-neighborhood `O_i`. -/
def O (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.adj i j

/-- In-neighborhood `I_i`. -/
def I (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => D.adj j i

/-- Gap set `F_i`. -/
def Fset (D : OrientedDigraph V) (i : V) : Finset V :=
  Finset.univ.filter fun j => j ≠ i ∧ ¬ D.adj i j ∧ ¬ D.adj j i

/-- Forward covering operator `(B_q x)_i = x_i + q ∑_j A_{ij} x_j`. -/
def Bmul (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + q * ∑ j, D.A i j * x j

/-- Reverse covering operator `(B_qᵀ y)_i = y_i + q ∑_j A_{ji} y_j`. -/
def BTmul (D : OrientedDigraph V) (q : ℝ) (y : V → ℝ) (i : V) : ℝ :=
  y i + q * ∑ j, D.A j i * y j

/-- Covering quadratic matrix operator `(L_q x)_i = x_i + (q/(q-2)) ∑_j F_{ij} x_j`. -/
def Lmul (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  x i + (q / (q - 2)) * ∑ j, D.F i j * x j

/-- Covering quadratic form `Q_q(x) = xᵀ L_q x`. -/
def Qform (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) : ℝ :=
  ∑ i, x i * D.Lmul q x i

/-- Gap quadratic form `xᵀ F x`. -/
def Fform (D : OrientedDigraph V) (x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, D.F i j * x i * x j

/-- Adjacency bilinear form `uᵀ A x`. -/
def Abilin (D : OrientedDigraph V) (u x : V → ℝ) : ℝ :=
  ∑ i, ∑ j, D.A i j * u i * x j

/-- Reachability within `r` steps (including `0` steps / hold). -/
inductive Reach (D : OrientedDigraph V) : ℕ → V → V → Prop
  | refl (i : V) : D.Reach 0 i i
  | step {r : ℕ} {i j k : V} : D.adj i j → D.Reach r j k → D.Reach (r + 1) i k

/-- Reachability within at most `h` steps. -/
def ReachLe (D : OrientedDigraph V) (h : ℕ) (i j : V) : Prop :=
  ∃ r ≤ h, D.Reach r i j

/-- No directed closed walk of length `1 ≤ k ≤ q` (girth `> q`). -/
def NoShortCycle (D : OrientedDigraph V) (q : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ q → ∀ i, ¬ D.Reach k i i

/-- Triangle-free underlying graph (no undirected triangle). -/
def TriangleFree (D : OrientedDigraph V) : Prop :=
  ∀ i j k, (D.adj i j ∨ D.adj j i) → (D.adj j k ∨ D.adj k j) →
    ¬ (D.adj i k ∨ D.adj k i)

omit [Fintype V] [DecidableEq V] in
lemma A_nonneg (D : OrientedDigraph V) (i j : V) : 0 ≤ D.A i j := by
  unfold A; split_ifs <;> norm_num

omit [Fintype V] in
lemma F_nonneg (D : OrientedDigraph V) (i j : V) : 0 ≤ D.F i j := by
  unfold F; split_ifs <;> norm_num

omit [Fintype V] in
lemma F_symm (D : OrientedDigraph V) (i j : V) : D.F i j = D.F j i := by
  unfold F
  by_cases h : i ≠ j ∧ ¬ D.adj i j ∧ ¬ D.adj j i
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.2, h.2.1⟩]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'; exact h ⟨h'.1.symm, h'.2.2, h'.2.1⟩

omit [Fintype V] in
lemma A_add_AT_add_F (D : OrientedDigraph V) (i j : V) :
    (if i = j then (1 : ℝ) else 0) + D.A i j + D.A j i + D.F i j = 1 := by
  unfold A F
  by_cases heq : i = j
  · subst heq
    have hll := D.loopless i
    simp [hll]
  · by_cases hij : D.adj i j
    · have hji := D.oriented i j hij
      simp [heq, hij, hji]
    · by_cases hji : D.adj j i
      · simp [heq, hij, hji]
      · simp [heq, hij, hji]

lemma hL_identity (D : OrientedDigraph V) {q : ℝ} (hq : q ≠ 2) (x : V → ℝ) (i : V) :
    (q - 2) * D.Lmul q x i = q * (∑ j, x j) - D.Bmul q x i - D.BTmul q x i := by
  unfold Lmul Bmul BTmul
  have hh : q - 2 ≠ 0 := sub_ne_zero.mpr hq
  calc (q - 2) * (x i + q / (q - 2) * ∑ j, D.F i j * x j)
      = (q - 2) * x i + q * ∑ j, D.F i j * x j := by field_simp [hh]
    _ = q * ∑ j, ((if i = j then (1 : ℝ) else 0) + D.A i j + D.A j i + D.F i j) * x j
        - q * ∑ j, (if i = j then (1 : ℝ) else 0) * x j
        - q * ∑ j, D.A i j * x j - q * ∑ j, D.A j i * x j + (q - 2) * x i := by
          simp_rw [add_mul, Finset.sum_add_distrib]; ring
    _ = q * (∑ j, x j) - (x i + q * ∑ j, D.A i j * x j)
        - (x i + q * ∑ j, D.A j i * x j) := by
          simp_rw [D.A_add_AT_add_F i, one_mul]
          have hdiag : ∑ j, (if i = j then (1 : ℝ) else 0) * x j = x i := by
            simp
          rw [hdiag]; ring

lemma Qform_identity (D : OrientedDigraph V) {q : ℝ} (hq : q ≠ 2) (x : V → ℝ) :
    (q - 2) * D.Qform q x = q * (∑ i, x i) ^ 2 - 2 * ∑ i, x i * D.Bmul q x i := by
  unfold Qform
  rw [Finset.mul_sum]
  have hrew : ∀ i, (q - 2) * (x i * D.Lmul q x i) =
      x i * (q * (∑ j, x j) - D.Bmul q x i - D.BTmul q x i) := by
    intro i; rw [← D.hL_identity hq x i]; ring
  simp_rw [hrew]
  have hBT : ∑ i, x i * D.BTmul q x i = ∑ i, x i * D.Bmul q x i := by
    unfold BTmul Bmul
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  calc ∑ i, x i * (q * (∑ j, x j) - D.Bmul q x i - D.BTmul q x i)
      = q * (∑ i, x i) * (∑ j, x j) - ∑ i, x i * D.Bmul q x i - ∑ i, x i * D.BTmul q x i := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
    _ = q * (∑ i, x i) ^ 2 - 2 * ∑ i, x i * D.Bmul q x i := by
        rw [hBT]; ring

lemma Qform_eq_norm_add_F (D : OrientedDigraph V) (q : ℝ) (x : V → ℝ) :
    D.Qform q x = (∑ i, (x i) ^ 2) + (q / (q - 2)) * D.Fform x := by
  unfold Qform Lmul Fform
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => by ring
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Fform_symm_bilin (D : OrientedDigraph V) (x y : V → ℝ) :
    ∑ i, ∑ j, D.F i j * x i * y j = ∑ i, ∑ j, D.F i j * y i * x j := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [D.F_symm j i]; ring

omit [DecidableEq V] in
lemma Abilin_transpose (D : OrientedDigraph V) (u x : V → ℝ) :
    ∑ i, u i * ∑ j, D.A j i * x j = D.Abilin x u := by
  unfold Abilin
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end OrientedDigraph

/-- Reverse digraph `Dᵀ`. -/
def revDigraph {V : Type*} (D : OrientedDigraph V) : OrientedDigraph V where
  adj i j := D.adj j i
  loopless i := D.loopless i
  oriented i j h := D.oriented j i h

/-- Skew-symmetric zero-sum minimax helper: on any finite nonempty type, a real
skew-symmetric matrix `S` (`Sᵀ = -S`) admits a probability `α` with `S α ≤ 0`. -/
lemma exists_skew_minimax_prob {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (S : V → V → ℝ) (hskew : ∀ i j, S j i = - S i j) :
    ∃ α : V → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∀ i, ∑ j, S i j * α j ≤ 0) := by
  classical
  let K : Set (V → ℝ) := {y | ∀ i, ∑ j, S i j * y j ≥ 1}
  -- Consider the compact convex set C = {v | ∃ α ∈ Δ, ∀ i, v i ≥ (S α)_i} intersected with box,
  -- or apply Hahn-Banach separating the compact image of the simplex from the open positive orthant!
  let Δ : Set (V → ℝ) := {α | (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1}
  let img : Set (V → ℝ) := (fun α i => ∑ j, S i j * α j) '' Δ
  let posOrth : Set (V → ℝ) := {v | ∀ i, 0 < v i}
  by_contra hnone
  have hdisj : Disjoint img posOrth := by
    rw [Set.disjoint_left]
    rintro v ⟨α, hα, rfl⟩ hv
    -- If S α > 0 entrywise, then αᵀ S α > 0, contradicting skew-symmetry αᵀ S α = 0!
    have hpos : 0 < ∑ i, α i * ∑ j, S i j * α j := by
      have hne : ∃ i, 0 < α i := by
        by_contra h
        push Not at h
        have hzero : ∑ i, α i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (h i) (hα.1 i)
        linarith [hα.2]
      obtain ⟨i0, hi0⟩ := hne
      refine Finset.sum_pos' (fun i _ => mul_nonneg (hα.1 i) (le_of_lt (hv i))) ?_
      exact ⟨i0, Finset.mem_univ _, mul_pos hi0 (hv i0)⟩
    have hzero : ∑ i, α i * ∑ j, S i j * α j = 0 := by
      have h1 : ∑ i, α i * ∑ j, S i j * α j = - ∑ i, α i * ∑ j, S i j * α j := by
        calc ∑ i, α i * ∑ j, S i j * α j
            = ∑ i, ∑ j, S i j * (α i * α j) := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j, ∑ i, S i j * (α i * α j) := Finset.sum_comm
          _ = ∑ i, ∑ j, S j i * (α j * α i) := by rfl
          _ = ∑ i, ∑ j, (- S i j) * (α i * α j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hskew i j]; ring
          _ = - ∑ i, α i * ∑ j, S i j * α j := by
              simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    linarith
  -- Actually we want to separate `img` from `{v | ∀ i, v i ≤ 0}`, which is closed convex!
  let nonPos : Set (V → ℝ) := {v | ∀ i, v i ≤ 0}
  have hdisj' : Disjoint img nonPos := by
    rw [Set.disjoint_left]
    rintro v ⟨α, hα, rfl⟩ hv
    exact hnone ⟨α, hα.1, hα.2, hv⟩
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1 := by
      intro α hα i _
      refine ⟨hα.1 i, ?_⟩
      calc α i ≤ ∑ j, α j := Finset.single_le_sum (fun j _ => hα.1 j) (Finset.mem_univ i)
        _ = 1 := hα.2
    refine (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset ?_ hsub
    have h1 : IsClosed {α : V → ℝ | ∀ i, 0 ≤ α i} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i : V => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {α : V → ℝ | ∑ i : V, α i = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_conv : Convex ℝ Δ := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hx.2, hy.2]; linarith
  let Lmap : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun α i => ∑ j, S i j * α j
      map_add' := fun x y => by ext i; simp_rw [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }
  have hcont : Continuous Lmap :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul (continuous_apply j)
  have himg_compact : IsCompact img := hΔ_compact.image hcont
  have himg_conv : Convex ℝ img := hΔ_conv.linear_image Lmap
  have hnp_conv : Convex ℝ nonPos := fun x hx y hy a b ha hb _ i =>
    add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i)) (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  have hnp_closed : IsClosed nonPos := by
    simpa only [nonPos, Set.ofPred_forall] using
      isClosed_iInter fun i : V => isClosed_le (continuous_apply i) continuous_const
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed himg_conv himg_compact hnp_conv hnp_closed hdisj'
  let w : V → ℝ := fun i => f (Pi.single i 1)
  have hw_eval : ∀ z : V → ℝ, f z = ∑ i, w i * z i := by
    intro z
    have hz : z = ∑ i, z i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]; ring
  have hv_lt : v < 0 := by
    have h0 : (0 : V → ℝ) ∈ nonPos := fun _ => le_rfl
    have := hfv 0 h0
    linarith [map_zero f]
  have hw_nonpos : ∀ i, w i ≤ 0 := by
    intro i
    by_contra hi
    push Not at hi
    let t : ℝ := (|v| + 1) / w i
    have ht_nn : 0 ≤ t := div_nonneg (by positivity) (le_of_lt hi)
    let z : V → ℝ := fun j => if j = i then -t else 0
    have hz : z ∈ nonPos := fun j => by dsimp [z]; split_ifs <;> linarith
    have hf := hfv z hz
    have hev : f z = w i * (-t) := by
      rw [hw_eval]
      have : ∀ j, w j * z j = if j = i then w i * (-t) else 0 := fun j => by
        dsimp [z]; by_cases hj : j = i <;> simp [hj]
      simp [this]
    have hval : w i * (-t) = -(|v| + 1) := by
      dsimp [t]; field_simp [ne_of_gt hi]
    have hneg : v < -(|v| + 1) := by linarith [hf, hev, hval]
    linarith [neg_abs_le v]
  have hnw_sum_pos : 0 < ∑ i, (-w i) := by
    by_contra h
    push Not at h
    have hw0 : ∀ i, w i = 0 := fun i => by
      have h1 : -w i ≤ 0 :=
        (Finset.single_le_sum (fun j _ => neg_nonneg.mpr (hw_nonpos j)) (Finset.mem_univ i)).trans h
      linarith [hw_nonpos i]
    obtain ⟨i0⟩ := ‹Nonempty V›
    have hα0 : Pi.single i0 (1 : ℝ) ∈ Δ := by
      refine ⟨fun j => by simp only [Pi.single_apply]; split_ifs <;> norm_num, ?_⟩
      simp [Pi.single_apply]
    have hfu' := hfu _ ⟨_, hα0, rfl⟩
    have hf0 : f (Lmap (Pi.single i0 1)) = 0 := by rw [hw_eval]; simp [hw0]
    change f (Lmap (Pi.single i0 1)) < u at hfu'
    have hfv0 := hfv 0 (fun _ => le_rfl)
    linarith [map_zero f]
  let π : V → ℝ := fun i => (-w i) / ∑ j, (-w j)
  have hπ_nn : ∀ i, 0 ≤ π i := fun i => div_nonneg (neg_nonneg.mpr (hw_nonpos i)) (le_of_lt hnw_sum_pos)
  have hπ_sum : ∑ i, π i = 1 := by
    dsimp [π]; rw [← Finset.sum_div, div_self (ne_of_gt hnw_sum_pos)]
  have hπ_mem : π ∈ Δ := ⟨hπ_nn, hπ_sum⟩
  have hfu' := hfu _ ⟨π, hπ_mem, rfl⟩
  have hf_zero : f (Lmap π) = 0 := by
    rw [hw_eval]
    have h1 : ∑ i, w i * Lmap π i = -(∑ j, (-w j)) * ∑ i, π i * ∑ j, S i j * π j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [π, Lmap]
      field_simp [ne_of_gt hnw_sum_pos]
    have h2 : ∑ i, π i * ∑ j, S i j * π j = 0 := by
      have hs : ∑ i, π i * ∑ j, S i j * π j = - ∑ i, π i * ∑ j, S i j * π j := by
        calc ∑ i, π i * ∑ j, S i j * π j
            = ∑ i, ∑ j, S i j * (π i * π j) := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = ∑ j, ∑ i, S i j * (π i * π j) := Finset.sum_comm
          _ = ∑ i, ∑ j, S j i * (π j * π i) := rfl
          _ = ∑ i, ∑ j, (- S i j) * (π i * π j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hskew i j]; ring
          _ = - ∑ i, π i * ∑ j, S i j * π j := by
              simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [h1, h2, mul_zero]
  change f (Lmap π) < u at hfu'
  linarith

/-- Corollary: on any nonempty oriented digraph `D`, there is a probability `α`
with `(A α)_i ≤ 1/2` for all `i` (and symmetrically `(Aᵀ α)_i ≤ 1/2`). -/
lemma exists_oriented_half_prob {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (D : OrientedDigraph V) :
    ∃ α : V → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i = 1) ∧ (∀ i, ∑ j, D.A i j * α j ≤ (1 : ℝ) / 2) := by
  obtain ⟨α, hnn, hsum, hle⟩ := exists_skew_minimax_prob
    (fun i j => D.A i j - D.A j i) (fun i j => by ring)
  refine ⟨α, hnn, hsum, fun i => ?_⟩
  have h1 : ∑ j, (D.A i j - D.A j i) * α j ≤ 0 := hle i
  have h2 : ∑ j, (D.A i j + D.A j i) * α j ≤ ∑ j, α j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hsum1 := D.A_add_AT_add_F i j
    have hdiag : (0 : ℝ) ≤ if i = j then 1 else 0 := by split_ifs <;> norm_num
    have hF : 0 ≤ D.F i j := D.F_nonneg i j
    nlinarith [hnn j]
  have hadd : ∑ j, (D.A i j - D.A j i) * α j + ∑ j, (D.A i j + D.A j i) * α j =
      2 * ∑ j, D.A i j * α j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- On any nonempty oriented digraph `D`, there is a probability `σ` with `(Aᵀ - A) σ ≤ 0`
(equivalently `Bᵀ σ ≤ (3/2) 1` at `q = 3`). -/
lemma exists_oriented_skew_prob {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (D : OrientedDigraph V) :
    ∃ σ : V → ℝ, (∀ i, 0 ≤ σ i) ∧ (∑ i, σ i = 1) ∧
      (∀ i, ∑ j, (D.A j i - D.A i j) * σ j ≤ 0) ∧
      (∀ i, D.BTmul 3 σ i ≤ (3 : ℝ) / 2) := by
  obtain ⟨σ, hnn, hsum, hle⟩ := exists_skew_minimax_prob
    (fun i j => D.A j i - D.A i j) (fun i j => by ring)
  refine ⟨σ, hnn, hsum, hle, fun i => ?_⟩
  unfold OrientedDigraph.BTmul
  have h1 : ∑ j, (D.A j i - D.A i j) * σ j ≤ 0 := hle i
  have h2 : ∑ j, (D.A j i + D.A i j) * σ j ≤ 1 - σ i := by
    calc ∑ j, (D.A j i + D.A i j) * σ j
        ≤ ∑ j, (1 - (if i = j then (1 : ℝ) else 0)) * σ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hsum1 := D.A_add_AT_add_F i j
          have hF : 0 ≤ D.F i j := D.F_nonneg i j
          nlinarith [hnn j]
      _ = (∑ j, σ j) - ∑ j, (if i = j then (1 : ℝ) else 0) * σ j := by
          simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
      _ = 1 - σ i := by rw [hsum]; simp
  have hadd : ∑ j, (D.A j i - D.A i j) * σ j + ∑ j, (D.A j i + D.A i j) * σ j =
      2 * ∑ j, D.A j i * σ j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hσ_nn : 0 ≤ σ i := hnn i
  linarith

/-! ## Section 1: Complete `q = 3` Cyclic-Interval Attachment 1-Round Conditioning (`A45 (C3)`) -/

/-- Exact 8-weight `α` vector for `A45 (C3)` indexed on `-8..-1` (shift `k = r + 8`). -/
def alphaC3 : ℤ → ℤ
  | -8 => 1
  | -7 => -1
  | -6 => 0
  | -5 => -5
  | -4 => -2
  | -3 => -22
  | -2 => -12
  | -1 => -172
  | _  => 0

/-- Exact 8-weight `β` vector for `A45 (C3)` indexed on `-8..-1`. -/
def betaC3 : ℤ → ℤ
  | -8 => 2
  | -7 => -2
  | -6 => 6
  | -5 => -10
  | -4 => 23
  | -3 => -42
  | -2 => 88
  | -1 => -172
  | _  => 0

/-- Exact `c_r` multiplier on `2 a_r - 3 v_r` for `A45 (C3)`. -/
def cC3 : ℤ → ℤ
  | -5 => 4
  | -3 => 19
  | -1 => 84
  | 0  => 172
  | _  => 0

/-- Window sum `l_r = α_r + α_{r-1} + α_{r-2}`. -/
def lC3 (r : ℤ) : ℤ := alphaC3 r + alphaC3 (r - 1) + alphaC3 (r - 2)

/-- Window sum `m_r = β_r + β_{r-1} + β_{r-2}`. -/
def mC3 (r : ℤ) : ℤ := betaC3 r + betaC3 (r - 1) + betaC3 (r - 2)

/-- Coefficient of `a_r` on the LHS of `A45 (C3)`. -/
def coeffAC3 (r : ℤ) : ℤ :=
  3 * alphaC3 r - lC3 r + 3 * betaC3 (r - 2) - mC3 r + 2 * cC3 r

/-- Coefficient of `b_r` on the LHS of `A45 (C3)`. -/
def coeffBC3 (r : ℤ) : ℤ :=
  3 * alphaC3 r + 3 * betaC3 (r - 2) - 3 * mC3 r

/-- Coefficient of `u_r` on the LHS of `A45 (C3)`. -/
def coeffUC3 (r : ℤ) : ℤ :=
  3 * betaC3 (r - 2) - mC3 r

/-- Coefficient of `v_r` on the LHS of `A45 (C3)`. -/
def coeffVC3 (r : ℤ) : ℤ :=
  3 * betaC3 (r - 2) - 3 * mC3 r - 3 * cC3 r

/-- Coefficient of `e_r` on the LHS of `A45 (C3)`. -/
def coeffEC3 (r : ℤ) : ℤ :=
  lC3 r - mC3 r

private lemma coeffC3_check_all :
    (∀ r ∈ Finset.Icc (-8 : ℤ) 1,
      coeffAC3 r ≤ (if r = 0 then 876 else 0) ∧
      coeffBC3 r ≤ (if r = 0 then 516 else 0) ∧
      coeffUC3 r ≤ (if r = 0 then 348 else 0) ∧
      coeffVC3 r ≤ 0 ∧
      coeffEC3 r ≤ 0) ∧
    (-3 * ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), alphaC3 r - 640 + 1 = 0) ∧
    (3 * ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), betaC3 r + 320 + 1 = 0) := by
  decide

/-- **Theorem (A45 §7.2 `(C3)` — Complete `q = 3` translated-window certificate).**
For ANY index map `idx : ℤ → V` (covering arbitrary circle orders `N = 3d + 1`, arbitrary
wrap-arounds, and arbitrary balanced core extensions with column certificates `θ_r`),
if all variables `a, b, u, v, e, F_0, G_0 ≥ 0`, `G_0 ≥ 2 F_0`, `2 a ≥ 3 v`, and the
8 forward/reverse window equations `A_r = 0, C_r = 0` (`r = -8..-1`) hold, then
`F_0 + G_0 ≤ 876 a_{idx 0} + 516 b_{idx 0} + 348 u_{idx 0}`. -/
theorem cyclic_interval_C3_certificate {V : Type*}
    (idx : ℤ → V)
    (a b u v e : V → ℝ) (F0 G0 : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (he : ∀ i, 0 ≤ e i)
    (_hF0 : 0 ≤ F0) (_hG0 : 0 ≤ G0)
    (hGF : 2 * F0 ≤ G0)
    (h2a3v : ∀ i, 3 * v i ≤ 2 * a i)
    (hA : ∀ r ∈ Finset.Icc (-8 : ℤ) (-1),
      3 * (a (idx r) + b (idx r)) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 2, (a (idx (r + j)) - e (idx (r + j))) - 3 * F0 = 0)
    (hC : ∀ r ∈ Finset.Icc (-8 : ℤ) (-1),
      3 * (a (idx (r + 2)) + b (idx (r + 2)) + u (idx (r + 2)) + v (idx (r + 2))) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 2,
          (a (idx (r + j)) + 3 * b (idx (r + j)) + u (idx (r + j)) + 3 * v (idx (r + j)) +
            e (idx (r + j))) + 3 * G0 = 0) :
    F0 + G0 ≤ 876 * a (idx 0) + 516 * b (idx 0) + 348 * u (idx 0) := by
  have hsum_A : ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ) *
      (3 * (a (idx r) + b (idx r)) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 2, (a (idx (r + j)) - e (idx (r + j))) - 3 * F0) = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [hA r hr, mul_zero]
  have hsum_C : ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) *
      (3 * (a (idx (r + 2)) + b (idx (r + 2)) + u (idx (r + 2)) + v (idx (r + 2))) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 2,
          (a (idx (r + j)) + 3 * b (idx (r + j)) + u (idx (r + j)) + 3 * v (idx (r + j)) +
            e (idx (r + j))) + 3 * G0) = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [hC r hr, mul_zero]
  have hreidx_sum : ∀ (w : ℤ → ℤ) (g : V → ℝ),
      (∀ r, r ∉ Finset.Icc (-8 : ℤ) (-1) → w r = 0) →
      ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) *
        ∑ j ∈ Finset.Icc (0 : ℤ) 2, g (idx (r + j)) =
      ∑ s ∈ Finset.Icc (-8 : ℤ) 1, ((w s + w (s - 1) + w (s - 2) : ℤ) : ℝ) * g (idx s) := by
    intro w g hsupp
    have hIcc : Finset.Icc (0 : ℤ) 2 = {0, 1, 2} := by decide
    simp_rw [hIcc, Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)), Finset.sum_singleton]
    have hshift : ∀ k : ℤ, k ∈ ({0, 1, 2} : Finset ℤ) →
        ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
        ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (w (s - k) : ℝ) * g (idx s) := by
      intro k hk
      have h1 : ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
          ∑ s ∈ Finset.Icc (-8 + k) (-1 + k), (w (s - k) : ℝ) * g (idx s) := by
        refine Finset.sum_bij (fun r _ => r + k) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r1 _ r2 _ h; omega
        · intro s hs; refine ⟨s - k, ?_, by ring⟩; rw [Finset.mem_Icc] at hs ⊢; omega
        · intro r _; simp [add_sub_cancel_right]
      rw [h1]
      refine Finset.sum_subset ?_ ?_
      · intro s hs
        rw [Finset.mem_Icc] at hs ⊢
        fin_cases hk <;> omega
      · intro s hs hnot
        have hw0 : w (s - k) = 0 := hsupp _ fun hm => hnot (by
          rw [Finset.mem_Icc] at hm ⊢; omega)
        simp [hw0]
    calc ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * (g (idx (r + 0)) + (g (idx (r + 1)) + g (idx (r + 2))))
        = (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + 0))) +
          (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + 1))) +
          (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + 2))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; ring
      _ = (∑ s ∈ Finset.Icc (-8 : ℤ) 1, (w (s - 0) : ℝ) * g (idx s)) +
          (∑ s ∈ Finset.Icc (-8 : ℤ) 1, (w (s - 1) : ℝ) * g (idx s)) +
          (∑ s ∈ Finset.Icc (-8 : ℤ) 1, (w (s - 2) : ℝ) * g (idx s)) := by
          rw [hshift 0 (by decide), hshift 1 (by decide), hshift 2 (by decide)]
      _ = ∑ s ∈ Finset.Icc (-8 : ℤ) 1, ((w s + w (s - 1) + w (s - 2) : ℤ) : ℝ) * g (idx s) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by push_cast; ring
  have hreidx_single : ∀ (w : ℤ → ℤ) (k : ℤ) (g : V → ℝ),
      k ∈ ({0, 2} : Finset ℤ) →
      (∀ r, r ∉ Finset.Icc (-8 : ℤ) (-1) → w r = 0) →
      ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
      ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (w (s - k) : ℝ) * g (idx s) := by
    intro w k g hk hsupp
    have h1 : ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
        ∑ s ∈ Finset.Icc (-8 + k) (-1 + k), (w (s - k) : ℝ) * g (idx s) := by
      refine Finset.sum_bij (fun r _ => r + k) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r1 _ r2 _ h; omega
      · intro s hs; refine ⟨s - k, ?_, by ring⟩; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro r _; simp [add_sub_cancel_right]
    rw [h1]
    refine Finset.sum_subset ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; fin_cases hk <;> omega
    · intro s _ hnot
      have hw0 : w (s - k) = 0 := hsupp _ fun hm => hnot (by
        rw [Finset.mem_Icc] at hm ⊢; omega)
      simp [hw0]
  have hsupp_a : ∀ r, r ∉ Finset.Icc (-8 : ℤ) (-1) → alphaC3 r = 0 := by
    intro r hr; rw [Finset.mem_Icc] at hr; unfold alphaC3; split <;> omega
  have hsupp_b : ∀ r, r ∉ Finset.Icc (-8 : ℤ) (-1) → betaC3 r = 0 := by
    intro r hr; rw [Finset.mem_Icc] at hr; unfold betaC3; split <;> omega
  -- Expand `hsum_A` and `hsum_C` over `s ∈ Icc (-8) 1`.
  have hA_exp :
      ∑ s ∈ Finset.Icc (-8 : ℤ) 1,
        (((3 * alphaC3 s - lC3 s : ℤ) : ℝ) * a (idx s) +
         ((3 * alphaC3 s : ℤ) : ℝ) * b (idx s) +
         ((lC3 s : ℤ) : ℝ) * e (idx s)) -
      3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ)) * F0 = 0 := by
    have hsplit : ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ) *
        (3 * (a (idx r) + b (idx r)) -
          ∑ j ∈ Finset.Icc (0 : ℤ) 2, (a (idx (r + j)) - e (idx (r + j))) - 3 * F0) =
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ) * a (idx (r + 0))) +
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ) * b (idx (r + 0))) -
        (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, a (idx (r + j))) +
        (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, e (idx (r + j))) -
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ)) * F0 := by
      have ht : ∀ r : ℤ, (alphaC3 r : ℝ) *
          (3 * (a (idx r) + b (idx r)) -
            ∑ j ∈ Finset.Icc (0 : ℤ) 2, (a (idx (r + j)) - e (idx (r + j))) - 3 * F0) =
          3 * ((alphaC3 r : ℝ) * a (idx (r + 0))) +
          3 * ((alphaC3 r : ℝ) * b (idx (r + 0))) -
          ((alphaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, a (idx (r + j))) +
          ((alphaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, e (idx (r + j))) -
          3 * (alphaC3 r : ℝ) * F0 := fun r => by
        rw [add_zero, Finset.sum_sub_distrib]; ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit, hreidx_single alphaC3 0 a (by decide) hsupp_a,
        hreidx_single alphaC3 0 b (by decide) hsupp_a,
        hreidx_sum alphaC3 a hsupp_a, hreidx_sum alphaC3 e hsupp_a] at hsum_A
    have h1 : ∀ s ∈ Finset.Icc (-8 : ℤ) 1,
        (((3 * alphaC3 s - lC3 s : ℤ) : ℝ) * a (idx s) +
         ((3 * alphaC3 s : ℤ) : ℝ) * b (idx s) +
         ((lC3 s : ℤ) : ℝ) * e (idx s)) =
        ((3 * alphaC3 s : ℤ) : ℝ) * a (idx s) +
        ((3 * alphaC3 s : ℤ) : ℝ) * b (idx s) -
        ((lC3 s : ℤ) : ℝ) * a (idx s) +
        ((lC3 s : ℤ) : ℝ) * e (idx s) := fun s _ => by push_cast; ring
    have h2 : ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (lC3 s : ℝ) * a (idx s) =
        ∑ s ∈ Finset.Icc (-8 : ℤ) 1,
          ((alphaC3 s + alphaC3 (s - 1) + alphaC3 (s - 2) : ℤ) : ℝ) * a (idx s) :=
      Finset.sum_congr rfl fun s _ => by unfold lC3; simp only
    have h3 : ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (lC3 s : ℝ) * e (idx s) =
        ∑ s ∈ Finset.Icc (-8 : ℤ) 1,
          ((alphaC3 s + alphaC3 (s - 1) + alphaC3 (s - 2) : ℤ) : ℝ) * e (idx s) :=
      Finset.sum_congr rfl fun s _ => by unfold lC3; simp only
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib, h2, h3]
    have h4a : ∑ s ∈ Finset.Icc (-8 : ℤ) 1, ((3 * alphaC3 s : ℤ) : ℝ) * a (idx s) =
        3 * ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (alphaC3 (s - 0) : ℝ) * a (idx s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [sub_zero]; push_cast; ring
    have h4b : ∑ s ∈ Finset.Icc (-8 : ℤ) 1, ((3 * alphaC3 s : ℤ) : ℝ) * b (idx s) =
        3 * ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (alphaC3 (s - 0) : ℝ) * b (idx s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [sub_zero]; push_cast; ring
    rw [h4a, h4b]; linarith only [hsum_A]
  have hC_exp :
      ∑ s ∈ Finset.Icc (-8 : ℤ) 1,
        (((3 * betaC3 (s - 2) - mC3 s : ℤ) : ℝ) * a (idx s) +
         ((3 * betaC3 (s - 2) - 3 * mC3 s : ℤ) : ℝ) * b (idx s) +
         ((3 * betaC3 (s - 2) - mC3 s : ℤ) : ℝ) * u (idx s) +
         ((3 * betaC3 (s - 2) - 3 * mC3 s : ℤ) : ℝ) * v (idx s) +
         ((-mC3 s : ℤ) : ℝ) * e (idx s)) +
      3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ)) * G0 = 0 := by
    have hsplit : ∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) *
        (3 * (a (idx (r + 2)) + b (idx (r + 2)) + u (idx (r + 2)) + v (idx (r + 2))) -
          ∑ j ∈ Finset.Icc (0 : ℤ) 2,
            (a (idx (r + j)) + 3 * b (idx (r + j)) + u (idx (r + j)) + 3 * v (idx (r + j)) +
              e (idx (r + j))) + 3 * G0) =
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * a (idx (r + 2))) +
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * b (idx (r + 2))) +
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * u (idx (r + 2))) +
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * v (idx (r + 2))) -
        (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, a (idx (r + j))) -
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, b (idx (r + j))) -
        (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, u (idx (r + j))) -
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, v (idx (r + j))) -
        (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, e (idx (r + j))) +
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ)) * G0 := by
      have ht : ∀ r : ℤ, (betaC3 r : ℝ) *
          (3 * (a (idx (r + 2)) + b (idx (r + 2)) + u (idx (r + 2)) + v (idx (r + 2))) -
            ∑ j ∈ Finset.Icc (0 : ℤ) 2,
              (a (idx (r + j)) + 3 * b (idx (r + j)) + u (idx (r + j)) + 3 * v (idx (r + j)) +
                e (idx (r + j))) + 3 * G0) =
          3 * ((betaC3 r : ℝ) * a (idx (r + 2))) +
          3 * ((betaC3 r : ℝ) * b (idx (r + 2))) +
          3 * ((betaC3 r : ℝ) * u (idx (r + 2))) +
          3 * ((betaC3 r : ℝ) * v (idx (r + 2))) -
          ((betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, a (idx (r + j))) -
          3 * ((betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, b (idx (r + j))) -
          ((betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, u (idx (r + j))) -
          3 * ((betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, v (idx (r + j))) -
          ((betaC3 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 2, e (idx (r + j))) +
          3 * (betaC3 r : ℝ) * G0 := fun r => by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit,
        hreidx_single betaC3 2 a (by decide) hsupp_b,
        hreidx_single betaC3 2 b (by decide) hsupp_b,
        hreidx_single betaC3 2 u (by decide) hsupp_b,
        hreidx_single betaC3 2 v (by decide) hsupp_b,
        hreidx_sum betaC3 a hsupp_b, hreidx_sum betaC3 b hsupp_b,
        hreidx_sum betaC3 u hsupp_b, hreidx_sum betaC3 v hsupp_b,
        hreidx_sum betaC3 e hsupp_b] at hsum_C
    convert hsum_C using 1
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    unfold mC3; push_cast; ring
  have hcheck := coeffC3_check_all
  have hα_sum : -3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ)) - 640 + 1 = 0 := by
    exact_mod_cast hcheck.2.1
  have hβ_sum : 3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ)) + 320 + 1 = 0 := by
    exact_mod_cast hcheck.2.2
  have hc_term : 0 ≤ ∑ s ∈ Finset.Icc (-8 : ℤ) 1, (cC3 s : ℝ) * (2 * a (idx s) - 3 * v (idx s)) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (sub_nonneg.mpr (h2a3v (idx s)))
    exact_mod_cast (by unfold cC3; split <;> omega : (0 : ℤ) ≤ cC3 s)
  have hLHS_le :
      (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
        (((coeffAC3 s : ℤ) : ℝ) * a (idx s) +
         ((coeffBC3 s : ℤ) : ℝ) * b (idx s) +
         ((coeffUC3 s : ℤ) : ℝ) * u (idx s) +
         ((coeffVC3 s : ℤ) : ℝ) * v (idx s) +
         ((coeffEC3 s : ℤ) : ℝ) * e (idx s))) ≤
      876 * a (idx 0) + 516 * b (idx 0) + 348 * u (idx 0) := by
    have hRHS_eq : 876 * a (idx 0) + 516 * b (idx 0) + 348 * u (idx 0) =
        ∑ s ∈ Finset.Icc (-8 : ℤ) 1,
          (((if s = 0 then (876 : ℤ) else 0) : ℝ) * a (idx s) +
           ((if s = 0 then (516 : ℤ) else 0) : ℝ) * b (idx s) +
           ((if s = 0 then (348 : ℤ) else 0) : ℝ) * u (idx s)) := by
      simp_rw [Finset.sum_add_distrib]
      have h0mem : (0 : ℤ) ∈ Finset.Icc (-8 : ℤ) 1 := by decide
      simp [Finset.sum_ite_eq', h0mem]
    rw [hRHS_eq]
    refine Finset.sum_le_sum fun s hs => ?_
    obtain ⟨hca, hcb, hcu, hcv, hce⟩ := hcheck.1 s hs
    have ha_le := mul_le_mul_of_nonneg_right (show (coeffAC3 s : ℝ) ≤ ((if s = 0 then (876 : ℤ) else 0) : ℝ) by exact_mod_cast hca) (ha (idx s))
    have hb_le := mul_le_mul_of_nonneg_right (show (coeffBC3 s : ℝ) ≤ ((if s = 0 then (516 : ℤ) else 0) : ℝ) by exact_mod_cast hcb) (hb (idx s))
    have hu_le := mul_le_mul_of_nonneg_right (show (coeffUC3 s : ℝ) ≤ ((if s = 0 then (348 : ℤ) else 0) : ℝ) by exact_mod_cast hcu) (hu (idx s))
    have hv_le := mul_le_mul_of_nonneg_right (show (coeffVC3 s : ℝ) ≤ (0 : ℝ) by exact_mod_cast hcv) (hv (idx s))
    have he_le := mul_le_mul_of_nonneg_right (show (coeffEC3 s : ℝ) ≤ (0 : ℝ) by exact_mod_cast hce) (he (idx s))
    linarith
  have hcombine : F0 + G0 ≤
      (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
        (((coeffAC3 s : ℤ) : ℝ) * a (idx s) +
         ((coeffBC3 s : ℤ) : ℝ) * b (idx s) +
         ((coeffUC3 s : ℤ) : ℝ) * u (idx s) +
         ((coeffVC3 s : ℤ) : ℝ) * v (idx s) +
         ((coeffEC3 s : ℤ) : ℝ) * e (idx s))) := by
    have hsum_eq :
        (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
          (((coeffAC3 s : ℤ) : ℝ) * a (idx s) +
           ((coeffBC3 s : ℤ) : ℝ) * b (idx s) +
           ((coeffUC3 s : ℤ) : ℝ) * u (idx s) +
           ((coeffVC3 s : ℤ) : ℝ) * v (idx s) +
           ((coeffEC3 s : ℤ) : ℝ) * e (idx s))) -
        (∑ s ∈ Finset.Icc (-8 : ℤ) 1, (cC3 s : ℝ) * (2 * a (idx s) - 3 * v (idx s))) -
        (320 * (G0 - 2 * F0) + F0 + G0) =
        (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
          (((3 * alphaC3 s - lC3 s : ℤ) : ℝ) * a (idx s) +
           ((3 * alphaC3 s : ℤ) : ℝ) * b (idx s) +
           ((lC3 s : ℤ) : ℝ) * e (idx s))) -
        3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ)) * F0 +
        ((∑ s ∈ Finset.Icc (-8 : ℤ) 1,
          (((3 * betaC3 (s - 2) - mC3 s : ℤ) : ℝ) * a (idx s) +
           ((3 * betaC3 (s - 2) - 3 * mC3 s : ℤ) : ℝ) * b (idx s) +
           ((3 * betaC3 (s - 2) - mC3 s : ℤ) : ℝ) * u (idx s) +
           ((3 * betaC3 (s - 2) - 3 * mC3 s : ℤ) : ℝ) * v (idx s) +
           ((-mC3 s : ℤ) : ℝ) * e (idx s))) +
         3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ)) * G0) := by
      have hvar :
          (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
            (((coeffAC3 s : ℤ) : ℝ) * a (idx s) +
             ((coeffBC3 s : ℤ) : ℝ) * b (idx s) +
             ((coeffUC3 s : ℤ) : ℝ) * u (idx s) +
             ((coeffVC3 s : ℤ) : ℝ) * v (idx s) +
             ((coeffEC3 s : ℤ) : ℝ) * e (idx s))) -
          (∑ s ∈ Finset.Icc (-8 : ℤ) 1, (cC3 s : ℝ) * (2 * a (idx s) - 3 * v (idx s))) =
          (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
            (((3 * alphaC3 s - lC3 s : ℤ) : ℝ) * a (idx s) +
             ((3 * alphaC3 s : ℤ) : ℝ) * b (idx s) +
             ((lC3 s : ℤ) : ℝ) * e (idx s))) +
          (∑ s ∈ Finset.Icc (-8 : ℤ) 1,
            (((3 * betaC3 (s - 2) - mC3 s : ℤ) : ℝ) * a (idx s) +
             ((3 * betaC3 (s - 2) - 3 * mC3 s : ℤ) : ℝ) * b (idx s) +
             ((3 * betaC3 (s - 2) - mC3 s : ℤ) : ℝ) * u (idx s) +
             ((3 * betaC3 (s - 2) - 3 * mC3 s : ℤ) : ℝ) * v (idx s) +
             ((-mC3 s : ℤ) : ℝ) * e (idx s))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by
          unfold coeffAC3 coeffBC3 coeffUC3 coeffVC3 coeffEC3; push_cast; ring
      have hconst : -(320 * (G0 - 2 * F0) + F0 + G0) =
          -3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (alphaC3 r : ℝ)) * F0 +
          3 * (∑ r ∈ Finset.Icc (-8 : ℤ) (-1), (betaC3 r : ℝ)) * G0 := by
        linear_combination -F0 * hα_sum - G0 * hβ_sum
      linarith
    linarith [hA_exp, hC_exp, hc_term, hGF]
  linarith

/-! ## Section 2: `q = 4` Disjoint-Ball Charge & Translated-Window Theorem (`A49 (49C1)–(49C2)`) -/

/-- **Lemma (A49 §3.1 — Minimum incoming probability mass bound at girth `> 4`).**
For any probability `p` on a finite loopless oriented digraph with girth `> 4`,
`min_x (∑_y A_{yx} p_y) ≤ 1/3`. -/
lemma min_in_mass_le_one_third_girth4 {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (D : OrientedDigraph V) (hg : D.NoShortCycle 4)
    (p : V → ℝ) (hp_nn : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1) :
    ∃ x : V, ∑ y, D.A y x * p y ≤ (1 : ℝ) / 3 := by
  let InM : V → ℝ := fun x => ∑ y, D.A y x * p y
  let OutM : V → ℝ := fun x => ∑ y, D.A x y * p y
  let μ : ℝ := ∑ x, p x * InM x
  have hIO : ∑ x, p x * OutM x = μ := by
    dsimp [μ, OutM, InM]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  by_contra hnone
  push Not at hnone
  let S : Finset V := Finset.univ.filter fun x => 0 < p x
  have hS_ne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∑ i, p i = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra hne
      have hi : 0 < p i := lt_of_le_of_ne (hp_nn i) (Ne.symm hne)
      have : i ∈ S := by simp [S, hi]
      rw [h] at this; exact Finset.notMem_empty _ this
    linarith
  obtain ⟨x0, hx0, hδ_min⟩ := S.exists_min_image InM hS_ne
  let δ : ℝ := InM x0
  have hδ_gt : (1 : ℝ) / 3 < δ := hnone x0
  have hδ_pos : 0 < δ := by linarith
  have hIn_ge : ∀ x, 0 < p x → δ ≤ InM x := fun x hx => hδ_min x (by simp [S, hx])
  have hμ_ge : δ ≤ μ := by
    calc δ = ∑ x, p x * δ := by rw [← Finset.sum_mul, hp_sum, one_mul]
      _ ≤ ∑ x, p x * InM x := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hx : 0 < p x
          · exact mul_le_mul_of_nonneg_left (hIn_ge x hx) (le_of_lt hx)
          · have h0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp_nn x)
            simp [h0]
  have hμ_pos : 0 < μ := by linarith
  -- At girth > 4, the 1-or-2-step backward set `Rm x` and forward set `Rp x` are disjoint!
  classical
  let Rm : V → Finset V := fun x => Finset.univ.filter fun y => D.adj y x = true ∨ ∃ z, D.adj y z ∧ D.adj z x
  let Rp : V → Finset V := fun x => Finset.univ.filter fun y => D.adj x y = true ∨ ∃ z, D.adj x z ∧ D.adj z y
  let Rminus : V → ℝ := fun x => ∑ y ∈ Rm x, p y
  let Rplus : V → ℝ := fun x => ∑ y ∈ Rp x, p y
  have hdisj : ∀ x, Disjoint (Rm x) (Rp x) := by
    intro x
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    simp only [Rm, Rp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h1a | ⟨z1, h1b, h1c⟩
    · rcases h2 with h2a | ⟨z2, h2b, h2c⟩
      · exact D.oriented y x (by simpa using h1a) (by simpa using h2a)
      · exact hg 3 (by decide) (by decide) x (.step h2b (.step h2c (.step (by simpa using h1a) (.refl x))))
    · rcases h2 with h2a | ⟨z2, h2b, h2c⟩
      · exact hg 3 (by decide) (by decide) x (.step (by simpa using h2a) (.step h1b (.step h1c (.refl x))))
      · exact hg 4 (by decide) (by decide) x (.step h2b (.step h2c (.step h1b (.step h1c (.refl x)))))
  have hR_sum : ∀ x, Rminus x + Rplus x ≤ 1 := by
    intro x
    calc Rminus x + Rplus x = ∑ y ∈ Rm x ∪ Rp x, p y := (Finset.sum_union (hdisj x)).symm
      _ ≤ ∑ y, p y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hp_nn y
      _ = 1 := hp_sum
  -- On `I_x`, oriented pairs have mass `≤ I_x^2 / 2`, giving `Rminus x ≥ δ + I_x / 2` when `I_x > 0`.
  have hRm_ge : ∀ x, 0 < InM x → δ + InM x / 2 ≤ Rminus x := by
    intro x hIx
    have hIsub : D.I x ⊆ Rm x := fun y hy => by
      simp [Rm]; exact Or.inl (by simpa [OrientedDigraph.I] using hy)
    have hInM_eq : InM x = ∑ y ∈ D.I x, p y := by
      dsimp [InM]; simp [OrientedDigraph.A, OrientedDigraph.I, Finset.sum_filter]
    have hRdiff : ∑ y ∈ Rm x \ D.I x, p y = Rminus x - InM x := by
      have hs := Finset.sum_sdiff hIsub (f := p); linarith
    have hper : ∀ z ∈ D.I x, InM z ≤ (∑ y ∈ D.I x, D.A y z * p y) + (Rminus x - InM x) := by
      intro z hz
      have hzx : D.adj z x := by simpa [OrientedDigraph.I] using hz
      have hsub : ∀ y, D.A y z * p y ≤ (if y ∈ D.I x then D.A y z * p y else 0) +
          (if y ∈ Rm x \ D.I x then p y else 0) := by
        intro y
        by_cases hyz : D.adj y z
        · have hyRm : y ∈ Rm x := by simp [Rm]; exact Or.inr ⟨z, hyz, hzx⟩
          by_cases hyI : y ∈ D.I x
          · simp [OrientedDigraph.A, hyz, hyI]
          · simp [OrientedDigraph.A, hyz, hyI, Finset.mem_sdiff, hyRm]
        · simp [OrientedDigraph.A, hyz]
          split_ifs <;> linarith [hp_nn y]
      calc InM z = ∑ y, D.A y z * p y := rfl
        _ ≤ ∑ y, ((if y ∈ D.I x then D.A y z * p y else 0) +
                  (if y ∈ Rm x \ D.I x then p y else 0)) := Finset.sum_le_sum fun y _ => hsub y
        _ = (∑ y ∈ D.I x, D.A y z * p y) + ∑ y ∈ Rm x \ D.I x, p y := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ y ∈ D.I x, D.A y z * p y) + (Rminus x - InM x) := by rw [hRdiff]
    have hori_sum : ∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y ≤ (InM x) ^ 2 / 2 := by
      have hdup : 2 * ∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y ≤ (∑ z ∈ D.I x, p z) ^ 2 := by
        have h1 : 2 * ∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y =
            ∑ z ∈ D.I x, ∑ y ∈ D.I x, (D.A y z + D.A z y) * p z * p y := by
          have hs : ∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A z y * p z * p y =
              ∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
          calc 2 * ∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y
              = (∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y) +
                (∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A z y * p z * p y) := by rw [hs]; ring
            _ = ∑ z ∈ D.I x, ∑ y ∈ D.I x, (D.A y z + D.A z y) * p z * p y := by
                simp_rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
        rw [h1]
        calc ∑ z ∈ D.I x, ∑ y ∈ D.I x, (D.A y z + D.A z y) * p z * p y
            ≤ ∑ z ∈ D.I x, ∑ y ∈ D.I x, p z * p y := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => by
                have hA1 : D.A y z + D.A z y ≤ 1 := by
                  unfold OrientedDigraph.A
                  by_cases h : D.adj y z
                  · simp [h, D.oriented y z h]
                  · by_cases h' : D.adj z y <;> simp [h, h']
                nlinarith [hA1, mul_nonneg (hp_nn z) (hp_nn y)]
          _ = (∑ z ∈ D.I x, p z) ^ 2 := by
              rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      rw [← hInM_eq] at hdup; linarith
    have hlow : InM x * δ ≤ ∑ z ∈ D.I x, p z * InM z := by
      calc InM x * δ = ∑ z ∈ D.I x, p z * δ := by rw [hInM_eq, Finset.sum_mul]
        _ ≤ ∑ z ∈ D.I x, p z * InM z := Finset.sum_le_sum fun z _ => by
            by_cases hz : 0 < p z
            · exact mul_le_mul_of_nonneg_left (hIn_ge z hz) (le_of_lt hz)
            · have h0 : p z = 0 := le_antisymm (not_lt.mp hz) (hp_nn z)
              simp [h0]
    have hhigh : ∑ z ∈ D.I x, p z * InM z ≤
        (InM x) ^ 2 / 2 + InM x * (Rminus x - InM x) := by
      calc ∑ z ∈ D.I x, p z * InM z
          ≤ ∑ z ∈ D.I x, p z * ((∑ y ∈ D.I x, D.A y z * p y) + (Rminus x - InM x)) :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hper z hz) (hp_nn z)
        _ = (∑ z ∈ D.I x, ∑ y ∈ D.I x, D.A y z * p z * p y) +
            (∑ z ∈ D.I x, p z) * (Rminus x - InM x) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (InM x) ^ 2 / 2 + InM x * (Rminus x - InM x) := by
            rw [← hInM_eq]; linarith
    nlinarith
  have hRp_ge : ∀ x, (OutM x) ^ 2 / 2 + ∑ z, D.A x z * p z * OutM z ≤ OutM x * Rplus x := by
    intro x
    have hOsub : D.O x ⊆ Rp x := fun y hy => by
      simp [Rp]; exact Or.inl (by simpa [OrientedDigraph.O] using hy)
    have hOut_eq : OutM x = ∑ y ∈ D.O x, p y := by
      dsimp [OutM]; simp [OrientedDigraph.A, OrientedDigraph.O, Finset.sum_filter]
    have hRdiff : ∑ y ∈ Rp x \ D.O x, p y = Rplus x - OutM x := by
      have hs := Finset.sum_sdiff hOsub (f := p); linarith
    have hper : ∀ z ∈ D.O x, OutM z ≤ (∑ y ∈ D.O x, D.A z y * p y) + (Rplus x - OutM x) := by
      intro z hz
      have hxz : D.adj x z := by simpa [OrientedDigraph.O] using hz
      have hstep : ∀ y, D.A z y * p y ≤ (if y ∈ D.O x then D.A z y * p y else 0) +
          (if y ∈ Rp x \ D.O x then p y else 0) := by
        intro y
        by_cases hzy : D.adj z y
        · have hyRp : y ∈ Rp x := by simp [Rp]; exact Or.inr ⟨z, hxz, hzy⟩
          by_cases hyO : y ∈ D.O x
          · simp [OrientedDigraph.A, hzy, hyO]
          · simp [OrientedDigraph.A, hzy, hyO, Finset.mem_sdiff, hyRp]
        · simp [OrientedDigraph.A, hzy]
          split_ifs <;> linarith [hp_nn y]
      calc OutM z = ∑ y, D.A z y * p y := rfl
        _ ≤ ∑ y, ((if y ∈ D.O x then D.A z y * p y else 0) +
                  (if y ∈ Rp x \ D.O x then p y else 0)) := Finset.sum_le_sum fun y _ => hstep y
        _ = (∑ y ∈ D.O x, D.A z y * p y) + ∑ y ∈ Rp x \ D.O x, p y := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                Finset.sum_ite_mem, Finset.univ_inter]
        _ = (∑ y ∈ D.O x, D.A z y * p y) + (Rplus x - OutM x) := by rw [hRdiff]
    have hsum_z : ∑ z, D.A x z * p z * OutM z = ∑ z ∈ D.O x, p z * OutM z := by
      simp [OrientedDigraph.A, OrientedDigraph.O, Finset.sum_filter]
    have hori_sum : ∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y ≤ (OutM x) ^ 2 / 2 := by
      have hdup : 2 * ∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y ≤ (∑ z ∈ D.O x, p z) ^ 2 := by
        have h1 : 2 * ∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y =
            ∑ z ∈ D.O x, ∑ y ∈ D.O x, (D.A z y + D.A y z) * p z * p y := by
          have hs : ∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A y z * p z * p y =
              ∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
          calc 2 * ∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y
              = (∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y) +
                (∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A y z * p z * p y) := by rw [hs]; ring
            _ = ∑ z ∈ D.O x, ∑ y ∈ D.O x, (D.A z y + D.A y z) * p z * p y := by
                simp_rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
        rw [h1]
        calc ∑ z ∈ D.O x, ∑ y ∈ D.O x, (D.A z y + D.A y z) * p z * p y
            ≤ ∑ z ∈ D.O x, ∑ y ∈ D.O x, p z * p y := Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun y _ => by
                have hA1 : D.A z y + D.A y z ≤ 1 := by
                  unfold OrientedDigraph.A
                  by_cases h : D.adj z y
                  · simp [h, D.oriented z y h]
                  · by_cases h' : D.adj y z <;> simp [h, h']
                nlinarith [hA1, mul_nonneg (hp_nn z) (hp_nn y)]
          _ = (∑ z ∈ D.O x, p z) ^ 2 := by
              rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm
      rw [← hOut_eq] at hdup; linarith
    have hmul : ∑ z ∈ D.O x, p z * OutM z ≤
        (OutM x) ^ 2 / 2 + OutM x * (Rplus x - OutM x) := by
      calc ∑ z ∈ D.O x, p z * OutM z
          ≤ ∑ z ∈ D.O x, p z * ((∑ y ∈ D.O x, D.A z y * p y) + (Rplus x - OutM x)) :=
            Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hper z hz) (hp_nn z)
        _ = (∑ z ∈ D.O x, ∑ y ∈ D.O x, D.A z y * p z * p y) +
            (∑ z ∈ D.O x, p z) * (Rplus x - OutM x) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (OutM x) ^ 2 / 2 + OutM x * (Rplus x - OutM x) := by
            rw [← hOut_eq]; linarith
    rw [hsum_z]; linarith
  -- Average `OutM x * (Rminus x + Rplus x ≤ 1)` over `p`!
  let H := ∑ x, p x * InM x * OutM x
  let K := ∑ x, p x * (OutM x) ^ 2
  have hRm_avg : ∑ x, p x * OutM x * Rminus x ≥ δ * μ + H / 2 := by
    calc ∑ x, p x * OutM x * Rminus x
        ≥ ∑ x, p x * OutM x * (δ + InM x / 2) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hIx : 0 < InM x
          · exact mul_le_mul_of_nonneg_left (hRm_ge x hIx)
              (mul_nonneg (hp_nn x) (Finset.sum_nonneg fun y _ => mul_nonneg (D.A_nonneg x y) (hp_nn y)))
          · by_cases hpx : 0 < p x
            · exact absurd (lt_of_lt_of_le hδ_pos (hIn_ge x hpx)) (by linarith)
            · have h0 : p x = 0 := le_antisymm (not_lt.mp hpx) (hp_nn x)
              simp [h0]
      _ = δ * μ + H / 2 := by
          have ht : ∀ x, p x * OutM x * (δ + InM x / 2) = δ * (p x * OutM x) + (p x * InM x * OutM x) / 2 := fun _ => by ring
          simp_rw [ht]
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
          congr 1; rw [← hIO]
  have hRp_avg : ∑ x, p x * OutM x * Rplus x ≥ K / 2 + H := by
    have hsum_z : ∑ x, p x * ∑ z, D.A x z * p z * OutM z = H := by
      dsimp [H, InM]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ => by ring
    calc ∑ x, p x * OutM x * Rplus x
        ≥ ∑ x, p x * ((OutM x) ^ 2 / 2 + ∑ z, D.A x z * p z * OutM z) :=
          Finset.sum_le_sum fun x _ => by
            have := mul_le_mul_of_nonneg_left (hRp_ge x) (hp_nn x)
            linarith
      _ = K / 2 + H := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · dsimp [K]; rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun x _ => by ring
  have htotal : δ * μ + (3 / 2 : ℝ) * H + K / 2 ≤ μ := by
    have hle : ∑ x, p x * OutM x * (Rminus x + Rplus x) ≤ μ := by
      calc ∑ x, p x * OutM x * (Rminus x + Rplus x)
          ≤ ∑ x, p x * OutM x * 1 := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hR_sum x)
              (mul_nonneg (hp_nn x) (Finset.sum_nonneg fun y _ => mul_nonneg (D.A_nonneg x y) (hp_nn y)))
        _ = μ := by simp [hIO]
    have hsplit : ∑ x, p x * OutM x * (Rminus x + Rplus x) =
        ∑ x, p x * OutM x * Rminus x + ∑ x, p x * OutM x * Rplus x := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  have hH_ge : δ * μ ≤ H := by
    calc δ * μ = ∑ x, p x * OutM x * δ := by rw [← Finset.sum_mul, hIO]; ring
      _ ≤ ∑ x, p x * OutM x * InM x := Finset.sum_le_sum fun x _ => by
          by_cases hx : 0 < p x
          · exact mul_le_mul_of_nonneg_left (hIn_ge x hx)
              (mul_nonneg (hp_nn x) (Finset.sum_nonneg fun y _ => mul_nonneg (D.A_nonneg x y) (hp_nn y)))
          · have h0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp_nn x)
            simp [h0]
      _ = H := Finset.sum_congr rfl fun x _ => by ring
  have hK_ge : μ ^ 2 ≤ K := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun x => Real.sqrt (p x)) (fun x => Real.sqrt (p x) * OutM x)
    have hL : ∑ x, Real.sqrt (p x) * (Real.sqrt (p x) * OutM x) = μ := by
      rw [← hIO]; exact Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (hp_nn x)]
    have hR1 : ∑ x, (Real.sqrt (p x)) ^ 2 = 1 := by
      rw [← hp_sum]; exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (hp_nn x)
    have hR2 : ∑ x, (Real.sqrt (p x) * OutM x) ^ 2 = K :=
      Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (hp_nn x)]
    rw [hL, hR1, hR2, one_mul] at hcs; exact hcs
  have h3δμ : 3 * δ * μ ≤ δ * μ + (3 / 2 : ℝ) * H + K / 2 := by nlinarith
  nlinarith

/-- Exact 12-entry `ell` vector for `A49 (49C2)` (`q = 4`), indexed `-12..-1`. -/
def ellC4 : ℤ → ℤ
  | -12 => 16780064
  | -11 => 35047072
  | -10 => -56805471
  | -9  => -1659445
  | -8  => -7805948
  | -7  => -287173744
  | -6  => 26152269
  | -5  => -89609141
  | -4  => -1519399336
  | -3  => -527618736
  | -2  => -5702239512
  | -1  => -3801493008
  | _   => 0

/-- Exact 12-entry `m` vector for `A49 (49C2)` (`q = 4`), indexed `-12..-1`. -/
def mC4 : ℤ → ℤ
  | -12 => 50340192
  | -11 => 38020960
  | -10 => -88361152
  | -9  => 201360768
  | -8  => 1063264
  | -7  => -467507488
  | -6  => 1445622472
  | -5  => -974925192
  | -4  => -1873219744
  | -3  => 7185012352
  | -2  => -8236568184
  | -1  => -1267164336
  | _   => 0

/-- Exact `c_r` multiplier on `3 a_r - 8 v_r` for `A49 (49C2)` (`q = 4`). -/
def cC4 : ℤ → ℤ
  | -7 => 265083456
  | -4 => 1402522464
  | -2 => 2924775576
  | -1 => 2318720168
  | 1  => 1267164336
  | _  => 0

/-- Window sum `L_r = ∑_{j=0}^3 ell_{r-j}`. -/
def LC4 (r : ℤ) : ℤ := ellC4 r + ellC4 (r - 1) + ellC4 (r - 2) + ellC4 (r - 3)

/-- Window sum `M_r = ∑_{j=0}^3 m_{r-j}`. -/
def MC4 (r : ℤ) : ℤ := mC4 r + mC4 (r - 1) + mC4 (r - 2) + mC4 (r - 3)

private lemma coeffC4_check_all :
    (∀ r ∈ Finset.Icc (-12 : ℤ) 2, r ≠ 0 →
      (4 * ellC4 r - LC4 r + 4 * mC4 (r - 3) - MC4 r + 3 * cC4 r +
        (if r = 1 then 10137314688 else 0)) ≤ 0 ∧
      (4 * ellC4 r + 4 * mC4 (r - 3) - 4 * MC4 r +
        (if r = 1 then -5068657344 else 0)) ≤ 0 ∧
      (8 * mC4 (r - 3) - 2 * MC4 r) ≤ 0 ∧
      (8 * mC4 (r - 3) - 8 * MC4 r - 8 * cC4 r) ≤ 0 ∧
      (LC4 r - MC4 r) ≤ 0) ∧
    (-4 * ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), ellC4 r - 3 * 15945304352 + 172613312 = 0) ∧
    (4 * ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), mC4 r + 15945304352 = 0) := by
  decide

/-- **Theorem (A49 §3.2 `(49C2)` — Exact `q = 4` translated-window certificate).**
At any zero exterior slack `a_0 = b_0 = u_0 = v_0 = e_0 = 0` with `3 a ≥ 8 v` and `G ≥ 3 F`,
`b_1 ≥ 2 a_1 + (172613312 / 5068657344) * F`. In particular `F > 0` forces `b_1 > 2 a_1`. -/
theorem cyclic_interval_49C2_certificate {V : Type*}
    (idx : ℤ → V)
    (a b u v e : V → ℝ) (F0 G0 : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 ≤ v i) (he : ∀ i, 0 ≤ e i)
    (hGF : 3 * F0 ≤ G0)
    (h3a8v : ∀ i, 8 * v i ≤ 3 * a i)
    (ha0 : a (idx 0) = 0) (hb0 : b (idx 0) = 0) (hu0 : u (idx 0) = 0)
    (hv0 : v (idx 0) = 0) (he0 : e (idx 0) = 0)
    (hA : ∀ r ∈ Finset.Icc (-12 : ℤ) (-1),
      4 * (a (idx r) + b (idx r)) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 3, (a (idx (r + j)) - e (idx (r + j))) - 4 * F0 = 0)
    (hC : ∀ r ∈ Finset.Icc (-12 : ℤ) (-1),
      4 * (a (idx (r + 3)) + b (idx (r + 3)) + 2 * u (idx (r + 3)) + 2 * v (idx (r + 3))) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 3,
          (a (idx (r + j)) + 4 * b (idx (r + j)) + 2 * u (idx (r + j)) + 8 * v (idx (r + j)) +
            e (idx (r + j))) + 4 * G0 = 0) :
    5068657344 * (2 * a (idx 1) - b (idx 1)) + 172613312 * F0 ≤ 0 := by
  have hsum_A : ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ) *
      (4 * (a (idx r) + b (idx r)) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 3, (a (idx (r + j)) - e (idx (r + j))) - 4 * F0) = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [hA r hr, mul_zero]
  have hsum_C : ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) *
      (4 * (a (idx (r + 3)) + b (idx (r + 3)) + 2 * u (idx (r + 3)) + 2 * v (idx (r + 3))) -
        ∑ j ∈ Finset.Icc (0 : ℤ) 3,
          (a (idx (r + j)) + 4 * b (idx (r + j)) + 2 * u (idx (r + j)) + 8 * v (idx (r + j)) +
            e (idx (r + j))) + 4 * G0) = 0 :=
    Finset.sum_eq_zero fun r hr => by rw [hC r hr, mul_zero]
  have hsupp_l : ∀ r, r ∉ Finset.Icc (-12 : ℤ) (-1) → ellC4 r = 0 := by
    intro r hr; rw [Finset.mem_Icc] at hr; unfold ellC4; split <;> omega
  have hsupp_m : ∀ r, r ∉ Finset.Icc (-12 : ℤ) (-1) → mC4 r = 0 := by
    intro r hr; rw [Finset.mem_Icc] at hr; unfold mC4; split <;> omega
  have hreidx_sum4 : ∀ (w : ℤ → ℤ) (g : V → ℝ),
      (∀ r, r ∉ Finset.Icc (-12 : ℤ) (-1) → w r = 0) →
      ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) *
        ∑ j ∈ Finset.Icc (0 : ℤ) 3, g (idx (r + j)) =
      ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        ((w s + w (s - 1) + w (s - 2) + w (s - 3) : ℤ) : ℝ) * g (idx s) := by
    intro w g hsupp
    have hIcc : Finset.Icc (0 : ℤ) 3 = {0, 1, 2, 3} := by decide
    simp_rw [hIcc, Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)), Finset.sum_singleton]
    have hshift : ∀ k : ℤ, k ∈ ({0, 1, 2, 3} : Finset ℤ) →
        ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
        ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (w (s - k) : ℝ) * g (idx s) := by
      intro k hk
      have h1 : ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
          ∑ s ∈ Finset.Icc (-12 + k) (-1 + k), (w (s - k) : ℝ) * g (idx s) := by
        refine Finset.sum_bij (fun r _ => r + k) ?_ ?_ ?_ ?_
        · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
        · intro r1 _ r2 _ h; omega
        · intro s hs; refine ⟨s - k, ?_, by ring⟩; rw [Finset.mem_Icc] at hs ⊢; omega
        · intro r _; simp [add_sub_cancel_right]
      rw [h1]
      refine Finset.sum_subset ?_ ?_
      · intro s hs; rw [Finset.mem_Icc] at hs ⊢; fin_cases hk <;> omega
      · intro s _ hnot
        have hw0 : w (s - k) = 0 := hsupp _ fun hm => hnot (by
          rw [Finset.mem_Icc] at hm ⊢; omega)
        simp [hw0]
    calc ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) *
            (g (idx (r + 0)) + (g (idx (r + 1)) + (g (idx (r + 2)) + g (idx (r + 3)))))
        = (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + 0))) +
          (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + 1))) +
          (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + 2))) +
          (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + 3))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]; ring
      _ = (∑ s ∈ Finset.Icc (-12 : ℤ) 2, (w (s - 0) : ℝ) * g (idx s)) +
          (∑ s ∈ Finset.Icc (-12 : ℤ) 2, (w (s - 1) : ℝ) * g (idx s)) +
          (∑ s ∈ Finset.Icc (-12 : ℤ) 2, (w (s - 2) : ℝ) * g (idx s)) +
          (∑ s ∈ Finset.Icc (-12 : ℤ) 2, (w (s - 3) : ℝ) * g (idx s)) := by
          rw [hshift 0 (by decide), hshift 1 (by decide), hshift 2 (by decide), hshift 3 (by decide)]
      _ = ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
            ((w s + w (s - 1) + w (s - 2) + w (s - 3) : ℤ) : ℝ) * g (idx s) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => by push_cast; ring
  have hreidx_single4 : ∀ (w : ℤ → ℤ) (k : ℤ) (g : V → ℝ),
      k ∈ ({0, 3} : Finset ℤ) →
      (∀ r, r ∉ Finset.Icc (-12 : ℤ) (-1) → w r = 0) →
      ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
      ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (w (s - k) : ℝ) * g (idx s) := by
    intro w k g hk hsupp
    have h1 : ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (w r : ℝ) * g (idx (r + k)) =
        ∑ s ∈ Finset.Icc (-12 + k) (-1 + k), (w (s - k) : ℝ) * g (idx s) := by
      refine Finset.sum_bij (fun r _ => r + k) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_Icc] at hr ⊢; omega
      · intro r1 _ r2 _ h; omega
      · intro s hs; refine ⟨s - k, ?_, by ring⟩; rw [Finset.mem_Icc] at hs ⊢; omega
      · intro r _; simp [add_sub_cancel_right]
    rw [h1]
    refine Finset.sum_subset ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs ⊢; fin_cases hk <;> omega
    · intro s _ hnot
      have hw0 : w (s - k) = 0 := hsupp _ fun hm => hnot (by
        rw [Finset.mem_Icc] at hm ⊢; omega)
      simp [hw0]
  have hA_exp :
      ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * ellC4 s - LC4 s : ℤ) : ℝ) * a (idx s) +
         ((4 * ellC4 s : ℤ) : ℝ) * b (idx s) +
         ((LC4 s : ℤ) : ℝ) * e (idx s)) -
      4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ)) * F0 = 0 := by
    have hsplit : ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ) *
        (4 * (a (idx r) + b (idx r)) -
          ∑ j ∈ Finset.Icc (0 : ℤ) 3, (a (idx (r + j)) - e (idx (r + j))) - 4 * F0) =
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ) * a (idx (r + 0))) +
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ) * b (idx (r + 0))) -
        (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, a (idx (r + j))) +
        (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, e (idx (r + j))) -
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ)) * F0 := by
      have ht : ∀ r : ℤ, (ellC4 r : ℝ) *
          (4 * (a (idx r) + b (idx r)) -
            ∑ j ∈ Finset.Icc (0 : ℤ) 3, (a (idx (r + j)) - e (idx (r + j))) - 4 * F0) =
          4 * ((ellC4 r : ℝ) * a (idx (r + 0))) +
          4 * ((ellC4 r : ℝ) * b (idx (r + 0))) -
          ((ellC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, a (idx (r + j))) +
          ((ellC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, e (idx (r + j))) -
          4 * (ellC4 r : ℝ) * F0 := fun r => by
        rw [add_zero, Finset.sum_sub_distrib]; ring
      simp_rw [ht]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit, hreidx_single4 ellC4 0 a (by decide) hsupp_l,
        hreidx_single4 ellC4 0 b (by decide) hsupp_l,
        hreidx_sum4 ellC4 a hsupp_l, hreidx_sum4 ellC4 e hsupp_l] at hsum_A
    have h1 : ∀ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * ellC4 s - LC4 s : ℤ) : ℝ) * a (idx s) +
         ((4 * ellC4 s : ℤ) : ℝ) * b (idx s) +
         ((LC4 s : ℤ) : ℝ) * e (idx s)) =
        ((4 * ellC4 s : ℤ) : ℝ) * a (idx s) +
        ((4 * ellC4 s : ℤ) : ℝ) * b (idx s) -
        ((LC4 s : ℤ) : ℝ) * a (idx s) +
        ((LC4 s : ℤ) : ℝ) * e (idx s) := fun s _ => by push_cast; ring
    have h2 : ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (LC4 s : ℝ) * a (idx s) =
        ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          ((ellC4 s + ellC4 (s - 1) + ellC4 (s - 2) + ellC4 (s - 3) : ℤ) : ℝ) * a (idx s) :=
      Finset.sum_congr rfl fun s _ => by unfold LC4; simp only
    have h3 : ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (LC4 s : ℝ) * e (idx s) =
        ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          ((ellC4 s + ellC4 (s - 1) + ellC4 (s - 2) + ellC4 (s - 3) : ℤ) : ℝ) * e (idx s) :=
      Finset.sum_congr rfl fun s _ => by unfold LC4; simp only
    rw [Finset.sum_congr rfl h1]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib, h2, h3]
    have h4a : ∑ s ∈ Finset.Icc (-12 : ℤ) 2, ((4 * ellC4 s : ℤ) : ℝ) * a (idx s) =
        4 * ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (ellC4 (s - 0) : ℝ) * a (idx s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [sub_zero]; push_cast; ring
    have h4b : ∑ s ∈ Finset.Icc (-12 : ℤ) 2, ((4 * ellC4 s : ℤ) : ℝ) * b (idx s) =
        4 * ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (ellC4 (s - 0) : ℝ) * b (idx s) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by simp only [sub_zero]; push_cast; ring
    rw [h4a, h4b]; linarith only [hsum_A]
  have hC_exp :
      ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * mC4 (s - 3) - MC4 s : ℤ) : ℝ) * a (idx s) +
         ((4 * mC4 (s - 3) - 4 * MC4 s : ℤ) : ℝ) * b (idx s) +
         ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) * u (idx s) +
         ((8 * mC4 (s - 3) - 8 * MC4 s : ℤ) : ℝ) * v (idx s) +
         ((-MC4 s : ℤ) : ℝ) * e (idx s)) +
      4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ)) * G0 = 0 := by
    have hsplit : ∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) *
        (4 * (a (idx (r + 3)) + b (idx (r + 3)) + 2 * u (idx (r + 3)) + 2 * v (idx (r + 3))) -
          ∑ j ∈ Finset.Icc (0 : ℤ) 3,
            (a (idx (r + j)) + 4 * b (idx (r + j)) + 2 * u (idx (r + j)) + 8 * v (idx (r + j)) +
              e (idx (r + j))) + 4 * G0) =
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * a (idx (r + 3))) +
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * b (idx (r + 3))) +
        8 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * u (idx (r + 3))) +
        8 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * v (idx (r + 3))) -
        (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, a (idx (r + j))) -
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, b (idx (r + j))) -
        2 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, u (idx (r + j))) -
        8 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, v (idx (r + j))) -
        (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, e (idx (r + j))) +
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ)) * G0 := by
      have ht : ∀ r : ℤ, (mC4 r : ℝ) *
          (4 * (a (idx (r + 3)) + b (idx (r + 3)) + 2 * u (idx (r + 3)) + 2 * v (idx (r + 3))) -
            ∑ j ∈ Finset.Icc (0 : ℤ) 3,
              (a (idx (r + j)) + 4 * b (idx (r + j)) + 2 * u (idx (r + j)) + 8 * v (idx (r + j)) +
                e (idx (r + j))) + 4 * G0) =
          4 * ((mC4 r : ℝ) * a (idx (r + 3))) +
          4 * ((mC4 r : ℝ) * b (idx (r + 3))) +
          8 * ((mC4 r : ℝ) * u (idx (r + 3))) +
          8 * ((mC4 r : ℝ) * v (idx (r + 3))) -
          ((mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, a (idx (r + j))) -
          4 * ((mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, b (idx (r + j))) -
          2 * ((mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, u (idx (r + j))) -
          8 * ((mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, v (idx (r + j))) -
          ((mC4 r : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) 3, e (idx (r + j))) +
          4 * (mC4 r : ℝ) * G0 := fun r => by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      simp_rw [ht]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hsplit,
        hreidx_single4 mC4 3 a (by decide) hsupp_m,
        hreidx_single4 mC4 3 b (by decide) hsupp_m,
        hreidx_single4 mC4 3 u (by decide) hsupp_m,
        hreidx_single4 mC4 3 v (by decide) hsupp_m,
        hreidx_sum4 mC4 a hsupp_m, hreidx_sum4 mC4 b hsupp_m,
        hreidx_sum4 mC4 u hsupp_m, hreidx_sum4 mC4 v hsupp_m,
        hreidx_sum4 mC4 e hsupp_m] at hsum_C
    convert hsum_C using 1
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ => ?_
    unfold MC4; push_cast; ring
  have hcheck := coeffC4_check_all
  have hℓ_sum : -4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ)) - 3 * 15945304352 + 172613312 = 0 := by
    exact_mod_cast hcheck.2.1
  have hm_sum : 4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ)) + 15945304352 = 0 := by
    exact_mod_cast hcheck.2.2
  have hc_term : 0 ≤ ∑ s ∈ Finset.Icc (-12 : ℤ) 2, (cC4 s : ℝ) * (3 * a (idx s) - 8 * v (idx s)) := by
    refine Finset.sum_nonneg fun s _ => mul_nonneg ?_ (sub_nonneg.mpr (h3a8v (idx s)))
    exact_mod_cast (by unfold cC4; split <;> omega : (0 : ℤ) ≤ cC4 s)
  have hvar_nonpos :
      ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * ellC4 s - LC4 s + 4 * mC4 (s - 3) - MC4 s + 3 * cC4 s +
            (if s = 1 then 10137314688 else 0) : ℤ) : ℝ) * a (idx s) +
         ((4 * ellC4 s + 4 * mC4 (s - 3) - 4 * MC4 s +
            (if s = 1 then -5068657344 else 0) : ℤ) : ℝ) * b (idx s) +
         ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) * u (idx s) +
         ((8 * mC4 (s - 3) - 8 * MC4 s - 8 * cC4 s : ℤ) : ℝ) * v (idx s) +
         ((LC4 s - MC4 s : ℤ) : ℝ) * e (idx s)) ≤ 0 := by
    refine Finset.sum_nonpos fun s hs => ?_
    by_cases hs0 : s = 0
    · subst hs0; simp [ha0, hb0, hu0, hv0, he0]
    · obtain ⟨hca, hcb, hcu, hcv, hce⟩ := hcheck.1 s hs hs0
      have ha_le := mul_nonpos_of_nonpos_of_nonneg (show ((4 * ellC4 s - LC4 s + 4 * mC4 (s - 3) - MC4 s + 3 * cC4 s + (if s = 1 then 10137314688 else 0) : ℤ) : ℝ) ≤ 0 by exact_mod_cast hca) (ha (idx s))
      have hb_le := mul_nonpos_of_nonpos_of_nonneg (show ((4 * ellC4 s + 4 * mC4 (s - 3) - 4 * MC4 s + (if s = 1 then -5068657344 else 0) : ℤ) : ℝ) ≤ 0 by exact_mod_cast hcb) (hb (idx s))
      have hu_le := mul_nonpos_of_nonpos_of_nonneg (show ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) ≤ 0 by exact_mod_cast hcu) (hu (idx s))
      have hv_le := mul_nonpos_of_nonpos_of_nonneg (show ((8 * mC4 (s - 3) - 8 * MC4 s - 8 * cC4 s : ℤ) : ℝ) ≤ 0 by exact_mod_cast hcv) (hv (idx s))
      have he_le := mul_nonpos_of_nonpos_of_nonneg (show ((LC4 s - MC4 s : ℤ) : ℝ) ≤ 0 by exact_mod_cast hce) (he (idx s))
      linarith
  have h1_mem : (1 : ℤ) ∈ Finset.Icc (-12 : ℤ) 2 := by decide
  have hsum_id :
      (∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * ellC4 s - LC4 s + 4 * mC4 (s - 3) - MC4 s + 3 * cC4 s +
            (if s = 1 then 10137314688 else 0) : ℤ) : ℝ) * a (idx s) +
         ((4 * ellC4 s + 4 * mC4 (s - 3) - 4 * MC4 s +
            (if s = 1 then -5068657344 else 0) : ℤ) : ℝ) * b (idx s) +
         ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) * u (idx s) +
         ((8 * mC4 (s - 3) - 8 * MC4 s - 8 * cC4 s : ℤ) : ℝ) * v (idx s) +
         ((LC4 s - MC4 s : ℤ) : ℝ) * e (idx s))) =
      (∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * ellC4 s - LC4 s : ℤ) : ℝ) * a (idx s) +
         ((4 * ellC4 s : ℤ) : ℝ) * b (idx s) +
         ((LC4 s : ℤ) : ℝ) * e (idx s))) -
      4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ)) * F0 +
      ((∑ s ∈ Finset.Icc (-12 : ℤ) 2,
        (((4 * mC4 (s - 3) - MC4 s : ℤ) : ℝ) * a (idx s) +
         ((4 * mC4 (s - 3) - 4 * MC4 s : ℤ) : ℝ) * b (idx s) +
         ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) * u (idx s) +
         ((8 * mC4 (s - 3) - 8 * MC4 s : ℤ) : ℝ) * v (idx s) +
         ((-MC4 s : ℤ) : ℝ) * e (idx s))) +
       4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ)) * G0) +
      (∑ s ∈ Finset.Icc (-12 : ℤ) 2, (cC4 s : ℝ) * (3 * a (idx s) - 8 * v (idx s))) +
      15945304352 * (G0 - 3 * F0) +
      5068657344 * (2 * a (idx 1) - b (idx 1)) + 172613312 * F0 := by
    have hconst : 15945304352 * (G0 - 3 * F0) + 172613312 * F0 =
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (ellC4 r : ℝ)) * F0 -
        4 * (∑ r ∈ Finset.Icc (-12 : ℤ) (-1), (mC4 r : ℝ)) * G0 := by
      linear_combination F0 * hℓ_sum + G0 * hm_sum
    have h1term : 5068657344 * (2 * a (idx 1) - b (idx 1)) =
        ∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          (((if s = 1 then (10137314688 : ℤ) else 0) : ℝ) * a (idx s) +
           ((if s = 1 then (-5068657344 : ℤ) else 0) : ℝ) * b (idx s)) := by
      simp [Finset.sum_add_distrib, Finset.sum_ite_eq', h1_mem]
      ring
    have hvars :
        (∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          (((4 * ellC4 s - LC4 s + 4 * mC4 (s - 3) - MC4 s + 3 * cC4 s +
              (if s = 1 then 10137314688 else 0) : ℤ) : ℝ) * a (idx s) +
           ((4 * ellC4 s + 4 * mC4 (s - 3) - 4 * MC4 s +
              (if s = 1 then -5068657344 else 0) : ℤ) : ℝ) * b (idx s) +
           ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) * u (idx s) +
           ((8 * mC4 (s - 3) - 8 * MC4 s - 8 * cC4 s : ℤ) : ℝ) * v (idx s) +
           ((LC4 s - MC4 s : ℤ) : ℝ) * e (idx s))) =
        (∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          (((4 * ellC4 s - LC4 s : ℤ) : ℝ) * a (idx s) +
           ((4 * ellC4 s : ℤ) : ℝ) * b (idx s) +
           ((LC4 s : ℤ) : ℝ) * e (idx s))) +
        (∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          (((4 * mC4 (s - 3) - MC4 s : ℤ) : ℝ) * a (idx s) +
           ((4 * mC4 (s - 3) - 4 * MC4 s : ℤ) : ℝ) * b (idx s) +
           ((8 * mC4 (s - 3) - 2 * MC4 s : ℤ) : ℝ) * u (idx s) +
           ((8 * mC4 (s - 3) - 8 * MC4 s : ℤ) : ℝ) * v (idx s) +
           ((-MC4 s : ℤ) : ℝ) * e (idx s))) +
        (∑ s ∈ Finset.Icc (-12 : ℤ) 2, (cC4 s : ℝ) * (3 * a (idx s) - 8 * v (idx s))) +
        (∑ s ∈ Finset.Icc (-12 : ℤ) 2,
          (((if s = 1 then (10137314688 : ℤ) else 0) : ℝ) * a (idx s) +
           ((if s = 1 then (-5068657344 : ℤ) else 0) : ℝ) * b (idx s))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by push_cast; ring
    linarith
  linarith [hvar_nonpos, hsum_id, hA_exp, hC_exp, hc_term, hGF]

/-! ## Section 3: Non-Balanced Substitution Certificate Rule at `q = 3` (`A49 §3.4 (49C3)`) -/

/-- Block correction category in `A49 (49C3)`. -/
inductive BlockClass
  | balanced
  | universalSourceSink
  | general

/-- Internal block bound certifying `R_i` in `A49 (49C3)`:
for any legal block `H`, nonnegative `α, p, m`, and nonnegative `t, y` with totals `x_tot, y_tot`,
there exist probability vectors `σ, τ` on `H` bounding the internal input and price terms. -/
theorem block_internal_correction_q3 {W : Type*} [Fintype W] [Nonempty W] [DecidableEq W]
    (H : OrientedDigraph W) (cls : BlockClass)
    (hbal : cls = .balanced → ∃ π : W → ℝ, (∀ u, 0 ≤ π u) ∧ (∑ u, π u = 1) ∧
      (∀ u, H.Bmul 3 π u = 1) ∧ (∀ u, H.BTmul 3 π u = 1) ∧ (∀ u, H.Lmul 3 π u = 1))
    (hss : cls = .universalSourceSink →
      ∃ src snk : W, (∀ u, u ≠ src → H.adj src u) ∧ (∀ u, u ≠ snk → H.adj u snk))
    (α p m : ℝ) (hα : 0 ≤ α) (hp : 0 ≤ p) (hm : 0 ≤ m)
    (t y : W → ℝ) (ht : ∀ u, 0 ≤ t u) (hy : ∀ u, 0 ≤ y u) :
    ∃ σ τ : W → ℝ,
      (∀ u, 0 ≤ σ u) ∧ (∑ u, σ u = 1) ∧
      (∀ u, 0 ≤ τ u) ∧ (∑ u, τ u = 1) ∧
      (∑ u, (α * σ u) * H.Bmul 3 t u + ∑ u, (p * σ u - m * τ u) * H.Lmul 3 t u +
       ∑ u, (m * τ u - p * σ u) * H.BTmul 3 y u) ≤
      (α + p - m) * (∑ u, t u) + (m - p) * (∑ u, y u) +
        match cls with
        | .balanced => 0
        | .universalSourceSink => m * (∑ u, t u)
        | .general => (m + α / 2 + 2 * p) * (∑ u, t u) + (p + m / 2) * (∑ u, y u) := by
  have hBT_adj : ∀ (σ z : W → ℝ),
      ∑ u, σ u * H.Bmul 3 z u = ∑ u, z u * H.BTmul 3 σ u := by
    intro σ z; unfold OrientedDigraph.Bmul OrientedDigraph.BTmul
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hB_adj : ∀ (σ z : W → ℝ),
      ∑ u, σ u * H.BTmul 3 z u = ∑ u, z u * H.Bmul 3 σ u := by
    intro σ z; unfold OrientedDigraph.Bmul OrientedDigraph.BTmul
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  have hL_adj : ∀ (σ z : W → ℝ),
      ∑ u, σ u * H.Lmul 3 z u = ∑ u, z u * H.Lmul 3 σ u := by
    intro σ z; unfold OrientedDigraph.Lmul
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun u _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [H.F_symm v u]; ring
  have hrewrite : ∀ (σ τ : W → ℝ),
      (∑ u, (α * σ u) * H.Bmul 3 t u + ∑ u, (p * σ u - m * τ u) * H.Lmul 3 t u +
       ∑ u, (m * τ u - p * σ u) * H.BTmul 3 y u) =
      ∑ u, t u * (α * H.BTmul 3 σ u + p * H.Lmul 3 σ u - m * H.Lmul 3 τ u) +
      ∑ u, y u * (m * H.Bmul 3 τ u - p * H.Bmul 3 σ u) := by
    intro σ τ
    have h1 : ∑ u, (α * σ u) * H.Bmul 3 t u = α * ∑ u, t u * H.BTmul 3 σ u := by
      rw [← hBT_adj σ t, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ => by ring
    have h2 : ∑ u, (p * σ u - m * τ u) * H.Lmul 3 t u =
        p * ∑ u, t u * H.Lmul 3 σ u - m * ∑ u, t u * H.Lmul 3 τ u := by
      rw [← hL_adj σ t, ← hL_adj τ t, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have h3 : ∑ u, (m * τ u - p * σ u) * H.BTmul 3 y u =
        m * ∑ u, y u * H.Bmul 3 τ u - p * ∑ u, y u * H.Bmul 3 σ u := by
      rw [← hB_adj τ y, ← hB_adj σ y, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    rw [h1, h2, h3]
    simp_rw [Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  cases cls with
  | balanced =>
    obtain ⟨π, hπ_nn, hπ_sum, hB, hBT, hL⟩ := hbal rfl
    refine ⟨π, π, hπ_nn, hπ_sum, hπ_nn, hπ_sum, ?_⟩
    rw [hrewrite π π]
    simp_rw [hBT, hL, hB]
    have h1 : ∑ u, t u * (α * 1 + p * 1 - m * 1) = (α + p - m) * ∑ u, t u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    have h2 : ∑ u, y u * (m * 1 - p * 1) = (m - p) * ∑ u, y u := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    linarith
  | universalSourceSink =>
    obtain ⟨src, snk, hsrc, hsnk⟩ := hss rfl
    let σ : W → ℝ := Pi.single snk 1
    let τ : W → ℝ := Pi.single src 1
    have hσ_nn : ∀ u, 0 ≤ σ u := fun u => by dsimp [σ]; simp only [Pi.single_apply]; split_ifs <;> norm_num
    have hτ_nn : ∀ u, 0 ≤ τ u := fun u => by dsimp [τ]; simp only [Pi.single_apply]; split_ifs <;> norm_num
    have hσ_sum : ∑ u, σ u = 1 := by simp [σ, Pi.single_apply]
    have hτ_sum : ∑ u, τ u = 1 := by simp [τ, Pi.single_apply]
    refine ⟨σ, τ, hσ_nn, hσ_sum, hτ_nn, hτ_sum, ?_⟩
    rw [hrewrite σ τ]
    have hBTσ : ∀ u, H.BTmul 3 σ u ≤ 1 := by
      intro u; unfold OrientedDigraph.BTmul
      have hsum : ∑ v, H.A v u * σ v = H.A snk u := by simp [σ, Pi.single_apply]
      rw [hsum]
      by_cases heq : u = snk
      · subst heq; simp [σ, OrientedDigraph.A, H.loopless]
      · have hno : ¬ H.adj snk u := H.oriented u snk (hsnk u heq)
        simp [σ, heq, OrientedDigraph.A, hno]
    have hLσ : ∀ u, H.Lmul 3 σ u ≤ 1 := by
      intro u; unfold OrientedDigraph.Lmul
      have hsum : ∑ v, H.F u v * σ v = H.F u snk := by simp [σ, Pi.single_apply]
      rw [hsum]
      by_cases heq : u = snk
      · subst heq; simp [σ, OrientedDigraph.F]
      · have hF0 : H.F u snk = 0 := by unfold OrientedDigraph.F; simp [hsnk u heq]
        simp [σ, heq, hF0]
    have hLτ : ∀ u, 0 ≤ H.Lmul 3 τ u := by
      intro u; unfold OrientedDigraph.Lmul
      exact add_nonneg (hτ_nn u) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (H.F_nonneg u v) (hτ_nn v)))
    have hBσ : ∀ u, 1 ≤ H.Bmul 3 σ u := by
      intro u; unfold OrientedDigraph.Bmul
      have hsum : ∑ v, H.A u v * σ v = H.A u snk := by simp [σ, Pi.single_apply]
      rw [hsum]
      by_cases heq : u = snk
      · subst heq; simp [σ, OrientedDigraph.A, H.loopless]
      · simp [σ, heq, OrientedDigraph.A, hsnk u heq]
    have hBτ : ∀ u, H.Bmul 3 τ u ≤ 1 := by
      intro u; unfold OrientedDigraph.Bmul
      have hsum : ∑ v, H.A u v * τ v = H.A u src := by simp [τ, Pi.single_apply]
      rw [hsum]
      by_cases heq : u = src
      · subst heq; simp [τ, OrientedDigraph.A, H.loopless]
      · have hno : ¬ H.adj u src := H.oriented src u (hsrc u heq)
        simp [τ, heq, OrientedDigraph.A, hno]
    have ht_le : ∑ u, t u * (α * H.BTmul 3 σ u + p * H.Lmul 3 σ u - m * H.Lmul 3 τ u) ≤
        (α + p) * ∑ u, t u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => by
        rw [mul_comm (α + p) (t u)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hBTσ u, hLσ u, hLτ u]) (ht u)
    have hy_le : ∑ u, y u * (m * H.Bmul 3 τ u - p * H.Bmul 3 σ u) ≤
        (m - p) * ∑ u, y u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => by
        rw [mul_comm (m - p) (y u)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hBτ u, hBσ u]) (hy u)
    linarith
  | general =>
    obtain ⟨σ, hσ_nn, hσ_sum, _, hBTσ⟩ := exists_oriented_skew_prob H
    obtain ⟨τ, hτ_nn, hτ_sum, _, hBτ⟩ := exists_oriented_skew_prob (revDigraph H)
    have hBτ' : ∀ u, H.Bmul 3 τ u ≤ (3 : ℝ) / 2 := fun u => hBτ u
    refine ⟨σ, τ, hσ_nn, hσ_sum, hτ_nn, hτ_sum, ?_⟩
    rw [hrewrite σ τ]
    have hLσ_le : ∀ u, H.Lmul 3 σ u ≤ 3 := by
      intro u; unfold OrientedDigraph.Lmul
      have h1 : ∑ v, H.F u v * σ v ≤ 1 - σ u := by
        calc ∑ v, H.F u v * σ v
            ≤ ∑ v, (1 - (if u = v then (1 : ℝ) else 0)) * σ v := by
              refine Finset.sum_le_sum fun v _ => ?_
              have hs := H.A_add_AT_add_F u v
              nlinarith [H.A_nonneg u v, H.A_nonneg v u, hσ_nn v]
          _ = (∑ v, σ v) - σ u := by simp [sub_mul, one_mul, Finset.sum_sub_distrib]
          _ = 1 - σ u := by rw [hσ_sum]
      have hσ0 : 0 ≤ σ u := hσ_nn u
      norm_num at *; linarith
    have hLτ_nn : ∀ u, 0 ≤ H.Lmul 3 τ u := by
      intro u; unfold OrientedDigraph.Lmul
      exact add_nonneg (hτ_nn u) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (H.F_nonneg u v) (hτ_nn v)))
    have hBσ_nn : ∀ u, 0 ≤ H.Bmul 3 σ u := by
      intro u; unfold OrientedDigraph.Bmul
      exact add_nonneg (hσ_nn u) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ =>
        mul_nonneg (H.A_nonneg u v) (hσ_nn v)))
    have ht_le : ∑ u, t u * (α * H.BTmul 3 σ u + p * H.Lmul 3 σ u - m * H.Lmul 3 τ u) ≤
        ((3 : ℝ) / 2 * α + 3 * p) * ∑ u, t u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => by
        rw [mul_comm ((3 : ℝ) / 2 * α + 3 * p) (t u)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hBTσ u, hLσ_le u, hLτ_nn u]) (ht u)
    have hy_le : ∑ u, y u * (m * H.Bmul 3 τ u - p * H.Bmul 3 σ u) ≤
        ((3 : ℝ) / 2 * m) * ∑ u, y u := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => by
        rw [mul_comm ((3 : ℝ) / 2 * m) (y u)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [hBτ' u, hBσ_nn u]) (hy u)
    linarith

/-! ## Section 4: Strengthened Bipartite-DAG Prefix Bound `(S47)` & Fiber Theorem (`A47 §2.3`) -/

/-- **Theorem (A47 §2.3 `(S47)` — Strengthened bipartite-DAG prefix bound).**
Given the reverse-order quadratic bound `f ≤ x y + x G + y H - G² - G H - H²` with
`G, H ≥ 0` and `G + H ≤ min x y`, we have
`E = (x + y)² - 3 f ≥ (max 0 (max (x - 2y) (y - 2x)))²`. -/
theorem bipartite_dag_prefix_S47 {x y f G H : ℝ}
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hG : 0 ≤ G) (hH : 0 ≤ H)
    (hGH : G + H ≤ min x y)
    (hf : f ≤ x * y + x * G + y * H - G ^ 2 - G * H - H ^ 2) :
    (max 0 (max (x - 2 * y) (y - 2 * x))) ^ 2 ≤ (x + y) ^ 2 - 3 * f := by
  have hGHx : G + H ≤ x := le_trans hGH (min_le_left _ _)
  have hGHy : G + H ≤ y := le_trans hGH (min_le_right _ _)
  have h0 : 0 ≤ (x + y) ^ 2 - 3 * f := by
    have hS7 : (x + y) ^ 2 - 3 * (x * y + x * G + y * H - G ^ 2 - G * H - H ^ 2) =
        (x - y / 2 - 3 * G / 2) ^ 2 + 3 / 4 * (y - G - 2 * H) ^ 2 := by ring
    have hnn : 0 ≤ (x - y / 2 - 3 * G / 2) ^ 2 + 3 / 4 * (y - G - 2 * H) ^ 2 := by positivity
    linarith
  have hy2x : y ≥ 2 * x → (y - 2 * x) ^ 2 ≤ (x + y) ^ 2 - 3 * f := by
    intro h
    have hid : (x + y) ^ 2 - 3 * (x * y + x * G + y * H - G ^ 2 - G * H - H ^ 2) -
        (y - 2 * x) ^ 2 =
        3 * ((y - 2 * x) * (x - H) + G ^ 2 + G * (H - x) + (H - x) ^ 2) := by ring
    -- Wait: check coeff of x^2, xy, y^2, xG, yH, G^2, GH, H^2:
    -- (x+y)^2 - 3xy - (y-2x)^2 = x^2 - xy + y^2 - (y^2 - 4xy + 4x^2) = 3xy - 3x^2 = 3x(y-x).
    -- Minus 3(xG + yH - G^2 - GH - H^2) = 3(xy - x^2 - xG - yH + G^2 + GH + H^2).
    -- Check (y-2x)(x-H) + G^2 + G(H-x) + (H-x)^2 = xy - 2x^2 - yH + 2xH + G^2 + GH - xG + H^2 - 2xH + x^2
    -- = xy - x^2 - yH - xG + G^2 + GH + H^2! EXACT!
    have hterm : 0 ≤ (y - 2 * x) * (x - H) + G ^ 2 + G * (H - x) + (H - x) ^ 2 := by
      have h1 : G ≤ x - H := by linarith
      have h2 : 0 ≤ (y - 2 * x) * (x - H) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ G ^ 2 + G * (H - x) + (H - x) ^ 2 := by nlinarith [sq_nonneg (G - (x - H))]
      linarith
    linarith
  have hx2y : x ≥ 2 * y → (x - 2 * y) ^ 2 ≤ (x + y) ^ 2 - 3 * f := by
    intro h
    have hid : (x + y) ^ 2 - 3 * (x * y + x * G + y * H - G ^ 2 - G * H - H ^ 2) -
        (x - 2 * y) ^ 2 =
        3 * ((x - 2 * y) * (y - G) + H ^ 2 + H * (G - y) + (G - y) ^ 2) := by ring
    have hterm : 0 ≤ (x - 2 * y) * (y - G) + H ^ 2 + H * (G - y) + (G - y) ^ 2 := by
      have h1 : H ≤ y - G := by linarith
      have h2 : 0 ≤ (x - 2 * y) * (y - G) := mul_nonneg (by linarith) (by linarith)
      have h3 : 0 ≤ H ^ 2 + H * (G - y) + (G - y) ^ 2 := by nlinarith [sq_nonneg (H - (y - G))]
      linarith
    linarith
  by_cases h1 : y - 2 * x ≥ 0
  · have h2 : x - 2 * y ≤ 0 := by linarith
    have hm : max 0 (max (x - 2 * y) (y - 2 * x)) = y - 2 * x := by
      rw [max_eq_right (le_trans h2 h1), max_eq_right h1]
    rw [hm]; exact hy2x (by linarith)
  · by_cases h2 : x - 2 * y ≥ 0
    · have hm : max 0 (max (x - 2 * y) (y - 2 * x)) = x - 2 * y := by
        rw [max_eq_left (by linarith : y - 2 * x ≤ x - 2 * y), max_eq_right h2]
      rw [hm]; exact hx2y (by linarith)
    · have hm : max 0 (max (x - 2 * y) (y - 2 * x)) = 0 := by
        rw [max_eq_left (max_le (by linarith) (by linarith))]
      rw [hm]; norm_num; linarith

/-- **Theorem (A47 §2.3 — Clean terminal selector fiber theorem `L_S ≥ 0`).**
Given the completed/reduced bipartite-DAG energies `E, E₁, E₀` satisfying `(S47)`,
missing-mass gain `3 D_*`, and terminal losses bounded by `(z₁ - n₁)_+² + 2 D₁` and
`(z₂ - n₂)_+² + 2 D₂`, the total fiber budget satisfies `L_S ≥ D_* ≥ 0`. -/
theorem clean_terminal_bipartite_fiber_nonneg
    {x y x0 y0 u v Dstar E E1 E0 loss1 loss2 : ℝ}
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 ≤ Dstar)
    (hx0 : x0 = x - u) (hy0 : y0 = y - v) (hx0_nn : 0 ≤ x0) (hy0_nn : 0 ≤ y0)
    (hE_gain : E1 + 3 * Dstar ≤ E)
    (hE1_S47 : (max 0 (max (x - 2 * y) (y - 2 * x))) ^ 2 ≤ E1)
    (hE0_S47 : (max 0 (max (x0 - 2 * y0) (y0 - 2 * x0))) ^ 2 ≤ E0)
    (hE1_vs_E0 : E0 + (u + v) ^ 2 + u * (2 * y0 - x0) + v * (2 * x0 - y0) ≤ E1)
    (hloss1 : loss1 ≤ u ^ 2) (hloss2 : loss2 ≤ v ^ 2)
    (_hlossD : loss1 + loss2 ≤ u ^ 2 + v ^ 2 + 2 * Dstar) :
    Dstar ≤ E - loss1 - loss2 := by
  have hE1_ge : u ^ 2 + v ^ 2 ≤ E1 := by
    have hE0_nn : 0 ≤ E0 := le_trans (sq_nonneg _) hE0_S47
    by_cases hboth : 0 ≤ 2 * y0 - x0 ∧ 0 ≤ 2 * x0 - y0
    · nlinarith [hE1_vs_E0, hE0_nn, mul_nonneg hu hboth.1, mul_nonneg hv hboth.2]
    · by_cases hd1 : 0 < y0 - 2 * x0
      · let d := y0 - 2 * x0
        have hE0_d : d ^ 2 ≤ E0 := by
          refine le_trans ?_ hE0_S47
          have hle : d ≤ max 0 (max (x0 - 2 * y0) (y0 - 2 * x0)) :=
            le_trans (le_max_right _ _) (le_max_right _ _)
          exact pow_le_pow_left₀ (le_of_lt hd1) hle 2
        by_cases hsub : v * (d - 2 * u) ≤ d ^ 2
        · have hid : u ^ 2 + v ^ 2 ≤ d ^ 2 + (u + v) ^ 2 + u * (2 * y0 - x0) + v * (2 * x0 - y0) := by
            have hyx : 2 * y0 - x0 = 2 * d + 3 * x0 := by dsimp [d]; ring
            have hxy : 2 * x0 - y0 = -d := by dsimp [d]; ring
            rw [hyx, hxy]
            nlinarith [mul_nonneg hu hx0_nn, mul_nonneg hu hv]
          linarith
        · push Not at hsub
          have hd_gt : 2 * u < d := by
            by_contra hle; push Not at hle
            have : v * (d - 2 * u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hv (by linarith)
            nlinarith [sq_nonneg d]
          have hdiff : y - 2 * x = d + v - 2 * u := by dsimp [d]; linarith
          have hE1_d : (d + v - 2 * u) ^ 2 ≤ E1 := by
            refine le_trans ?_ hE1_S47
            have hle : d + v - 2 * u ≤ max 0 (max (x - 2 * y) (y - 2 * x)) := by
              rw [← hdiff]; exact le_trans (le_max_right _ _) (le_max_right _ _)
            exact pow_le_pow_left₀ (by linarith) hle 2
          nlinarith [sq_nonneg (d - 2 * u)]
      · -- Symmetric case: `x0 - 2 * y0 > 0`
        have hd2 : 0 < x0 - 2 * y0 := by
          push Not at hboth hd1
          by_cases h1 : 0 ≤ 2 * y0 - x0
          · have h2 : 2 * x0 - y0 < 0 := hboth h1
            linarith
          · linarith
        let d := x0 - 2 * y0
        have hE0_d : d ^ 2 ≤ E0 := by
          refine le_trans ?_ hE0_S47
          have hle : d ≤ max 0 (max (x0 - 2 * y0) (y0 - 2 * x0)) :=
            le_trans (le_max_left _ _) (le_max_right _ _)
          exact pow_le_pow_left₀ (le_of_lt hd2) hle 2
        by_cases hsub : u * (d - 2 * v) ≤ d ^ 2
        · have hid : u ^ 2 + v ^ 2 ≤ d ^ 2 + (u + v) ^ 2 + u * (2 * y0 - x0) + v * (2 * x0 - y0) := by
            have hyx : 2 * y0 - x0 = -d := by dsimp [d]; ring
            have hxy : 2 * x0 - y0 = 2 * d + 3 * y0 := by dsimp [d]; ring
            rw [hyx, hxy]
            nlinarith [mul_nonneg hv hy0_nn, mul_nonneg hu hv]
          linarith
        · push Not at hsub
          have hd_gt : 2 * v < d := by
            by_contra hle; push Not at hle
            have : u * (d - 2 * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu (by linarith)
            nlinarith [sq_nonneg d]
          have hdiff : x - 2 * y = d + u - 2 * v := by dsimp [d]; linarith
          have hE1_d : (d + u - 2 * v) ^ 2 ≤ E1 := by
            refine le_trans ?_ hE1_S47
            have hle : d + u - 2 * v ≤ max 0 (max (x - 2 * y) (y - 2 * x)) := by
              rw [← hdiff]; exact le_trans (le_max_left _ _) (le_max_right _ _)
            exact pow_le_pow_left₀ (by linarith) hle 2
          nlinarith [sq_nonneg (d - 2 * v)]
  linarith

/-! ## Section 5: Adaptive Radius-`h` Adding-Roots `(49P)` & Two-Move `(H, T)` Rule (`A49 §2.1, §2.3`) -/

/-- **Theorem (A49 §2.1 `(49P)` — Adaptive radius-`h` adding-roots lemma).**
If a block `B` satisfies `(49R)` with destinations inside `B` (total mass `a`, cost `c_B`,
gap `F_B`, norm slack `L_B`), and each outside row `i ∉ B` has a disjoint destination pool
with unit cost `d_i` satisfying `q h d_i² ≤ 4 a G_i` (`G_i = x(B ∩ F_i)`), then the global
shipment satisfies `(49R)`. -/
theorem adaptive_adding_roots_49P {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (q h : ℝ) (hq : 0 < q) (hh : 0 < h)
    (x : V → ℝ) (hx : ∀ i, 0 ≤ x i)
    (d G : V → ℝ) (hd : ∀ i, 0 ≤ d i) (hG : ∀ i, 0 ≤ G i)
    (cB FB LB : ℝ) (hFB : 0 ≤ FB) (hLB : 0 ≤ LB)
    (hB_49R : q * h * cB ^ 2 ≤ FB * LB)
    (hpool : ∀ i ∈ Bᶜ, q * h * (d i) ^ 2 ≤ 4 * (∑ j ∈ B, x j) * G i)
    (Ftot Ltot : ℝ)
    (hF_pack : FB + ∑ i ∈ Bᶜ, 2 * x i * G i ≤ Ftot)
    (hL_pack : LB + ∑ i ∈ Bᶜ, 2 * (∑ j ∈ B, x j) * x i ≤ Ltot) :
    q * h * (cB + ∑ i ∈ Bᶜ, x i * d i) ^ 2 ≤ Ftot * Ltot := by
  let a : ℝ := ∑ j ∈ B, x j
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun j _ => hx j
  have hc_term : ∀ i ∈ Bᶜ, Real.sqrt (q * h) * (x i * d i) ≤
      Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i) := by
    intro i hi
    have hsq : (Real.sqrt (q * h) * (x i * d i)) ^ 2 ≤ (2 * x i * G i) * (2 * a * x i) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hp := hpool i hi
      nlinarith [sq_nonneg (x i)]
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) (hx i)) (hG i))]
    exact Real.le_sqrt_of_sq_le hsq
  have hcB_le : Real.sqrt (q * h) * |cB| ≤ Real.sqrt FB * Real.sqrt LB := by
    rw [← Real.sqrt_mul hFB]
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    exact hB_49R
  have hsum_le : Real.sqrt (q * h) * |cB + ∑ i ∈ Bᶜ, x i * d i| ≤
      Real.sqrt FB * Real.sqrt LB +
      ∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i) := by
    calc Real.sqrt (q * h) * |cB + ∑ i ∈ Bᶜ, x i * d i|
        ≤ Real.sqrt (q * h) * (|cB| + ∑ i ∈ Bᶜ, x i * d i) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          calc |cB + ∑ i ∈ Bᶜ, x i * d i|
              ≤ |cB| + |∑ i ∈ Bᶜ, x i * d i| := abs_add_le _ _
            _ = |cB| + ∑ i ∈ Bᶜ, x i * d i := by
                rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hd i))]
      _ = Real.sqrt (q * h) * |cB| + ∑ i ∈ Bᶜ, Real.sqrt (q * h) * (x i * d i) := by
          rw [mul_add, Finset.mul_sum]
      _ ≤ Real.sqrt FB * Real.sqrt LB +
          ∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i) :=
          add_le_add hcB_le (Finset.sum_le_sum hc_term)
  -- Cauchy-Schwarz on the reserved pairs `(√FB, √(2 x_i G_i))` and `(√LB, √(2 a x_i))`.
  have hCS : (Real.sqrt FB * Real.sqrt LB +
        ∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i)) ^ 2 ≤
      (FB + ∑ i ∈ Bᶜ, 2 * x i * G i) * (LB + ∑ i ∈ Bᶜ, 2 * a * x i) := by
    have hcs_tail := Finset.sum_mul_sq_le_sq_mul_sq Bᶜ
      (fun i => Real.sqrt (2 * x i * G i)) (fun i => Real.sqrt (2 * a * x i))
    have hsq_l : ∀ i, Real.sqrt (2 * x i * G i) ^ 2 = 2 * x i * G i := fun i =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) (hx i)) (hG i))
    have hsq_r : ∀ i, Real.sqrt (2 * a * x i) ^ 2 = 2 * a * x i := fun i =>
      Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) ha_nn) (hx i))
    simp_rw [hsq_l, hsq_r] at hcs_tail
    have hA_nn : 0 ≤ ∑ i ∈ Bᶜ, 2 * x i * G i := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num) (hx i)) (hG i)
    have hB_nn : 0 ≤ ∑ i ∈ Bᶜ, 2 * a * x i := Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (by norm_num) ha_nn) (hx i)
    have hcross : 2 * (Real.sqrt FB * Real.sqrt LB) *
          (∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i)) ≤
        FB * (∑ i ∈ Bᶜ, 2 * a * x i) + LB * (∑ i ∈ Bᶜ, 2 * x i * G i) := by
      have h1 : Real.sqrt FB * Real.sqrt LB *
            (∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i)) ≤
          Real.sqrt (FB * (∑ i ∈ Bᶜ, 2 * a * x i)) * Real.sqrt (LB * (∑ i ∈ Bᶜ, 2 * x i * G i)) := by
        have hsq1 : (∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i)) ^ 2 ≤
            (∑ i ∈ Bᶜ, 2 * x i * G i) * (∑ i ∈ Bᶜ, 2 * a * x i) := hcs_tail
        have hprod : 0 ≤ ∑ i ∈ Bᶜ, Real.sqrt (2 * x i * G i) * Real.sqrt (2 * a * x i) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        rw [← Real.sqrt_mul hFB, ← Real.sqrt_mul (mul_nonneg hFB hB_nn)]
        rw [show FB * (∑ i ∈ Bᶜ, 2 * a * x i) * (LB * (∑ i ∈ Bᶜ, 2 * x i * G i)) =
            (FB * LB) * ((∑ i ∈ Bᶜ, 2 * x i * G i) * (∑ i ∈ Bᶜ, 2 * a * x i)) by ring]
        rw [Real.sqrt_mul (mul_nonneg hFB hLB)]
        exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsq1) (Real.sqrt_nonneg (FB * LB))
      have ham : 2 * Real.sqrt (FB * (∑ i ∈ Bᶜ, 2 * a * x i)) *
            Real.sqrt (LB * (∑ i ∈ Bᶜ, 2 * x i * G i)) ≤
          FB * (∑ i ∈ Bᶜ, 2 * a * x i) + LB * (∑ i ∈ Bᶜ, 2 * x i * G i) := by
        nlinarith [sq_nonneg (Real.sqrt (FB * (∑ i ∈ Bᶜ, 2 * a * x i)) -
            Real.sqrt (LB * (∑ i ∈ Bᶜ, 2 * x i * G i))),
          Real.sq_sqrt (mul_nonneg hFB hB_nn),
          Real.sq_sqrt (mul_nonneg hLB hA_nn)]
      linarith
    have hsqFL : (Real.sqrt FB * Real.sqrt LB) ^ 2 = FB * LB := by
      rw [mul_pow, Real.sq_sqrt hFB, Real.sq_sqrt hLB]
    nlinarith
  have hsq_final : q * h * (cB + ∑ i ∈ Bᶜ, x i * d i) ^ 2 =
      (Real.sqrt (q * h) * |cB + ∑ i ∈ Bᶜ, x i * d i|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
  rw [hsq_final]
  refine le_trans (pow_le_pow_left₀ (by positivity) hsum_le 2) ?_
  refine le_trans hCS ?_
  have hF_nn : 0 ≤ FB + ∑ i ∈ Bᶜ, 2 * x i * G i :=
    add_nonneg hFB (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (hx i)) (hG i))
  have hL_nn : 0 ≤ LB + ∑ i ∈ Bᶜ, 2 * a * x i :=
    add_nonneg hLB (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) ha_nn) (hx i))
  exact mul_le_mul hF_pack hL_pack hL_nn (le_trans hF_nn hF_pack)

/-- **Theorem (A49 §2.3 — Two-move shared-destination `(H, T)` rule for `(49R)`).**
For any `q ≥ 3` (`h = q - 2`), if `c = xᵀ H A x`, `d = xᵀ T A x`, `l ≥ 0`, `F_x ≥ 0`,
`h d ≤ F_x`, and `2 c + h d ≤ l` (with `c, d ≥ 0`), then either move `H` or move `T`
satisfies `q h (move)² ≤ F_x · l`. -/
theorem two_move_shared_destination_rule
    {q c d l Fx : ℝ} (hq : 3 ≤ q) (hc : 0 ≤ c) (hd : 0 ≤ d) (_hl : 0 ≤ l)
    (h1 : (q - 2) * d ≤ Fx) (h2 : 2 * c + (q - 2) * d ≤ l) :
    q * (q - 2) * c ^ 2 ≤ Fx * l ∨ q * (q - 2) * d ^ 2 ≤ Fx * l := by
  have hh : 0 < q - 2 := by linarith
  by_cases hqd : l ≤ q * d
  · left
    have hq_c : q * c ≤ l := by nlinarith
    have hFx_ge : (q - 2) * l ≤ q * Fx := by nlinarith
    have h1' : (q - 2) * (q * c) ≤ q * Fx := le_trans (mul_le_mul_of_nonneg_left hq_c (le_of_lt hh)) hFx_ge
    have h2' : q * (q - 2) * c ^ 2 ≤ Fx * (q * c) := by
      have := mul_le_mul_of_nonneg_right h1' hc
      linarith
    have h3' : Fx * (q * c) ≤ Fx * l :=
      mul_le_mul_of_nonneg_left hq_c (le_trans (mul_nonneg (le_of_lt hh) hd) h1)
    exact le_trans h2' h3'
  · right
    push Not at hqd
    have h1' : q * (q - 2) * d ^ 2 = ((q - 2) * d) * (q * d) := by ring
    rw [h1']
    exact mul_le_mul h1 (le_of_lt hqd) (mul_nonneg (by linarith) hd) (le_trans (mul_nonneg (le_of_lt hh) hd) h1)

/-! ## Section 6: All-`q` Covering-to-Game Escape Suite (`A47 (E1)`, `A49 (49E)–(49I)`) -/

/-- Integration helper: if `W ≥ d² / 2` and `G₀ ≥ 0`, `q > 0`, `h ≥ 0`, then
`2 q W + h (G₀² - (G₀ - q √(2W))₊²) ≥ 2 q W + h (G₀² - (G₀ - q d)₊²)`. -/
private lemma sqrt_escape_mono {W d G0 q h : ℝ}
    (_hd : 0 ≤ d) (hW : d ^ 2 / 2 ≤ W) (hq : 0 ≤ q) (hh : 0 ≤ h) :
    2 * q * W + h * (G0 ^ 2 - (max 0 (G0 - q * d)) ^ 2) ≤
    2 * q * W + h * (G0 ^ 2 - (max 0 (G0 - q * Real.sqrt (2 * W))) ^ 2) := by
  have hd_le : d ≤ Real.sqrt (2 * W) := Real.le_sqrt_of_sq_le (by linarith)
  have hmax : max 0 (G0 - q * Real.sqrt (2 * W)) ≤ max 0 (G0 - q * d) :=
    max_le_max_left 0 (by nlinarith)
  have hsq : (max 0 (G0 - q * Real.sqrt (2 * W))) ^ 2 ≤ (max 0 (G0 - q * d)) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) hmax 2
  nlinarith

private lemma reverse_deletion_E2_endpoint1
    {q h k ρ X γ m Y : ℝ}
    (hq : 3 ≤ q) (hh_def : h = q - 2) (hk_def : k = q - 1)
    (hρ_def : ρ = (2 * q ^ 2 - 2 * q + 1) / q ^ 3)
    (hX_pos : 0 < X) (hqX_le : q * X ≤ 1) (hm_le : m ≤ 1)
    (hγ_ge : k ≤ γ) (hY_nn : 0 ≤ Y)
    (hY_def : Y = (γ - X) / q - (γ ^ 2 - 1 - q * h * m) / (2 * q ^ 2 * X)) :
    let Y1 := (γ - X) / q - (γ ^ 2 - 1 - q * h) / (2 * q ^ 2 * X)
    h * (1 - 1) * (1 + q * h * 1) - 2 * γ * X - h * k ^ 2 * X ^ 2 +
      2 * ((q * k ^ 2 + 1) * X - 1 - q * h * 1) * Y1 + q * Y1 ^ 2 + ρ * q * Y1 / k ≤ 0 := by
  intro Y1
  have hq_pos : 0 < q := by linarith only [hq]
  have hh_pos : 0 < h := by linarith only [hq, hh_def]
  have hk_pos : 0 < k := by linarith only [hq, hk_def]
  have hden : 0 < 2 * q ^ 2 * X := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hq_pos)) hX_pos
  have hY1_nn : 0 ≤ Y1 := by
    have hY1_eq : 2 * q ^ 2 * X * Y1 = 2 * q ^ 2 * X * Y + q * h * (1 - m) := by
      rw [hY_def]; dsimp [Y1]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos]; ring
    have hnn : 0 ≤ 2 * q ^ 2 * X * Y + q * h * (1 - m) :=
      add_nonneg (mul_nonneg (le_of_lt hden) hY_nn)
        (mul_nonneg (mul_nonneg (le_of_lt hq_pos) (le_of_lt hh_pos)) (sub_nonneg.mpr hm_le))
    exact (mul_nonneg_iff_of_pos_left hden).mp (by rw [hY1_eq]; exact hnn)
  have hY1_le : Y1 ≤ (k - X) / q := by
    have hY1_sub : 2 * q ^ 2 * X * ((k - X) / q - Y1) = (γ - k) * (γ + k - 2 * q * X) := by
      dsimp [Y1]; rw [hk_def, hh_def]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos]; ring
    have hnn : 0 ≤ (γ - k) * (γ + k - 2 * q * X) :=
      mul_nonneg (by linarith only [hγ_ge]) (by linarith only [hγ_ge, hq, hk_def, hqX_le])
    have hsub : 0 ≤ (k - X) / q - Y1 := (mul_nonneg_iff_of_pos_left hden).mp (by rw [hY1_sub]; exact hnn)
    linarith only [hsub]
  let g : ℝ → ℝ := fun y =>
    -2 * k * X - h * k ^ 2 * X ^ 2 + 2 * ((q * k ^ 2 + 1) * X - 1 - q * h) * y +
    q * y ^ 2 + ρ * q * y / k
  have hle_g : h * (1 - 1) * (1 + q * h * 1) - 2 * γ * X - h * k ^ 2 * X ^ 2 +
      2 * ((q * k ^ 2 + 1) * X - 1 - q * h * 1) * Y1 + q * Y1 ^ 2 + ρ * q * Y1 / k ≤ g Y1 := by
    have hγk : 0 ≤ 2 * X * (γ - k) := mul_nonneg (by linarith only [hX_pos]) (by linarith only [hγ_ge])
    dsimp [g]; linarith only [hγk]
  have hg_conv : g Y1 ≤ max (g 0) (g ((k - X) / q)) := by
    have hB_pos : 0 < (k - X) / q := div_pos (by nlinarith only [hq, hk_def, hqX_le, hX_pos]) hq_pos
    let t1 : ℝ := Y1 / ((k - X) / q)
    have ht1_0 : 0 ≤ t1 := div_nonneg hY1_nn (le_of_lt hB_pos)
    have ht1_1 : t1 ≤ 1 := (div_le_one hB_pos).mpr hY1_le
    have hid : (1 - t1) * g 0 + t1 * g ((k - X) / q) - g Y1 =
        q * t1 * (1 - t1) * ((k - X) / q) ^ 2 := by
      have hY1_eq : Y1 = t1 * ((k - X) / q) := (div_mul_cancel₀ Y1 (ne_of_gt hB_pos)).symm
      rw [hY1_eq]; dsimp only [g]; ring
    have hnn : 0 ≤ q * t1 * (1 - t1) * ((k - X) / q) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hq_pos) ht1_0) (sub_nonneg.mpr ht1_1)) (sq_nonneg _)
    calc g Y1 ≤ (1 - t1) * g 0 + t1 * g ((k - X) / q) := by linarith only [hid, hnn]
      _ ≤ (1 - t1) * max (g 0) (g ((k - X) / q)) + t1 * max (g 0) (g ((k - X) / q)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1_1))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) ht1_0)
      _ = max (g 0) (g ((k - X) / q)) := by ring
  have hg0 : g 0 ≤ 0 := by
    have h1 : 0 ≤ 2 * k * X := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hk_pos)) (le_of_lt hX_pos)
    have h2 : 0 ≤ h * k ^ 2 * X ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hh_pos) (sq_nonneg k)) (sq_nonneg X)
    dsimp only [g]; simp only [mul_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0)]
    linarith only [h1, h2]
  have hg_top : g ((k - X) / q) ≤ 0 := by
    have hEX : g ((k - X) / q) =
        -(ρ * X / k) + (-(q ^ 2 * k ^ 2 + 1) / q) * (X - 1 / q) ^ 2 +
        (2 * (q ^ 5 - 4 * q ^ 4 + 5 * q ^ 3 - 3 * q ^ 2 + q - 1) / q ^ 2) * (X - 1 / q) := by
      dsimp [g]; rw [hρ_def, hk_def, hh_def]
      field_simp [ne_of_gt hq_pos, ne_of_gt (show 0 < q - 1 by linarith only [hq])]; ring
    let s : ℝ := q - 3
    have hs : 0 ≤ s := by dsimp [s]; linarith only [hq]
    have hpoly : 0 < q ^ 5 - 4 * q ^ 4 + 5 * q ^ 3 - 3 * q ^ 2 + q - 1 := by
      have hsid : q ^ 5 - 4 * q ^ 4 + 5 * q ^ 3 - 3 * q ^ 2 + q - 1 =
          s ^ 5 + 11 * s ^ 4 + 47 * s ^ 3 + 96 * s ^ 2 + 91 * s + 29 := by dsimp [s]; ring
      rw [hsid]; positivity
    have h1 : (-(q ^ 2 * k ^ 2 + 1) / q) * (X - 1 / q) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (le_of_lt hq_pos))
        (sq_nonneg _)
    have hX_le1q : X - 1 / q ≤ 0 := by
      have : X ≤ 1 / q := (le_div_iff₀ hq_pos).mpr (by linarith only [hqX_le])
      linarith only [this]
    have h2 : (2 * (q ^ 5 - 4 * q ^ 4 + 5 * q ^ 3 - 3 * q ^ 2 + q - 1) / q ^ 2) * (X - 1 / q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith only [hpoly]) (sq_nonneg q)) hX_le1q
    have hρ_nn : 0 ≤ ρ := by
      rw [hρ_def]
      have hnum : 0 ≤ 2 * q ^ 2 - 2 * q + 1 := by nlinarith only [hq]
      exact div_nonneg hnum (pow_nonneg (le_of_lt hq_pos) 3)
    have h3 : -(ρ * X / k) ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_nonneg hρ_nn (le_of_lt hX_pos)) (le_of_lt hk_pos))
    linarith only [hEX, h1, h2, h3]
  exact le_trans hle_g (le_trans hg_conv (max_le hg0 hg_top))

private lemma reverse_deletion_E2_endpoint0
    {qn : ℕ} {q h k ρ X γ m Y : ℝ} (hqn : 3 ≤ qn) (hq_def : q = (qn : ℝ))
    (hh_def : h = q - 2) (hk_def : k = q - 1)
    (hρ_def : ρ = (2 * q ^ 2 - 2 * q + 1) / q ^ 3)
    (hX_pos : 0 < X) (hqX_le : q * X ≤ 1)
    (_hm_nn : 0 ≤ m) (hm_le : m ≤ 1)
    (hγ_ge : k ≤ γ) (hY_nn : 0 ≤ Y)
    (hY_def : Y = (γ - X) / q - (γ ^ 2 - 1 - q * h * m) / (2 * q ^ 2 * X)) :
    let m0 := (γ ^ 2 - 1 - 2 * q * X * (γ - X)) / (q * h)
    let mlo := max 0 m0
    let Y' := (γ - X) / q - (γ ^ 2 - 1 - q * h * mlo) / (2 * q ^ 2 * X)
    h * (mlo - 1) * (1 + q * h * mlo) - 2 * γ * X - h * k ^ 2 * X ^ 2 +
      2 * ((q * k ^ 2 + 1) * X - 1 - q * h * mlo) * Y' + q * Y' ^ 2 + ρ * q * Y' / k ≤ 0 := by
  intro m0 mlo Y'
  have hq : (3 : ℝ) ≤ q := by rw [hq_def]; exact_mod_cast hqn
  have hq_pos : 0 < q := by linarith only [hq]
  have hh_pos : 0 < h := by linarith only [hq, hh_def]
  have hk_pos : 0 < k := by linarith only [hq, hk_def]
  have hY_m0 : (γ - X) / q - (γ ^ 2 - 1 - q * h * m0) / (2 * q ^ 2 * X) = 0 := by
    dsimp only [m0]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos, ne_of_gt hh_pos]; ring
  have hm0_le : m0 ≤ m := by
    have heq : (q * h) * (m - m0) = 2 * q ^ 2 * X * Y := by
      rw [hY_def]; dsimp only [m0]
      field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos, ne_of_gt hh_pos]; ring
    have hnn : 0 ≤ 2 * q ^ 2 * X * Y := by positivity
    nlinarith only [heq, hnn, mul_pos hq_pos hh_pos]
  by_cases h0 : m0 ≥ 0
  · have hmlo_eq : mlo = m0 := max_eq_right h0
    have hY'_eq : Y' = 0 := by dsimp only [Y']; rw [hmlo_eq]; exact hY_m0
    rw [hY'_eq, hmlo_eq]
    have hm0_le1 : m0 ≤ 1 := le_trans hm0_le hm_le
    have ht1 : h * (m0 - 1) * (1 + q * h * m0) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hh_pos) (sub_nonpos.mpr hm0_le1))
        (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (le_of_lt hq_pos) (le_of_lt hh_pos)) h0))
    have ht2 : 0 ≤ 2 * γ * X := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hq, hk_def, hγ_ge])) (le_of_lt hX_pos)
    have ht3 : 0 ≤ h * k ^ 2 * X ^ 2 := mul_nonneg (mul_nonneg (le_of_lt hh_pos) (sq_nonneg k)) (sq_nonneg X)
    simp only [mul_zero, add_zero, zero_div, zero_pow (by decide : 2 ≠ 0)]
    linarith only [ht1, ht2, ht3]
  · push Not at h0
    have hmlo_eq : mlo = 0 := max_eq_left (le_of_lt h0)
    let Y0 : ℝ := (γ - X) / q - (γ ^ 2 - 1) / (2 * q ^ 2 * X)
    have hY'_eq : Y' = Y0 := by dsimp only [Y', Y0]; rw [hmlo_eq]; ring
    rw [hY'_eq, hmlo_eq]
    have hY0_nn : 0 ≤ Y0 := by
      have heq : 2 * q ^ 2 * X * Y0 = - q * h * m0 := by
        dsimp only [Y0, m0]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos, ne_of_gt hh_pos]; ring
      have hpos : 0 < - q * h * m0 := by
        have := mul_pos (mul_pos hq_pos hh_pos) (neg_pos.mpr h0); linarith only [this]
      have hden : 0 < 2 * q ^ 2 * X := by positivity
      exact le_of_lt (pos_of_mul_pos_right (heq ▸ hpos) (le_of_lt hden))
    have hY0_le : Y0 ≤ k / q - h / 2 := by
      have hstep1 : 2 * q * X * (γ - X) - (γ ^ 2 - 1) ≤ 2 * q * X * (k - X) - (k ^ 2 - 1) := by
        have hid : (2 * q * X * (k - X) - (k ^ 2 - 1)) - (2 * q * X * (γ - X) - (γ ^ 2 - 1)) =
            (γ - k) * (γ + k - 2 * q * X) := by ring
        have hnn : 0 ≤ (γ - k) * (γ + k - 2 * q * X) :=
          mul_nonneg (by linarith only [hγ_ge]) (by linarith only [hγ_ge, hq, hk_def, hqX_le])
        linarith only [hid, hnn]
      have hstep2 : 2 * q ^ 2 * X * Y0 = 2 * q * X * (γ - X) - (γ ^ 2 - 1) := by
        dsimp only [Y0]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos]
      have hstep3 : k ^ 2 - 1 = q * h := by rw [hk_def, hh_def]; ring
      have hstep4 : 2 * q * X * (k - X) - q * h ≤ 2 * q ^ 2 * X * (k / q - h / 2) := by
        have hid : 2 * q ^ 2 * X * (k / q - h / 2) - (2 * q * X * (k - X) - q * h) =
            q * h * (1 - q * X) + 2 * q * X ^ 2 := by
          field_simp [ne_of_gt hq_pos]; ring
        have h1 : 0 ≤ q * h * (1 - q * X) := mul_nonneg (mul_nonneg (le_of_lt hq_pos) (le_of_lt hh_pos)) (sub_nonneg.mpr hqX_le)
        have h2 : 0 ≤ 2 * q * X ^ 2 := by positivity
        linarith only [hid, h1, h2]
      have hden : 0 < 2 * q ^ 2 * X := by positivity
      exact le_of_mul_le_mul_left (by linarith only [hstep1, hstep2, hstep3, hstep4] : 2 * q ^ 2 * X * Y0 ≤ 2 * q ^ 2 * X * (k / q - h / 2)) hden
    have hq3_bound : qn = 3 ∧ Y0 ≤ (1 : ℝ) / 6 := by
      have h0_le : 0 ≤ k / q - h / 2 := le_trans hY0_nn hY0_le
      have hnum : 0 ≤ 2 * k - q * h := by
        have := mul_nonneg h0_le (by positivity : 0 ≤ 2 * q)
        field_simp [ne_of_gt hq_pos] at this; linarith only [this]
      have hq_lt : q < 4 := by
        by_contra h4; push Not at h4
        have hid : 2 * k - q * h = 4 * q - 2 - q ^ 2 := by rw [hk_def, hh_def]; ring
        nlinarith only [h4, hnum, hid]
      have hqn3 : qn = 3 := by
        have hlt4 : qn < 4 := by exact_mod_cast (hq_def ▸ hq_lt : (qn : ℝ) < 4)
        omega
      refine ⟨hqn3, ?_⟩
      have hq3 : q = 3 := by rw [hq_def, hqn3]; norm_num
      have hk2 : k = 2 := by rw [hk_def, hq3]; norm_num
      have hh1 : h = 1 := by rw [hh_def, hq3]; norm_num
      rw [hq3, hk2, hh1] at hY0_le; linarith only [hY0_le]
    rcases hq3_bound with ⟨hqn3, hY0_6⟩
    have hq3 : q = 3 := by rw [hq_def, hqn3]; norm_num
    have hk2 : k = 2 := by rw [hk_def, hq3]; norm_num
    have hh1 : h = 1 := by rw [hh_def, hq3]; norm_num
    have hρv : ρ = (13 : ℝ) / 27 := by rw [hρ_def, hq3]; norm_num
    have hγ_ge2 : 2 ≤ γ := by linarith only [hγ_ge, hk2]
    have hγ_qX : (1 : ℝ) ≤ γ - 3 * X := by rw [hq3] at hqX_le; linarith only [hγ_ge2, hqX_le]
    have hR0_orig : h * (0 - 1) * (1 + q * h * 0) - 2 * γ * X - h * k ^ 2 * X ^ 2 +
          2 * ((q * k ^ 2 + 1) * X - 1 - q * h * 0) * Y0 + q * Y0 ^ 2 =
        -h * (γ - q * X) ^ 2 - h * (X ^ 2 + Y0 ^ 2) - 2 * X * (γ - Y0) -
          2 * Y0 * (1 - q * X - k * Y0) := by
      have hγ0 : γ ^ 2 = 1 + 2 * q * X * (γ - X - q * Y0) := by
        have hY0_mul : 2 * q ^ 2 * X * Y0 = 2 * q * X * (γ - X) - (γ ^ 2 - 1) := by
          dsimp only [Y0]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos]
        linarith only [hY0_mul]
      have hsub : h * γ ^ 2 = h * (1 + 2 * q * X * (γ - X - q * Y0)) := by rw [hγ0]
      rw [hh_def] at hsub; rw [hk_def, hh_def]
      linear_combination hsub
    have hR0 : h * (0 - 1) * (1 + q * h * 0) - 2 * γ * X - h * k ^ 2 * X ^ 2 +
          2 * ((q * k ^ 2 + 1) * X - 1 - q * h * 0) * Y0 + q * Y0 ^ 2 + ρ * q * Y0 / k ≤
        -(γ - 3 * X) ^ 2 + 3 * Y0 ^ 2 + (13 / 18) * Y0 := by
      rw [hR0_orig, hq3, hk2, hh1, hρv]
      have hq_Y2 : (13 / 27 : ℝ) * 3 * Y0 / 2 = (13 / 18) * Y0 := by ring
      rw [hq_Y2]
      have hrem : -1 * (γ - 3 * X) ^ 2 - 1 * (X ^ 2 + Y0 ^ 2) - 2 * X * (γ - Y0) -
          2 * Y0 * (1 - 3 * X - 2 * Y0) + (13 / 18 : ℝ) * Y0 =
          -(γ - 3 * X) ^ 2 + (13 / 18) * Y0 - X ^ 2 - Y0 * (2 - 3 * Y0) -
          2 * X * (γ - 4 * Y0) := by ring
      have hp0 : 0 ≤ 3 * Y0 ^ 2 := by positivity
      have hp1 : 0 ≤ X ^ 2 := sq_nonneg X
      have hp2 : 0 ≤ Y0 * (2 - 3 * Y0) := mul_nonneg hY0_nn (by linarith only [hY0_6])
      have hp3 : 0 ≤ 2 * X * (γ - 4 * Y0) := mul_nonneg (by linarith only [hX_pos]) (by linarith only [hγ_ge2, hY0_6])
      linarith only [hrem, hp0, hp1, hp2, hp3]
    have hsq_ge : 1 ≤ (γ - 3 * X) ^ 2 := by nlinarith only [hγ_qX]
    have hY_poly : 3 * Y0 ^ 2 + (13 / 18) * Y0 ≤ 1 := by
      have h1 : Y0 ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := sq_le_sq' (le_trans (by norm_num) hY0_nn) hY0_6
      linarith only [h1, hY0_6]
    linarith only [hR0, hsq_ge, hY_poly]

/-- **Theorem (A47 §4.1 `(E2)` — Analytic lower bound behind reverse-deletion `(E1)`).**
For every `q ≥ 3` (`h = q - 2, k = q - 1, ρ = (2 q² - 2 q + 1) / q³`),
at `0 < X ≤ 1/q`, `0 ≤ m ≤ 1`, `γ ≥ k`, `γ² = 1 + q h m + 2 q X t`, `q Y = γ - X - t`, `Y ≥ 0`:
`h (m (1 + q h m) - (γ - q X)²) - L₀ ≤ -ρ q Y / k`. -/
theorem reverse_deletion_E2_bound
    {qn : ℕ} {X γ m t Y : ℝ} (hqn : 3 ≤ qn)
    (hX_pos : 0 < X) (hX_le : X ≤ 1 / (qn : ℝ))
    (hm_nn : 0 ≤ m) (hm_le : m ≤ 1)
    (hγ_ge : (qn : ℝ) - 1 ≤ γ)
    (hγ_sq : γ ^ 2 = 1 + (qn : ℝ) * ((qn : ℝ) - 2) * m + 2 * (qn : ℝ) * X * t)
    (hY_eq : (qn : ℝ) * Y = γ - X - t) (hY_nn : 0 ≤ Y) :
    let q : ℝ := (qn : ℝ)
    let h := q - 2
    let k := q - 1
    let ρ := (2 * q ^ 2 - 2 * q + 1) / q ^ 3
    let D0 := (γ - Y) / q
    let V := (γ + 1) / q + h * m
    let L0 := h * (X ^ 2 + Y ^ 2) + 2 * q * (X * D0 + Y * (V - X - Y - D0))
    h * (m * (1 + q * h * m) - (γ - q * X) ^ 2) - L0 ≤ -ρ * q * Y / k := by
  intro q h k ρ D0 V L0
  have hq : (3 : ℝ) ≤ q := by dsimp [q]; exact_mod_cast hqn
  have hq_pos : 0 < q := by linarith
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hk_pos : 0 < k := by dsimp [k]; linarith
  have hqX_le : q * X ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hX_le (le_of_lt hq_pos)
    field_simp [ne_of_gt hq_pos] at this; linarith
  -- Express `t` from `hγ_sq` and verify `R` equals the polynomial in `(m, X, γ, Y)`.
  have ht_eq : 2 * q * X * t = γ ^ 2 - 1 - q * h * m := by dsimp [h]; linarith
  have hR_eq : h * (m * (1 + q * h * m) - (γ - q * X) ^ 2) - L0 =
      h * (m - 1) * (1 + q * h * m) - 2 * γ * X - h * k ^ 2 * X ^ 2 +
      2 * ((q * k ^ 2 + 1) * X - 1 - q * h * m) * Y + q * Y ^ 2 := by
    have hR_alg : h * (m * (1 + q * h * m) - (γ - q * X) ^ 2) - L0 =
        h * (m - 1) * (1 + q * h * m) + h * (1 + q * h * m) - h * γ ^ 2 +
        2 * q * h * γ * X - q ^ 2 * h * X ^ 2 -
        h * X ^ 2 - h * Y ^ 2 - 2 * X * (γ - Y) - 2 * Y * (1 + q * h * m + Y - q * X - q * Y) := by
      dsimp [L0, V, D0, h]
      field_simp [ne_of_gt hq_pos]; ring
    have hγ_sub : h * γ ^ 2 = h * (1 + q * h * m) + 2 * q * h * X * (γ - X - q * Y) := by
      have : γ ^ 2 = 1 + q * h * m + 2 * q * X * (γ - X - q * Y) := by
        linear_combination hγ_sq + 2 * q * X * hY_eq
      linear_combination h * this
    rw [hR_alg, hγ_sub]
    dsimp [k, h]; ring
  -- Define `f(m') = R(m') + ρ q Y(m') / k` with `Y(m') = (γ - X)/q - (γ² - 1 - q h m')/(2 q² X)`.
  let f : ℝ → ℝ := fun m' =>
    let Y' := (γ - X) / q - (γ ^ 2 - 1 - q * h * m') / (2 * q ^ 2 * X)
    h * (m' - 1) * (1 + q * h * m') - 2 * γ * X - h * k ^ 2 * X ^ 2 +
      2 * ((q * k ^ 2 + 1) * X - 1 - q * h * m') * Y' + q * Y' ^ 2 + ρ * q * Y' / k
  have hY_def : Y = (γ - X) / q - (γ ^ 2 - 1 - q * h * m) / (2 * q ^ 2 * X) := by
    field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos]
    linear_combination 2 * q * X * hY_eq - ht_eq
  -- Convexity: `f m ≤ max (f m_lo) (f 1)` where `m_lo = max 0 m_zero` (`Y(m_zero) = 0`)!
  let m0 : ℝ := (γ ^ 2 - 1 - 2 * q * X * (γ - X)) / (q * h)
  have hY_m0 : (γ - X) / q - (γ ^ 2 - 1 - q * h * m0) / (2 * q ^ 2 * X) = 0 := by
    dsimp [m0]; field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos, ne_of_gt hh_pos]; ring
  have hm0_le : m0 ≤ m := by
    have : (q * h) * (m - m0) = 2 * q ^ 2 * X * Y := by
      rw [hY_def]; dsimp [m0]
      field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos, ne_of_gt hh_pos]; ring
    have hnn : 0 ≤ 2 * q ^ 2 * X * Y := by positivity
    nlinarith [mul_pos hq_pos hh_pos]
  let mlo : ℝ := max 0 m0
  have hmlo_le : mlo ≤ m := max_le hm_nn hm0_le
  have hconv : f m ≤ max (f mlo) (f 1) := by
    let c : ℝ := h ^ 2 * (2 * q * X - 1) ^ 2 / (4 * q * X ^ 2)
    have hc_nn : 0 ≤ c := by positivity
    have hf_expand : ∀ a b t : ℝ, 0 ≤ t → t ≤ 1 →
        f ((1 - t) * a + t * b) ≤ (1 - t) * f a + t * f b := by
      intro a b t ht0 ht1
      have hid : (1 - t) * f a + t * f b - f ((1 - t) * a + t * b) =
          c * t * (1 - t) * (a - b) ^ 2 := by
        dsimp [f, c]
        field_simp [ne_of_gt hq_pos, ne_of_gt hX_pos, ne_of_gt hk_pos]
        ring
      have hnn : 0 ≤ c * t * (1 - t) * (a - b) ^ 2 := by
        have := mul_nonneg (mul_nonneg hc_nn ht0) (sub_nonneg.mpr ht1)
        exact mul_nonneg this (sq_nonneg _)
      linarith
    by_cases heq : mlo = 1
    · have hm1 : m = 1 := le_antisymm hm_le (heq ▸ hmlo_le)
      rw [hm1]; exact le_max_right _ _
    · have hlt : mlo < 1 := lt_of_le_of_ne (le_trans hmlo_le hm_le) heq
      let s : ℝ := (m - mlo) / (1 - mlo)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hmlo_le) (by linarith)
      have hs1 : s ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hms : (1 - s) * mlo + s * 1 = m := by dsimp [s]; field_simp [show 1 - mlo ≠ 0 by linarith]; ring
      have := hf_expand mlo 1 s hs0 hs1
      rw [hms] at this
      calc f m ≤ (1 - s) * f mlo + s * f 1 := this
        _ ≤ (1 - s) * max (f mlo) (f 1) + s * max (f mlo) (f 1) :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith))
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hs0)
        _ = max (f mlo) (f 1) := by ring
  -- Endpoint 1: `f mlo ≤ 0`.
  have hf_mlo : f mlo ≤ 0 :=
    reverse_deletion_E2_endpoint0 hqn rfl rfl rfl rfl hX_pos hqX_le hm_nn hm_le hγ_ge hY_nn hY_def
  -- Endpoint 2: `f 1 ≤ 0`.
  have hf_1 : f 1 ≤ 0 := by
    have h := reverse_deletion_E2_endpoint1 hq rfl rfl rfl hX_pos hqX_le hm_le hγ_ge hY_nn hY_def
    simpa only [f, mul_one] using h
  have hfm : f m ≤ 0 := le_trans hconv (max_le hf_mlo hf_1)
  have hfm_eq : f m = h * (m * (1 + q * h * m) - (γ - q * X) ^ 2) - L0 + ρ * q * Y / k := by
    dsimp [f]; rw [← hY_def, hR_eq]
  have hneg_ρ : -ρ * q * Y / k = -(ρ * q * Y / k) := by ring
  linarith only [hfm, hfm_eq, hneg_ρ]

/-- **Theorem (A49 §4.1 `(49E)` — Max-contact-free lower bound on total reverse escape).**
Given `h (Q_H - G₀²) ≤ -ρ q Y / k + 2 q W - 2 q X (f - f₀)`, `Q_H ≥ (G₀ - q d)₊²`,
and `W ≥ d² / 2`, we obtain `(49E)` with zero bound on the maximum incoming contact. -/
theorem escape_lower_bound_49E
    {q G0 Y W d QH X f f0 : ℝ} (hq : 3 ≤ q)
    (hd_nn : 0 ≤ d) (hW_d : d ^ 2 / 2 ≤ W)
    (hX_nn : 0 ≤ X) (hf_ge : f0 ≤ f)
    (hE2 : (q - 2) * (QH - G0 ^ 2) ≤
      -((2 * q ^ 2 - 2 * q + 1) / q ^ 3) * q * Y / (q - 1) + 2 * q * W - 2 * q * X * (f - f0))
    (hQH_ge : (max 0 (G0 - q * d)) ^ 2 ≤ QH) :
    ((2 * q ^ 2 - 2 * q + 1) / q ^ 3) * q * Y / (q - 1) ≤
      2 * q * W + (q - 2) * (G0 ^ 2 - (max 0 (G0 - q * Real.sqrt (2 * W))) ^ 2) := by
  have hh_nn : 0 ≤ q - 2 := by linarith
  have hdrop : 0 ≤ 2 * q * X * (f - f0) := by
    have : 0 ≤ q := by linarith
    have : 0 ≤ f - f0 := sub_nonneg.mpr hf_ge
    positivity
  have h1 : (q - 2) * ((max 0 (G0 - q * d)) ^ 2 - G0 ^ 2) ≤ (q - 2) * (QH - G0 ^ 2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hQH_ge (G0 ^ 2)) hh_nn
  have h2 : 2 * q * W + (q - 2) * (G0 ^ 2 - (max 0 (G0 - q * d)) ^ 2) ≤
      2 * q * W + (q - 2) * (G0 ^ 2 - (max 0 (G0 - q * Real.sqrt (2 * W))) ^ 2) :=
    sqrt_escape_mono (G0 := G0) hd_nn hW_d (by linarith : 0 ≤ q) hh_nn
  let ρ : ℝ := ((2 * q ^ 2 - 2 * q + 1) / q ^ 3) * q * Y / (q - 1)
  have hE2' : (q - 2) * (QH - G0 ^ 2) ≤ -ρ + 2 * q * W - 2 * q * X * (f - f0) := by
    have : -((2 * q ^ 2 - 2 * q + 1) / q ^ 3) * q * Y / (q - 1) = -ρ := by dsimp [ρ]; ring
    linarith only [hE2, this]
  change ρ ≤ 2 * q * W + (q - 2) * (G0 ^ 2 - (max 0 (G0 - q * Real.sqrt (2 * W))) ^ 2)
  linarith only [hE2', h1, h2, hdrop]

/-- **Theorem (A49 §4.1 `(49F)` — Forward deletion lower bound `2 q k W₊ ≥ min{(1-qX-P)₊, kP}²`).** -/
theorem forward_deletion_49F
    {q X P Wplus c : ℝ} (hq : 3 ≤ q) (_hP : 0 ≤ P)
    (hc_eq : c = min (max 0 (1 - q * X - P)) ((q - 1) * P))
    (hW_int : c ^ 2 / (2 * q * (q - 1)) ≤ Wplus) :
    (min (max 0 (1 - q * X - P)) ((q - 1) * P)) ^ 2 ≤ 2 * q * (q - 1) * Wplus := by
  rw [← hc_eq]
  have hden : 0 < 2 * q * (q - 1) := by nlinarith
  rwa [div_le_iff₀ hden, mul_comm] at hW_int

/-- **Theorem (A49 §4.1 `(49G)` — Forced reverse arcs into `C`).**
Even when `(49F)` vanishes, some `a ∈ C` satisfies
`q v(I_a ∩ U) ≥ γ - q X - v(C) ≥ (γ - k) + h δ + k (1/q - X) + k Y / q > 0`. -/
theorem reverse_arcs_into_C_49G
    {q γ X Y m δ f f0 vC vU : ℝ} (hq : 3 ≤ q)
    (hγ_ge : q - 1 ≤ γ) (hX_lt : X < 1 / q) (hY_pos : 0 < Y)
    (hδ_eq : m = 1 - δ) (hδ_nn : 0 ≤ δ)
    (hf0_eq : f0 = (γ - Y) / q) (hf_ge : f0 ≤ f)
    (hvC_eq : vC = (γ + 1) / q + (q - 2) * m - X - Y - f)
    (hscore : γ - q * X ≤ vC + q * vU) :
    (γ - (q - 1)) + (q - 2) * δ + (q - 1) * (1 / q - X) + (q - 1) * Y / q ≤ q * vU ∧
    0 < q * vU := by
  have hq_pos : 0 < q := by linarith
  have hh_nn : 0 ≤ q - 2 := by linarith
  have hk_pos : 0 < q - 1 := by linarith
  have hvC_le : vC ≤ (γ + 1) / q + (q - 2) * (1 - δ) - X - Y - (γ - Y) / q := by
    rw [hvC_eq, hδ_eq, ← hf0_eq]; linarith
  have hid : γ - q * X - ((γ + 1) / q + (q - 2) * (1 - δ) - X - Y - (γ - Y) / q) =
      (γ - (q - 1)) + (q - 2) * δ + (q - 1) * (1 / q - X) + (q - 1) * Y / q := by
    field_simp [ne_of_gt hq_pos]; ring
  have hbound : (γ - (q - 1)) + (q - 2) * δ + (q - 1) * (1 / q - X) + (q - 1) * Y / q ≤ q * vU := by
    linarith
  have hpos : 0 < (γ - (q - 1)) + (q - 2) * δ + (q - 1) * (1 / q - X) + (q - 1) * Y / q := by
    have h1 : 0 ≤ γ - (q - 1) := by linarith
    have h2 : 0 ≤ (q - 2) * δ := mul_nonneg hh_nn hδ_nn
    have h3 : 0 < (q - 1) * (1 / q - X) := mul_pos hk_pos (by linarith)
    have h4 : 0 < (q - 1) * Y / q := div_pos (mul_pos hk_pos hY_pos) hq_pos
    linarith
  exact ⟨hbound, lt_of_lt_of_le hpos hbound⟩

/-- **Theorem (A49 §4.2 `(49H)` — Partial-deletion reverse repair identity).**
From the reverse repair inequality `2 rᵀ L v ≥ 2 q² m X R - (t / (q R)) Q(r)` and the
reduced cost `Q_red = m (1 + q h m) - X² - 2 q X f / h - 2 rᵀ L v + Q(r) ≥ G_r²`,
we obtain `(49H)`. -/
theorem partial_deletion_reverse_repair_49H
    {q γ X Y m δ t f f0 R Qr rLv Qred Gr : ℝ} (hq : 3 ≤ q)
    (_hR_pos : 0 < R) (_hX_pos : 0 < X)
    (hδ_eq : m = 1 - δ)
    (hγ_sq : γ ^ 2 = 1 + q * (q - 2) * m + 2 * q * X * t)
    (ht_eq : t = γ - X - q * Y)
    (hf0_eq : f0 = (γ - Y) / q)
    (hrepair : 2 * q ^ 2 * m * X * R - (t / (q * R)) * Qr ≤ 2 * rLv)
    (hQred_eq : Qred = m * (1 + q * (q - 2) * m) - X ^ 2 - 2 * q * X * f / (q - 2) - 2 * rLv + Qr)
    (hQred_ge : Gr ^ 2 ≤ Qred) :
    let h := q - 2; let k := q - 1; let G0 := γ - q * X
    let D := 2 * γ * X + h * k ^ 2 * X ^ 2 - 2 * X * Y + h * δ * (G0 ^ 2 - q * h * X ^ 2)
    D + 2 * q * X * (f - f0) ≤
      h * (G0 ^ 2 - Gr ^ 2) + 2 * h * q ^ 2 * m * X * (Y - R) + h * (1 + t / (q * R)) * Qr := by
  intro h k G0 D
  have hq_pos : 0 < q := by linarith
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have h1 : h * Gr ^ 2 ≤ h * (m * (1 + q * h * m) - X ^ 2) - 2 * q * X * f - 2 * h * rLv + h * Qr := by
    have := mul_le_mul_of_nonneg_left hQred_ge (le_of_lt hh_pos)
    rw [hQred_eq] at this
    have hf_simp : h * (2 * q * X * f / h) = 2 * q * X * f := mul_div_cancel₀ _ (ne_of_gt hh_pos)
    dsimp [h] at hf_simp this ⊢
    linarith only [this, hf_simp]
  have h2 : -2 * h * rLv ≤ -2 * h * q ^ 2 * m * X * R + h * (t / (q * R)) * Qr := by
    have := mul_le_mul_of_nonneg_left hrepair (le_of_lt hh_pos)
    linarith
  have h3 : h * (G0 ^ 2 - m * (1 + q * h * m) + X ^ 2) + 2 * q * X * f0 +
        2 * h * q ^ 2 * m * X * Y = D := by
    -- Substitute `m = 1 - δ`, `γ² = 1 + q h m + 2 q X t`, `t = γ - X - q Y`, `f0 = (γ - Y)/q`.
    have hG0_sq : G0 ^ 2 = 1 + q * h * m + 2 * q * X * t - 2 * q * γ * X + q ^ 2 * X ^ 2 := by
      dsimp [G0]; linear_combination hγ_sq
    dsimp [D]; rw [hG0_sq, hf0_eq, ht_eq]
    dsimp [k, h]; rw [hδ_eq]
    field_simp [ne_of_gt hq_pos]; ring
  linarith

/-- **Theorem (A49 §4.2 `(49I)` — Concentration bound on predecessors).**
If `l ≥ 2`, `α = 1 - 2/(q l)`, `Y ≤ 2 X / α`, `r = v|_I` (`R = Y`), and `Q(r) ≤ α Y²`,
then `(49H)` forces `G_r < G_0` (i.e., `M_r > X`). -/
theorem concentration_49I
    {q γ X Y δ G0 Gr Qr : ℝ} {l : ℕ} (hq : 3 ≤ q) (hl : 2 ≤ l)
    (hX_pos : 0 < X) (hX_lt : X < 1 / q) (hY_pos : 0 < Y)
    (hγ_ge : q - 1 ≤ γ) (hδ_nn : 0 ≤ δ) (hG0_eq : G0 = γ - q * X)
    (hY_le : Y ≤ 2 * X / (1 - 2 / (q * (l : ℝ))))
    (h49H : let h := q - 2; let k := q - 1
      2 * γ * X + h * k ^ 2 * X ^ 2 - 2 * X * Y + h * δ * (G0 ^ 2 - q * h * X ^ 2) ≤
      h * (G0 ^ 2 - Gr ^ 2) + h * (1 + (γ - X - q * Y) / (q * Y)) * Qr)
    (hQr : Qr ≤ (1 - 2 / (q * (l : ℝ))) * Y ^ 2) :
    Gr ^ 2 < G0 ^ 2 := by
  let h := q - 2
  let k := q - 1
  let α : ℝ := 1 - 2 / (q * (l : ℝ))
  have hq_pos : 0 < q := by linarith
  have hh_pos : 0 < h := by dsimp [h]; linarith
  have hk_ge : 2 ≤ k := by dsimp [k]; linarith
  have hql_ge : 6 ≤ q * (l : ℝ) := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    nlinarith
  have hα_ge : (2 : ℝ) / 3 ≤ α := by
    dsimp [α]; have : 2 / (q * (l : ℝ)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hα_pos : 0 < α := by linarith
  have hα_le1 : α ≤ 1 := by dsimp [α]; linarith [show 0 ≤ 2 / (q * (l : ℝ)) by positivity]
  have hqX_lt : q * X < 1 := by
    have := mul_lt_mul_of_pos_left hX_lt hq_pos
    field_simp [ne_of_gt hq_pos] at this; linarith
  have hγ_gt_X : X < γ := by
    have h1 : X < 1 := by nlinarith only [hq, hqX_lt, hX_pos]
    linarith only [hq, hγ_ge, h1]
  have hG0_pos : 0 < G0 ^ 2 - q * h * X ^ 2 := by
    have hG0_gt : h < G0 := by rw [hG0_eq]; dsimp [h]; linarith only [hq, hγ_ge, hqX_lt]
    have hh_ge1 : 1 ≤ h := by dsimp [h]; linarith only [hq]
    have hqX2 : q * X ^ 2 < 1 := by
      have hX_lt1 : X < 1 := by nlinarith only [hq, hqX_lt, hX_pos]
      nlinarith only [hqX_lt, hX_lt1, hX_pos]
    have hqX2h : q * h * X ^ 2 < h := by nlinarith only [hqX2, hh_pos]
    have hG0_sq : h ^ 2 < G0 ^ 2 := by nlinarith only [hG0_gt, hh_pos]
    have hh_le_h2 : h ≤ h ^ 2 := by nlinarith only [hh_ge1]
    linarith only [hG0_sq, hh_le_h2, hqX2h]
  have hD_sub : 0 < 2 * γ * X + h * k ^ 2 * X ^ 2 - 2 * X * Y +
      h * δ * (G0 ^ 2 - q * h * X ^ 2) - (h / q) * (α * (γ - X) * Y) := by
    have hY_dec : 0 ≤ 2 * X + (h / q) * α * (γ - X) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (div_nonneg (le_of_lt hh_pos) (le_of_lt hq_pos)) (le_of_lt hα_pos)) (by linarith only [hγ_gt_X]))
    have hstep1 : 0 ≤ (2 * X + (h / q) * α * (γ - X)) * (2 * X / α - Y) :=
      mul_nonneg hY_dec (sub_nonneg.mpr hY_le)
    have hhq_lt : h / q < 1 := (div_lt_one hq_pos).mpr (by dsimp [h]; linarith)
    have hstep2 : 2 * γ * X + h * k ^ 2 * X ^ 2 - 2 * X * (2 * X / α) +
        h * δ * (G0 ^ 2 - q * h * X ^ 2) - (h / q) * (α * (γ - X) * (2 * X / α)) =
        X ^ 2 * (h * k ^ 2 - 4 / α + 2 * (h / q)) +
        2 * γ * X * (1 - h / q) + h * δ * (G0 ^ 2 - q * h * X ^ 2) := by
      field_simp [ne_of_gt hα_pos, ne_of_gt hq_pos]; ring
    have hnum_pos : 0 < 2 * γ * (1 - h / q) + X * (h * k ^ 2 - 4 / α + 2 * (h / q)) := by
      have h1hq : 1 - h / q = 2 / q := by dsimp [h]; field_simp [ne_of_gt hq_pos]; ring
      have h2hq : 2 * (h / q) = 2 - 4 / q := by dsimp [h]; field_simp [ne_of_gt hq_pos]; ring
      have hhk : 4 ≤ h * k ^ 2 := by
        have : 1 ≤ h := by dsimp [h]; linarith
        nlinarith
      have h4α : 4 / α ≤ 6 := by rw [div_le_iff₀ hα_pos]; linarith
      have hqX_lt : q * X < 1 := by
        have := mul_lt_mul_of_pos_left hX_lt hq_pos
        field_simp [ne_of_gt hq_pos] at this; linarith
      have h4γ : 8 ≤ 2 * q * γ * (1 - h / q) := by
        rw [h1hq]; field_simp [ne_of_gt hq_pos]; dsimp [k] at hk_ge; linarith
      by_cases hc_nn : 0 ≤ h * k ^ 2 - 4 / α + 2 * (h / q)
      · have hγ_pos : 0 < γ := by linarith
        have hpos1 : 0 < 2 * γ * (1 - h / q) := by rw [h1hq]; positivity
        have hpos2 : 0 ≤ X * (h * k ^ 2 - 4 / α + 2 * (h / q)) := mul_nonneg (le_of_lt hX_pos) hc_nn
        linarith
      · push Not at hc_nn
        have hqX_bd : (h * k ^ 2 - 4 / α + 2 * (h / q)) / q < X * (h * k ^ 2 - 4 / α + 2 * (h / q)) := by
          have : X < 1 / q := hX_lt
          have hmul := mul_lt_mul_of_neg_right this hc_nn
          rwa [one_div_mul_eq_div] at hmul
        have hlb : 0 < 4 * γ + (h * k ^ 2 - 4 / α + 2 * (h / q)) := by
          rw [h2hq]
          have h4q : 4 / q ≤ 4 / 3 := by
            rw [div_le_div_iff₀ hq_pos (by norm_num)]; linarith
          linarith
        have hsum_eq : 2 * γ * (1 - h / q) + (h * k ^ 2 - 4 / α + 2 * (h / q)) / q =
            (4 * γ + (h * k ^ 2 - 4 / α + 2 * (h / q))) / q := by
          rw [h1hq]; field_simp [ne_of_gt hq_pos]; ring
        have hpos_div : 0 < (4 * γ + (h * k ^ 2 - 4 / α + 2 * (h / q))) / q := div_pos hlb hq_pos
        linarith
    have hD_at_top : 0 < 2 * γ * X + h * k ^ 2 * X ^ 2 - 2 * X * (2 * X / α) +
        h * δ * (G0 ^ 2 - q * h * X ^ 2) - (h / q) * (α * (γ - X) * (2 * X / α)) := by
      rw [hstep2]
      have : X ^ 2 * (h * k ^ 2 - 4 / α + 2 * (h / q)) + 2 * γ * X * (1 - h / q) =
          X * (2 * γ * (1 - h / q) + X * (h * k ^ 2 - 4 / α + 2 * (h / q))) := by ring
      rw [this]
      have hterm1 : 0 < X * (2 * γ * (1 - h / q) + X * (h * k ^ 2 - 4 / α + 2 * (h / q))) :=
        mul_pos hX_pos hnum_pos
      have hterm2 : 0 ≤ h * δ * (G0 ^ 2 - q * h * X ^ 2) :=
        mul_nonneg (mul_nonneg (le_of_lt hh_pos) hδ_nn) (le_of_lt hG0_pos)
      linarith only [hterm1, hterm2]
    linarith
  have hlast_sharp : h * (1 + (γ - X - q * Y) / (q * Y)) * Qr ≤ (h / q) * (α * (γ - X) * Y) := by
    have hcoeff : 1 + (γ - X - q * Y) / (q * Y) = (γ - X) / (q * Y) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hY_pos]; ring
    rw [hcoeff]
    have hnn : 0 ≤ h * ((γ - X) / (q * Y)) :=
      mul_nonneg (le_of_lt hh_pos) (div_nonneg (by linarith only [hγ_gt_X]) (le_of_lt (mul_pos hq_pos hY_pos)))
    calc h * ((γ - X) / (q * Y)) * Qr
        ≤ h * ((γ - X) / (q * Y)) * (α * Y ^ 2) := mul_le_mul_of_nonneg_left hQr hnn
      _ = (h / q) * (α * (γ - X) * Y) := by field_simp [ne_of_gt hq_pos, ne_of_gt hY_pos]
  have hGr_lt : h * Gr ^ 2 < h * G0 ^ 2 := by
    have h49H' : 2 * γ * X + h * k ^ 2 * X ^ 2 - 2 * X * Y + h * δ * (G0 ^ 2 - q * h * X ^ 2) ≤
        h * (G0 ^ 2 - Gr ^ 2) + h * (1 + (γ - X - q * Y) / (q * Y)) * Qr := h49H
    linarith only [hD_sub, hlast_sharp, h49H']
  have hGr2_lt : Gr ^ 2 < G0 ^ 2 := lt_of_mul_lt_mul_left hGr_lt (le_of_lt hh_pos)
  nlinarith only [hGr2_lt, hG0_eq, hqX_lt, hγ_ge, hq]

/-- **Theorem (A49 §4.1 / A47 §4.1 — Sole predecessor exclusion).**
In a sole-predecessor configuration `I_i = {j}`, `(E1)` forces `J_* = O_j \ {i} ≠ ∅`,
and by saturation every `a ∈ J_*` gives `t = X + k z_a + q z(O_i \ (O_a ∪ {a})) > X`.
Hence `I_i = {j}, O_j = {i}` is impossible, and any sole predecessor requires `t > X`. -/
theorem sole_predecessor_requires_t_gt_X
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) {q : ℝ} (hq : 3 ≤ q)
    (z : V → ℝ) (hz : ∀ v, 0 < z v)
    (i j : V) (t : ℝ)
    (hJ_ne : ∃ a ∈ D.O j, a ≠ i)
    (htight : ∀ a ∈ D.O j, a ≠ i →
      t = z i + (q - 1) * z a + q * ∑ u ∈ D.O i \ (D.O a ∪ {a}), z u) :
    z i < t := by
  obtain ⟨a, haj, hai⟩ := hJ_ne
  rw [htight a haj hai]
  have h1 : 0 < (q - 1) * z a := mul_pos (by linarith) (hz a)
  have h2 : 0 ≤ q * ∑ u ∈ D.O i \ (D.O a ∪ {a}), z u :=
    mul_nonneg (by linarith) (Finset.sum_nonneg fun u _ => le_of_lt (hz u))
  linarith

/-! ## Section 7: Half-Contact Predecessor-Price Transfer `(49K)` & Pentagon Class (`A49 §4.4`) -/

/-- `(A1)` pair certificate on an oriented digraph `D` at `q = 3` with apex `i`,
cycle `C = O_i`, predecessors `I_* = I_i`, exterior `D_ext = F_i`. -/
def SatisfiesA1 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (Dext : Finset V) (x z : V → ℝ) : Prop :=
  let X := ∑ v, x v
  let Z := ∑ v, z v
  (0 < X + Z) ∧ (∀ v, 0 ≤ x v) ∧ (∀ v, 0 ≤ z v) ∧
  (∀ j, x j + ∑ v, D.A v j * x v + 2 * ∑ v, D.A j v * z v ≤ X) ∧
  (∀ j, z j + 2 * ∑ v, D.A v j * x v + ∑ v, D.A j v * z v ≤ Z) ∧
  (∀ f ∈ Dext, z f + 3 * ∑ g ∈ Dext, D.A f g * z g ≤ ∑ g ∈ Dext, z g)

/-- **Theorem (A49 §4.4 — Zero-packing pentagon class satisfies `(A1)` with `z(D) = 0`).**
If `C = O_i` is an induced directed 5-cycle (`n = 5`), every `f ∈ F_i` has at most 2
parents in `C`, and no two-parent vertex in `F_i` sends to `I_* = I_i`, then `(A1)` holds
with `z(F_i) = 0` (using zero packing law!). -/
theorem zero_packing_pentagon_A1 {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (i : V)
    (hcardC : (D.O i).card = 5)
    (hC_reg_in : ∀ j ∈ D.O i, ∑ v ∈ D.O i, D.A v j = 1)
    (hC_reg_out : ∀ j ∈ D.O i, ∑ v ∈ D.O i, D.A j v = 1)
    (hno_C_to_I : ∀ j ∈ D.O i, ∀ k ∈ D.I i, ¬ D.adj j k)
    (hno_C_to_F : ∀ j ∈ D.O i, ∀ f ∈ D.Fset i, ¬ D.adj j f)
    (hhalf : ∀ f ∈ D.Fset i, ((D.O i).filter fun j => D.adj j f).card ≤ 2)
    (hno_2_to_I : ∀ f ∈ D.Fset i, 2 ≤ ((D.O i).filter fun j => D.adj j f).card →
      ∀ k ∈ D.I i, ¬ D.adj f k) :
    ∃ x z : V → ℝ, SatisfiesA1 D (D.Fset i) x z ∧ (∑ f ∈ D.Fset i, z f = 0) := by
  have hpart : ∀ v : V, v = i ∨ v ∈ D.O i ∨ v ∈ D.I i ∨ v ∈ D.Fset i := by
    intro v
    by_cases hv : v = i; · exact Or.inl hv
    by_cases ho : D.adj i v; · exact Or.inr (Or.inl (by simp [OrientedDigraph.O, ho]))
    by_cases hi : D.adj v i; · exact Or.inr (Or.inr (Or.inl (by simp [OrientedDigraph.I, hi])))
    exact Or.inr (Or.inr (Or.inr (by simp [OrientedDigraph.Fset, hv, ho, hi])))
  have hdisj_iO : i ∉ D.O i := by simp [OrientedDigraph.O, D.loopless]
  have hdisj_iI : i ∉ D.I i := by simp [OrientedDigraph.I, D.loopless]
  have hdisj_iF : i ∉ D.Fset i := by simp [OrientedDigraph.Fset]
  have hdisj_OI : Disjoint (D.O i) (D.I i) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    simp only [OrientedDigraph.O, OrientedDigraph.I, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact D.oriented i v hv1 hv2
  have hdisj_OF : Disjoint (D.O i) (D.Fset i) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    simp only [OrientedDigraph.O, OrientedDigraph.Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hv2.2.1 hv1
  have hdisj_IF : Disjoint (D.I i) (D.Fset i) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    simp only [OrientedDigraph.I, OrientedDigraph.Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hv2.2.2 hv1
  -- Define `x`: 1 on `{i} ∪ C`, 0 elsewhere.
  let x : V → ℝ := fun v => if v = i ∨ v ∈ D.O i then 1 else 0
  have hx_nn : ∀ v, 0 ≤ x v := fun v => by dsimp [x]; split_ifs <;> norm_num
  have hX_eq : ∑ v, x v = 6 := by
    have hset : Finset.univ.filter (fun v => v = i ∨ v ∈ D.O i) = insert i (D.O i) := by
      ext v; simp
    calc ∑ v, x v = ((Finset.univ.filter fun v => v = i ∨ v ∈ D.O i).card : ℝ) := by
          simp [x]
      _ = ((insert i (D.O i)).card : ℝ) := by rw [hset]
      _ = (D.O i).card + 1 := by rw [Finset.card_insert_of_notMem hdisj_iO]; push_cast; ring
      _ = 6 := by rw [hcardC]; norm_num
  -- Define `z`: if `I_*` is empty, `4 e_i`; else `2 e_i + 2 α` for skew minimax `α` on `I_*`.
  by_cases hI_ne : (D.I i).Nonempty
  · let : Nonempty {v : V // v ∈ D.I i} := ⟨⟨hI_ne.choose, hI_ne.choose_spec⟩⟩
    let DI : OrientedDigraph {v : V // v ∈ D.I i} :=
      { adj := fun u v => D.adj u.val v.val
        loopless := fun u => D.loopless u.val
        oriented := fun u v => D.oriented u.val v.val }
    obtain ⟨α, hα_nn, hα_sum, hα_half⟩ := exists_oriented_half_prob DI
    let z : V → ℝ := fun v =>
      if v = i then 2 else if hv : v ∈ D.I i then 2 * α ⟨v, hv⟩ else 0
    have hz_nn : ∀ v, 0 ≤ z v := fun v => by
      dsimp [z]; split_ifs with h1 h2
      · norm_num
      · exact mul_nonneg (by norm_num) (hα_nn ⟨v, h2⟩)
      · norm_num
    have hne_of_I : ∀ {v}, v ∈ D.I i → v ≠ i := fun hv h => hdisj_iI (by rwa [h] at hv)
    have hne_of_O : ∀ {v}, v ∈ D.O i → v ≠ i := fun hv h => hdisj_iO (by rwa [h] at hv)
    have hne_of_F : ∀ {v}, v ∈ D.Fset i → v ≠ i := fun hv h => hdisj_iF (by rwa [h] at hv)
    have hD_sub_i : ∀ {v}, v ∈ D.Fset i → v ∉ D.I i := fun hv => Finset.disjoint_right.mp hdisj_IF hv
    have hZ_eq : ∑ v, z v = 4 := by
      have hsplit : ∑ v, z v = z i + ∑ v ∈ D.I i, z v := by
        rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]
        congr 1; symm
        refine Finset.sum_subset (fun v hv => Finset.mem_erase.mpr ⟨hne_of_I hv, Finset.mem_univ v⟩) ?_
        intro v hv hnot
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
        dsimp [z]; rw [ite_eq_right hv, dite_eq_right hnot]
      rw [hsplit]
      have hzi : z i = 2 := by dsimp [z]; simp
      have hzI : ∑ v ∈ D.I i, z v = 2 := by
        calc ∑ v ∈ D.I i, z v = ∑ u : {v : V // v ∈ D.I i}, 2 * α u := by
              refine Finset.sum_bij (fun v hv => ⟨v, hv⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro u _; exact ⟨u.val, u.property, rfl⟩
              · intro v hv; dsimp [z]; rw [ite_eq_right (hne_of_I hv), dite_eq_left hv]
          _ = 2 * ∑ u, α u := by rw [← Finset.mul_sum]
          _ = 2 := by rw [hα_sum]; norm_num
      linarith
    have hzF_zero : ∑ f ∈ D.Fset i, z f = 0 := Finset.sum_eq_zero fun f hf => by
      dsimp [z]; rw [ite_eq_right (hne_of_F hf), dite_eq_right (hD_sub_i hf)]
    refine ⟨x, z, ?_, hzF_zero⟩
    refine ⟨by linarith, hx_nn, hz_nn, ?_, ?_, ?_⟩
    · -- First load `x_j + x(I_j) + 2 z(O_j) ≤ 6`.
      intro j
      rw [hX_eq]
      rcases hpart j with hji | hjO | hjI | hjF
      · -- j = i
        subst j
        have h1 : x i = 1 := by dsimp [x]; simp
        have h2 : ∑ v, D.A v i * x v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hvi : D.adj v i
          · have hnotO : v ∉ D.O i := fun h => D.oriented i v (by simpa [OrientedDigraph.O] using h) hvi
            have hne : v ≠ i := fun (h : _ = i) => D.loopless i (by rwa [h] at hvi)
            simp [x, hne, hnotO]
          · simp [OrientedDigraph.A, hvi]
        have h3 : ∑ v, D.A i v * z v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hiv : D.adj i v
          · have hnotI : v ∉ D.I i := fun h => D.oriented i v hiv (by simpa [OrientedDigraph.I] using h)
            have hne : v ≠ i := fun (h : _ = i) => D.loopless i (by rwa [h] at hiv)
            simp [z, hne, hnotI]
          · simp [OrientedDigraph.A, hiv]
        linarith
      · -- j ∈ C = O_i
        have hj_adj : D.adj i j := by simpa [OrientedDigraph.O] using hjO
        have h1 : x j = 1 := by dsimp [x]; simp [hjO]
        have h2 : ∑ v, D.A v j * x v = 2 := by
          have hsub : ∀ v, D.A v j * x v = if v = i then 1 else if v ∈ D.O i then D.A v j else 0 := by
            intro v; dsimp [x]
            by_cases hvi : v = i
            · subst hvi; simp [OrientedDigraph.A, hj_adj]
            · by_cases hvO : v ∈ D.O i <;> simp [hvi, hvO]
          simp_rw [hsub]
          have : ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) =
              ∑ v ∈ D.O i, D.A v j := by
            rw [← Finset.sum_filter]
            congr 1; ext v; simp; exact fun hv => fun (heq : _ = i) => hdisj_iO (by rwa [heq] at hv)
          have hsplit : ∑ v, (if v = i then (1 : ℝ) else if v ∈ D.O i then D.A v j else 0) =
              1 + ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
          -- Direct sum:
          calc ∑ v, (if v = i then (1 : ℝ) else if v ∈ D.O i then D.A v j else 0)
              = 1 + ∑ v ∈ D.O i, D.A v j := by rw [hsplit, this]
            _ = 2 := by rw [hC_reg_in j hjO]; norm_num
        have h3 : ∑ v, D.A j v * z v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hjv : D.adj j v
          · have hne : v ≠ i := fun (h : _ = i) => D.oriented i j hj_adj (by rwa [h] at hjv)
            have hnotI : v ∉ D.I i := fun h => hno_C_to_I j hjO v h hjv
            simp [z, hne, hnotI]
          · simp [OrientedDigraph.A, hjv]
        linarith
      · -- j ∈ I_*
        have hj_adj : D.adj j i := by simpa [OrientedDigraph.I] using hjI
        have h1 : x j = 0 := by
          dsimp [x]; simp [show j ≠ i from fun (h : _ = i) => hdisj_iI (by rwa [h] at hjI), Finset.disjoint_right.mp hdisj_OI hjI]
        have h2 : ∑ v, D.A v j * x v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hvj : D.adj v j
          · have hne : v ≠ i := fun (h : _ = i) => D.oriented j i hj_adj (by rwa [h] at hvj)
            have hnotO : v ∉ D.O i := fun h => hno_C_to_I v h j hjI hvj
            simp [x, hne, hnotO]
          · simp [OrientedDigraph.A, hvj]
        have h3 : ∑ v, D.A j v * z v ≤ 3 := by
          have hsplit : ∑ v, D.A j v * z v = D.A j i * z i + ∑ v ∈ D.I i, D.A j v * z v := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            congr 1
            refine (Finset.sum_subset (fun v hv => by simp [Finset.mem_erase]; exact fun (heq : _ = i) => hdisj_iI (by rwa [heq] at hv)) ?_).symm
            intro v hv hnot
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
            simp [z, hv, hnot]
          rw [hsplit]
          have hzi : D.A j i * z i = 2 := by simp [OrientedDigraph.A, hj_adj, z]
          have hzI : ∑ v ∈ D.I i, D.A j v * z v ≤ 1 := by
            calc ∑ v ∈ D.I i, D.A j v * z v
                = 2 * ∑ u : {v : V // v ∈ D.I i}, DI.A ⟨j, hjI⟩ u * α u := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_bij (fun v hv => ⟨v, hv⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro _ _ _ _ h; exact congrArg Subtype.val h
                  · intro u _; exact ⟨u.val, u.property, rfl⟩
                  · intro v hv; dsimp [z, DI, OrientedDigraph.A]
                    rw [ite_eq_right (fun (heq : _ = i) => hdisj_iI (by rwa [heq] at hv)), dite_eq_left hv]; ring
              _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left (hα_half ⟨j, hjI⟩) (by norm_num)
              _ = 1 := by norm_num
          linarith
        linarith
      · -- j ∈ F_i
        have hne : j ≠ i := (by simpa [OrientedDigraph.Fset] using hjF : j ≠ i ∧ _ ∧ _).1
        have h1 : x j = 0 := by dsimp [x]; simp [hne, Finset.disjoint_right.mp hdisj_OF hjF]
        have h2 : ∑ v, D.A v j * x v ≤ 2 := by
          have hsub : ∀ v, D.A v j * x v = if v ∈ (D.O i).filter (fun u => D.adj u j) then 1 else 0 := by
            intro v
            by_cases hvi : v = i
            · rw [hvi]
              have hnot : ¬ D.adj i j := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ ¬ D.adj i j ∧ _).2.1
              simp [OrientedDigraph.A, hnot, hdisj_iO]
            · by_cases hvO : v ∈ D.O i
              · by_cases hvj : D.adj v j <;> simp [OrientedDigraph.A, x, hvi, hvO, hvj]
              · simp [x, hvi, hvO]
          simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (Finset.univ.filter fun v => v ∈ (D.O i).filter fun u => D.adj u j) =
              (D.O i).filter fun u => D.adj u j := by ext v; simp
          rw [this]; exact_mod_cast hhalf j hjF
        have hnoti : ¬ D.adj j i := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2
        by_cases h2p : 2 ≤ ((D.O i).filter fun u => D.adj u j).card
        · have h3 : ∑ v, D.A j v * z v = 0 := Finset.sum_eq_zero fun v _ => by
            by_cases hjv : D.adj j v
            · have hvne : v ≠ i := fun (h : _ = i) => hnoti (by rwa [h] at hjv)
              have hnotI : v ∉ D.I i := fun h => hno_2_to_I j hjF h2p v h hjv
              simp [z, hvne, hnotI]
            · simp [OrientedDigraph.A, hjv]
          linarith
        · have h2' : ∑ v, D.A v j * x v ≤ 1 := by
            have hsub : ∀ v, D.A v j * x v = if v ∈ (D.O i).filter (fun u => D.adj u j) then 1 else 0 := by
              intro v
              by_cases hvi : v = i
              · rw [hvi]
                have hnot : ¬ D.adj i j := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ ¬ D.adj i j ∧ _).2.1
                simp [OrientedDigraph.A, hnot, hdisj_iO]
              · by_cases hvO : v ∈ D.O i
                · by_cases hvj : D.adj v j <;> simp [OrientedDigraph.A, x, hvi, hvO, hvj]
                · simp [x, hvi, hvO]
            simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have : (Finset.univ.filter fun v => v ∈ (D.O i).filter fun u => D.adj u j) =
                (D.O i).filter fun u => D.adj u j := by ext v; simp
            rw [this]; exact_mod_cast (by omega : ((D.O i).filter fun u => D.adj u j).card ≤ 1)
          have h3 : ∑ v, D.A j v * z v ≤ 2 := by
            calc ∑ v, D.A j v * z v
                = ∑ v ∈ D.I i, D.A j v * z v := by
                    symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => ?_
                    by_cases hvi : v = i
                    · rw [hvi]; simp [OrientedDigraph.A, hnoti]
                    · simp [z, hvi, hnot]
              _ ≤ ∑ v ∈ D.I i, z v := Finset.sum_le_sum fun v _ => by
                    have hA1 : D.A j v ≤ 1 := by unfold OrientedDigraph.A; split_ifs <;> norm_num
                    exact mul_le_of_le_one_left (hz_nn v) hA1
              _ = 2 := by
                    calc ∑ v ∈ D.I i, z v = ∑ u : {v : V // v ∈ D.I i}, 2 * α u := by
                          refine Finset.sum_bij (fun v hv => ⟨v, hv⟩) ?_ ?_ ?_ ?_
                          · intro _ _; exact Finset.mem_univ _
                          · intro _ _ _ _ h; exact congrArg Subtype.val h
                          · intro u _; exact ⟨u.val, u.property, rfl⟩
                          · intro v hv; dsimp [z]; rw [ite_eq_right (hne_of_I hv), dite_eq_left hv]
                      _ = 2 * ∑ u, α u := by rw [← Finset.mul_sum]
                      _ = 2 := by rw [hα_sum]; norm_num
          linarith
    · -- Second load `z_j + 2 x(I_j) + z(O_j) ≤ 4`.
      intro j
      rw [hZ_eq]
      rcases hpart j with hji | hjO | hjI | hjF
      · -- j = i
        subst j
        have h1 : z i = 2 := by dsimp [z]; simp
        have h2 : ∑ v, D.A v i * x v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hvi : D.adj v i
          · have hnotO : v ∉ D.O i := fun h => D.oriented i v (by simpa [OrientedDigraph.O] using h) hvi
            have hne : v ≠ i := fun (h : _ = i) => D.loopless i (by rwa [h] at hvi)
            simp [x, hne, hnotO]
          · simp [OrientedDigraph.A, hvi]
        have h3 : ∑ v, D.A i v * z v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hiv : D.adj i v
          · have hnotI : v ∉ D.I i := fun h => D.oriented i v hiv (by simpa [OrientedDigraph.I] using h)
            have hne : v ≠ i := fun (h : _ = i) => D.loopless i (by rwa [h] at hiv)
            simp [z, hne, hnotI]
          · simp [OrientedDigraph.A, hiv]
        linarith
      · -- j ∈ C
        have hj_adj : D.adj i j := by simpa [OrientedDigraph.O] using hjO
        have h1 : z j = 0 := by
          dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iO (by rwa [h] at hjO)), dite_eq_right (Finset.disjoint_left.mp hdisj_OI hjO)]
        have h2 : ∑ v, D.A v j * x v = 2 := by
          have hsub : ∀ v, D.A v j * x v = if v = i then 1 else if v ∈ D.O i then D.A v j else 0 := by
            intro v; dsimp [x]
            by_cases hvi : v = i
            · subst hvi; simp [OrientedDigraph.A, hj_adj]
            · by_cases hvO : v ∈ D.O i <;> simp [hvi, hvO]
          simp_rw [hsub]
          have hsplit : ∑ v, (if v = i then (1 : ℝ) else if v ∈ D.O i then D.A v j else 0) =
              1 + ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
          rw [hsplit]
          have : ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) =
              ∑ v ∈ D.O i, D.A v j := by
            rw [← Finset.sum_filter]; congr 1; ext v; simp; exact fun hv heq => hdisj_iO (heq ▸ hv)
          rw [this, hC_reg_in j hjO]; norm_num
        have h3 : ∑ v, D.A j v * z v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hjv : D.adj j v
          · have hne : v ≠ i := fun (h : _ = i) => D.oriented i j hj_adj (by rwa [h] at hjv)
            have hnotI : v ∉ D.I i := fun h => hno_C_to_I j hjO v h hjv
            simp [z, hne, hnotI]
          · simp [OrientedDigraph.A, hjv]
        linarith
      · -- j ∈ I_*
        have h2 : ∑ v, D.A v j * x v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hvj : D.adj v j
          · have hne : v ≠ i := fun h => D.oriented j i (by simpa [OrientedDigraph.I] using hjI) (h ▸ hvj)
            have hnotO : v ∉ D.O i := fun h => hno_C_to_I v h j hjI hvj
            simp [x, hne, hnotO]
          · simp [OrientedDigraph.A, hvj]
        have h3 : z j + ∑ v, D.A j v * z v ≤ ∑ v, z v := by
          calc z j + ∑ v, D.A j v * z v
              ≤ z j + ∑ v ∈ Finset.univ.erase j, z v := by
                refine add_le_add_right ?_ _
                rw [← Finset.add_sum_erase Finset.univ (fun v => D.A j v * z v) (Finset.mem_univ j)]
                simp only [OrientedDigraph.A, D.loopless j, ↓reduceIte, zero_mul, zero_add]
                refine Finset.sum_le_sum fun v _ => by
                  have hA1 : D.A j v ≤ 1 := by unfold OrientedDigraph.A; split_ifs <;> norm_num
                  exact mul_le_of_le_one_left (hz_nn v) hA1
            _ = ∑ v, z v := Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)
        linarith
      · -- j ∈ F_i
        have h1 : z j = 0 := by
          dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iF (by rwa [h] at hjF)), dite_eq_right (Finset.disjoint_right.mp hdisj_IF hjF)]
        by_cases h2p : 2 ≤ ((D.O i).filter fun u => D.adj u j).card
        · have h2 : ∑ v, D.A v j * x v ≤ 2 := by
            have hsub : ∀ v, D.A v j * x v = if v ∈ (D.O i).filter (fun u => D.adj u j) then 1 else 0 := by
              intro v
              by_cases hvi : v = i
              · rw [hvi]
                have hnot : ¬ D.adj i j := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ ¬ D.adj i j ∧ _).2.1
                simp [OrientedDigraph.A, hnot, hdisj_iO]
              · by_cases hvO : v ∈ D.O i
                · by_cases hvj : D.adj v j <;> simp [OrientedDigraph.A, x, hvi, hvO, hvj]
                · simp [x, hvi, hvO]
            simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have : (Finset.univ.filter fun v => v ∈ (D.O i).filter fun u => D.adj u j) =
                (D.O i).filter fun u => D.adj u j := by ext v; simp
            rw [this]; exact_mod_cast hhalf j hjF
          have h3 : ∑ v, D.A j v * z v = 0 := Finset.sum_eq_zero fun v _ => by
            by_cases hjv : D.adj j v
            · have hne : v ≠ i := fun h =>
                (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2 (h ▸ hjv)
              have hnotI : v ∉ D.I i := fun h => hno_2_to_I j hjF h2p v h hjv
              simp [z, hne, hnotI]
            · simp [OrientedDigraph.A, hjv]
          linarith
        · have h2 : ∑ v, D.A v j * x v ≤ 1 := by
            have hsub : ∀ v, D.A v j * x v = if v ∈ (D.O i).filter (fun u => D.adj u j) then 1 else 0 := by
              intro v
              by_cases hvi : v = i
              · rw [hvi]
                have hnot : ¬ D.adj i j := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ ¬ D.adj i j ∧ _).2.1
                simp [OrientedDigraph.A, hnot, hdisj_iO]
              · by_cases hvO : v ∈ D.O i
                · by_cases hvj : D.adj v j <;> simp [OrientedDigraph.A, x, hvi, hvO, hvj]
                · simp [x, hvi, hvO]
            simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
            have : (Finset.univ.filter fun v => v ∈ (D.O i).filter fun u => D.adj u j) =
                (D.O i).filter fun u => D.adj u j := by ext v; simp
            rw [this]; exact_mod_cast (by omega : ((D.O i).filter fun u => D.adj u j).card ≤ 1)
          have h3 : ∑ v, D.A j v * z v ≤ 2 := by
            have hnoti : ¬ D.adj j i := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2
            calc ∑ v, D.A j v * z v
                ≤ ∑ v ∈ D.I i, z v := by
                  calc ∑ v, D.A j v * z v
                      = ∑ v ∈ D.I i, D.A j v * z v := by
                        symm; refine Finset.sum_subset (Finset.subset_univ _) fun v _ hnot => ?_
                        by_cases hvi : v = i
                        · subst hvi; simp [OrientedDigraph.A, hnoti]
                        · simp [z, hvi, hnot]
                    _ ≤ ∑ v ∈ D.I i, z v := Finset.sum_le_sum fun v _ => by
                        have hA1 : D.A j v ≤ 1 := by unfold OrientedDigraph.A; split_ifs <;> norm_num
                        nlinarith [hz_nn v]
              _ = 2 := by
                  calc ∑ v ∈ D.I i, z v = ∑ u : {v : V // v ∈ D.I i}, 2 * α u := by
                        refine Finset.sum_bij (fun v hv => ⟨v, hv⟩) ?_ ?_ ?_ ?_
                        · intro _ _; exact Finset.mem_univ _
                        · intro _ _ _ _ h; exact congrArg Subtype.val h
                        · intro u _; exact ⟨u.val, u.property, rfl⟩
                        · intro v hv; dsimp [z]; rw [ite_eq_right (fun (heq : _ = i) => hdisj_iI (by rwa [heq] at hv)), dite_eq_left hv]
                    _ = 2 * ∑ u, α u := by rw [← Finset.mul_sum]
                    _ = 2 := by rw [hα_sum]; norm_num
          linarith
    · -- Exterior packing `z = 0` on `F_i`.
      intro f hf
      rw [hzF_zero]
      have h0 : z f = 0 := by
        dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iF (by rwa [h] at hf)), dite_eq_right (Finset.disjoint_right.mp hdisj_IF hf)]
      have hs0 : ∑ g ∈ D.Fset i, D.A f g * z g = 0 := Finset.sum_eq_zero fun g hg => by
        dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iF (by rwa [h] at hg)), dite_eq_right (Finset.disjoint_right.mp hdisj_IF hg), mul_zero]
      linarith
  · -- Empty `I_*`: put all 4 units of `z` at `i`.
    have hI_empty : D.I i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI_ne
    let z : V → ℝ := fun v => if v = i then 4 else 0
    have hz_nn : ∀ v, 0 ≤ z v := fun v => by dsimp [z]; split_ifs <;> norm_num
    have hZ_eq : ∑ v, z v = 4 := by simp [z, Finset.sum_ite_eq']
    have hzF_zero : ∑ f ∈ D.Fset i, z f = 0 := Finset.sum_eq_zero fun f hf => by
      dsimp [z]; rw [ite_eq_right (fun (heq : _ = i) => hdisj_iF (by rwa [heq] at hf))]
    refine ⟨x, z, ?_, hzF_zero⟩
    refine ⟨by linarith, hx_nn, hz_nn, ?_, ?_, ?_⟩
    · intro j; rw [hX_eq]
      rcases hpart j with hji | hjO | hjI | hjF
      · subst j
        have h1 : x i = 1 := by dsimp [x]; simp
        have h2 : ∑ v, D.A v i * x v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hvi : D.adj v i
          · exact absurd (by simpa [OrientedDigraph.I] using hvi : v ∈ D.I i) (by simp [hI_empty])
          · simp [OrientedDigraph.A, hvi]
        have h3 : ∑ v, D.A i v * z v = 0 := by simp [z, OrientedDigraph.A, D.loopless]
        linarith
      · have hj_adj : D.adj i j := by simpa [OrientedDigraph.O] using hjO
        have h1 : x j = 1 := by dsimp [x]; simp [hjO]
        have h2 : ∑ v, D.A v j * x v = 2 := by
          have hsub : ∀ v, D.A v j * x v = if v = i then 1 else if v ∈ D.O i then D.A v j else 0 := by
            intro v; dsimp [x]
            by_cases hvi : v = i
            · subst hvi; simp [OrientedDigraph.A, hj_adj]
            · by_cases hvO : v ∈ D.O i <;> simp [hvi, hvO]
          simp_rw [hsub]
          have hsplit : ∑ v, (if v = i then (1 : ℝ) else if v ∈ D.O i then D.A v j else 0) =
              1 + ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
          rw [hsplit]
          have : ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) =
              ∑ v ∈ D.O i, D.A v j := by
            rw [← Finset.sum_filter]; congr 1; ext v; simp; exact fun hv heq => hdisj_iO (heq ▸ hv)
          rw [this, hC_reg_in j hjO]; norm_num
        have h3 : ∑ v, D.A j v * z v = 0 := by
          simp [z, OrientedDigraph.A, D.oriented i j hj_adj]
        linarith
      · exact absurd hjI (by simp [hI_empty])
      · have hnoti : ¬ D.adj j i := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2
        have hne : j ≠ i := (by simpa [OrientedDigraph.Fset] using hjF : j ≠ i ∧ _ ∧ _).1
        have h1 : x j = 0 := by dsimp [x]; simp [hne, Finset.disjoint_right.mp hdisj_OF hjF]
        have h2 : ∑ v, D.A v j * x v ≤ 2 := by
          have hsub : ∀ v, D.A v j * x v = if v ∈ (D.O i).filter (fun u => D.adj u j) then 1 else 0 := by
            intro v
            by_cases hvi : v = i
            · rw [hvi]
              have hnot : ¬ D.adj i j := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ ¬ D.adj i j ∧ _).2.1
              simp [OrientedDigraph.A, hnot, hdisj_iO]
            · by_cases hvO : v ∈ D.O i
              · by_cases hvj : D.adj v j <;> simp [OrientedDigraph.A, x, hvi, hvO, hvj]
              · simp [x, hvi, hvO]
          simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (Finset.univ.filter fun v => v ∈ (D.O i).filter fun u => D.adj u j) =
              (D.O i).filter fun u => D.adj u j := by ext v; simp
          rw [this]; exact_mod_cast hhalf j hjF
        have h3 : ∑ v, D.A j v * z v = 0 := by simp [z, OrientedDigraph.A, hnoti]
        linarith
    · intro j; rw [hZ_eq]
      rcases hpart j with hji | hjO | hjI | hjF
      · subst j
        have h1 : z i = 4 := by dsimp [z]; simp
        have h2 : ∑ v, D.A v i * x v = 0 := Finset.sum_eq_zero fun v _ => by
          by_cases hvi : D.adj v i
          · exact absurd (by simpa [OrientedDigraph.I] using hvi : v ∈ D.I i) (by simp [hI_empty])
          · simp [OrientedDigraph.A, hvi]
        have h3 : ∑ v, D.A i v * z v = 0 := by simp [z, OrientedDigraph.A, D.loopless]
        linarith
      · have hj_adj : D.adj i j := by simpa [OrientedDigraph.O] using hjO
        have h1 : z j = 0 := by dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iO (by rwa [h] at hjO))]
        have h2 : ∑ v, D.A v j * x v = 2 := by
          have hsub : ∀ v, D.A v j * x v = if v = i then 1 else if v ∈ D.O i then D.A v j else 0 := by
            intro v; dsimp [x]
            by_cases hvi : v = i
            · subst hvi; simp [OrientedDigraph.A, hj_adj]
            · by_cases hvO : v ∈ D.O i <;> simp [hvi, hvO]
          simp_rw [hsub]
          have hsplit : ∑ v, (if v = i then (1 : ℝ) else if v ∈ D.O i then D.A v j else 0) =
              1 + ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [↓reduceIte]; congr 1
            exact Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.ne_of_mem_erase hv)
          rw [hsplit]
          have : ∑ v ∈ Finset.univ.erase i, (if v ∈ D.O i then D.A v j else 0) =
              ∑ v ∈ D.O i, D.A v j := by
            rw [← Finset.sum_filter]; congr 1; ext v; simp; exact fun hv heq => hdisj_iO (heq ▸ hv)
          rw [this, hC_reg_in j hjO]; norm_num
        have h3 : ∑ v, D.A j v * z v = 0 := by simp [z, OrientedDigraph.A, D.oriented i j hj_adj]
        linarith
      · exact absurd hjI (by simp [hI_empty])
      · have hnoti : ¬ D.adj j i := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2
        have h1 : z j = 0 := by dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iF (by rwa [h] at hjF))]
        have h2 : ∑ v, D.A v j * x v ≤ 2 := by
          have hsub : ∀ v, D.A v j * x v = if v ∈ (D.O i).filter (fun u => D.adj u j) then 1 else 0 := by
            intro v
            by_cases hvi : v = i
            · rw [hvi]
              have hnot : ¬ D.adj i j := (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ ¬ D.adj i j ∧ _).2.1
              simp [OrientedDigraph.A, hnot, hdisj_iO]
            · by_cases hvO : v ∈ D.O i
              · by_cases hvj : D.adj v j <;> simp [OrientedDigraph.A, x, hvi, hvO, hvj]
              · simp [x, hvi, hvO]
          simp_rw [hsub, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          have : (Finset.univ.filter fun v => v ∈ (D.O i).filter fun u => D.adj u j) =
              (D.O i).filter fun u => D.adj u j := by ext v; simp
          rw [this]; exact_mod_cast hhalf j hjF
        have h3 : ∑ v, D.A j v * z v = 0 := by simp [z, OrientedDigraph.A, hnoti]
        linarith
    · intro f hf
      rw [hzF_zero]
      have h0 : z f = 0 := by dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iF (by rwa [h] at hf))]
      have hs0 : ∑ g ∈ D.Fset i, D.A f g * z g = 0 := Finset.sum_eq_zero fun g hg => by
        dsimp [z]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iF (by rwa [h] at hg)), mul_zero]
      linarith

/-- **Theorem (A49 §4.4 `(49K)` — Predecessor-price transfer certificate for half-contact apexes).**
For `n = 4` or `n = 5`, given any packing probability `β` on `D = F_i` with `β(O_j) ≤ 2/n`
on `C = O_i` and `B[D] β ≤ 1`, and any predecessor price vector `w ≥ 0` on `I_*` of total
`p ∈ [0, e]` satisfying the three linear inequalities `(49K)`, the explicit pair
`x_C = 1, x_i = d, z_i = e - p, z_D = b β, z_{I_*} = w` satisfies `(A1)`. -/
theorem half_contact_transfer_49K {V : Type*} [Fintype V] [DecidableEq V]
    (D : OrientedDigraph V) (i : V) (n : ℕ) (hn : n = 4 ∨ n = 5)
    (hcardC : (D.O i).card = n)
    (hC_reg_in : ∀ j ∈ D.O i, ∑ v ∈ D.O i, D.A v j = 1)
    (_hC_reg_out : ∀ j ∈ D.O i, ∑ v ∈ D.O i, D.A j v = 1)
    (hno_C_to_I : ∀ j ∈ D.O i, ∀ k ∈ D.I i, ¬ D.adj j k)
    (_hno_C_to_F : ∀ j ∈ D.O i, ∀ f ∈ D.Fset i, ¬ D.adj j f)
    (β w : V → ℝ) (u p : ℝ)
    (hβ_nn : ∀ v, 0 ≤ β v) (hβ_supp : ∀ v, v ∉ D.Fset i → β v = 0)
    (hβ_sum : ∑ f ∈ D.Fset i, β f = 1)
    (hβ_pack : ∀ f ∈ D.Fset i, β f + 3 * ∑ g ∈ D.Fset i, D.A f g * β g ≤ 1)
    (_hβ_u : ∀ f ∈ D.Fset i, β f + ∑ g ∈ D.Fset i, D.A f g * β g ≤ u)
    (hβ_C : ∀ j ∈ D.O i, ∑ f ∈ D.Fset i, D.A j f * β f ≤ 2 / (n : ℝ))
    (hw_nn : ∀ v, 0 ≤ w v) (hw_supp : ∀ v, v ∉ D.I i → w v = 0)
    (hw_sum : ∑ k ∈ D.I i, w k = p)
    (hp_nn : 0 ≤ p)
    (b_f : V → ℝ) (hbf : ∀ f ∈ D.Fset i, ((D.O i).filter fun j => D.adj j f).card = b_f f)
    (h49K_I : ∀ j ∈ D.I i,
      let b := (n : ℝ) * ((n : ℝ) - 2) / 4
      let d := (6 - (n : ℝ)) / 4 + b * u / 2
      let X := (n : ℝ) + d
      let e := 4 + b * u - b
      let c := (X / 2 - e) / b
      b * (∑ f ∈ D.Fset i, D.A j f * β f - c) ≤ p - ∑ k ∈ D.I i, D.A j k * w k)
    (h49K_F1 : ∀ f ∈ D.Fset i,
      let b := (n : ℝ) * ((n : ℝ) - 2) / 4
      let d := (6 - (n : ℝ)) / 4 + b * u / 2
      let X := (n : ℝ) + d
      ∑ k ∈ D.I i, D.A f k * w k ≤ (X - b_f f) / 2 - b * ∑ g ∈ D.Fset i, D.A f g * β g)
    (h49K_F2 : ∀ f ∈ D.Fset i,
      let b := (n : ℝ) * ((n : ℝ) - 2) / 4
      ∑ k ∈ D.I i, D.A f k * w k ≤ 4 - 2 * b_f f + b * (u - β f - ∑ g ∈ D.Fset i, D.A f g * β g))
    (hp_le_e : p ≤ 4 + ((n : ℝ) * ((n : ℝ) - 2) / 4) * u - (n : ℝ) * ((n : ℝ) - 2) / 4)
    (hu_nn : 0 ≤ u) :
    ∃ x z : V → ℝ, SatisfiesA1 D (D.Fset i) x z := by
  have hpart : ∀ v : V, v = i ∨ v ∈ D.O i ∨ v ∈ D.I i ∨ v ∈ D.Fset i := by
    intro v
    by_cases hv : v = i; · exact Or.inl hv
    by_cases ho : D.adj i v; · exact Or.inr (Or.inl (by simp [OrientedDigraph.O, ho]))
    by_cases hi : D.adj v i; · exact Or.inr (Or.inr (Or.inl (by simp [OrientedDigraph.I, hi])))
    exact Or.inr (Or.inr (Or.inr (by simp [OrientedDigraph.Fset, hv, ho, hi])))
  have hdisj_iO : i ∉ D.O i := by simp [OrientedDigraph.O, D.loopless]
  have hdisj_iI : i ∉ D.I i := by simp [OrientedDigraph.I, D.loopless]
  have hdisj_iF : i ∉ D.Fset i := by simp [OrientedDigraph.Fset]
  have hdisj_OI : Disjoint (D.O i) (D.I i) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    simp only [OrientedDigraph.O, OrientedDigraph.I, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact D.oriented i v hv1 hv2
  have hdisj_OF : Disjoint (D.O i) (D.Fset i) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    simp only [OrientedDigraph.O, OrientedDigraph.Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hv2.2.1 hv1
  have hdisj_IF : Disjoint (D.I i) (D.Fset i) := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    simp only [OrientedDigraph.I, OrientedDigraph.Fset, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact hv2.2.2 hv1
  let b : ℝ := (n : ℝ) * ((n : ℝ) - 2) / 4
  let d : ℝ := (6 - (n : ℝ)) / 4 + b * u / 2
  let X : ℝ := (n : ℝ) + d
  let e : ℝ := 4 + b * u - b
  let c : ℝ := (X / 2 - e) / b
  have hb_pos : 0 < b := by rcases hn with rfl | rfl <;> norm_num [b]
  have hd_pos : 0 < d := by rcases hn with rfl | rfl <;> dsimp [d] <;> nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rcases hn with rfl | rfl <;> norm_num
  have he_sub_p : 0 ≤ e - p := by dsimp [e, b]; linarith
  have hZ_val : e - p + b + p = 4 + b * u := by dsimp [e]; ring
  let x : V → ℝ := fun v => if v = i then d else if v ∈ D.O i then 1 else 0
  let z : V → ℝ := fun v => if v = i then e - p else b * β v + w v
  have hx_nn : ∀ v, 0 ≤ x v := fun v => by dsimp [x]; split_ifs <;> linarith
  have hz_nn : ∀ v, 0 ≤ z v := fun v => by
    dsimp [z]; split_ifs
    · exact he_sub_p
    · exact add_nonneg (mul_nonneg (le_of_lt hb_pos) (hβ_nn v)) (hw_nn v)
  have hX_eq : ∑ v, x v = X := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)]
    have hxi : x i = d := by dsimp [x]; simp
    have hxrest : ∑ v ∈ Finset.univ.erase i, x v = (n : ℝ) := by
      have : ∑ v ∈ Finset.univ.erase i, x v = ∑ v ∈ D.O i, (1 : ℝ) := by
        symm
        calc ∑ v ∈ D.O i, (1 : ℝ) = ∑ v ∈ D.O i, x v := Finset.sum_congr rfl fun v hv => by
                dsimp [x]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iO (by rwa [h] at hv)), ite_eq_left hv]
          _ = ∑ v ∈ Finset.univ.erase i, x v := Finset.sum_subset
                (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iO (by rwa [h] at hv))
                (fun v hv hnot => by
                  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
                  dsimp [x]; rw [ite_eq_right hv, ite_eq_right hnot])
      rw [this, Finset.sum_const, nsmul_eq_mul, mul_one, hcardC]
    rw [hxi, hxrest]; dsimp [X]; ring
  have hZ_eq : ∑ v, z v = 4 + b * u := by
    rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i)]
    have hzi : z i = e - p := by dsimp [z]; simp
    have hzrest : ∑ v ∈ Finset.univ.erase i, z v = b + p := by
      have hrew : ∑ v ∈ Finset.univ.erase i, z v =
          b * ∑ v ∈ Finset.univ.erase i, β v + ∑ v ∈ Finset.univ.erase i, w v := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
          dsimp [z]; rw [ite_eq_right hv]
      have hβr : ∑ v ∈ Finset.univ.erase i, β v = 1 := by
        rw [← hβ_sum]; symm
        refine Finset.sum_subset (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iF (by rwa [h] at hv))
          (fun v _ hnot => hβ_supp v hnot)
      have hwr : ∑ v ∈ Finset.univ.erase i, w v = p := by
        rw [← hw_sum]; symm
        refine Finset.sum_subset (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iI (by rwa [h] at hv))
          (fun v _ hnot => hw_supp v hnot)
      rw [hrew, hβr, hwr]; ring
    rw [hzi, hzrest]; linarith only [hZ_val]
  have hne_of_I : ∀ {v}, v ∈ D.I i → v ≠ i := fun hv h => hdisj_iI (by rwa [h] at hv)
  have hne_of_O : ∀ {v}, v ∈ D.O i → v ≠ i := fun hv h => hdisj_iO (by rwa [h] at hv)
  have hne_of_F : ∀ {v}, v ∈ D.Fset i → v ≠ i := fun hv h => hdisj_iF (by rwa [h] at hv)
  have hbc_eq : b * c = X / 2 - e := by dsimp [c]; field_simp [ne_of_gt hb_pos]
  have hIn_x_C : ∀ j ∈ D.O i, ∑ v, D.A v j * x v = d + 1 := by
    intro j hjO
    have hj_adj : D.adj i j := by simpa [OrientedDigraph.O] using hjO
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : D.A i j * x i = d := by simp [OrientedDigraph.A, hj_adj, x]
    have h2 : ∑ v ∈ Finset.univ.erase i, D.A v j * x v = 1 := by
      rw [← hC_reg_in j hjO]; symm
      calc ∑ v ∈ D.O i, D.A v j = ∑ v ∈ D.O i, D.A v j * x v := Finset.sum_congr rfl fun v hv => by
              dsimp [x]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iO (by rwa [h] at hv)), ite_eq_left hv, mul_one]
        _ = ∑ v ∈ Finset.univ.erase i, D.A v j * x v := Finset.sum_subset
              (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iO (by rwa [h] at hv))
              (fun v hv hnot => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
                dsimp [x]; rw [ite_eq_right hv, ite_eq_right hnot, mul_zero])
    linarith
  have hIn_x_F : ∀ f ∈ D.Fset i, ∑ v, D.A v f * x v = b_f f := by
    intro f hfF
    have hnoti : ¬ D.adj i f := (by simpa [OrientedDigraph.Fset] using hfF : _ ∧ ¬ D.adj i f ∧ _).2.1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : D.A i f * x i = 0 := by simp [OrientedDigraph.A, hnoti]
    rw [h1, zero_add]
    calc ∑ v ∈ Finset.univ.erase i, D.A v f * x v
        = ∑ v ∈ D.O i, D.A v f := by
          symm
          calc ∑ v ∈ D.O i, D.A v f = ∑ v ∈ D.O i, D.A v f * x v := Finset.sum_congr rfl fun v hv => by
                  dsimp [x]; rw [ite_eq_right (fun (h : _ = i) => hdisj_iO (by rwa [h] at hv)), ite_eq_left hv, mul_one]
            _ = ∑ v ∈ Finset.univ.erase i, D.A v f * x v := Finset.sum_subset
                  (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iO (by rwa [h] at hv))
                  (fun v hv hnot => by
                    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
                    dsimp [x]; rw [ite_eq_right hv, ite_eq_right hnot, mul_zero])
      _ = ((D.O i).filter fun v => D.adj v f).card := by
          unfold OrientedDigraph.A; simp
      _ = b_f f := hbf f hfF
  have hOut_z_split : ∀ j, j ≠ i →
      ∑ v, D.A j v * z v = D.A j i * (e - p) + b * ∑ f ∈ D.Fset i, D.A j f * β f +
        ∑ k ∈ D.I i, D.A j k * w k := by
    intro j _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hzi : D.A j i * z i = D.A j i * (e - p) := by dsimp [z]; simp
    have hrest : ∑ v ∈ Finset.univ.erase i, D.A j v * z v =
        b * ∑ v ∈ Finset.univ.erase i, D.A j v * β v +
        ∑ v ∈ Finset.univ.erase i, D.A j v * w v := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hv
        dsimp [z]; rw [ite_eq_right hv]; ring
    have hβr : ∑ v ∈ Finset.univ.erase i, D.A j v * β v = ∑ f ∈ D.Fset i, D.A j f * β f := by
      symm; refine Finset.sum_subset (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iF (by rwa [h] at hv))
        (fun v _ hnot => by simp [hβ_supp v hnot])
    have hwr : ∑ v ∈ Finset.univ.erase i, D.A j v * w v = ∑ k ∈ D.I i, D.A j k * w k := by
      symm; refine Finset.sum_subset (fun v hv => by simp [Finset.mem_erase]; exact fun (h : _ = i) => hdisj_iI (by rwa [h] at hv))
        (fun v _ hnot => by simp [hw_supp v hnot])
    rw [hzi, hrest, hβr, hwr]; ring
  refine ⟨x, z, ?_, hx_nn, hz_nn, ?_, ?_, ?_⟩
  · linarith [hX_eq, hZ_eq, hb_pos, hd_pos, hn_pos]
  · -- First load `x_j + x(I_j) + 2 z(O_j) ≤ X`.
    intro j; rw [hX_eq]
    rcases hpart j with hji | hjO | hjI | hjF
    · subst j
      have h1 : x i = d := by dsimp [x]; simp
      have h2 : ∑ v, D.A v i * x v = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hvi : D.adj v i
        · simp [x, show v ≠ i from fun (h : _ = i) => D.loopless i (by rwa [h] at hvi),
                show v ∉ D.O i from fun h => D.oriented i v (by simpa [OrientedDigraph.O] using h) hvi]
        · simp [OrientedDigraph.A, hvi]
      have h3 : ∑ v, D.A i v * z v = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hiv : D.adj i v
        · have hvO : v ∈ D.O i := by simp [OrientedDigraph.O, hiv]
          simp [z, show v ≠ i from fun (h : _ = i) => D.loopless i (by rwa [h] at hiv),
                hβ_supp v (Finset.disjoint_left.mp hdisj_OF hvO),
                hw_supp v (Finset.disjoint_left.mp hdisj_OI hvO)]
        · simp [OrientedDigraph.A, hiv]
      dsimp [X]; linarith
    · have hjne : j ≠ i := fun (h : _ = i) => hdisj_iO (by rwa [h] at hjO)
      have h1 : x j = 1 := by dsimp [x]; simp [hjne, hjO]
      have h2 := hIn_x_C j hjO
      have h3 := hOut_z_split j hjne
      have hji : D.A j i = 0 := by
        simp [OrientedDigraph.A, D.oriented i j (by simpa [OrientedDigraph.O] using hjO)]
      have hw0 : ∑ k ∈ D.I i, D.A j k * w k = 0 := Finset.sum_eq_zero fun k hk => by
        simp [OrientedDigraph.A, hno_C_to_I j hjO k hk]
      have hβle : ∑ f ∈ D.Fset i, D.A j f * β f ≤ 2 / (n : ℝ) := hβ_C j hjO
      have hbn : 2 * (b * (2 / (n : ℝ))) = (n : ℝ) - 2 := by
        dsimp [b]; field_simp [ne_of_gt hn_pos]; ring
      rw [hji, hw0] at h3
      dsimp [X] at *; nlinarith [mul_le_mul_of_nonneg_left hβle (le_of_lt hb_pos)]
    · have hjne : j ≠ i := fun (h : _ = i) => hdisj_iI (by rwa [h] at hjI)
      have hji : D.A j i = 1 := by simp [OrientedDigraph.A, show D.adj j i by simpa [OrientedDigraph.I] using hjI]
      have h1 : x j = 0 := by dsimp [x]; simp [hjne, Finset.disjoint_right.mp hdisj_OI hjI]
      have h2 : ∑ v, D.A v j * x v = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hvj : D.adj v j
        · have hvne : v ≠ i := fun h => D.oriented j i (by simpa [OrientedDigraph.I] using hjI) (h ▸ hvj)
          have hnotO : v ∉ D.O i := fun h => hno_C_to_I v h j hjI hvj
          simp [x, hvne, hnotO]
        · simp [OrientedDigraph.A, hvj]
      have h3 := hOut_z_split j hjne
      rw [hji] at h3
      have hI := h49K_I j hjI
      dsimp [b, d, X, e, c] at hI hbc_eq h3 ⊢
      linarith
    · have hjne : j ≠ i := fun (h : _ = i) => hdisj_iF (by rwa [h] at hjF)
      have hji : D.A j i = 0 := by
        simp [OrientedDigraph.A, (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2]
      have h1 : x j = 0 := by dsimp [x]; simp [hjne, Finset.disjoint_right.mp hdisj_OF hjF]
      have h2 := hIn_x_F j hjF
      have h3 := hOut_z_split j hjne
      rw [hji] at h3
      have hF1 := h49K_F1 j hjF
      dsimp [b, d, X] at hF1 h3 ⊢
      linarith
  · -- Second load `z_j + 2 x(I_j) + z(O_j) ≤ 4 + b u`.
    intro j; rw [hZ_eq]
    rcases hpart j with hji | hjO | hjI | hjF
    · subst j
      have h1 : z i = e - p := by dsimp [z]; simp
      have h2 : ∑ v, D.A v i * x v = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hvi : D.adj v i
        · simp [x, show v ≠ i from fun (h : _ = i) => D.loopless i (by rwa [h] at hvi),
                show v ∉ D.O i from fun h => D.oriented i v (by simpa [OrientedDigraph.O] using h) hvi]
        · simp [OrientedDigraph.A, hvi]
      have h3 : ∑ v, D.A i v * z v = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hiv : D.adj i v
        · have hvO : v ∈ D.O i := by simp [OrientedDigraph.O, hiv]
          simp [z, show v ≠ i from fun (h : _ = i) => D.loopless i (by rwa [h] at hiv),
                hβ_supp v (Finset.disjoint_left.mp hdisj_OF hvO),
                hw_supp v (Finset.disjoint_left.mp hdisj_OI hvO)]
        · simp [OrientedDigraph.A, hiv]
      linarith
    · have hjne : j ≠ i := fun (h : _ = i) => hdisj_iO (by rwa [h] at hjO)
      have h1 : z j = 0 := by
        dsimp [z]; rw [ite_eq_right hjne, hβ_supp j (Finset.disjoint_left.mp hdisj_OF hjO),
                       hw_supp j (Finset.disjoint_left.mp hdisj_OI hjO)]; ring
      have h2 := hIn_x_C j hjO
      have h3 := hOut_z_split j hjne
      have hji : D.A j i = 0 := by
        simp [OrientedDigraph.A, D.oriented i j (by simpa [OrientedDigraph.O] using hjO)]
      have hw0 : ∑ k ∈ D.I i, D.A j k * w k = 0 := Finset.sum_eq_zero fun k hk => by
        simp [OrientedDigraph.A, hno_C_to_I j hjO k hk]
      have hβle : ∑ f ∈ D.Fset i, D.A j f * β f ≤ 2 / (n : ℝ) := hβ_C j hjO
      have hbn : b * (2 / (n : ℝ)) = ((n : ℝ) - 2) / 2 := by
        dsimp [b]; field_simp [ne_of_gt hn_pos]; ring
      rw [hji, hw0] at h3
      dsimp [d] at *; nlinarith [mul_le_mul_of_nonneg_left hβle (le_of_lt hb_pos)]
    · have h2 : ∑ v, D.A v j * x v = 0 := Finset.sum_eq_zero fun v _ => by
        by_cases hvj : D.adj v j
        · have hvne : v ≠ i := fun h => D.oriented j i (by simpa [OrientedDigraph.I] using hjI) (h ▸ hvj)
          have hnotO : v ∉ D.O i := fun h => hno_C_to_I v h j hjI hvj
          simp [x, hvne, hnotO]
        · simp [OrientedDigraph.A, hvj]
      have h3 : z j + ∑ v, D.A j v * z v ≤ ∑ v, z v := by
        calc z j + ∑ v, D.A j v * z v
            ≤ z j + ∑ v ∈ Finset.univ.erase j, z v := by
              refine add_le_add_right ?_ _
              rw [← Finset.add_sum_erase Finset.univ (fun v => D.A j v * z v) (Finset.mem_univ j)]
              simp only [OrientedDigraph.A, D.loopless j, ↓reduceIte, zero_mul, zero_add]
              refine Finset.sum_le_sum fun v _ => by
                have hA1 : D.A j v ≤ 1 := by unfold OrientedDigraph.A; split_ifs <;> norm_num
                exact mul_le_of_le_one_left (hz_nn v) hA1
          _ = ∑ v, z v := Finset.add_sum_erase Finset.univ z (Finset.mem_univ j)
      linarith
    · have hjne : j ≠ i := fun (h : _ = i) => hdisj_iF (by rwa [h] at hjF)
      have hji : D.A j i = 0 := by
        simp [OrientedDigraph.A, (by simpa [OrientedDigraph.Fset] using hjF : _ ∧ _ ∧ ¬ D.adj j i).2.2]
      have h1 : z j = b * β j := by
        dsimp [z]; rw [ite_eq_right hjne, hw_supp j (Finset.disjoint_right.mp hdisj_IF hjF), add_zero]
      have h2 := hIn_x_F j hjF
      have h3 := hOut_z_split j hjne
      rw [hji] at h3
      have hF2 := h49K_F2 j hjF
      have hF2' : ∑ k ∈ D.I i, D.A j k * w k ≤
          4 - 2 * b_f j + b * (u - β j - ∑ g ∈ D.Fset i, D.A j g * β g) := hF2
      rw [h1, h2, h3, zero_mul, zero_add]
      linarith only [hF2']
  · -- Exterior packing `B[D] z_D ≤ z(D) 1`.
    intro f hf
    have hsum_zD : ∑ g ∈ D.Fset i, z g = b := by
      calc ∑ g ∈ D.Fset i, z g = b * ∑ g ∈ D.Fset i, β g := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g hg => by
              have hne : g ≠ i := fun h => hdisj_iF (by rwa [h] at hg)
              dsimp [z]; rw [ite_eq_right hne, hw_supp g (Finset.disjoint_right.mp hdisj_IF hg), add_zero]
        _ = b := by rw [hβ_sum, mul_one]
    have hzf : z f = b * β f := by
      have hne : f ≠ i := fun h => hdisj_iF (by rwa [h] at hf)
      dsimp [z]; rw [ite_eq_right hne, hw_supp f (Finset.disjoint_right.mp hdisj_IF hf), add_zero]
    have hsum_Az : ∑ g ∈ D.Fset i, D.A f g * z g = b * ∑ g ∈ D.Fset i, D.A f g * β g := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g hg => by
        have hne : g ≠ i := fun h => hdisj_iF (by rwa [h] at hg)
        dsimp [z]; rw [ite_eq_right hne, hw_supp g (Finset.disjoint_right.mp hdisj_IF hg), add_zero]; ring
    rw [hsum_zD, hzf, hsum_Az]
    have := mul_le_mul_of_nonneg_left (hβ_pack f hf) (le_of_lt hb_pos)
    linarith

end DATG.Batch8.TrackA

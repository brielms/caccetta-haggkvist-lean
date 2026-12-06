import checkpoints.shen_extension.FlatPeelReach
import checkpoints.shen_extension.FlatExchangeChain

/-!
# Three-Petal Direct `ForwardMerge.NativeMergePays` Exits, All-Odd-`q` Bridge Criticality, and `q = 3` Weight Windows

Direct Door-2 theorems connecting Factor 2a's 3-petal flower (`2 * m = q + 1`, `2 ≤ m`)
to `ForwardMerge.NativeMergePays` and `FlatPeelReach.budget` — with ZERO `U₁`-flatness
and ZERO `Sat` hypotheses for the core all-odd-`q` theorems:

1. **Exact Automorphism Symmetrization & Reversal (`ThreePetal.reverse`, `ThreePetal.symWeight`):**
   Every 3-petal flower is invariant under the cyclic 3-petal automorphism `P → Q → H → P`
   and closes under graph reversal `E ↦ E^rev` (`f i ↦ f (m - 1 - i)`). Any strict positive
   row weighting `w` on `V` averages to a 3-petal-symmetric strict positive weighting `symWeight w`.
2. **All-Odd-`q` Exact Exterior Mass Pigeonhole (`exists_heavy_petal_outW`):**
   For EVERY odd `q = 2 * m - 1` (`2 ≤ m`) and ANY 3-petal-symmetric positive strict row
   weighting `w` on `V`:
   `∑ j ∈ range (m - 1), (q * mass (outN E W (f j)) w - mass W w) > (m - 3) * S + (2m - 1) * a 0 + a (m - 1) > 0`,
   forcing an index `j < m - 1` with `mass W w < q * mass (outN E W (f j)) w`.
3. **All-Odd-`q` Direct `ForwardMerge.NativeMergePays` Trigger & Module Kill (`native_merge_of_safe_outW`,
   `no_module_native_merge`):**
   Whenever every `outN E W (f j)` (`j < m - 1`) stays in `FlatPeelReach.interior E V W (q - 1)`
   (in particular, whenever `outN E W (f j) ⊆ W_in^{all}` for all `j < m - 1`, covering EVERY
   module 3-petal flower for all odd `q = 2 * m - 1`!), `ForwardMerge.NativeMergePays q D V`
   fires directly on `U = W` without needing `U₁` flat or `Sat`.
4. **All-Odd-`q` Non-Uniform Exit Arc Criticality (`smallRow_without_nonuniform_exit_W_arcs`):**
   For EVERY odd `q = 2 * m - 1`, deleting all arcs inside `W` entering non-uniform exit
   vertices (`W_out \ W_out^{all}`) yields a subgraph `J ⊆ E` satisfying `¬SmallRow q J V →
   ForwardMerge.NativeMergePays q D V`, hence unconditionally `SmallRow q J V`!
5. **Sharp `q = 3` (`m = 2`) Asymmetric Bridge Criticality (`q3_bridge_critical_native_merge`,
   `q3_smallRow_without_bridges`):**
   At `q = 3`, deleting ONLY the asymmetric bridge arcs `(U₀ \ U₁) → (V₁ \ V₀)` inside `W`
   yields `J_bridge ⊆ E` with `¬SmallRow 3 J_bridge V → ForwardMerge.NativeMergePays 3 D V`,
   hence unconditionally `SmallRow 3 J_bridge V`!
6. **Sharp `q = 3` Petal Weight Window & `U₁`-Flat Ratio Squeeze (`q3_petal_ratio_window`,
   `q3_dual_petal_ratio_window`, `q3_flat_child_column_squeeze`, `q3_flat_child_row_squeeze`):**
   Applying `FlatPeelReach.budget` on `V \ {f 0, g 0, h 0}`, `V \ {f 1, g 1, h 1}`, and `W`
   proves unconditionally (even WITH asymmetric bridges!):
   - `2 * w (f 0) < 3 * w (f 1)`, `w (f 1) < 3 * w (f 0)`, `2 * w (f 0) < 3 * mass bridgeTails w`,
   - and dually `2 * p (f 1) < 3 * p (f 0)`, `p (f 0) < 3 * p (f 1)`, `2 * p (f 1) < 3 * mass bridgeHeads p`.
   Combining with the exact `U₁`-flat surplus identity proves `9 * pU (f 0) < 7 * pU (f 1)` and
   `9 * zU (f 1) < 7 * zU (f 0)`, forcing BOTH `U₀ \ U₁ ≠ ∅` and `V₁ \ V₀ ≠ ∅` WITHOUT `Sat`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.ThreePetalNativeMerge

open Finset BRq2 BRq3 BR45 WeightedSD ForwardMerge FlatPeelReach FlatExchangeChain

/-- A 3-petal flower `V = ((P ∪ Q) ∪ H) ∪ W` (`2 * m = q + 1`, `2 ≤ m`). -/
structure ThreePetal (q m : ℕ) (E : CH.Digraph) (V P Q H W : Finset ℕ)
    (f g h : ℕ → ℕ) : Prop where
  hm : 2 ≤ m
  bal : 2 * m = q + 1
  cover : ((P ∪ Q) ∪ H) ∪ W = V
  disjPQ : Disjoint P Q
  disjPH : Disjoint P H
  disjQH : Disjoint Q H
  disjPW : Disjoint P W
  disjQW : Disjoint Q W
  disjHW : Disjoint H W
  pChain : Chain E P f
  qChain : Chain E Q g
  hChain : Chain E H h
  pCard : P.card = m
  qCard : Q.card = m
  hCard : H.card = m
  pqArc : ∀ i < m, ∀ j < m, E (f i) (g j) = true ↔ i = m - 1 ∧ j = 0
  qpArc : ∀ i < m, ∀ j < m, E (g i) (f j) = true ↔ i = m - 1 ∧ j = 0
  phArc : ∀ i < m, ∀ j < m, E (f i) (h j) = true ↔ i = m - 1 ∧ j = 0
  hpArc : ∀ i < m, ∀ j < m, E (h i) (f j) = true ↔ i = m - 1 ∧ j = 0
  qhArc : ∀ i < m, ∀ j < m, E (g i) (h j) = true ↔ i = m - 1 ∧ j = 0
  hqArc : ∀ i < m, ∀ j < m, E (h i) (g j) = true ↔ i = m - 1 ∧ j = 0
  outW : ∀ i < m, ∀ w ∈ W, E (f i) w = E (g i) w ∧ E (g i) w = E (h i) w
  inW : ∀ i < m, ∀ w ∈ W, E w (f i) = E w (g i) ∧ E w (g i) = E w (h i)

namespace ThreePetal

variable {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}

lemma hq_ge_three (F : ThreePetal q m E V P Q H W f g h) : 3 ≤ q := by
  have := F.hm; have := F.bal; omega

lemma subP (F : ThreePetal q m E V P Q H W f g h) : P ⊆ V :=
  F.cover ▸ subset_union_left.trans (subset_union_left.trans subset_union_left)

lemma subQ (F : ThreePetal q m E V P Q H W f g h) : Q ⊆ V :=
  F.cover ▸ subset_union_right.trans (subset_union_left.trans subset_union_left)

lemma subH (F : ThreePetal q m E V P Q H W f g h) : H ⊆ V :=
  F.cover ▸ subset_union_right.trans subset_union_left

lemma subW (F : ThreePetal q m E V P Q H W f g h) : W ⊆ V :=
  F.cover ▸ subset_union_right

lemma fMem (F : ThreePetal q m E V P Q H W f g h) {i : ℕ} (hi : i < m) : f i ∈ P :=
  F.pChain.mem (F.pCard.symm ▸ hi)

lemma gMem (F : ThreePetal q m E V P Q H W f g h) {i : ℕ} (hi : i < m) : g i ∈ Q :=
  F.qChain.mem (F.qCard.symm ▸ hi)

lemma hMem (F : ThreePetal q m E V P Q H W f g h) {i : ℕ} (hi : i < m) : h i ∈ H :=
  F.hChain.mem (F.hCard.symm ▸ hi)

lemma disj_petals_W (F : ThreePetal q m E V P Q H W f g h) : Disjoint ((P ∪ Q) ∪ H) W :=
  disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨F.disjPW, F.disjQW⟩, F.disjHW⟩

lemma card_V_eq (F : ThreePetal q m E V P Q H W f g h) : V.card = 3 * m + W.card := by
  have dPQH : Disjoint (P ∪ Q) H := disjoint_union_left.mpr ⟨F.disjPH, F.disjQH⟩
  rw [← F.cover, card_union_of_disjoint F.disj_petals_W, card_union_of_disjoint dPQH,
    card_union_of_disjoint F.disjPQ, F.pCard, F.qCard, F.hCard]
  omega

lemma card_W_add_one_lt (F : ThreePetal q m E V P Q H W f g h) : W.card + 1 < V.card := by
  have := F.card_V_eq; have := F.hm; omega

private lemma sum_petal {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (φ : ℕ → ℚ) : ∑ u ∈ L, φ u = ∑ i ∈ range m, φ (fn i) := by
  conv_lhs => rw [← hc.span, sum_image hc.injective, hcard]

private lemma sum_V_split (F : ThreePetal q m E V P Q H W f g h) (φ : ℕ → ℚ) :
    ∑ u ∈ V, φ u = (∑ u ∈ P, φ u) + (∑ u ∈ Q, φ u) + (∑ u ∈ H, φ u) + (∑ u ∈ W, φ u) := by
  have dPQH : Disjoint (P ∪ Q) H := disjoint_union_left.mpr ⟨F.disjPH, F.disjQH⟩
  simp only [← F.cover, sum_union F.disj_petals_W, sum_union dPQH, sum_union F.disjPQ]

private lemma chain_outW_self {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    WeightedSD.outW E L w (fn i) = if i + 1 < m then w (fn (i + 1)) else 0 := by
  rw [WeightedSD.outW, sum_petal hc hcard]
  have h1 : ∀ j ∈ range m, (if E (fn i) (fn j) = true then w (fn j) else 0) =
      if j = i + 1 then w (fn j) else 0 := by
    intro j hj
    have hj' : j < m := mem_range.mp hj
    exact if_congr (hc.edge i (hcard.symm ▸ hi) j (hcard.symm ▸ hj')) rfl rfl
  rw [sum_congr rfl h1]
  by_cases hlt : i + 1 < m
  · rw [ite_eq_left hlt, sum_ite_eq' (range m) (i + 1) (fun j => w (fn j)),
      ite_eq_left (mem_range.mpr hlt)]
  · rw [ite_eq_right hlt, sum_ite_eq' (range m) (i + 1) (fun j => w (fn j)),
      ite_eq_right (by simp [mem_range, hlt])]

private lemma bridge_outW {L : Finset ℕ} {fn gn : ℕ → ℕ} (hc : Chain E L gn) (hcard : L.card = m)
    (hm : 0 < m) (harc : ∀ i < m, ∀ j < m, E (fn i) (gn j) = true ↔ i = m - 1 ∧ j = 0)
    (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    WeightedSD.outW E L w (fn i) = if i = m - 1 then w (gn 0) else 0 := by
  rw [WeightedSD.outW, sum_petal hc hcard]
  have h1 : ∀ j ∈ range m, (if E (fn i) (gn j) = true then w (gn j) else 0) =
      if i = m - 1 ∧ j = 0 then w (gn j) else 0 := by
    intro j hj
    exact if_congr (harc i hi j (mem_range.mp hj)) rfl rfl
  rw [sum_congr rfl h1]
  by_cases heq : i = m - 1
  · subst heq
    simp only [true_and, ↓reduceIte]
    rw [sum_ite_eq' (range m) 0 (fun j => w (gn j)), ite_eq_left (mem_range.mpr hm)]
  · simp [heq]

private lemma chain_reverse {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m) :
    Chain (fun u v => E v u) L (fun i => fn (m - 1 - i)) where
  span := by
    ext x
    simp only [mem_image, mem_range, hcard]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hc.mem (hcard.symm ▸ (by omega : m - 1 - i < m))
    · intro hx
      obtain ⟨k, hk, rfl⟩ := hc.index hx
      rw [hcard] at hk
      exact ⟨m - 1 - k, by omega, by congr 1; omega⟩
  injective := by
    intro i hi j hj heq
    have hi' : i < m := by rw [mem_coe, mem_range, hcard] at hi; exact hi
    have hj' : j < m := by rw [mem_coe, mem_range, hcard] at hj; exact hj
    have hsub := hc.injective (mem_coe.mpr (mem_range.mpr (hcard.symm ▸ (by omega : m - 1 - i < m))))
      (mem_coe.mpr (mem_range.mpr (hcard.symm ▸ (by omega : m - 1 - j < m)))) heq
    omega
  edge := by
    intro i hi j hj
    rw [hcard] at hi hj
    rw [hc.edge (m - 1 - j) (hcard.symm ▸ (by omega)) (m - 1 - i) (hcard.symm ▸ (by omega))]
    omega

/-- Exact graph-reversal involution on a 3-petal flower. -/
theorem reverse (F : ThreePetal q m E V P Q H W f g h) :
    ThreePetal q m (fun u v => E v u) V P Q H W
      (fun i => f (m - 1 - i)) (fun i => g (m - 1 - i)) (fun i => h (m - 1 - i)) where
  hm := F.hm
  bal := F.bal
  cover := F.cover
  disjPQ := F.disjPQ
  disjPH := F.disjPH
  disjQH := F.disjQH
  disjPW := F.disjPW
  disjQW := F.disjQW
  disjHW := F.disjHW
  pChain := chain_reverse F.pChain F.pCard
  qChain := chain_reverse F.qChain F.qCard
  hChain := chain_reverse F.hChain F.hCard
  pCard := F.pCard
  qCard := F.qCard
  hCard := F.hCard
  pqArc := fun i hi j hj => by
    rw [F.qpArc (m - 1 - j) (by omega) (m - 1 - i) (by omega)]; omega
  qpArc := fun i hi j hj => by
    rw [F.pqArc (m - 1 - j) (by omega) (m - 1 - i) (by omega)]; omega
  phArc := fun i hi j hj => by
    rw [F.hpArc (m - 1 - j) (by omega) (m - 1 - i) (by omega)]; omega
  hpArc := fun i hi j hj => by
    rw [F.phArc (m - 1 - j) (by omega) (m - 1 - i) (by omega)]; omega
  qhArc := fun i hi j hj => by
    rw [F.hqArc (m - 1 - j) (by omega) (m - 1 - i) (by omega)]; omega
  hqArc := fun i hi j hj => by
    rw [F.qhArc (m - 1 - j) (by omega) (m - 1 - i) (by omega)]; omega
  outW := fun i hi w hw => F.inW (m - 1 - i) (by omega) w hw
  inW := fun i hi w hw => F.outW (m - 1 - i) (by omega) w hw

/-- Delete the arcs inside `W` where a Boolean predicate `cut u v` holds. -/
def deleteWArcs (E : CH.Digraph) (W : Finset ℕ) (cut : ℕ → ℕ → Bool) : CH.Digraph :=
  fun u v => if u ∈ W ∧ v ∈ W ∧ cut u v = true then false else E u v

/-- Deleting any collection of arcs with both endpoints inside `W` preserves `ThreePetal`. -/
theorem delete_W_arcs (F : ThreePetal q m E V P Q H W f g h) (cut : ℕ → ℕ → Bool) :
    ThreePetal q m (deleteWArcs E W cut) V P Q H W f g h := by
  have hnotP : ∀ u ∈ P, u ∉ W := fun u hu => disjoint_left.mp F.disjPW hu
  have hnotQ : ∀ u ∈ Q, u ∉ W := fun u hu => disjoint_left.mp F.disjQW hu
  have hnotH : ∀ u ∈ H, u ∉ W := fun u hu => disjoint_left.mp F.disjHW hu
  have hJ_of_notW_left : ∀ {u v}, u ∉ W → deleteWArcs E W cut u v = E u v := fun hu => by simp [deleteWArcs, hu]
  have hJ_of_notW_right : ∀ {u v}, v ∉ W → deleteWArcs E W cut u v = E u v := fun hv => by simp [deleteWArcs, hv]
  exact
    { hm := F.hm
      bal := F.bal
      cover := F.cover
      disjPQ := F.disjPQ
      disjPH := F.disjPH
      disjQH := F.disjQH
      disjPW := F.disjPW
      disjQW := F.disjQW
      disjHW := F.disjHW
      pChain :=
        { span := F.pChain.span
          injective := F.pChain.injective
          edge := fun i hi j hj => by
            rw [hJ_of_notW_left (hnotP _ (F.pChain.mem hi))]
            exact F.pChain.edge i hi j hj }
      qChain :=
        { span := F.qChain.span
          injective := F.qChain.injective
          edge := fun i hi j hj => by
            rw [hJ_of_notW_left (hnotQ _ (F.qChain.mem hi))]
            exact F.qChain.edge i hi j hj }
      hChain :=
        { span := F.hChain.span
          injective := F.hChain.injective
          edge := fun i hi j hj => by
            rw [hJ_of_notW_left (hnotH _ (F.hChain.mem hi))]
            exact F.hChain.edge i hi j hj }
      pCard := F.pCard
      qCard := F.qCard
      hCard := F.hCard
      pqArc := fun i hi j hj => by
        rw [hJ_of_notW_left (hnotP _ (F.fMem hi))]; exact F.pqArc i hi j hj
      qpArc := fun i hi j hj => by
        rw [hJ_of_notW_left (hnotQ _ (F.gMem hi))]; exact F.qpArc i hi j hj
      phArc := fun i hi j hj => by
        rw [hJ_of_notW_left (hnotP _ (F.fMem hi))]; exact F.phArc i hi j hj
      hpArc := fun i hi j hj => by
        rw [hJ_of_notW_left (hnotH _ (F.hMem hi))]; exact F.hpArc i hi j hj
      qhArc := fun i hi j hj => by
        rw [hJ_of_notW_left (hnotQ _ (F.gMem hi))]; exact F.qhArc i hi j hj
      hqArc := fun i hi j hj => by
        rw [hJ_of_notW_left (hnotH _ (F.hMem hi))]; exact F.hqArc i hi j hj
      outW := fun i hi w hw => by
        rw [hJ_of_notW_left (hnotP _ (F.fMem hi)), hJ_of_notW_left (hnotQ _ (F.gMem hi)),
          hJ_of_notW_left (hnotH _ (F.hMem hi))]
        exact F.outW i hi w hw
      inW := fun i hi w hw => by
        rw [hJ_of_notW_right (hnotP _ (F.fMem hi)), hJ_of_notW_right (hnotQ _ (F.gMem hi)),
          hJ_of_notW_right (hnotH _ (F.hMem hi))]
        exact F.inW i hi w hw }

/-! ### Section 1: Cyclic 3-Petal Automorphism Symmetrization -/

/-- Cyclically symmetrize a rational weighting across the 3 petals `P, Q, H`, scaling `W` by `3`. -/
noncomputable def symWeight (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) (u : ℕ) : ℚ :=
  if hP : u ∈ P then
    let i := (F.pChain.index hP).choose
    w (f i) + w (g i) + w (h i)
  else if hQ : u ∈ Q then
    let i := (F.qChain.index hQ).choose
    w (f i) + w (g i) + w (h i)
  else if hH : u ∈ H then
    let i := (F.hChain.index hH).choose
    w (f i) + w (g i) + w (h i)
  else
    3 * w u

lemma symWeight_f (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    F.symWeight w (f i) = w (f i) + w (g i) + w (h i) := by
  have hP : f i ∈ P := F.fMem hi
  simp only [symWeight, dite_eq_left hP]
  have hspec := (F.pChain.index hP).choose_spec
  have heq : (F.pChain.index hP).choose = i :=
    F.pChain.injective (mem_coe.mpr (mem_range.mpr hspec.1))
      (mem_coe.mpr (mem_range.mpr (F.pCard.symm ▸ hi))) hspec.2
  rw [heq]

lemma symWeight_g (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    F.symWeight w (g i) = w (f i) + w (g i) + w (h i) := by
  have hQ : g i ∈ Q := F.gMem hi
  have hnotP : g i ∉ P := disjoint_right.mp F.disjPQ hQ
  simp only [symWeight, dite_eq_right hnotP, dite_eq_left hQ]
  have hspec := (F.qChain.index hQ).choose_spec
  have heq : (F.qChain.index hQ).choose = i :=
    F.qChain.injective (mem_coe.mpr (mem_range.mpr hspec.1))
      (mem_coe.mpr (mem_range.mpr (F.qCard.symm ▸ hi))) hspec.2
  rw [heq]

lemma symWeight_h (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    F.symWeight w (h i) = w (f i) + w (g i) + w (h i) := by
  have hH : h i ∈ H := F.hMem hi
  have hnotP : h i ∉ P := disjoint_right.mp F.disjPH hH
  have hnotQ : h i ∉ Q := disjoint_right.mp F.disjQH hH
  simp only [symWeight, dite_eq_right hnotP, dite_eq_right hnotQ, dite_eq_left hH]
  have hspec := (F.hChain.index hH).choose_spec
  have heq : (F.hChain.index hH).choose = i :=
    F.hChain.injective (mem_coe.mpr (mem_range.mpr hspec.1))
      (mem_coe.mpr (mem_range.mpr (F.hCard.symm ▸ hi))) hspec.2
  rw [heq]

lemma symWeight_W (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {u : ℕ} (hu : u ∈ W) :
    F.symWeight w u = 3 * w u := by
  have hnotP : u ∉ P := disjoint_right.mp F.disjPW hu
  have hnotQ : u ∉ Q := disjoint_right.mp F.disjQW hu
  have hnotH : u ∉ H := disjoint_right.mp F.disjHW hu
  simp only [symWeight, dite_eq_right hnotP, dite_eq_right hnotQ, dite_eq_right hnotH]

lemma symWeight_sym (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    F.symWeight w (g i) = F.symWeight w (f i) ∧ F.symWeight w (h i) = F.symWeight w (f i) := by
  rw [F.symWeight_f w hi, F.symWeight_g w hi, F.symWeight_h w hi]; exact ⟨rfl, rfl⟩

lemma symWeight_pos (F : ThreePetal q m E V P Q H W f g h) {w : ℕ → ℚ}
    (hw : ∀ u ∈ V, 0 < w u) : ∀ u ∈ V, 0 < F.symWeight w u := by
  intro u hu
  rw [← F.cover] at hu
  rcases mem_union.mp hu with hPQH | huW
  · rcases mem_union.mp hPQH with hPQ | huH
    · rcases mem_union.mp hPQ with huP | huQ
      · obtain ⟨i, hi, rfl⟩ := F.pChain.index huP
        rw [F.pCard] at hi
        rw [F.symWeight_f w hi]
        linarith [hw _ (F.subP (F.fMem hi)), hw _ (F.subQ (F.gMem hi)), hw _ (F.subH (F.hMem hi))]
      · obtain ⟨i, hi, rfl⟩ := F.qChain.index huQ
        rw [F.qCard] at hi
        rw [F.symWeight_g w hi]
        linarith [hw _ (F.subP (F.fMem hi)), hw _ (F.subQ (F.gMem hi)), hw _ (F.subH (F.hMem hi))]
    · obtain ⟨i, hi, rfl⟩ := F.hChain.index huH
      rw [F.hCard] at hi
      rw [F.symWeight_h w hi]
      linarith [hw _ (F.subP (F.fMem hi)), hw _ (F.subQ (F.gMem hi)), hw _ (F.subH (F.hMem hi))]
  · rw [F.symWeight_W w huW]
    linarith [hw u (F.subW huW)]

lemma symWeight_mass (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) :
    mass V (F.symWeight w) = 3 * mass V w := by
  simp only [mass, F.sum_V_split]
  have hP : ∑ u ∈ P, F.symWeight w u = (∑ u ∈ P, w u) + (∑ u ∈ Q, w u) + (∑ u ∈ H, w u) := by
    rw [sum_petal F.pChain F.pCard, sum_petal F.pChain F.pCard,
      sum_petal F.qChain F.qCard, sum_petal F.hChain F.hCard]
    rw [sum_congr rfl fun i hi => F.symWeight_f w (mem_range.mp hi)]
    simp only [sum_add_distrib]
  have hQ : ∑ u ∈ Q, F.symWeight w u = (∑ u ∈ P, w u) + (∑ u ∈ Q, w u) + (∑ u ∈ H, w u) := by
    rw [sum_petal F.qChain F.qCard, sum_petal F.pChain F.pCard,
      sum_petal F.qChain F.qCard, sum_petal F.hChain F.hCard]
    rw [sum_congr rfl fun i hi => F.symWeight_g w (mem_range.mp hi)]
    simp only [sum_add_distrib]
  have hH : ∑ u ∈ H, F.symWeight w u = (∑ u ∈ P, w u) + (∑ u ∈ Q, w u) + (∑ u ∈ H, w u) := by
    rw [sum_petal F.hChain F.hCard, sum_petal F.pChain F.pCard,
      sum_petal F.qChain F.qCard, sum_petal F.hChain F.hCard]
    rw [sum_congr rfl fun i hi => F.symWeight_h w (mem_range.mp hi)]
    simp only [sum_add_distrib]
  have hW : ∑ u ∈ W, F.symWeight w u = 3 * ∑ u ∈ W, w u := by
    rw [sum_congr rfl fun u hu => F.symWeight_W w hu, ← mul_sum]
  rw [hP, hQ, hH, hW]; ring

private lemma outW_V_split (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) (u : ℕ) :
    WeightedSD.outW E V w u = WeightedSD.outW E P w u + WeightedSD.outW E Q w u + WeightedSD.outW E H w u + WeightedSD.outW E W w u :=
  F.sum_V_split (fun v => if E u v = true then w v else 0)

lemma symWeight_row_petal (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {i : ℕ} (hi : i < m) :
    WeightedSD.row q E V (F.symWeight w) (f i) = WeightedSD.row q E V w (f i) + WeightedSD.row q E V w (g i) + WeightedSD.row q E V w (h i) ∧
    WeightedSD.row q E V (F.symWeight w) (g i) = WeightedSD.row q E V w (f i) + WeightedSD.row q E V w (g i) + WeightedSD.row q E V w (h i) ∧
    WeightedSD.row q E V (F.symWeight w) (h i) = WeightedSD.row q E V w (f i) + WeightedSD.row q E V w (g i) + WeightedSD.row q E V w (h i) := by
  have hm0 : 0 < m := by have := F.hm; omega
  have hW_fg : WeightedSD.outW E W w (f i) = WeightedSD.outW E W w (g i) :=
    sum_congr rfl fun u hu => by rw [(F.outW i hi u hu).1]
  have hW_gh : WeightedSD.outW E W w (g i) = WeightedSD.outW E W w (h i) :=
    sum_congr rfl fun u hu => by rw [(F.outW i hi u hu).2]
  have hW_sym_f : WeightedSD.outW E W (F.symWeight w) (f i) = 3 * WeightedSD.outW E W w (f i) := by
    rw [WeightedSD.outW, WeightedSD.outW, mul_sum]
    exact sum_congr rfl fun u hu => by rw [F.symWeight_W w hu]; split_ifs <;> ring
  have hW_sym_g : WeightedSD.outW E W (F.symWeight w) (g i) = 3 * WeightedSD.outW E W w (f i) := by
    rw [WeightedSD.outW, WeightedSD.outW, mul_sum]
    exact sum_congr rfl fun u hu => by
      rw [F.symWeight_W w hu, (F.outW i hi u hu).1]; split_ifs <;> ring
  have hW_sym_h : WeightedSD.outW E W (F.symWeight w) (h i) = 3 * WeightedSD.outW E W w (f i) := by
    rw [WeightedSD.outW, WeightedSD.outW, mul_sum]
    exact sum_congr rfl fun u hu => by
      rw [F.symWeight_W w hu, ← (F.outW i hi u hu).2, ← (F.outW i hi u hu).1]; split_ifs <;> ring
  have hsum : WeightedSD.row q E V w (f i) + WeightedSD.row q E V w (g i) + WeightedSD.row q E V w (h i) =
      (w (f i) + w (g i) + w (h i)) +
      (q : ℚ) * ((if i + 1 < m then w (f (i + 1)) + w (g (i + 1)) + w (h (i + 1)) else 0) +
        (if i = m - 1 then 2 * (w (f 0) + w (g 0) + w (h 0)) else 0) +
        3 * WeightedSD.outW E W w (f i)) := by
    simp only [WeightedSD.row, F.outW_V_split]
    rw [chain_outW_self F.pChain F.pCard w hi, bridge_outW F.qChain F.qCard hm0 F.pqArc w hi,
      bridge_outW F.hChain F.hCard hm0 F.phArc w hi,
      bridge_outW F.pChain F.pCard hm0 F.qpArc w hi, chain_outW_self F.qChain F.qCard w hi,
      bridge_outW F.hChain F.hCard hm0 F.qhArc w hi,
      bridge_outW F.pChain F.pCard hm0 F.hpArc w hi, bridge_outW F.qChain F.qCard hm0 F.hqArc w hi,
      chain_outW_self F.hChain F.hCard w hi, ← hW_gh, ← hW_fg]
    split_ifs <;> ring
  have hsym_eval : ∀ (x : ℕ) (hx : F.symWeight w x = w (f i) + w (g i) + w (h i))
      (hout : WeightedSD.outW E V (F.symWeight w) x =
        (if i + 1 < m then w (f (i + 1)) + w (g (i + 1)) + w (h (i + 1)) else 0) +
        (if i = m - 1 then 2 * (w (f 0) + w (g 0) + w (h 0)) else 0) +
        3 * WeightedSD.outW E W w (f i)),
      WeightedSD.row q E V (F.symWeight w) x =
        WeightedSD.row q E V w (f i) + WeightedSD.row q E V w (g i) + WeightedSD.row q E V w (h i) := by
    intro x hx hout; rw [hsum, WeightedSD.row, hx, hout]
  refine ⟨hsym_eval (f i) (F.symWeight_f w hi) ?_,
    hsym_eval (g i) (F.symWeight_g w hi) ?_,
    hsym_eval (h i) (F.symWeight_h w hi) ?_⟩
  · rw [F.outW_V_split, chain_outW_self F.pChain F.pCard _ hi,
      bridge_outW F.qChain F.qCard hm0 F.pqArc _ hi,
      bridge_outW F.hChain F.hCard hm0 F.phArc _ hi, hW_sym_f,
      F.symWeight_g w hm0, F.symWeight_h w hm0]
    by_cases hlt : i + 1 < m
    · rw [ite_eq_left hlt, ite_eq_left hlt, F.symWeight_f w hlt]; split_ifs <;> ring
    · simp only [hlt, ↓reduceIte]; split_ifs <;> ring
  · rw [F.outW_V_split, bridge_outW F.pChain F.pCard hm0 F.qpArc _ hi,
      chain_outW_self F.qChain F.qCard _ hi,
      bridge_outW F.hChain F.hCard hm0 F.qhArc _ hi, hW_sym_g,
      F.symWeight_f w hm0, F.symWeight_h w hm0]
    by_cases hlt : i + 1 < m
    · rw [ite_eq_left hlt, ite_eq_left hlt, F.symWeight_g w hlt]; split_ifs <;> ring
    · simp only [hlt, ↓reduceIte]; split_ifs <;> ring
  · rw [F.outW_V_split, bridge_outW F.pChain F.pCard hm0 F.hpArc _ hi,
      bridge_outW F.qChain F.qCard hm0 F.hqArc _ hi,
      chain_outW_self F.hChain F.hCard _ hi, hW_sym_h,
      F.symWeight_f w hm0, F.symWeight_g w hm0]
    by_cases hlt : i + 1 < m
    · rw [ite_eq_left hlt, ite_eq_left hlt, F.symWeight_h w hlt]; split_ifs <;> ring
    · simp only [hlt, ↓reduceIte]; split_ifs <;> ring

lemma symWeight_row_W (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ) {u : ℕ} (hu : u ∈ W) :
    WeightedSD.row q E V (F.symWeight w) u = 3 * WeightedSD.row q E V w u := by
  simp only [WeightedSD.row, F.outW_V_split, F.symWeight_W w hu]
  have hP : WeightedSD.outW E P (F.symWeight w) u =
      WeightedSD.outW E P w u + WeightedSD.outW E Q w u + WeightedSD.outW E H w u := by
    simp only [WeightedSD.outW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
      sum_petal F.hChain F.hCard]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [F.symWeight_f w hi', (F.inW i hi' u hu).1, (F.inW i hi' u hu).2]
    split_ifs <;> ring
  have hQ : WeightedSD.outW E Q (F.symWeight w) u =
      WeightedSD.outW E P w u + WeightedSD.outW E Q w u + WeightedSD.outW E H w u := by
    simp only [WeightedSD.outW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
      sum_petal F.hChain F.hCard]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [F.symWeight_g w hi', (F.inW i hi' u hu).1, (F.inW i hi' u hu).2]
    split_ifs <;> ring
  have hH : WeightedSD.outW E H (F.symWeight w) u =
      WeightedSD.outW E P w u + WeightedSD.outW E Q w u + WeightedSD.outW E H w u := by
    simp only [WeightedSD.outW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
      sum_petal F.hChain F.hCard]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [F.symWeight_h w hi', (F.inW i hi' u hu).1, (F.inW i hi' u hu).2]
    split_ifs <;> ring
  have hW : WeightedSD.outW E W (F.symWeight w) u = 3 * WeightedSD.outW E W w u := by
    rw [WeightedSD.outW, WeightedSD.outW, mul_sum]
    exact sum_congr rfl fun v hv => by rw [F.symWeight_W w hv]; split_ifs <;> ring
  rw [hP, hQ, hH, hW]; ring

lemma symWeight_row_strict (F : ThreePetal q m E V P Q H W f g h) {w : ℕ → ℚ}
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u) :
    ∀ u ∈ V, mass V (F.symWeight w) < WeightedSD.row q E V (F.symWeight w) u := by
  intro u hu
  rw [F.symWeight_mass]
  rw [← F.cover] at hu
  rcases mem_union.mp hu with hPQH | huW
  · rcases mem_union.mp hPQH with hPQ | huH
    · rcases mem_union.mp hPQ with huP | huQ
      · obtain ⟨i, hi, rfl⟩ := F.pChain.index huP
        rw [F.pCard] at hi
        rw [(F.symWeight_row_petal w hi).1]
        linarith [hstrict _ (F.subP (F.fMem hi)), hstrict _ (F.subQ (F.gMem hi)),
          hstrict _ (F.subH (F.hMem hi))]
      · obtain ⟨i, hi, rfl⟩ := F.qChain.index huQ
        rw [F.qCard] at hi
        rw [(F.symWeight_row_petal w hi).2.1]
        linarith [hstrict _ (F.subP (F.fMem hi)), hstrict _ (F.subQ (F.gMem hi)),
          hstrict _ (F.subH (F.hMem hi))]
    · obtain ⟨i, hi, rfl⟩ := F.hChain.index huH
      rw [F.hCard] at hi
      rw [(F.symWeight_row_petal w hi).2.2]
      linarith [hstrict _ (F.subP (F.fMem hi)), hstrict _ (F.subQ (F.gMem hi)),
        hstrict _ (F.subH (F.hMem hi))]
  · rw [F.symWeight_row_W w huW]
    linarith [hstrict u (F.subW huW)]

/-! ### Section 2: All-Odd-`q` Exact Exterior Mass Pigeonhole -/

lemma sym_mass_V (F : ThreePetal q m E V P Q H W f g h) {w : ℕ → ℚ}
    (hsym : ∀ i < m, w (g i) = w (f i) ∧ w (h i) = w (f i)) :
    mass V w = 3 * (∑ r ∈ range m, w (f r)) + mass W w := by
  simp only [mass, F.sum_V_split]
  have hP : ∑ u ∈ P, w u = ∑ r ∈ range m, w (f r) := sum_petal F.pChain F.pCard w
  have hQ : ∑ u ∈ Q, w u = ∑ r ∈ range m, w (f r) := by
    rw [sum_petal F.qChain F.qCard w]
    exact sum_congr rfl fun i hi => (hsym i (mem_range.mp hi)).1
  have hH : ∑ u ∈ H, w u = ∑ r ∈ range m, w (f r) := by
    rw [sum_petal F.hChain F.hCard w]
    exact sum_congr rfl fun i hi => (hsym i (mem_range.mp hi)).2
  rw [hP, hQ, hH]; ring

lemma row_f_interior (F : ThreePetal q m E V P Q H W f g h) (w : ℕ → ℚ)
    {j : ℕ} (hj : j < m - 1) :
    WeightedSD.row q E V w (f j) = w (f j) + (q : ℚ) * w (f (j + 1)) + (q : ℚ) * mass (outN E W (f j)) w := by
  have hm0 : 0 < m := by have := F.hm; omega
  have hjm : j < m := by omega
  have hjne : j ≠ m - 1 := by omega
  have hj1 : j + 1 < m := by omega
  rw [WeightedSD.row, F.outW_V_split, chain_outW_self F.pChain F.pCard w hjm,
    bridge_outW F.qChain F.qCard hm0 F.pqArc w hjm,
    bridge_outW F.hChain F.hCard hm0 F.phArc w hjm,
    ite_eq_left hj1, ite_eq_right hjne, ite_eq_right hjne, outW_eq_mass]
  ring

/-- **All-Odd-`q` Exterior Mass Pigeonhole:**
for EVERY odd `q = 2 * m - 1` (`2 ≤ m`) and ANY 3-petal-symmetric positive strict row
weighting `w` on `V`, some non-terminal petal index `j < m - 1` satisfies
`mass W w < q * mass (outN E W (f j)) w` (and `W.Nonempty`). -/
theorem exists_heavy_petal_outW (F : ThreePetal q m E V P Q H W f g h) {w : ℕ → ℚ}
    (hsym : ∀ i < m, w (g i) = w (f i) ∧ w (h i) = w (f i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u) :
    ∃ j < m - 1, mass W w < (q : ℚ) * mass (outN E W (f j)) w := by
  let a : ℕ → ℚ := fun i => w (f i)
  let S : ℚ := ∑ r ∈ range m, a r
  have hm2 : 2 ≤ m := F.hm
  have hq_eq : (q : ℚ) = 2 * (m : ℚ) - 1 := by
    have hb : (2 * m : ℚ) = (q : ℚ) + 1 := by exact_mod_cast F.bal
    linarith
  have hstep : ∀ j ∈ range (m - 1),
      3 * S - a j - (q : ℚ) * a (j + 1) < (q : ℚ) * mass (outN E W (f j)) w - mass W w := by
    intro j hj
    have hj' : j < m - 1 := mem_range.mp hj
    have hrow := hstrict (f j) (F.subP (F.fMem (by omega)))
    rw [F.sym_mass_V hsym, F.row_f_interior w hj'] at hrow
    dsimp only [a, S]
    linarith
  have hne : (range (m - 1)).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
  have hsum_lt :
      ∑ j ∈ range (m - 1), (3 * S - a j - (q : ℚ) * a (j + 1)) <
        ∑ j ∈ range (m - 1), ((q : ℚ) * mass (outN E W (f j)) w - mass W w) :=
    sum_lt_sum_of_nonempty hne hstep
  have hm1_eq : m - 1 + 1 = m := by omega
  have hsum_a : ∑ j ∈ range (m - 1), a j = S - a (m - 1) := by
    have h := sum_range_succ a (m - 1)
    rw [hm1_eq] at h
    dsimp only [S]; linarith
  have hsum_a1 : ∑ j ∈ range (m - 1), a (j + 1) = S - a 0 := by
    have h := sum_range_succ' a (m - 1)
    rw [hm1_eq] at h
    dsimp only [S]; linarith
  have hconst : ∑ _j ∈ range (m - 1), (3 * S) = ((m : ℚ) - 1) * (3 * S) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    have hcast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      have : (m - 1 : ℕ) + 1 = m := hm1_eq
      have : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by exact_mod_cast this
      linarith
    rw [hcast]
  have hlhs_eq :
      ∑ j ∈ range (m - 1), (3 * S - a j - (q : ℚ) * a (j + 1)) =
        ((m : ℚ) - 3) * S + (2 * (m : ℚ) - 1) * a 0 + a (m - 1) := by
    simp only [sum_sub_distrib, ← mul_sum, hconst, hsum_a, hsum_a1, hq_eq]
    ring
  have ha0 : 0 < a 0 := hpos (f 0) (F.subP (F.fMem (by omega)))
  have hal : 0 < a (m - 1) := hpos (f (m - 1)) (F.subP (F.fMem (by omega)))
  have hlhs_pos : 0 < ((m : ℚ) - 3) * S + (2 * (m : ℚ) - 1) * a 0 + a (m - 1) := by
    by_cases hm_eq : m = 2
    · subst hm_eq
      have hS2 : S = a 0 + a 1 := by
        dsimp only [S]; rw [sum_range_succ, sum_range_one]
      rw [hS2]; norm_num; linarith
    · have hm3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (show 3 ≤ m by omega)
      have hS_nn : 0 ≤ S := sum_nonneg fun r hr => (hpos (f r) (F.subP (F.fMem (mem_range.mp hr)))).le
      have h1 : 0 ≤ ((m : ℚ) - 3) * S := mul_nonneg (by linarith) hS_nn
      have h2 : 0 < (2 * (m : ℚ) - 1) * a 0 := mul_pos (by linarith) ha0
      linarith
  have hrhs_pos : 0 < ∑ j ∈ range (m - 1), ((q : ℚ) * mass (outN E W (f j)) w - mass W w) := by
    linarith [hsum_lt, hlhs_eq, hlhs_pos]
  by_contra! hall
  have hle : ∑ j ∈ range (m - 1), ((q : ℚ) * mass (outN E W (f j)) w - mass W w) ≤ 0 :=
    sum_nonpos fun j hj => sub_nonpos.mpr (hall j (mem_range.mp hj))
  linarith

lemma nonempty_W_of_heavy (_F : ThreePetal q m E V P Q H W f g h) {w : ℕ → ℚ}
    {j : ℕ} (hheavy : mass W w < (q : ℚ) * mass (outN E W (f j)) w) : W.Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hout_empty : outN E W (f j) = ∅ := subset_empty.mp (hemp ▸ outN_subset)
  rw [hout_empty, hemp] at hheavy
  simp [mass] at hheavy

/-! ### Section 3: Direct All-Odd-`q` `ForwardMerge.NativeMergePays` Exits & Bridge Criticality -/

/-- **All-Odd-`q` Direct `ForwardMerge.NativeMergePays` Trigger:**
if `E ⊆ D` is a 3-petal flower with `¬SmallRow q E V` and every `outN E W (f j)` (`j < m - 1`)
stays inside `FlatPeelReach.interior E V W (q - 1)`, then `ForwardMerge.NativeMergePays q D V`
fires directly on `U = W`. -/
theorem native_merge_of_safe_outW (F : ThreePetal q m E V P Q H W f g h)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (hsafe : ∀ j < m - 1, outN E W (f j) ⊆ interior E V W (q - 1)) :
    NativeMergePays q D V := by
  obtain ⟨x, xnn, _, xstrict⟩ := strict_witness_of_not_smallRow bad
  have xpos := strict_positive_of_proper_smallRow (fun S ss ne => small.induced free S ss ne)
    x xnn xstrict
  let w := F.symWeight x
  have wpos : ∀ u ∈ V, 0 < w u := F.symWeight_pos xpos
  have wstrict : ∀ u ∈ V, mass V w < WeightedSD.row q E V w u := F.symWeight_row_strict xstrict
  have wsym : ∀ i < m, w (g i) = w (f i) ∧ w (h i) = w (f i) := fun i hi => F.symWeight_sym x hi
  obtain ⟨j, hj, hheavy⟩ := F.exists_heavy_petal_outW wsym wpos wstrict
  have hWlive : W.Nonempty := F.nonempty_W_of_heavy hheavy
  have hsurv : outN E W (f j) ⊆ rounds q E V w W (q - 1) :=
    (hsafe j hj).trans (FlatPeelReach.survives F.subW (fun i hi => (wstrict i hi).le) (q - 1))
  have hsubR : ∀ l, rounds q E V w W l ⊆ V := by
    intro l
    induction l with
    | zero => exact F.subW
    | succ _ prev => exact (filter_subset _ _).trans prev
  have hmono : mass (outN E W (f j)) w ≤ mass (rounds q E V w W (q - 1)) w :=
    mass_mono hsurv fun i hi => (wpos i (hsubR (q - 1) hi)).le
  have hbill : mass W w ≤ (q : ℚ) * mass (rounds q E V w W (q - 1)) w :=
    hheavy.le.trans (mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg q))
  exact ⟨E, hsub, Or.inl ⟨W, F.subW, F.card_W_add_one_lt, hWlive, w, wpos, wstrict, hbill⟩⟩

private lemma walk_trans {G : CH.Digraph} {S : Finset ℕ} {a b c k l : ℕ}
    (w1 : Walk G S a b k) (w2 : Walk G S b c l) : Walk G S a c (k + l) := by
  induction w1 with
  | refl => simpa using w2
  | @step x y _ n hy hxy tail ih =>
    have := Walk.step hy hxy (ih w2)
    simpa [Nat.succ_add] using this

private lemma walk_sub_graph {G₁ G₂ : CH.Digraph} {S : Finset ℕ}
    (hsub : ∀ u v, G₁ u v = true → G₂ u v = true) {a b k : ℕ}
    (w : Walk G₁ S a b k) : Walk G₂ S a b k := by
  induction w with
  | refl => exact .refl _
  | step hv hed _ ih => exact .step hv (hsub _ _ hed) ih

private lemma walk_chain_path {L : Finset ℕ} {fn : ℕ → ℕ} (hc : Chain E L fn) (hcard : L.card = m)
    (hL : L ⊆ V) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    Walk E V (fn i) (fn j) (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  clear hij
  induction d with
  | zero => simp only [Nat.add_zero]; exact .refl _
  | succ d ih =>
    have hstep : Walk E V (fn (i + d)) (fn (i + d + 1)) 1 :=
      .step (hL (hc.mem (hcard.symm ▸ (by omega : i + d + 1 < m))))
        ((hc.edge (i + d) (hcard.symm ▸ (by omega)) (i + d + 1)
          (hcard.symm ▸ (by omega))).mpr rfl) (.refl _)
    have := walk_trans (ih (by omega)) hstep
    simpa [Nat.add_assoc] using this

private lemma first_exit_from_W {G : CH.Digraph} {a b k : ℕ}
    (w : Walk G V a b k) (ha : a ∈ W) (hb : b ∉ W) :
    ∃ l < k, ∃ v ∈ W, ∃ p ∈ V \ W, Walk G W a v l ∧ G v p = true := by
  induction w with
  | refl => exact (hb ha).elim
  | @step x y z n hyV hxy tail ih =>
    by_cases hyW : y ∈ W
    · obtain ⟨l, hlt, v, hvW, p, hpVW, wW, hvp⟩ := ih hyW hb
      exact ⟨l + 1, Nat.succ_lt_succ hlt, v, hvW, p, hpVW, .step hyW hxy wW, hvp⟩
    · exact ⟨0, Nat.zero_lt_succ n, x, ha, y, mem_sdiff.mpr ⟨hyV, hyW⟩, .refl _, hxy⟩

private lemma peel_last_walk {G : CH.Digraph} {S : Finset ℕ} {a b l : ℕ}
    (w : Walk G S a b (l + 1)) (ha : a ∈ S) :
    ∃ v ∈ S, Walk G S a v l ∧ G v b = true := by
  generalize hk : l + 1 = k at w
  induction w generalizing l with
  | refl => omega
  | @step x y z n hyS hxy tail ih =>
    have hn : n = l := by omega
    subst hn
    cases n with
    | zero =>
      cases tail
      exact ⟨x, ha, .refl _, hxy⟩
    | succ n' =>
      obtain ⟨v, hvS, wprev, hvb⟩ := ih hyS rfl
      exact ⟨v, hvS, .step hyS hxy wprev, hvb⟩

private lemma petal_inW_index (F : ThreePetal q m E V P Q H W f g h) {v p : ℕ}
    (hv : v ∈ W) (hp : p ∈ V \ W) (hvp : E v p = true) :
    ∃ r < m, E v (f r) = true := by
  have hpV := (mem_sdiff.mp hp).1
  have hpW := (mem_sdiff.mp hp).2
  rw [← F.cover] at hpV
  rcases mem_union.mp hpV with hPQH | hpW'
  · rcases mem_union.mp hPQH with hPQ | hpH
    · rcases mem_union.mp hPQ with hpP | hpQ
      · obtain ⟨r, hr, rfl⟩ := F.pChain.index hpP
        rw [F.pCard] at hr
        exact ⟨r, hr, hvp⟩
      · obtain ⟨r, hr, rfl⟩ := F.qChain.index hpQ
        rw [F.qCard] at hr
        exact ⟨r, hr, (F.inW r hr v hv).1.trans hvp⟩
    · obtain ⟨r, hr, rfl⟩ := F.hChain.index hpH
      rw [F.hCard] at hr
      exact ⟨r, hr, (F.inW r hr v hv).1.trans ((F.inW r hr v hv).2.trans hvp)⟩
  · exact (hpW hpW').elim

/-- No vertex of `outN E W (f j)` (`j < m - 1`) can point back to any petal vertex `f r`. -/
lemma outW_disjoint_inW (F : ThreePetal q m E V P Q H W f g h) (free : QFree E V q)
    {j r : ℕ} (hj : j < m - 1) (hr : r < m) {u : ℕ} (hu : u ∈ W)
    (hju : E (f j) u = true) (hur : E u (f r) = true) : False := by
  have hm := F.hm
  have hbal := F.bal
  by_cases hrj : r ≤ j
  · have w1 := walk_chain_path F.pChain F.pCard F.subP hrj (by omega)
    have w2 : Walk E V (f j) (f r) 2 :=
      .step (F.subW hu) hju (.step (F.subP (F.fMem hr)) hur (.refl _))
    exact free (f r) (j - r + 2) (by omega) (by omega) (walk_trans w1 w2)
  · have w1 := walk_chain_path F.pChain F.pCard F.subP (show r ≤ m - 1 by omega) (by omega)
    have w2 : Walk E V (f (m - 1)) (g 0) 1 :=
      .step (F.subQ (F.gMem (by omega)))
        ((F.pqArc (m - 1) (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩) (.refl _)
    have w3 := walk_chain_path F.qChain F.qCard F.subQ (Nat.zero_le j) (by omega)
    have hgu : E (g j) u = true := (F.outW j (by omega) u hu).1.symm.trans hju
    have w4 : Walk E V (g j) (f r) 2 :=
      .step (F.subW hu) hgu (.step (F.subP (F.fMem hr)) hur (.refl _))
    have w12 := walk_trans w1 w2
    have w123 := walk_trans w12 w3
    have wfull := walk_trans w123 w4
    exact free (f r) ((m - 1 - r + 1 + (j - 0)) + 2) (by omega) (by omega) wfull

/-- **All-Odd-`q` Direct Module / Uniform-Entry Kill via `ForwardMerge.NativeMergePays`:**
for EVERY odd `q = 2 * m - 1` (`2 ≤ m`), if `outN E W (f j) ⊆ W_in^{all}` for every `j < m - 1`
(in particular, for EVERY module 3-petal flower!) and `¬SmallRow q E V`, then
`ForwardMerge.NativeMergePays q D V` fires directly on `U = W` (with ZERO `U₁`-flat or `Sat` assumptions). -/
theorem no_module_native_merge (F : ThreePetal q m E V P Q H W f g h)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (huni : ∀ j < m - 1, ∀ u ∈ outN E W (f j), ∀ r < m, E (f r) u = true) :
    NativeMergePays q D V := by
  apply F.native_merge_of_safe_outW hsub free small bad
  intro j hj u hu
  have huW := (mem_outN.mp hu).1
  refine mem_filter.mpr ⟨F.subW huW, fun x hx => ?_⟩
  by_contra hxW
  obtain ⟨_, k, hk, walk⟩ := mem_ball.mp hx
  obtain ⟨l, hlk, v, hvW, p, hpVW, wW, hvp⟩ := first_exit_from_W walk huW hxW
  obtain ⟨r, hr, hvfr⟩ := F.petal_inW_index hvW hpVW hvp
  have hru : E (f r) u = true := huni j hj u hu r hr
  have wcyc : Walk E V (f r) (f r) (l + 2) :=
    .step (F.subW huW) hru (walk_trans (wW.mono F.subW) (.step (F.subP (F.fMem hr)) hvfr (.refl _)))
  exact free (f r) (l + 2) (by omega) (by omega) wcyc

/-- The subgraph of `E` obtained by deleting all `W → W` arcs entering non-uniform exit vertices
(`W_out \ W_out^{all}`). -/
def withoutNonuniformExitWArcs (_F : ThreePetal q m E V P Q H W f g h) : CH.Digraph :=
  deleteWArcs E W (fun _ v =>
    decide (∃ r ∈ range m, E v (f r) = true) && decide (∃ s ∈ range m, E v (f s) = false))

/-- **All-Odd-`q` Non-Uniform Exit Arc Criticality (`ForwardMerge.NativeMergePays` Exit):**
for EVERY odd `q = 2 * m - 1` (`2 ≤ m`), if `J := F.withoutNonuniformExitWArcs` still satisfies
`¬SmallRow q J V`, then `ForwardMerge.NativeMergePays q D V` fires directly on `(J, U = W)`! -/
theorem nonuniform_exit_critical_native_merge (F : ThreePetal q m E V P Q H W f g h)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (badJ : ¬SmallRow q F.withoutNonuniformExitWArcs V) :
    NativeMergePays q D V := by
  let cut : ℕ → ℕ → Bool := fun _ v =>
    decide (∃ r ∈ range m, E v (f r) = true) && decide (∃ s ∈ range m, E v (f s) = false)
  let J : CH.Digraph := F.withoutNonuniformExitWArcs
  have hJ_sub_E : ∀ u v, J u v = true → E u v = true := by
    intro u v huv
    dsimp only [J, withoutNonuniformExitWArcs, deleteWArcs] at huv
    split_ifs at huv
    exact huv
  have hJ_sub_D : ∀ u v, J u v = true → D u v = true := fun u v h => hsub u v (hJ_sub_E u v h)
  have FJ : ThreePetal q m J V P Q H W f g h := F.delete_W_arcs cut
  have freeJ : QFree J V q := qfree_sub hJ_sub_E free
  apply FJ.native_merge_of_safe_outW hJ_sub_D freeJ small badJ
  intro j hj u hu
  have huW := (mem_outN.mp hu).1
  have hfju : E (f j) u = true := hJ_sub_E _ _ (mem_outN.mp hu).2
  refine mem_filter.mpr ⟨F.subW huW, fun x hx => ?_⟩
  by_contra hxW
  obtain ⟨_, k, hk, walk⟩ := mem_ball.mp hx
  obtain ⟨l, hlk, v, hvW, p, hpVW, wW, hvp⟩ := first_exit_from_W walk huW hxW
  obtain ⟨r, hr, hvfr⟩ := F.petal_inW_index hvW hpVW (hJ_sub_E _ _ hvp)
  cases l with
  | zero =>
    cases wW
    exact F.outW_disjoint_inW free hj hr huW hfju hvfr
  | succ l' =>
    obtain ⟨vprev, hvprevW, _, hvprev_v⟩ := peel_last_walk wW huW
    have hall : ∀ s < m, E v (f s) = true := by
      intro s hs
      cases hvs : E v (f s)
      · have hcut : cut vprev v = true := by
          simp only [cut, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨r, mem_range.mpr hr, hvfr⟩, ⟨s, mem_range.mpr hs, hvs⟩⟩
        dsimp only [J, withoutNonuniformExitWArcs, deleteWArcs] at hvprev_v
        rw [ite_eq_left ⟨hvprevW, hvW, hcut⟩] at hvprev_v
        exact Bool.noConfusion hvprev_v
      · rfl
    have hvfj : E v (f j) = true := hall j (by omega)
    have wE : Walk E V u v (l' + 1) := (walk_sub_graph hJ_sub_E wW).mono F.subW
    let wstep : Walk E V v (f j) 1 := .step (F.subP (F.fMem (by omega))) hvfj (.refl _)
    let wcyc := Walk.step (F.subW huW) hfju (walk_trans wE wstep)
    exact free (f j) _ (by omega) (by omega) wcyc

/-- **All-Odd-`q` Corollary:** under `QFree D V q` and `SmallerSmallRow q V.card`,
deleting non-uniform exit arcs inside `W` unconditionally restores `SmallRow q _ V`! -/
theorem smallRow_without_nonuniform_exit_W_arcs (F : ThreePetal q m E V P Q H W f g h)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card) :
    SmallRow q F.withoutNonuniformExitWArcs V := by
  by_contra badJ
  have hq2 : 2 ≤ q := by have := F.hq_ge_three; omega
  exact ForwardMerge.no_native_merge hq2 freeD small
    (F.nonuniform_exit_critical_native_merge hsub (qfree_sub hsub freeD) small badJ)

/-! ### Section 4: Sharp `q = 3` (`m = 2`) Asymmetric Bridge Criticality & Weight Windows -/

/-- At `q = 3, m = 2`, delete ONLY the asymmetric bridge arcs `(U₀ \ U₁) → (V₁ \ V₀)` inside `W`. -/
def withoutAsymBridges (E : CH.Digraph) (W : Finset ℕ) (f : ℕ → ℕ) : CH.Digraph :=
  deleteWArcs E W (fun u v => E (f 0) u && !E (f 1) u && E v (f 1) && !E v (f 0))

/-- **Sharp `q = 3` Bridge Criticality (`ForwardMerge.NativeMergePays` Exit):**
deleting ONLY the asymmetric bridge arcs `(U₀ \ U₁) → (V₁ \ V₀)` inside `W` gives a subgraph `J`
such that `¬SmallRow 3 J V → ForwardMerge.NativeMergePays 3 D V`! -/
theorem q3_bridge_critical_native_merge (F : ThreePetal 3 2 E V P Q H W f g h)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (badJ : ¬SmallRow 3 (withoutAsymBridges E W f) V) :
    NativeMergePays 3 D V := by
  let cut : ℕ → ℕ → Bool := fun u v => E (f 0) u && !E (f 1) u && E v (f 1) && !E v (f 0)
  let J : CH.Digraph := withoutAsymBridges E W f
  have hJ_sub_E : ∀ u v, J u v = true → E u v = true := by
    intro u v huv
    dsimp only [J, withoutAsymBridges, deleteWArcs] at huv
    split_ifs at huv
    exact huv
  have hJ_sub_D : ∀ u v, J u v = true → D u v = true := fun u v h => hsub u v (hJ_sub_E u v h)
  have FJ : ThreePetal 3 2 J V P Q H W f g h := F.delete_W_arcs cut
  have freeJ : QFree J V 3 := qfree_sub hJ_sub_E free
  apply FJ.native_merge_of_safe_outW hJ_sub_D freeJ small badJ
  intro j hj u hu
  have hj0 : j = 0 := by omega
  subst hj0
  have huW := (mem_outN.mp hu).1
  have hf0u : E (f 0) u = true := hJ_sub_E _ _ (mem_outN.mp hu).2
  refine mem_filter.mpr ⟨F.subW huW, fun x hx => ?_⟩
  by_contra hxW
  obtain ⟨_, k, hk, walk⟩ := mem_ball.mp hx
  obtain ⟨l, hlk, v, hvW, p, hpVW, wW, hvp⟩ := first_exit_from_W walk huW hxW
  obtain ⟨r, hr, hvfr⟩ := F.petal_inW_index hvW hpVW (hJ_sub_E _ _ hvp)
  cases l with
  | zero =>
    cases wW
    exact F.outW_disjoint_inW free (by omega) hr huW hf0u hvfr
  | succ l' =>
    have hl0 : l' = 0 := by omega
    subst hl0
    cases wW with
    | step _ huv tail =>
      cases tail
      have huvE : E u v = true := hJ_sub_E _ _ huv
      have hvf0 : E v (f 0) = false := by
        cases h0 : E v (f 0)
        · rfl
        · exact (free (f 0) 3 (by decide) (by omega)
            (.step (F.subW huW) hf0u (.step (F.subW hvW) huvE
              (.step (F.subP (F.fMem (by omega))) h0 (.refl _))))).elim
      have hr1 : r = 1 := by
        by_contra hne
        have hr0 : r = 0 := by omega
        subst hr0
        exact Bool.noConfusion (hvf0.symm.trans hvfr)
      subst hr1
      have hf1u : E (f 1) u = false := by
        cases h1 : E (f 1) u
        · rfl
        · exact (free (f 1) 3 (by decide) (by omega)
            (.step (F.subW huW) h1 (.step (F.subW hvW) huvE
              (.step (F.subP (F.fMem (by omega))) hvfr (.refl _))))).elim
      have hcut : cut u v = true := by simp [cut, hf0u, hf1u, hvfr, hvf0]
      dsimp only [J, withoutAsymBridges, deleteWArcs] at huv
      rw [ite_eq_left ⟨huW, hvW, hcut⟩] at huv
      exact Bool.noConfusion huv

/-- **Sharp `q = 3` Bridge Criticality Corollary:**
under `QFree D V 3` and `SmallerSmallRow 3 V.card`, deleting ONLY `(U₀ \ U₁) → (V₁ \ V₀)`
unconditionally restores `SmallRow 3 _ V`! -/
theorem q3_smallRow_without_bridges (F : ThreePetal 3 2 E V P Q H W f g h)
    {D : CH.Digraph} (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V 3) (small : SmallerSmallRow 3 V.card) :
    SmallRow 3 (withoutAsymBridges E W f) V := by
  by_contra badJ
  exact ForwardMerge.no_native_merge (by decide) freeD small
    (F.q3_bridge_critical_native_merge hsub (qfree_sub hsub freeD) small badJ)

/-- At `q = 3, m = 2`, the set of `u₀`-only exterior vertices with an asymmetric bridge to `v₁`-only. -/
def q3BridgeTails (E : CH.Digraph) (W : Finset ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  W.filter fun u => E (f 0) u = true ∧ E (f 1) u = false ∧
    ∃ v ∈ W, E u v = true ∧ E v (f 1) = true ∧ E v (f 0) = false

private lemma q3_outW_no_petal_arc (F : ThreePetal 3 2 E V P Q H W f g h) (free : QFree E V 3)
    {i : ℕ} (hi : i < 2) {u : ℕ} (hu : u ∈ W) (hfiu : E (f i) u = true)
    {p : ℕ} (hp : p ∈ (P ∪ Q) ∪ H) (hup : E u p = true) : False := by
  have hpVW : p ∈ V \ W := mem_sdiff.mpr ⟨F.cover ▸ mem_union_left _ hp,
    disjoint_left.mp F.disj_petals_W hp⟩
  obtain ⟨r, hr, hufr⟩ := F.petal_inW_index hu hpVW hup
  by_cases hi0 : i = 0
  · subst hi0; exact F.outW_disjoint_inW free (by omega) hr hu hfiu hufr
  · have hi1 : i = 1 := by omega
    subst hi1
    by_cases hr1 : r = 1
    · subst hr1
      exact free (f 1) 2 (by decide) (by omega)
        (.step (F.subW hu) hfiu (.step (F.subP (F.fMem (by omega))) hufr (.refl _)))
    · have hr0 : r = 0 := by omega
      subst hr0
      have hf01 : E (f 0) (f 1) = true :=
        (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mpr rfl
      exact free (f 0) 3 (by decide) (by omega)
        (.step (F.subP (F.fMem (by omega))) hf01
          (.step (F.subW hu) hfiu (.step (F.subP (F.fMem (by omega))) hufr (.refl _))))

private lemma q3_outW_subset_interior_drop_layer (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) {i : ℕ} (hi : i < 2) :
    outN E W (f i) ⊆ interior E V (V \ {f i, g i, h i}) 2 := by
  intro u hu
  have huW := (mem_outN.mp hu).1
  have hfiu := (mem_outN.mp hu).2
  refine mem_filter.mpr ⟨F.subW huW, fun x hx => ?_⟩
  obtain ⟨hxV, k, hk, walk⟩ := mem_ball.mp hx
  refine mem_sdiff.mpr ⟨hxV, fun hxK => ?_⟩
  have hxPQH : x ∈ (P ∪ Q) ∪ H := by
    simp only [mem_insert, mem_singleton] at hxK
    rcases hxK with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (F.fMem hi))
    · exact mem_union_left _ (mem_union_right _ (F.gMem hi))
    · exact mem_union_right _ (F.hMem hi)
  have hxf_eq : ∀ y ∈ W, E y x = true → E y (f i) = true := by
    intro y hy hyx
    simp only [mem_insert, mem_singleton] at hxK
    rcases hxK with rfl | rfl | rfl
    · exact hyx
    · exact (F.inW i hi y hy).1.trans hyx
    · exact (F.inW i hi y hy).1.trans ((F.inW i hi y hy).2.trans hyx)
  cases walk with
  | refl => exact disjoint_left.mp F.disj_petals_W hxPQH huW
  | @step _ y _ l hyV huy tail =>
    cases tail with
    | refl => exact F.q3_outW_no_petal_arc free hi huW hfiu hxPQH huy
    | @step _ z _ l' hzV hyz tail' =>
      cases tail' with
      | refl =>
        have hyW : y ∈ W := by
          rw [← F.cover] at hyV
          rcases mem_union.mp hyV with hyPQH | hyW
          · exact (F.q3_outW_no_petal_arc free hi huW hfiu hyPQH huy).elim
          · exact hyW
        have hyfi : E y (f i) = true := hxf_eq y hyW hyz
        exact free (f i) 3 (by decide) (by omega)
          (.step (F.subW huW) hfiu (.step (F.subW hyW) huy
            (.step (F.subP (F.fMem hi)) hyfi (.refl _))))
      | step _ _ _ => omega

private lemma q3_layer_card (F : ThreePetal 3 2 E V P Q H W f g h) {i : ℕ} (hi : i < 2) :
    ({f i, g i, h i} : Finset ℕ) ⊆ V ∧ ({f i, g i, h i} : Finset ℕ).card = 3 := by
  have hfg : f i ≠ g i := fun e => disjoint_left.mp F.disjPQ (F.fMem hi) (e ▸ F.gMem hi)
  have hfh : f i ≠ h i := fun e => disjoint_left.mp F.disjPH (F.fMem hi) (e ▸ F.hMem hi)
  have hgh : g i ≠ h i := fun e => disjoint_left.mp F.disjQH (F.gMem hi) (e ▸ F.hMem hi)
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact F.subP (F.fMem hi)
    · exact F.subQ (F.gMem hi)
    · exact F.subH (F.hMem hi)
  · rw [card_insert_of_notMem (by simp [hfg, hfh]), card_insert_of_notMem (by simp [hgh]),
      card_singleton]

private lemma q3_layer_mass (F : ThreePetal 3 2 E V P Q H W f g h) {w : ℕ → ℚ}
    (hsym : ∀ i < 2, w (g i) = w (f i) ∧ w (h i) = w (f i)) {i : ℕ} (hi : i < 2) :
    mass (V \ {f i, g i, h i}) w = mass V w - 3 * w (f i) := by
  have hfg : f i ≠ g i := fun e => disjoint_left.mp F.disjPQ (F.fMem hi) (e ▸ F.gMem hi)
  have hfh : f i ≠ h i := fun e => disjoint_left.mp F.disjPH (F.fMem hi) (e ▸ F.hMem hi)
  have hgh : g i ≠ h i := fun e => disjoint_left.mp F.disjQH (F.gMem hi) (e ▸ F.hMem hi)
  have hsub := (F.q3_layer_card hi).1
  have hadd := sum_sdiff hsub (f := w)
  have hK : ∑ x ∈ ({f i, g i, h i} : Finset ℕ), w x = 3 * w (f i) := by
    rw [sum_insert (by simp [hfg, hfh]), sum_insert (by simp [hgh]), sum_singleton,
      (hsym i hi).1, (hsym i hi).2]; ring
  change mass (V \ {f i, g i, h i}) w + ∑ x ∈ ({f i, g i, h i} : Finset ℕ), w x = mass V w at hadd
  linarith

/-- **Sharp `q = 3` Unconditional Petal Weight Window & Bridge Tail Mass Floor:**
for ANY `QFree 3` 3-petal flower with `SmallerSmallRow 3 V.card` and ANY 3-petal-symmetric
positive strict row weighting `w` on `V` (even WITH asymmetric bridges!):
1. `2 * w (f 0) < 3 * w (f 1)` (from `U = V \ {f 0, g 0, h 0}`),
2. `w (f 1) < 3 * w (f 0)` (from `U = V \ {f 1, g 1, h 1}`),
3. `2 * w (f 0) < 3 * mass (q3BridgeTails E W f) w` (from `U = W`). -/
theorem q3_petal_ratio_window (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card) {w : ℕ → ℚ}
    (hsym : ∀ i < 2, w (g i) = w (f i) ∧ w (h i) = w (f i))
    (hpos : ∀ u ∈ V, 0 < w u)
    (hstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u) :
    2 * w (f 0) < 3 * w (f 1) ∧
    w (f 1) < 3 * w (f 0) ∧
    2 * w (f 0) < 3 * mass (q3BridgeTails E W f) w := by
  have hheavy0 : mass W w < (3 : ℚ) * mass (outN E W (f 0)) w := by
    obtain ⟨j, hj, hh⟩ := F.exists_heavy_petal_outW hsym hpos hstrict
    have : j = 0 := by omega
    subst this; exact hh
  have hWlive : W.Nonempty := F.nonempty_W_of_heavy hheavy0
  have hrow0 : WeightedSD.row 3 E V w (f 0) = w (f 0) + 3 * w (f 1) + 3 * mass (outN E W (f 0)) w := by
    simpa using F.row_f_interior w (by omega : 0 < 2 - 1)
  have hrow1 : WeightedSD.row 3 E V w (f 1) = w (f 1) + 6 * w (f 0) + 3 * mass (outN E W (f 1)) w := by
    rw [WeightedSD.row, F.outW_V_split, chain_outW_self F.pChain F.pCard w (by omega : 1 < 2),
      bridge_outW F.qChain F.qCard (by omega) F.pqArc w (by omega : 1 < 2),
      bridge_outW F.hChain F.hCard (by omega) F.phArc w (by omega : 1 < 2),
      ite_eq_right (by omega : ¬(1 + 1 < 2)), ite_eq_left (by omega : 1 = 2 - 1),
      ite_eq_left (by omega : 1 = 2 - 1), (hsym 0 (by omega)).1, (hsym 0 (by omega)).2, outW_eq_mass]
    norm_num; ring
  have hU_live : ∀ i < 2, (V \ {f i, g i, h i}).Nonempty := by
    intro i hi
    obtain ⟨u, huW⟩ := hWlive
    refine ⟨u, mem_sdiff.mpr ⟨F.subW huW, fun huK => ?_⟩⟩
    simp only [mem_insert, mem_singleton] at huK
    rcases huK with rfl | rfl | rfl
    · exact disjoint_left.mp F.disjPW (F.fMem hi) huW
    · exact disjoint_left.mp F.disjQW (F.gMem hi) huW
    · exact disjoint_left.mp F.disjHW (F.hMem hi) huW
  have hU_room : ∀ i < 2, (V \ {f i, g i, h i}).card + 1 < V.card := by
    intro i hi
    have hc := F.q3_layer_card hi
    have hsd := card_sdiff_add_card_eq_card hc.1
    omega
  have hbud0 : 3 * mass (outN E W (f 0)) w < mass V w - 3 * w (f 0) := by
    have hb := FlatPeelReach.budget (by decide : 2 ≤ 3) free small sdiff_subset
      (hU_room 0 (by omega)) (hU_live 0 (by omega)) hpos hstrict
    rw [F.q3_layer_mass hsym (by omega)] at hb
    have hm := mass_mono (F.q3_outW_subset_interior_drop_layer free (by omega : 0 < 2))
      fun u hu => (hpos u (mem_filter.mp hu).1).le
    have : (3 : ℚ) * mass (outN E W (f 0)) w ≤ (3 : ℚ) * mass (interior E V (V \ {f 0, g 0, h 0}) 2) w :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    norm_num at hb this ⊢; linarith
  have hbud1 : 3 * mass (outN E W (f 1)) w < mass V w - 3 * w (f 1) := by
    have hb := FlatPeelReach.budget (by decide : 2 ≤ 3) free small sdiff_subset
      (hU_room 1 (by omega)) (hU_live 1 (by omega)) hpos hstrict
    rw [F.q3_layer_mass hsym (by omega)] at hb
    have hm := mass_mono (F.q3_outW_subset_interior_drop_layer free (by omega : 1 < 2))
      fun u hu => (hpos u (mem_filter.mp hu).1).le
    have : (3 : ℚ) * mass (outN E W (f 1)) w ≤ (3 : ℚ) * mass (interior E V (V \ {f 1, g 1, h 1}) 2) w :=
      mul_le_mul_of_nonneg_left hm (by norm_num)
    norm_num at hb this ⊢; linarith
  have hst0 := hstrict (f 0) (F.subP (F.fMem (by omega)))
  have hst1 := hstrict (f 1) (F.subP (F.fMem (by omega)))
  rw [hrow0] at hst0
  rw [hrow1] at hst1
  have hratio0 : 2 * w (f 0) < 3 * w (f 1) := by linarith
  have hratio1 : w (f 1) < 3 * w (f 0) := by linarith
  -- Part 3: U = W gives 2 * w (f 0) < 3 * mass (q3BridgeTails E W f) w
  have hsafe_sdiff : outN E W (f 0) \ q3BridgeTails E W f ⊆ interior E V W 2 := by
    intro u hu
    have huOut := (mem_sdiff.mp hu).1
    have huNotB := (mem_sdiff.mp hu).2
    have huW := (mem_outN.mp huOut).1
    have hf0u := (mem_outN.mp huOut).2
    refine mem_filter.mpr ⟨F.subW huW, fun x hx => ?_⟩
    by_contra hxW
    obtain ⟨_, k, hk, walk⟩ := mem_ball.mp hx
    obtain ⟨l, hlk, v, hvW, p, hpVW, wW, hvp⟩ := first_exit_from_W walk huW hxW
    obtain ⟨r, hr, hvfr⟩ := F.petal_inW_index hvW hpVW hvp
    cases l with
    | zero =>
      cases wW
      exact F.outW_disjoint_inW free (by omega) hr huW hf0u hvfr
    | succ l' =>
      have hl0 : l' = 0 := by omega
      subst hl0
      cases wW with
      | step _ huv tail =>
        cases tail
        have hvf0 : E v (f 0) = false := by
          cases h0 : E v (f 0)
          · rfl
          · exact (free (f 0) 3 (by decide) (by omega)
              (.step (F.subW huW) hf0u (.step (F.subW hvW) huv
                (.step (F.subP (F.fMem (by omega))) h0 (.refl _))))).elim
        have hr1 : r = 1 := by
          by_contra hne
          have hr0 : r = 0 := by omega
          subst hr0
          exact Bool.noConfusion (hvf0.symm.trans hvfr)
        subst hr1
        have hf1u : E (f 1) u = false := by
          cases h1 : E (f 1) u
          · rfl
          · exact (free (f 1) 3 (by decide) (by omega)
              (.step (F.subW huW) h1 (.step (F.subW hvW) huv
                (.step (F.subP (F.fMem (by omega))) hvfr (.refl _))))).elim
        exact huNotB (mem_filter.mpr ⟨huW, hf0u, hf1u, v, hvW, huv, hvfr, hvf0⟩)
  have hBsub : q3BridgeTails E W f ⊆ outN E W (f 0) := fun u hu =>
    mem_outN.mpr ⟨(mem_filter.mp hu).1, (mem_filter.mp hu).2.1⟩
  have hsplit_out0 :
      mass (outN E W (f 0) \ q3BridgeTails E W f) w + mass (q3BridgeTails E W f) w =
        mass (outN E W (f 0)) w :=
    sum_sdiff hBsub
  have hbudW := FlatPeelReach.budget (by decide : 2 ≤ 3) free small F.subW
    F.card_W_add_one_lt hWlive hpos hstrict
  have hmonoW := mass_mono hsafe_sdiff fun u hu => (hpos u (mem_filter.mp hu).1).le
  have hmassV := F.sym_mass_V hsym
  have hS2 : ∑ r ∈ range 2, w (f r) = w (f 0) + w (f 1) := by
    rw [sum_range_succ, sum_range_one]
  rw [hS2] at hmassV
  have hbridge_bound : 2 * w (f 0) < 3 * mass (q3BridgeTails E W f) w := by
    have h1 : (3 : ℚ) * mass (outN E W (f 0) \ q3BridgeTails E W f) w ≤
        (3 : ℚ) * mass (interior E V W 2) w := mul_le_mul_of_nonneg_left hmonoW (by norm_num)
    norm_num at hbudW h1 ⊢
    linarith
  exact ⟨hratio0, hratio1, hbridge_bound⟩

/-- Dual `q = 3` bridge head set (`v₁`-only vertices receiving an arc from `u₀`-only). -/
def q3BridgeHeads (E : CH.Digraph) (W : Finset ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  W.filter fun v => E v (f 1) = true ∧ E v (f 0) = false ∧
    ∃ u ∈ W, E u v = true ∧ E (f 0) u = true ∧ E (f 1) u = false

/-- **Dual `q = 3` Unconditional Petal Weight Window & Bridge Head Mass Floor**
(obtained in one line from `F.reverse`!). -/
theorem q3_dual_petal_ratio_window (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card) {p : ℕ → ℚ}
    (hsym : ∀ i < 2, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hpos : ∀ u ∈ V, 0 < p u)
    (hstrict : ∀ u ∈ V, mass V p < WeightedSD.col 3 E V p u) :
    2 * p (f 1) < 3 * p (f 0) ∧
    p (f 0) < 3 * p (f 1) ∧
    2 * p (f 1) < 3 * mass (q3BridgeHeads E W f) p := by
  have hsym' : ∀ i < 2, p (g (2 - 1 - i)) = p (f (2 - 1 - i)) ∧
      p (h (2 - 1 - i)) = p (f (2 - 1 - i)) := fun i hi => hsym (2 - 1 - i) (by omega)
  have h := F.reverse.q3_petal_ratio_window free.reverse small hsym' hpos hstrict
  have hB : q3BridgeTails (fun u v => E v u) W (fun i => f (2 - 1 - i)) = q3BridgeHeads E W f := by
    ext v; simp [q3BridgeTails, q3BridgeHeads]
  simpa [hB] using h

/-- **Sharp `q = 3` `U₁`-Flat Ratio Squeeze (`9 * pU (f 0) < 7 * pU (f 1)` without `Sat`!):**
combining `2 * w (f 0) < 3 * w (f 1)` with a symmetric flat column dual `pU` on `U₁ = (P ∪ H) ∪ W`
forces `9 * pU (f 0) < 7 * pU (f 1)` and unconditionally produces a `v₁`-only vertex in `W`
WITHOUT needing `BRsub.Sat`! -/
theorem q3_flat_child_column_squeeze (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card) {w pU : ℕ → ℚ}
    (hwsym : ∀ i < 2, w (g i) = w (f i) ∧ w (h i) = w (f i))
    (hwpos : ∀ u ∈ V, 0 < w u)
    (hwstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u)
    (hpU_sym : ∀ i < 2, pU (h i) = pU (f i))
    (hpU_pos : ∀ u ∈ (P ∪ H) ∪ W, 0 < pU u)
    (hpU_mass : mass ((P ∪ H) ∪ W) pU = 1)
    (hpU_col : ∀ u ∈ (P ∪ H) ∪ W, WeightedSD.col 3 E ((P ∪ H) ∪ W) pU u = 1) :
    9 * pU (f 0) < 7 * pU (f 1) ∧ ∃ v ∈ W, E v (f 1) = true ∧ E v (f 0) = false := by
  have hratio : 2 * w (f 0) < 3 * w (f 1) := (F.q3_petal_ratio_window free small hwsym hwpos hwstrict).1
  -- Extend pU to V by setting pExt (g i) = pU (f i), pExt u = pU u on U₁
  let pExt : ℕ → ℚ := fun u =>
    if u = g 0 then pU (f 0) else if u = g 1 then pU (f 1) else pU u
  have hg01 : g 0 ≠ g 1 := fun e => by
    have := F.qChain.injective (mem_coe.mpr (mem_range.mpr (F.qCard.symm ▸ (by omega : 0 < 2))))
      (mem_coe.mpr (mem_range.mpr (F.qCard.symm ▸ (by omega : 1 < 2)))) e
    omega
  have hpExt_U1 : ∀ u ∈ (P ∪ H) ∪ W, pExt u = pU u := by
    intro u hu
    have hnotQ : u ∉ Q := by
      rcases mem_union.mp hu with hPH | huW
      · rcases mem_union.mp hPH with huP | huH
        · exact disjoint_left.mp F.disjPQ huP
        · exact disjoint_right.mp F.disjQH huH
      · exact disjoint_right.mp F.disjQW huW
    have h0 : u ≠ g 0 := fun e => hnotQ (e ▸ F.gMem (by omega))
    have h1 : u ≠ g 1 := fun e => hnotQ (e ▸ F.gMem (by omega))
    simp [pExt, h0, h1]
  have hpExt_g0 : pExt (g 0) = pU (f 0) := by simp [pExt]
  have hpExt_g1 : pExt (g 1) = pU (f 1) := by simp [pExt, hg01.symm]
  have hpExt_pos : ∀ u ∈ V, 0 < pExt u := by
    intro u hu
    rw [← F.cover] at hu
    rcases mem_union.mp hu with hPQH | huW
    · rcases mem_union.mp hPQH with hPQ | huH
      · rcases mem_union.mp hPQ with huP | huQ
        · rw [hpExt_U1 u (mem_union_left _ (mem_union_left _ huP))]
          exact hpU_pos u (mem_union_left _ (mem_union_left _ huP))
        · obtain ⟨i, hi, rfl⟩ := F.qChain.index huQ
          rw [F.qCard] at hi
          by_cases hi0 : i = 0
          · subst hi0; rw [hpExt_g0]; exact hpU_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
          · have hi1 : i = 1 := by omega
            subst hi1; rw [hpExt_g1]; exact hpU_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
      · rw [hpExt_U1 u (mem_union_left _ (mem_union_right _ huH))]
        exact hpU_pos u (mem_union_left _ (mem_union_right _ huH))
    · rw [hpExt_U1 u (mem_union_right _ huW)]
      exact hpU_pos u (mem_union_right _ huW)
  -- Compute col 3 E V pExt u for every u ∈ V!
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
  have hcol_U1_split : ∀ u : ℕ,
      WeightedSD.inW E ((P ∪ H) ∪ W) pU u = WeightedSD.inW E P pU u + WeightedSD.inW E H pU u + WeightedSD.inW E W pU u := by
    intro u; simp only [WeightedSD.inW, sum_union dPHW, sum_union F.disjPH]
  have hcol_V_split : ∀ u : ℕ,
      WeightedSD.inW E V pExt u = WeightedSD.inW E P pExt u + WeightedSD.inW E Q pExt u + WeightedSD.inW E H pExt u + WeightedSD.inW E W pExt u :=
    fun u => F.sum_V_split (fun v => if E v u = true then pExt v else 0)
  have hin_P : ∀ u, WeightedSD.inW E P pExt u = WeightedSD.inW E P pU u := fun u =>
    sum_congr rfl fun v hv => by rw [hpExt_U1 v (mem_union_left _ (mem_union_left _ hv))]
  have hin_H : ∀ u, WeightedSD.inW E H pExt u = WeightedSD.inW E H pU u := fun u =>
    sum_congr rfl fun v hv => by rw [hpExt_U1 v (mem_union_left _ (mem_union_right _ hv))]
  have hin_W : ∀ u, WeightedSD.inW E W pExt u = WeightedSD.inW E W pU u := fun u =>
    sum_congr rfl fun v hv => by rw [hpExt_U1 v (mem_union_right _ hv)]
  have hin_Q_f0 : WeightedSD.inW E Q pExt (f 0) = pU (f 1) := by
    rw [WeightedSD.inW, sum_petal F.qChain F.qCard]
    rw [sum_range_succ, sum_range_one]
    have h0 : E (g 0) (f 0) = false := by
      cases h : E (g 0) (f 0)
      · rfl
      · have := ((F.qpArc 0 (by omega) 0 (by omega)).mp h).1; omega
    have h1 : E (g 1) (f 0) = true := (F.qpArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
    simp [h0, h1, hpExt_g1]
  have hin_Q_f1 : WeightedSD.inW E Q pExt (f 1) = 0 := by
    rw [WeightedSD.inW, sum_petal F.qChain F.qCard]
    rw [sum_range_succ, sum_range_one]
    have h0 : E (g 0) (f 1) = false := by
      cases h : E (g 0) (f 1)
      · rfl
      · have := ((F.qpArc 0 (by omega) 1 (by omega)).mp h).2; omega
    have h1 : E (g 1) (f 1) = false := by
      cases h : E (g 1) (f 1)
      · rfl
      · have := ((F.qpArc 1 (by omega) 1 (by omega)).mp h).2; omega
    simp [h0, h1]
  have hin_Q_W : ∀ u ∈ W, WeightedSD.inW E Q pExt u = WeightedSD.inW E P pU u := by
    intro u hu
    rw [WeightedSD.inW, WeightedSD.inW, sum_petal F.qChain F.qCard, sum_petal F.pChain F.pCard]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [← (F.outW i hi' u hu).1]
    by_cases hi0 : i = 0
    · subst hi0; rw [hpExt_g0]
    · have hi1 : i = 1 := by omega
      subst hi1; rw [hpExt_g1]
  have hin_P_H_W : ∀ u ∈ W, WeightedSD.inW E H pU u = WeightedSD.inW E P pU u := by
    intro u hu
    rw [WeightedSD.inW, WeightedSD.inW, sum_petal F.hChain F.hCard, sum_petal F.pChain F.pCard]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [← (F.outW i hi' u hu).2, ← (F.outW i hi' u hu).1, hpU_sym i hi']
  -- Evaluate col 3 E V pExt on f 0, f 1, g 0, g 1, h 0, h 1, and W
  have hcol_f0 : WeightedSD.col 3 E V pExt (f 0) = 1 + 3 * pU (f 1) := by
    have hc := hpU_col (f 0) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc
    rw [WeightedSD.col, hcol_V_split, hpExt_U1 _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega)))),
      hin_P, hin_H, hin_W, hin_Q_f0]
    norm_num at hc ⊢; linarith
  have hcol_f1 : WeightedSD.col 3 E V pExt (f 1) = 1 := by
    have hc := hpU_col (f 1) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc
    rw [WeightedSD.col, hcol_V_split, hpExt_U1 _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega)))),
      hin_P, hin_H, hin_W, hin_Q_f1]
    norm_num at hc ⊢; linarith
  have hcol_h0 : WeightedSD.col 3 E V pExt (h 0) = 1 + 3 * pU (f 1) := by
    have hc := hpU_col (h 0) (mem_union_left _ (mem_union_right _ (F.hMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc
    have hin_Q_h0 : WeightedSD.inW E Q pExt (h 0) = pU (f 1) := by
      rw [WeightedSD.inW, sum_petal F.qChain F.qCard, sum_range_succ, sum_range_one]
      have h0 : E (g 0) (h 0) = false := by
        cases h' : E (g 0) (h 0)
        · rfl
        · have := ((F.qhArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have h1 : E (g 1) (h 0) = true := (F.qhArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [h0, h1, hpExt_g1]
    rw [WeightedSD.col, hcol_V_split, hpExt_U1 _ (mem_union_left _ (mem_union_right _ (F.hMem (by omega)))),
      hin_P, hin_H, hin_W, hin_Q_h0]
    norm_num at hc ⊢; linarith
  have hcol_h1 : WeightedSD.col 3 E V pExt (h 1) = 1 := by
    have hc := hpU_col (h 1) (mem_union_left _ (mem_union_right _ (F.hMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc
    have hin_Q_h1 : WeightedSD.inW E Q pExt (h 1) = 0 := by
      rw [WeightedSD.inW, sum_petal F.qChain F.qCard, sum_range_succ, sum_range_one]
      have h0 : E (g 0) (h 1) = false := by
        cases h' : E (g 0) (h 1)
        · rfl
        · have := ((F.qhArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have h1 : E (g 1) (h 1) = false := by
        cases h' : E (g 1) (h 1)
        · rfl
        · have := ((F.qhArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [h0, h1]
    rw [WeightedSD.col, hcol_V_split, hpExt_U1 _ (mem_union_left _ (mem_union_right _ (F.hMem (by omega)))),
      hin_P, hin_H, hin_W, hin_Q_h1]
    norm_num at hc ⊢; linarith
  have hcol_g0 : WeightedSD.col 3 E V pExt (g 0) = 1 + 3 * pU (f 1) := by
    have hc := hpU_col (f 0) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc
    have hP_f0 : WeightedSD.inW E P pU (f 0) = 0 := by
      rw [WeightedSD.inW, sum_petal F.pChain F.pCard, sum_range_succ, sum_range_one]
      have h0 : E (f 0) (f 0) = false := by
        cases h' : E (f 0) (f 0)
        · rfl
        · have := (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      have h1 : E (f 1) (f 0) = false := by
        cases h' : E (f 1) (f 0)
        · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      simp [h0, h1]
    have hH_f0 : WeightedSD.inW E H pU (f 0) = pU (f 1) := by
      rw [WeightedSD.inW, sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one]
      have h0 : E (h 0) (f 0) = false := by
        cases h' : E (h 0) (f 0)
        · rfl
        · have := ((F.hpArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have h1 : E (h 1) (f 0) = true := (F.hpArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [h0, h1, hpU_sym 1 (by omega)]
    have hP_g0 : WeightedSD.inW E P pU (g 0) = pU (f 1) := by
      rw [WeightedSD.inW, sum_petal F.pChain F.pCard, sum_range_succ, sum_range_one]
      have h0 : E (f 0) (g 0) = false := by
        cases h' : E (f 0) (g 0)
        · rfl
        · have := ((F.pqArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have h1 : E (f 1) (g 0) = true := (F.pqArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [h0, h1]
    have hQ_g0 : WeightedSD.inW E Q pExt (g 0) = 0 := by
      rw [WeightedSD.inW, sum_petal F.qChain F.qCard, sum_range_succ, sum_range_one]
      have h0 : E (g 0) (g 0) = false := by
        cases h' : E (g 0) (g 0)
        · rfl
        · have := (F.qChain.edge 0 (F.qCard.symm ▸ (by omega)) 0 (F.qCard.symm ▸ (by omega))).mp h'; omega
      have h1 : E (g 1) (g 0) = false := by
        cases h' : E (g 1) (g 0)
        · rfl
        · have := (F.qChain.edge 1 (F.qCard.symm ▸ (by omega)) 0 (F.qCard.symm ▸ (by omega))).mp h'; omega
      simp [h0, h1]
    have hH_g0 : WeightedSD.inW E H pU (g 0) = pU (f 1) := by
      rw [WeightedSD.inW, sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one]
      have h0 : E (h 0) (g 0) = false := by
        cases h' : E (h 0) (g 0)
        · rfl
        · have := ((F.hqArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have h1 : E (h 1) (g 0) = true := (F.hqArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [h0, h1, hpU_sym 1 (by omega)]
    have hW_g0 : WeightedSD.inW E W pU (g 0) = WeightedSD.inW E W pU (f 0) :=
      sum_congr rfl fun u hu => by rw [← (F.inW 0 (by omega) u hu).1]
    rw [WeightedSD.col, hcol_V_split, hpExt_g0, hin_P, hin_H, hin_W, hP_g0, hQ_g0, hH_g0, hW_g0]
    rw [hP_f0, hH_f0] at hc
    norm_num at hc ⊢; linarith
  have hcol_g1 : WeightedSD.col 3 E V pExt (g 1) = 1 := by
    have hc := hpU_col (f 1) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc
    have hP_f1 : WeightedSD.inW E P pU (f 1) = pU (f 0) := by
      rw [WeightedSD.inW, sum_petal F.pChain F.pCard, sum_range_succ, sum_range_one]
      have h0 : E (f 0) (f 1) = true :=
        (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mpr rfl
      have h1 : E (f 1) (f 1) = false := by
        cases h' : E (f 1) (f 1)
        · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mp h'; omega
      simp [h0, h1]
    have hH_f1 : WeightedSD.inW E H pU (f 1) = 0 := by
      rw [WeightedSD.inW, sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one]
      have h0 : E (h 0) (f 1) = false := by
        cases h' : E (h 0) (f 1)
        · rfl
        · have := ((F.hpArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have h1 : E (h 1) (f 1) = false := by
        cases h' : E (h 1) (f 1)
        · rfl
        · have := ((F.hpArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [h0, h1]
    have hP_g1 : WeightedSD.inW E P pU (g 1) = 0 := by
      rw [WeightedSD.inW, sum_petal F.pChain F.pCard, sum_range_succ, sum_range_one]
      have h0 : E (f 0) (g 1) = false := by
        cases h' : E (f 0) (g 1)
        · rfl
        · have := ((F.pqArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have h1 : E (f 1) (g 1) = false := by
        cases h' : E (f 1) (g 1)
        · rfl
        · have := ((F.pqArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [h0, h1]
    have hQ_g1 : WeightedSD.inW E Q pExt (g 1) = pU (f 0) := by
      rw [WeightedSD.inW, sum_petal F.qChain F.qCard, sum_range_succ, sum_range_one]
      have h0 : E (g 0) (g 1) = true :=
        (F.qChain.edge 0 (F.qCard.symm ▸ (by omega)) 1 (F.qCard.symm ▸ (by omega))).mpr rfl
      have h1 : E (g 1) (g 1) = false := by
        cases h' : E (g 1) (g 1)
        · rfl
        · have := (F.qChain.edge 1 (F.qCard.symm ▸ (by omega)) 1 (F.qCard.symm ▸ (by omega))).mp h'; omega
      simp [h0, h1, hpExt_g0]
    have hH_g1 : WeightedSD.inW E H pU (g 1) = 0 := by
      rw [WeightedSD.inW, sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one]
      have h0 : E (h 0) (g 1) = false := by
        cases h' : E (h 0) (g 1)
        · rfl
        · have := ((F.hqArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have h1 : E (h 1) (g 1) = false := by
        cases h' : E (h 1) (g 1)
        · rfl
        · have := ((F.hqArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [h0, h1]
    have hW_g1 : WeightedSD.inW E W pU (g 1) = WeightedSD.inW E W pU (f 1) :=
      sum_congr rfl fun u hu => by rw [← (F.inW 1 (by omega) u hu).1]
    rw [WeightedSD.col, hcol_V_split, hpExt_g1, hin_P, hin_H, hin_W, hP_g1, hQ_g1, hH_g1, hW_g1]
    rw [hP_f1, hH_f1] at hc
    norm_num at hc ⊢; linarith
  -- Now construct the balanced dual pB: scale P, Q, H by 2/3, keep W at 1!
  -- Wait: simpler! Just use pB u := 2/3 * pExt u on P ∪ Q ∪ H, and pU u on W!
  -- Even simpler: compute ∑_{u ∈ V} pB u * row 3 E V w u = ∑_{u ∈ V} w u * col 3 E V pB u!
  let pB : ℕ → ℚ := fun u => if u ∈ W then pU u else (2 / 3) * pExt u
  have hpB_mass : mass V pB = 1 := by
    simp only [mass, F.sum_V_split]
    have hP : ∑ u ∈ P, pB u = (2 / 3) * ∑ u ∈ P, pU u := by
      rw [mul_sum]
      exact sum_congr rfl fun u hu => by
        simp [pB, disjoint_left.mp F.disjPW hu, hpExt_U1 u (mem_union_left _ (mem_union_left _ hu))]
    have hQ : ∑ u ∈ Q, pB u = (2 / 3) * ∑ u ∈ P, pU u := by
      rw [sum_petal F.qChain F.qCard, sum_petal F.pChain F.pCard, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have hnotW : g i ∉ W := disjoint_left.mp F.disjQW (F.gMem hi')
      simp only [pB, ite_eq_right hnotW]
      by_cases hi0 : i = 0
      · subst hi0; rw [hpExt_g0]
      · have hi1 : i = 1 := by omega
        subst hi1; rw [hpExt_g1]
    have hH : ∑ u ∈ H, pB u = (2 / 3) * ∑ u ∈ P, pU u := by
      rw [sum_petal F.hChain F.hCard, sum_petal F.pChain F.pCard, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have hnotW : h i ∉ W := disjoint_left.mp F.disjHW (F.hMem hi')
      simp only [pB, ite_eq_right hnotW, hpExt_U1 _ (mem_union_left _ (mem_union_right _ (F.hMem hi'))),
        hpU_sym i hi']
    have hW : ∑ u ∈ W, pB u = ∑ u ∈ W, pU u := sum_congr rfl fun u hu => by simp [pB, hu]
    have hU1 : (∑ u ∈ P, pU u) + (∑ u ∈ H, pU u) + (∑ u ∈ W, pU u) = 1 := by
      simpa only [mass, sum_union dPHW, sum_union F.disjPH] using hpU_mass
    have hHP : ∑ u ∈ H, pU u = ∑ u ∈ P, pU u := by
      rw [sum_petal F.hChain F.hCard, sum_petal F.pChain F.pCard]
      exact sum_congr rfl fun i hi => hpU_sym i (mem_range.mp hi)
    rw [hP, hQ, hH, hW]; linarith
  have hpB_pos : ∀ u ∈ V, 0 < pB u := by
    intro u hu
    by_cases huW : u ∈ W
    · simp only [pB, ite_eq_left huW]; exact hpU_pos u (mem_union_right _ huW)
    · simp only [pB, ite_eq_right huW]; linarith [hpExt_pos u hu]
  have hcol_pB_W : ∀ u ∈ W, WeightedSD.col 3 E V pB u = 1 := by
    intro u hu
    have hc := hpU_col u (mem_union_right _ hu)
    rw [WeightedSD.col, hcol_U1_split, hin_P_H_W u hu] at hc
    rw [WeightedSD.col, WeightedSD.inW, F.sum_V_split (fun v => if E v u = true then pB v else 0)]
    have hP : ∑ v ∈ P, (if E v u = true then pB v else 0) = (2 / 3) * WeightedSD.inW E P pU u := by
      rw [WeightedSD.inW, mul_sum]
      exact sum_congr rfl fun v hv => by
        simp only [pB, ite_eq_right (disjoint_left.mp F.disjPW hv),
          hpExt_U1 v (mem_union_left _ (mem_union_left _ hv))]
        split_ifs <;> ring
    have hQ : ∑ v ∈ Q, (if E v u = true then pB v else 0) = (2 / 3) * WeightedSD.inW E P pU u := by
      rw [sum_petal F.qChain F.qCard, WeightedSD.inW, sum_petal F.pChain F.pCard, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simp only [pB, ite_eq_right (disjoint_left.mp F.disjQW (F.gMem hi')), ← (F.outW i hi' u hu).1]
      by_cases hi0 : i = 0
      · subst hi0; rw [hpExt_g0]; split_ifs <;> ring
      · have hi1 : i = 1 := by omega
        subst hi1; rw [hpExt_g1]; split_ifs <;> ring
    have hH : ∑ v ∈ H, (if E v u = true then pB v else 0) = (2 / 3) * WeightedSD.inW E P pU u := by
      rw [sum_petal F.hChain F.hCard, WeightedSD.inW, sum_petal F.pChain F.pCard, mul_sum]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      simp only [pB, ite_eq_right (disjoint_left.mp F.disjHW (F.hMem hi')),
        hpExt_U1 _ (mem_union_left _ (mem_union_right _ (F.hMem hi'))),
        ← (F.outW i hi' u hu).2, ← (F.outW i hi' u hu).1, hpU_sym i hi']
      split_ifs <;> ring
    have hW : ∑ v ∈ W, (if E v u = true then pB v else 0) = WeightedSD.inW E W pU u := by
      rw [WeightedSD.inW]; exact sum_congr rfl fun v hv => by simp [pB, hv]
    simp only [pB, ite_eq_left hu, hP, hQ, hH, hW]
    norm_num at hc ⊢; linarith
  have hcol_pB_petal : ∀ (x : ℕ) (hx : x ∉ W),
      WeightedSD.col 3 E V pB x = WeightedSD.col 3 E V pExt x - (1 / 3) * pExt x - (WeightedSD.inW E P pExt x + WeightedSD.inW E Q pExt x + WeightedSD.inW E H pExt x) := by
    intro x hx
    rw [WeightedSD.col, WeightedSD.col, WeightedSD.inW, F.sum_V_split (fun v => if E v x = true then pB v else 0), hcol_V_split]
    have hP : ∑ v ∈ P, (if E v x = true then pB v else 0) = (2 / 3) * WeightedSD.inW E P pExt x := by
      rw [WeightedSD.inW, mul_sum]; exact sum_congr rfl fun v hv => by
        simp only [pB, ite_eq_right (disjoint_left.mp F.disjPW hv)]; split_ifs <;> ring
    have hQ : ∑ v ∈ Q, (if E v x = true then pB v else 0) = (2 / 3) * WeightedSD.inW E Q pExt x := by
      rw [WeightedSD.inW, mul_sum]; exact sum_congr rfl fun v hv => by
        simp only [pB, ite_eq_right (disjoint_left.mp F.disjQW hv)]; split_ifs <;> ring
    have hH : ∑ v ∈ H, (if E v x = true then pB v else 0) = (2 / 3) * WeightedSD.inW E H pExt x := by
      rw [WeightedSD.inW, mul_sum]; exact sum_congr rfl fun v hv => by
        simp only [pB, ite_eq_right (disjoint_left.mp F.disjHW hv)]; split_ifs <;> ring
    have hW : ∑ v ∈ W, (if E v x = true then pB v else 0) = WeightedSD.inW E W pExt x := by
      rw [WeightedSD.inW]; exact sum_congr rfl fun v hv => by simp [pB, hv, hpExt_U1 v (mem_union_right _ hv)]
    simp only [pB, ite_eq_right hx, hP, hQ, hH, hW]
    norm_num; ring
  have hcol_pB_0 : WeightedSD.col 3 E V pB (f 0) = 1 + pU (f 1) - (1 / 3) * pU (f 0) ∧
      WeightedSD.col 3 E V pB (g 0) = 1 + pU (f 1) - (1 / 3) * pU (f 0) ∧
      WeightedSD.col 3 E V pB (h 0) = 1 + pU (f 1) - (1 / 3) * pU (f 0) := by
    -- Each of f 0, g 0, h 0 has inW_P + inW_Q + inW_H = 2 * pU (f 1), col pExt = 1 + 3 * pU (f 1)
    have h1 : WeightedSD.inW E P pExt (f 0) + WeightedSD.inW E Q pExt (f 0) + WeightedSD.inW E H pExt (f 0) = 2 * pU (f 1) := by
      rw [hin_P, hin_H, hin_Q_f0, WeightedSD.inW, WeightedSD.inW, sum_petal F.pChain F.pCard, sum_petal F.hChain F.hCard,
        sum_range_succ, sum_range_one, sum_range_succ, sum_range_one]
      have h00 : E (f 0) (f 0) = false := by
        cases h' : E (f 0) (f 0)
        · rfl
        · have := (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      have h10 : E (f 1) (f 0) = false := by
        cases h' : E (f 1) (f 0)
        · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      have hh00 : E (h 0) (f 0) = false := by
        cases h' : E (h 0) (f 0)
        · rfl
        · have := ((F.hpArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have hh10 : E (h 1) (f 0) = true := (F.hpArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [h00, h10, hh00, hh10, hpU_sym 1 (by omega)]; ring
    have h2 : WeightedSD.inW E P pExt (g 0) + WeightedSD.inW E Q pExt (g 0) + WeightedSD.inW E H pExt (g 0) = 2 * pU (f 1) := by
      rw [hin_P, hin_H, WeightedSD.inW, WeightedSD.inW, WeightedSD.inW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
        sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_one]
      have a1 : E (f 0) (g 0) = false := by
        cases h' : E (f 0) (g 0)
        · rfl
        · have := ((F.pqArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have a2 : E (f 1) (g 0) = true := (F.pqArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      have a3 : E (g 0) (g 0) = false := by
        cases h' : E (g 0) (g 0)
        · rfl
        · have := (F.qChain.edge 0 (F.qCard.symm ▸ (by omega)) 0 (F.qCard.symm ▸ (by omega))).mp h'; omega
      have a4 : E (g 1) (g 0) = false := by
        cases h' : E (g 1) (g 0)
        · rfl
        · have := (F.qChain.edge 1 (F.qCard.symm ▸ (by omega)) 0 (F.qCard.symm ▸ (by omega))).mp h'; omega
      have a5 : E (h 0) (g 0) = false := by
        cases h' : E (h 0) (g 0)
        · rfl
        · have := ((F.hqArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have a6 : E (h 1) (g 0) = true := (F.hqArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [a1, a2, a3, a4, a5, a6, hpU_sym 1 (by omega)]; ring
    have h3 : WeightedSD.inW E P pExt (h 0) + WeightedSD.inW E Q pExt (h 0) + WeightedSD.inW E H pExt (h 0) = 2 * pU (f 1) := by
      rw [hin_P, hin_H, WeightedSD.inW, WeightedSD.inW, WeightedSD.inW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
        sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_one]
      have a1 : E (f 0) (h 0) = false := by
        cases h' : E (f 0) (h 0)
        · rfl
        · have := ((F.phArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have a2 : E (f 1) (h 0) = true := (F.phArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      have a3 : E (g 0) (h 0) = false := by
        cases h' : E (g 0) (h 0)
        · rfl
        · have := ((F.qhArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have a4 : E (g 1) (h 0) = true := (F.qhArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      have a5 : E (h 0) (h 0) = false := by
        cases h' : E (h 0) (h 0)
        · rfl
        · have := (F.hChain.edge 0 (F.hCard.symm ▸ (by omega)) 0 (F.hCard.symm ▸ (by omega))).mp h'; omega
      have a6 : E (h 1) (h 0) = false := by
        cases h' : E (h 1) (h 0)
        · rfl
        · have := (F.hChain.edge 1 (F.hCard.symm ▸ (by omega)) 0 (F.hCard.symm ▸ (by omega))).mp h'; omega
      simp [a1, a2, a3, a4, a5, a6, hpExt_g1]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hcol_pB_petal _ (disjoint_left.mp F.disjPW (F.fMem (by omega))), hcol_f0, h1,
        hpExt_U1 _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))]; ring
    · rw [hcol_pB_petal _ (disjoint_left.mp F.disjQW (F.gMem (by omega))), hcol_g0, h2, hpExt_g0]; ring
    · rw [hcol_pB_petal _ (disjoint_left.mp F.disjHW (F.hMem (by omega))), hcol_h0, h3,
        hpExt_U1 _ (mem_union_left _ (mem_union_right _ (F.hMem (by omega)))), hpU_sym 0 (by omega)]; ring
  have hcol_pB_1 : WeightedSD.col 3 E V pB (f 1) = 1 - pU (f 0) - (1 / 3) * pU (f 1) ∧
      WeightedSD.col 3 E V pB (g 1) = 1 - pU (f 0) - (1 / 3) * pU (f 1) ∧
      WeightedSD.col 3 E V pB (h 1) = 1 - pU (f 0) - (1 / 3) * pU (f 1) := by
    have h1 : WeightedSD.inW E P pExt (f 1) + WeightedSD.inW E Q pExt (f 1) + WeightedSD.inW E H pExt (f 1) = pU (f 0) := by
      rw [hin_P, hin_H, hin_Q_f1, WeightedSD.inW, WeightedSD.inW, sum_petal F.pChain F.pCard, sum_petal F.hChain F.hCard,
        sum_range_succ, sum_range_one, sum_range_succ, sum_range_one]
      have a1 : E (f 0) (f 1) = true :=
        (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mpr rfl
      have a2 : E (f 1) (f 1) = false := by
        cases h' : E (f 1) (f 1)
        · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mp h'; omega
      have a3 : E (h 0) (f 1) = false := by
        cases h' : E (h 0) (f 1)
        · rfl
        · have := ((F.hpArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a4 : E (h 1) (f 1) = false := by
        cases h' : E (h 1) (f 1)
        · rfl
        · have := ((F.hpArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [a1, a2, a3, a4]
    have h2 : WeightedSD.inW E P pExt (g 1) + WeightedSD.inW E Q pExt (g 1) + WeightedSD.inW E H pExt (g 1) = pU (f 0) := by
      rw [hin_P, hin_H, WeightedSD.inW, WeightedSD.inW, WeightedSD.inW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
        sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_one]
      have a1 : E (f 0) (g 1) = false := by
        cases h' : E (f 0) (g 1)
        · rfl
        · have := ((F.pqArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a2 : E (f 1) (g 1) = false := by
        cases h' : E (f 1) (g 1)
        · rfl
        · have := ((F.pqArc 1 (by omega) 1 (by omega)).mp h').2; omega
      have a3 : E (g 0) (g 1) = true :=
        (F.qChain.edge 0 (F.qCard.symm ▸ (by omega)) 1 (F.qCard.symm ▸ (by omega))).mpr rfl
      have a4 : E (g 1) (g 1) = false := by
        cases h' : E (g 1) (g 1)
        · rfl
        · have := (F.qChain.edge 1 (F.qCard.symm ▸ (by omega)) 1 (F.qCard.symm ▸ (by omega))).mp h'; omega
      have a5 : E (h 0) (g 1) = false := by
        cases h' : E (h 0) (g 1)
        · rfl
        · have := ((F.hqArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a6 : E (h 1) (g 1) = false := by
        cases h' : E (h 1) (g 1)
        · rfl
        · have := ((F.hqArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [a1, a2, a3, a4, a5, a6, hpExt_g0]
    have h3 : WeightedSD.inW E P pExt (h 1) + WeightedSD.inW E Q pExt (h 1) + WeightedSD.inW E H pExt (h 1) = pU (f 0) := by
      rw [hin_P, hin_H, WeightedSD.inW, WeightedSD.inW, WeightedSD.inW, sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard,
        sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one,
        sum_range_succ, sum_range_one]
      have a1 : E (f 0) (h 1) = false := by
        cases h' : E (f 0) (h 1)
        · rfl
        · have := ((F.phArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a2 : E (f 1) (h 1) = false := by
        cases h' : E (f 1) (h 1)
        · rfl
        · have := ((F.phArc 1 (by omega) 1 (by omega)).mp h').2; omega
      have a3 : E (g 0) (h 1) = false := by
        cases h' : E (g 0) (h 1)
        · rfl
        · have := ((F.qhArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a4 : E (g 1) (h 1) = false := by
        cases h' : E (g 1) (h 1)
        · rfl
        · have := ((F.qhArc 1 (by omega) 1 (by omega)).mp h').2; omega
      have a5 : E (h 0) (h 1) = true :=
        (F.hChain.edge 0 (F.hCard.symm ▸ (by omega)) 1 (F.hCard.symm ▸ (by omega))).mpr rfl
      have a6 : E (h 1) (h 1) = false := by
        cases h' : E (h 1) (h 1)
        · rfl
        · have := (F.hChain.edge 1 (F.hCard.symm ▸ (by omega)) 1 (F.hCard.symm ▸ (by omega))).mp h'; omega
      simp [a1, a2, a3, a4, a5, a6, hpU_sym 0 (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcol_pB_petal _ (disjoint_left.mp F.disjPW (F.fMem (by omega))), hcol_f1, h1,
        hpExt_U1 _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))]; ring
    · rw [hcol_pB_petal _ (disjoint_left.mp F.disjQW (F.gMem (by omega))), hcol_g1, h2, hpExt_g1]; ring
    · rw [hcol_pB_petal _ (disjoint_left.mp F.disjHW (F.hMem (by omega))), hcol_h1, h3,
        hpExt_U1 _ (mem_union_left _ (mem_union_right _ (F.hMem (by omega)))), hpU_sym 1 (by omega)]; ring
  -- Pair pB with row 3 E V w > mass V w!
  have hpair_lt : mass V w < ∑ u ∈ V, pB u * WeightedSD.row 3 E V w u := by
    have hVne : V.Nonempty := ⟨f 0, F.subP (F.fMem (by omega))⟩
    have h1 : ∑ u ∈ V, pB u * mass V w < ∑ u ∈ V, pB u * WeightedSD.row 3 E V w u :=
      sum_lt_sum_of_nonempty hVne fun u hu => mul_lt_mul_of_pos_left (hwstrict u hu) (hpB_pos u hu)
    rw [← sum_mul, show ∑ u ∈ V, pB u = mass V pB from rfl, hpB_mass, one_mul] at h1
    exact h1
  have hswap : ∑ u ∈ V, pB u * WeightedSD.row 3 E V w u = ∑ u ∈ V, w u * WeightedSD.col 3 E V pB u := by
    have h1 : ∑ u ∈ V, pB u * WeightedSD.row 3 E V w u =
        (∑ u ∈ V, pB u * w u) + (3 : ℚ) * ∑ u ∈ V, ∑ v ∈ V, if E u v = true then pB u * w v else 0 := by
      simp only [WeightedSD.row, WeightedSD.outW, mul_add, sum_add_distrib]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun u _ => by
        rw [mul_left_comm]; congr 1; rw [mul_sum]
        exact sum_congr rfl fun v _ => by split_ifs <;> ring
    have h2 : ∑ u ∈ V, w u * WeightedSD.col 3 E V pB u =
        (∑ u ∈ V, pB u * w u) + (3 : ℚ) * ∑ v ∈ V, ∑ u ∈ V, if E u v = true then pB u * w v else 0 := by
      simp only [WeightedSD.col, WeightedSD.inW, mul_add, sum_add_distrib]
      congr 1
      · exact sum_congr rfl fun u _ => mul_comm _ _
      · rw [mul_sum]
        exact sum_congr rfl fun v _ => by
          rw [mul_left_comm]; congr 1; rw [mul_sum]
          exact sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [h1, h2, sum_comm]
  rw [hswap] at hpair_lt
  have hrhs : ∑ u ∈ V, w u * WeightedSD.col 3 E V pB u =
      mass V w + w (f 0) * (3 * pU (f 1) - pU (f 0)) - w (f 1) * (pU (f 1) + 3 * pU (f 0)) := by
    rw [F.sum_V_split (fun u => w u * WeightedSD.col 3 E V pB u),
      sum_petal F.pChain F.pCard, sum_petal F.qChain F.qCard, sum_petal F.hChain F.hCard,
      sum_range_succ, sum_range_one, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one,
      hcol_pB_0.1, hcol_pB_0.2.1, hcol_pB_0.2.2, hcol_pB_1.1, hcol_pB_1.2.1, hcol_pB_1.2.2,
      (hwsym 0 (by omega)).1, (hwsym 0 (by omega)).2, (hwsym 1 (by omega)).1, (hwsym 1 (by omega)).2]
    have hWsum : ∑ u ∈ W, w u * WeightedSD.col 3 E V pB u = mass W w := by
      rw [mass]
      exact sum_congr rfl fun u hu => by rw [hcol_pB_W u hu, mul_one]
    rw [hWsum, F.sym_mass_V hwsym, sum_range_succ, sum_range_one]
    ring
  rw [hrhs] at hpair_lt
  have hsur : 0 < w (f 0) * (3 * pU (f 1) - pU (f 0)) - w (f 1) * (pU (f 1) + 3 * pU (f 0)) := by
    linarith
  have hp0 : 0 < pU (f 0) := hpU_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  have hp1 : 0 < pU (f 1) := hpU_pos _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  have hw0 : 0 < w (f 0) := hwpos _ (F.subP (F.fMem (by omega)))
  have hw1 : 0 < w (f 1) := hwpos _ (F.subP (F.fMem (by omega)))
  have hpos_coeff : 0 < 3 * pU (f 1) - pU (f 0) := by
    by_contra! hle
    have h1 : w (f 0) * (3 * pU (f 1) - pU (f 0)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le hle
    have h2 : 0 < w (f 1) * (pU (f 1) + 3 * pU (f 0)) := mul_pos hw1 (by linarith)
    linarith
  have h97 : 9 * pU (f 0) < 7 * pU (f 1) := by
    have h1 : 2 * w (f 0) * (3 * pU (f 1) - pU (f 0)) < 3 * w (f 1) * (3 * pU (f 1) - pU (f 0)) :=
      mul_lt_mul_of_pos_right hratio hpos_coeff
    have h2 : 2 * w (f 1) * (pU (f 1) + 3 * pU (f 0)) < 2 * w (f 0) * (3 * pU (f 1) - pU (f 0)) := by
      linarith
    have h3 : 2 * w (f 1) * (pU (f 1) + 3 * pU (f 0)) < 3 * w (f 1) * (3 * pU (f 1) - pU (f 0)) :=
      h2.trans h1
    have h4 : 0 < w (f 1) * (7 * pU (f 1) - 9 * pU (f 0)) := by linarith
    have h5 : 0 < 7 * pU (f 1) - 9 * pU (f 0) := by
      by_contra! hle
      have := mul_nonpos_of_nonneg_of_nonpos hw1.le hle
      linarith
    linarith
  -- From 9 * pU (f 0) < 7 * pU (f 1), deduce pU (f 0) < pU (f 1), hence ∃ v ∈ W, v₁-only!
  have hv1_exists : ∃ v ∈ W, E v (f 1) = true ∧ E v (f 0) = false := by
    by_contra! hno
    have himp : ∀ v ∈ W, E v (f 1) = true → E v (f 0) = true := by
      intro v hv h1
      cases h0 : E v (f 0)
      · exact (hno v hv h1 h0).elim
      · rfl
    have hc0 := hpU_col (f 0) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    have hc1 := hpU_col (f 1) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    rw [WeightedSD.col, hcol_U1_split] at hc0 hc1
    have hP0 : WeightedSD.inW E P pU (f 0) = 0 := by
      rw [WeightedSD.inW, sum_petal F.pChain F.pCard, sum_range_succ, sum_range_one]
      have a1 : E (f 0) (f 0) = false := by
        cases h' : E (f 0) (f 0)
        · rfl
        · have := (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      have a2 : E (f 1) (f 0) = false := by
        cases h' : E (f 1) (f 0)
        · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      simp [a1, a2]
    have hH0 : WeightedSD.inW E H pU (f 0) = pU (f 1) := by
      rw [WeightedSD.inW, sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one]
      have a1 : E (h 0) (f 0) = false := by
        cases h' : E (h 0) (f 0)
        · rfl
        · have := ((F.hpArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have a2 : E (h 1) (f 0) = true := (F.hpArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp [a1, a2, hpU_sym 1 (by omega)]
    have hP1 : WeightedSD.inW E P pU (f 1) = pU (f 0) := by
      rw [WeightedSD.inW, sum_petal F.pChain F.pCard, sum_range_succ, sum_range_one]
      have a1 : E (f 0) (f 1) = true :=
        (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mpr rfl
      have a2 : E (f 1) (f 1) = false := by
        cases h' : E (f 1) (f 1)
        · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mp h'; omega
      simp [a1, a2]
    have hH1 : WeightedSD.inW E H pU (f 1) = 0 := by
      rw [WeightedSD.inW, sum_petal F.hChain F.hCard, sum_range_succ, sum_range_one]
      have a1 : E (h 0) (f 1) = false := by
        cases h' : E (h 0) (f 1)
        · rfl
        · have := ((F.hpArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a2 : E (h 1) (f 1) = false := by
        cases h' : E (h 1) (f 1)
        · rfl
        · have := ((F.hpArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [a1, a2]
    have hWle : WeightedSD.inW E W pU (f 1) ≤ WeightedSD.inW E W pU (f 0) := by
      apply sum_le_sum
      intro v hv
      by_cases h1 : E v (f 1) = true
      · rw [ite_eq_left h1, ite_eq_left (himp v hv h1)]
      · rw [ite_eq_right h1]; split_ifs
        · exact (hpU_pos v (mem_union_right _ hv)).le
        · exact le_rfl
    rw [hP0, hH0] at hc0
    rw [hP1, hH1] at hc1
    norm_num at hc0 hc1
    linarith
  exact ⟨h97, hv1_exists⟩

/-- **Dual `q = 3` `U₁`-Flat Row Squeeze (`9 * zU (f 1) < 7 * zU (f 0)` without `Sat`!):**
obtained in one line by applying `q3_flat_child_column_squeeze` to `F.reverse`! -/
theorem q3_flat_child_row_squeeze (F : ThreePetal 3 2 E V P Q H W f g h)
    (free : QFree E V 3) (small : SmallerSmallRow 3 V.card) {p zU : ℕ → ℚ}
    (hpsym : ∀ i < 2, p (g i) = p (f i) ∧ p (h i) = p (f i))
    (hppos : ∀ u ∈ V, 0 < p u)
    (hpstrict : ∀ u ∈ V, mass V p < WeightedSD.col 3 E V p u)
    (hzU_sym : ∀ i < 2, zU (h i) = zU (f i))
    (hzU_pos : ∀ u ∈ (P ∪ H) ∪ W, 0 < zU u)
    (hzU_mass : mass ((P ∪ H) ∪ W) zU = 1)
    (hzU_row : ∀ u ∈ (P ∪ H) ∪ W, WeightedSD.row 3 E ((P ∪ H) ∪ W) zU u = 1) :
    9 * zU (f 1) < 7 * zU (f 0) ∧ ∃ u ∈ W, E (f 0) u = true ∧ E (f 1) u = false := by
  have hpsym' : ∀ i < 2, p (g (2 - 1 - i)) = p (f (2 - 1 - i)) ∧
      p (h (2 - 1 - i)) = p (f (2 - 1 - i)) := fun i hi => hpsym (2 - 1 - i) (by omega)
  have hzU_sym' : ∀ i < 2, zU (h (2 - 1 - i)) = zU (f (2 - 1 - i)) := fun i hi =>
    hzU_sym (2 - 1 - i) (by omega)
  simpa using F.reverse.q3_flat_child_column_squeeze free.reverse small
    hpsym' hppos hpstrict hzU_sym' hzU_pos hzU_mass hzU_row

end ThreePetal

#print axioms ThreePetal.reverse
#print axioms ThreePetal.delete_W_arcs
#print axioms ThreePetal.symWeight_row_strict
#print axioms ThreePetal.exists_heavy_petal_outW
#print axioms ThreePetal.native_merge_of_safe_outW
#print axioms ThreePetal.no_module_native_merge
#print axioms ThreePetal.nonuniform_exit_critical_native_merge
#print axioms ThreePetal.smallRow_without_nonuniform_exit_W_arcs
#print axioms ThreePetal.q3_bridge_critical_native_merge
#print axioms ThreePetal.q3_smallRow_without_bridges
#print axioms ThreePetal.q3_petal_ratio_window
#print axioms ThreePetal.q3_dual_petal_ratio_window
#print axioms ThreePetal.q3_flat_child_column_squeeze
#print axioms ThreePetal.q3_flat_child_row_squeeze

end LeanCH.BR.Closure.ThreePetalNativeMerge

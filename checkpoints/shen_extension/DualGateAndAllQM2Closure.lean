import checkpoints.shen_extension.SharedArcPivotGate
import checkpoints.shen_extension.BalancedOffsetAndRatioClosure
import checkpoints.shen_extension.CatalogRuleRegistration

/-!
# Reverse-Edit Dual Pivot Gate, Universal All-`q` `m = 2` Distance-Gap Closure,
# Circulant Induced Descent, and `Trade` Funnel-Tail Zeroing
# (`DualGateAndAllQM2Closure.lean`, Module #42)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of four
structural closure theorems:

1. **Reverse-Edit Dual Pivot Gate (`rev_edit`, `edit_smallCol_of_smaller`):**
   `(fun i j => edit D a T H j i) = edit (fun i j => D j i) a H T`, immediately yielding
   `SmallCol q (edit D a T H) (V.erase a)` (`¬PaidCol`) from `SmallerSmallRow q V.card` across
   all 16 Capstone leaves.
2. **Universal All-`3 ≤ q` `m = 2` Distance Separation & All-`4 ≤ q` Zero-Exit Closure
   (`smallRow_of_proper_outClosed`, `m2_dist_U_Vin`, `m2_q4_no_arc_U_to_Vin`,
   `m2_q4_outClosed_U_smallRow`):**
   On ANY two-layer `P`-periodic orbit `O_P = {a t, b t | t < P}` inside a `QFree E V q`
   digraph (`3 ≤ q`, arbitrary `W`, ZERO `Sat`), `q - 2 ≤ dist_W(U, V_in)` unconditionally;
   for every `4 ≤ q`, `U → V_in = ∅`, and whenever `U → W₀ = ∅` (with `U.Nonempty ∨ W.Nonempty`),
   `SmallRow q E V` holds unconditionally via `smallRow_of_proper_outClosed`.
3. **Exact Order-Preserving Circulant Induced Descent (`circulant_induced_descent`):**
   For every `2 ≤ q` and `2 ≤ d`, deleting the `q`-vertex step-`d` subset
   `{0, d, ..., (q - 1) * d}` from `Z_{q*d+1}(1..d)` is literally isomorphic (via an explicit
   order-preserving bijection) to `Z_{q*(d-1)+1}(1..d-1)`.
4. **`Trade` Funnel-Tail Zeroing Reduction (`trade_funnel_tail_zero_realDual`):**
   Extending any `RealDual q E (V.erase s) 1 p` by `p' s = 0` annihilates every arc leaving `s`
   and automatically satisfies `realCol q E V p' j ≤ 1` for every `j ∈ V.erase s`, reducing full
   `RealDual q E V 1 p'` (hence `SmallRow q E V`) to the single column inequality
   `realCol q E V p' s ≤ 1`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.DualGateAndAllQM2Closure

open Finset BRq2 BRq3 BR45 WeightedSD SharedArcPivotGate
open scoped Classical

/-! ### Section 1: Reverse-Edit Dual Pivot Gate (`rev(edit D a T H) = edit (rev D) a H T`) -/

/-- Graph reversal swaps `T` and `H` in `SharedArcPivotGate.cutMany`. -/
theorem rev_cutMany (D : CH.Digraph) (a : ℕ) (T H : Finset ℕ) :
    (fun i j => cutMany D a T H j i) = cutMany (fun i j => D j i) a H T := by
  funext i j
  by_cases hi : i ∈ H <;> by_cases hj : j ∈ T <;>
    simp [cutMany, hi, hj, Bool.and_comm, Bool.and_left_comm]

/-- Graph reversal swaps `T` and `H` in `SharedArcPivotGate.edit`. -/
theorem rev_edit (D : CH.Digraph) (a : ℕ) (T H : Finset ℕ) :
    (fun i j => edit D a T H j i) = edit (fun i j => D j i) a H T := by
  funext i j
  unfold edit
  rw [congrFun (congrFun (rev_cutMany D a T H) i) j]
  congr 1
  simp [and_comm]

/-- Graph reversal preserves `QFree`. -/
private theorem qfree_rev_graph {q : ℕ} {D : CH.Digraph} {V : Finset ℕ}
    (free : QFree D V q) : QFree (fun i j => D j i) V q := by
  intro i k hpos hlen w
  have revWalk : ∀ {u v m : ℕ}, Walk (fun x y => D y x) V u v m → u ∈ V → Walk D V v u m := by
    intro u v m path hu
    induction path with
    | refl => exact .refl _
    | @step x y z n hy xy tail ih =>
      exact (ih hy).snoc hu xy
  have hiV : i ∈ V := by
    cases w with
    | refl => omega
    | step hy _ tail =>
      have hend : ∀ {u v m : ℕ}, Walk (fun x y => D y x) V u v m → u ∈ V → v ∈ V := by
        intro u v m p hu; induction p with | refl => exact hu | step h _ _ ih => exact ih h
      exact hend tail hy
  exact free i k hpos hlen (revWalk w hiV)

/-- **Dual Pivot-Gate Closure (`edit_smallCol_of_smaller`):**
Whenever `SmallerSmallRow q V.card` holds on a `QFree D V q` digraph, every legal reverse-rectangle
edit `edit D a T H` on `V.erase a` ALSO satisfies `SmallCol q (edit D a T H) (V.erase a)` (i.e.,
`SmallRow` on the reversed edited graph — immediately blocking `PaidCol` across all 16 leaves!). -/
theorem edit_smallCol_of_smaller {q : ℕ} {D : CH.Digraph} {V T H : Finset ℕ}
    (hq : 2 ≤ q) (free : QFree D V q) (small : SmallerSmallRow q V.card)
    {a : ℕ} (av : a ∈ V) (ts : T ⊆ V.erase a) (hs : H ⊆ V.erase a)
    (parents : ∀ t ∈ T, D t a = true) (heads : ∀ h ∈ H, D a h = true)
    (absent : ∀ t ∈ T, ∀ h ∈ H, D t h = false) :
    SmallRow q (fun i j => edit D a T H j i) (V.erase a) := by
  rw [rev_edit]
  have hrev_free : QFree (fun i j => D j i) V q := qfree_rev_graph free
  have hsafe : QFree (edit (fun i j => D j i) a H T) (V.erase a) q :=
    rectangle_safe hq hrev_free av hs ts heads parents (fun h hh t tt => absent t tt h hh)
  exact small _ _ (card_erase_lt_of_mem av) hsafe

/-! ### Section 2: Proper Out-Closed Subset Lemma & Universal All-`q` `m = 2` Distance Gap -/

/-- **Proper Out-Closed Subset Reduction (`smallRow_of_proper_outClosed`):**
If `S ⊂neq V` is a nonempty proper subset with ZERO out-arcs to `V \ S`, then `SmallerSmallRow q V.card`
immediately forces `SmallRow q E V` (for ALL `q`, ALL `V`, ZERO `Sat`!). -/
theorem smallRow_of_proper_outClosed {q : ℕ} {E : CH.Digraph} {V S : Finset ℕ}
    (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hSV : S ⊆ V) (hSneV : S ≠ V) (hSne : S.Nonempty)
    (hout : ∀ u ∈ S, ∀ v ∈ V, E u v = true → v ∈ S) :
    SmallRow q E V := by
  have hSlt : S.card < V.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSV, hSneV⟩)
  have hsrS : SmallRow q E S := small _ _ hSlt (free.mono_set hSV)
  intro w hw_nn _
  by_contra hstrict
  push Not at hstrict
  obtain ⟨u, huS, hrowS⟩ := hsrS w (fun v hv => hw_nn v (hSV hv)) hSne
  have hmass_le : mass S w ≤ mass V w :=
    sum_le_sum_of_subset_of_nonneg hSV (fun v hv _ => hw_nn v hv)
  have hout_eq : outW E S w u = outW E V w u := by
    unfold outW
    refine sum_subset hSV fun v hvV hvS => ?_
    have hno : E u v ≠ true := fun he => hvS (hout u huS v hvV he)
    simp [hno]
  have hrow_eq : WeightedSD.row q E S w u = WeightedSD.row q E V w u := by
    unfold WeightedSD.row; rw [hout_eq]
  have hgt := hstrict u (hSV huS)
  linarith

/-- Out-neighborhood of a two-layer `P`-periodic orbit inside `W`:
`U := {w ∈ W | a 0 → w ∨ b 0 → w}`. -/
def m2OutSet (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ → ℕ) : Finset ℕ :=
  W.filter fun w => E (a 0) w = true ∨ E (b 0) w = true

/-- In-neighborhood of a two-layer `P`-periodic orbit inside `W`:
`V_in := {w ∈ W | w → a 0 ∨ w → b 0}`. -/
def m2InSet (E : CH.Digraph) (W : Finset ℕ) (a b : ℕ → ℕ) : Finset ℕ :=
  W.filter fun w => E w (a 0) = true ∨ E w (b 0) = true

/-- **Universal All-`3 ≤ q` `m = 2` Distance Separation (`m2_dist_U_Vin`):**
On ANY two-layer `P`-periodic orbit (`a t → b t` and each `a t` has an in-neighbor `b s`, with
period-invariant arcs to/from `W`) inside a `QFree E V q` digraph (`3 ≤ q`, arbitrary `|W|`,
ZERO `Sat`), there is NO directed walk in `W` from `U` to `V_in` of length `≤ q - 3`
(so `q - 2 ≤ dist_W(U, V_in)` for ALL `3 ≤ q`!). -/
theorem m2_dist_U_Vin {q P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {a b : ℕ → ℕ}
    (hq : 3 ≤ q) (hP : 1 ≤ P) (free : QFree E V q)
    (haV : ∀ t < P, a t ∈ V) (hbV : ∀ t < P, b t ∈ V) (hWV : W ⊆ V)
    (edge_ab : ∀ t < P, E (a t) (b t) = true)
    (has_ba : ∀ t < P, ∃ s < P, E (b s) (a t) = true)
    (inW_b : ∀ t < P, ∀ u ∈ W, E u (b t) = E u (b 0))
    {u v : ℕ} (hu : u ∈ m2OutSet E W a b) (hv : v ∈ m2InSet E W a b)
    {k : ℕ} (hk : k ≤ q - 3) (walk : Walk E W u v k) : False := by
  have huW : u ∈ W := (mem_filter.mp hu).1
  have huE : E (a 0) u = true ∨ E (b 0) u = true := (mem_filter.mp hu).2
  have hvW : v ∈ W := (mem_filter.mp hv).1
  have hvE : E v (a 0) = true ∨ E v (b 0) = true := (mem_filter.mp hv).2
  have ha0 : a 0 ∈ V := haV 0 (by omega)
  have hb0 : b 0 ∈ V := hbV 0 (by omega)
  have wV : Walk E V u v k := walk.mono hWV
  rcases huE with hau | hbu <;> rcases hvE with hva | hvb
  · -- `a 0 → u ⇝ v → a 0` of length `k + 2 ≤ q - 1`
    exact free (a 0) (k + 2) (by omega) (by omega) (.step (hWV huW) hau (wV.snoc ha0 hva))
  · -- `a 0 → u ⇝ v → b s → a 0` of length `k + 3 ≤ q`
    obtain ⟨s, hsP, hbsa⟩ := has_ba 0 (by omega)
    have hvbs : E v (b s) = true := by rw [inW_b s hsP v hvW]; exact hvb
    exact free (a 0) (k + 3) (by omega) (by omega)
      (.step (hWV huW) hau ((wV.snoc (hbV s hsP) hvbs).snoc ha0 hbsa))
  · -- `b 0 → u ⇝ v → a 0 → b 0` of length `k + 3 ≤ q`
    exact free (b 0) (k + 3) (by omega) (by omega)
      (.step (hWV huW) hbu ((wV.snoc ha0 hva).snoc hb0 (edge_ab 0 (by omega))))
  · -- `b 0 → u ⇝ v → b 0` of length `k + 2 ≤ q - 1`
    exact free (b 0) (k + 2) (by omega) (by omega) (.step (hWV huW) hbu (wV.snoc hb0 hvb))

/-- **Corollary (`m2_U_disjoint_Vin`):** `U ∩ V_in = ∅` for ALL `3 ≤ q`. -/
theorem m2_U_disjoint_Vin {q P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {a b : ℕ → ℕ}
    (hq : 3 ≤ q) (hP : 1 ≤ P) (free : QFree E V q)
    (haV : ∀ t < P, a t ∈ V) (hbV : ∀ t < P, b t ∈ V) (hWV : W ⊆ V)
    (edge_ab : ∀ t < P, E (a t) (b t) = true)
    (has_ba : ∀ t < P, ∃ s < P, E (b s) (a t) = true)
    (inW_b : ∀ t < P, ∀ u ∈ W, E u (b t) = E u (b 0)) :
    Disjoint (m2OutSet E W a b) (m2InSet E W a b) := by
  rw [disjoint_left]
  intro u huU huIn
  exact m2_dist_U_Vin hq hP free haV hbV hWV edge_ab has_ba inW_b huU huIn (k := 0) (by omega) (.refl u)

/-- **Corollary (`m2_q4_no_arc_U_to_Vin`):** For EVERY `4 ≤ q`, `U → V_in` is 100% EMPTY! -/
theorem m2_q4_no_arc_U_to_Vin {q P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {a b : ℕ → ℕ}
    (hq : 4 ≤ q) (hP : 1 ≤ P) (free : QFree E V q)
    (haV : ∀ t < P, a t ∈ V) (hbV : ∀ t < P, b t ∈ V) (hWV : W ⊆ V)
    (edge_ab : ∀ t < P, E (a t) (b t) = true)
    (has_ba : ∀ t < P, ∃ s < P, E (b s) (a t) = true)
    (inW_b : ∀ t < P, ∀ u ∈ W, E u (b t) = E u (b 0))
    {u v : ℕ} (hu : u ∈ m2OutSet E W a b) (hv : v ∈ m2InSet E W a b) :
    E u v = false := by
  refine Bool.eq_false_iff.mpr fun huv => ?_
  have hvW : v ∈ W := (mem_filter.mp hv).1
  exact m2_dist_U_Vin (by omega) hP free haV hbV hWV edge_ab has_ba inW_b hu hv (k := 1) (by omega)
    (.step hvW huv (.refl v))

/-- **Unconditional All-`4 ≤ q`, All-`|W|` Zero-Exit `m = 2` Closure (`m2_q4_outClosed_U_smallRow`):**
For EVERY `4 ≤ q`, EVERY `1 ≤ P`, and EVERY `W` (`|W|` arbitrary, ZERO `Sat`) where `U` sends no
arcs into neutral vertices `W \ (U ∪ V_in)` (e.g., `W₀ = ∅`) and `W.Nonempty`:
`SmallerSmallRow q V.card` unconditionally proves **`SmallRow q E V`**! -/
theorem m2_q4_outClosed_U_smallRow {q P : ℕ} {E : CH.Digraph} {V W : Finset ℕ} {a b : ℕ → ℕ}
    (hq : 4 ≤ q) (hP : 1 ≤ P) (free : QFree E V q) (small : SmallerSmallRow q V.card)
    (hcover : ((range P).image a ∪ (range P).image b) ∪ W = V)
    (ha_not_W : ∀ t < P, a t ∉ W) (hb_not_W : ∀ t < P, b t ∉ W)
    (edge_ab : ∀ t < P, E (a t) (b t) = true)
    (has_ba : ∀ t < P, ∃ s < P, E (b s) (a t) = true)
    (outW_a : ∀ t < P, ∀ u ∈ W, E (a t) u = E (a 0) u)
    (outW_b : ∀ t < P, ∀ u ∈ W, E (b t) u = E (b 0) u)
    (inW_a : ∀ t < P, ∀ u ∈ W, E u (a t) = E u (a 0))
    (inW_b : ∀ t < P, ∀ u ∈ W, E u (b t) = E u (b 0))
    (hWne : W.Nonempty)
    (hnoW0 : ∀ u ∈ m2OutSet E W a b, ∀ w ∈ W,
      w ∉ m2OutSet E W a b → w ∉ m2InSet E W a b → E u w = false) :
    SmallRow q E V := by
  let O := (range P).image a ∪ (range P).image b
  have hOV : O ⊆ V := by rw [← hcover]; exact subset_union_left
  have hWV : W ⊆ V := by rw [← hcover]; exact subset_union_right
  have haV : ∀ t < P, a t ∈ V := fun t ht =>
    hOV (mem_union_left _ (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩))
  have hbV : ∀ t < P, b t ∈ V := fun t ht =>
    hOV (mem_union_right _ (mem_image.mpr ⟨t, mem_range.mpr ht, rfl⟩))
  have hdisj_OW : Disjoint O W := by
    rw [disjoint_left]; intro x hx hxW
    rcases mem_union.mp hx with ha | hb
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp ha; exact ha_not_W t (mem_range.mp ht) hxW
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hb; exact hb_not_W t (mem_range.mp ht) hxW
  let U := m2OutSet E W a b
  by_cases hUne : U.Nonempty
  · -- `U ⊂neq V` is nonempty and out-closed!
    have hUW : U ⊆ W := filter_subset _ _
    have hUV : U ⊆ V := hUW.trans hWV
    have hUneV : U ≠ V := fun h => by
      have ha0U : a 0 ∈ U := h ▸ haV 0 (by omega)
      exact ha_not_W 0 (by omega) (hUW ha0U)
    refine smallRow_of_proper_outClosed free small hUV hUneV hUne fun u huU v hvV huv => ?_
    have huW : u ∈ W := hUW huU
    have hdisjU := m2_U_disjoint_Vin (by omega) hP free haV hbV hWV edge_ab has_ba inW_b
    rw [← hcover] at hvV
    rcases mem_union.mp hvV with hvO | hvW
    · -- `v ∈ O` means `u ∈ V_in`, contradicting `U ∩ V_in = ∅`!
      have huIn : u ∈ m2InSet E W a b := by
        rw [m2InSet, mem_filter]
        refine ⟨huW, ?_⟩
        rcases mem_union.mp hvO with ha | hb
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
          exact Or.inl (by rw [← inW_a t (mem_range.mp ht) u huW]; exact huv)
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
          exact Or.inr (by rw [← inW_b t (mem_range.mp ht) u huW]; exact huv)
      exact False.elim (disjoint_left.mp hdisjU huU huIn)
    · -- `v ∈ W`: cannot be in `V_in` (by `4 ≤ q` zero-arc cut) nor in `W₀` (by `hnoW0`)!
      by_contra hvU
      by_cases hvIn : v ∈ m2InSet E W a b
      · exact Bool.noConfusion ((m2_q4_no_arc_U_to_Vin hq hP free haV hbV hWV edge_ab has_ba inW_b huU hvIn).symm.trans huv)
      · exact Bool.noConfusion ((hnoW0 u huU v hvW hvU hvIn).symm.trans huv)
  · -- `U = ∅`: then `O ⊂neq V` is nonempty and out-closed!
    have hOne : O.Nonempty := ⟨a 0, mem_union_left _ (mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩)⟩
    have hOneV : O ≠ V := fun h => by
      obtain ⟨w, hwW⟩ := hWne
      exact disjoint_left.mp hdisj_OW (h ▸ hWV hwW) hwW
    refine smallRow_of_proper_outClosed free small hOV hOneV hOne fun u huO v hvV huv => ?_
    rw [← hcover] at hvV
    rcases mem_union.mp hvV with hvO | hvW
    · exact hvO
    · exfalso; apply hUne; refine ⟨v, mem_filter.mpr ⟨hvW, ?_⟩⟩
      rcases mem_union.mp huO with ha | hb
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
        exact Or.inl (by rw [← outW_a t (mem_range.mp ht) v hvW]; exact huv)
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hb
        exact Or.inr (by rw [← outW_b t (mem_range.mp ht) v hvW]; exact huv)

/-! ### Section 3: Exact Order-Preserving Circulant Induced Descent (`Z_{q*d+1} \ S ≃ Z_{q*(d-1)+1}`) -/

/-- Circulant digraph `Z_n(1, ..., d)`: arc `i → j` iff `1 ≤ (j + n - i) % n ≤ d` (for `i, j < n`). -/
def circulantD (n d : ℕ) : CH.Digraph := fun i j =>
  decide (i < n ∧ j < n ∧ 1 ≤ (j + n - i) % n ∧ (j + n - i) % n ≤ d)

/-- Order-preserving embedding `Z_{q*(d-1)+1} ↪ Z_{q*d+1} \ {0, d, ..., (q-1)*d}`:
maps `k * (d - 1) + r` (`0 ≤ k < q, 0 ≤ r < d - 1`) to `k * d + (r + 1)` and `q * (d - 1)` to `q * d`. -/
def circulantLift (q d x : ℕ) : ℕ :=
  if x = q * (d - 1) then q * d
  else (x / (d - 1)) * d + (x % (d - 1)) + 1

/-- **Theorem G1-1 (`circulant_induced_descent`):**
For EVERY `2 ≤ q` and EVERY `2 ≤ d`, `circulantLift q d` is a strict order-preserving digraph
isomorphism from `Z_{q*(d-1)+1}(1..d-1)` onto the induced subgraph of `Z_{q*d+1}(1..d)` obtained
by deleting the `q`-vertex step-`d` subset `{0, d, 2*d, ..., (q-1)*d}`! -/
theorem circulant_induced_descent {q d : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) :
    (∀ x < q * (d - 1) + 1, circulantLift q d x < q * d + 1) ∧
    (∀ x < q * (d - 1) + 1, ∀ k < q, circulantLift q d x ≠ k * d) ∧
    (∀ x < q * (d - 1) + 1, ∀ y < q * (d - 1) + 1, x < y → circulantLift q d x < circulantLift q d y) ∧
    (∀ x < q * (d - 1) + 1, ∀ y < q * (d - 1) + 1,
      circulantD (q * d + 1) d (circulantLift q d x) (circulantLift q d y) =
      circulantD (q * (d - 1) + 1) (d - 1) x y) := by
  have hd1 : 0 < d - 1 := by omega
  have hdiv : ∀ x < q * (d - 1), x / (d - 1) < q := fun x hx =>
    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hlift_lt : ∀ x < q * (d - 1) + 1, circulantLift q d x < q * d + 1 := by
    intro x hx; unfold circulantLift
    split_ifs with heq
    · omega
    · have hxq : x / (d - 1) < q := hdiv x (by omega)
      have hxr : x % (d - 1) < d - 1 := Nat.mod_lt x hd1
      have hmul : (x / (d - 1) + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hlift_avoid : ∀ x < q * (d - 1) + 1, ∀ k < q, circulantLift q d x ≠ k * d := by
    intro x hx k hk; unfold circulantLift
    split_ifs with heq
    · intro h; have : q = k := Nat.eq_of_mul_eq_mul_right (by omega : 0 < d) h; omega
    · have hxr : x % (d - 1) < d - 1 := Nat.mod_lt x hd1
      intro h
      have hmod := congrArg (· % d) h
      rw [Nat.mul_mod_left] at hmod
      have hmodL : ((x / (d - 1)) * d + x % (d - 1) + 1) % d = x % (d - 1) + 1 := by
        rw [show (x / (d - 1)) * d + x % (d - 1) + 1 = (x % (d - 1) + 1) + d * (x / (d - 1)) by ring,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hmodL] at hmod; omega
  have hlift_mono : ∀ x < q * (d - 1) + 1, ∀ y < q * (d - 1) + 1, x < y →
      circulantLift q d x < circulantLift q d y := by
    intro x hx y hy hxy; unfold circulantLift
    split_ifs with hx1 hy1 hy1
    · omega
    · omega
    · have hxq : x / (d - 1) < q := hdiv x (by omega)
      have hxr : x % (d - 1) < d - 1 := Nat.mod_lt x hd1
      have hmul : (x / (d - 1) + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    · have hxd : x = (d - 1) * (x / (d - 1)) + x % (d - 1) := (Nat.div_add_mod x (d - 1)).symm
      have hyd : y = (d - 1) * (y / (d - 1)) + y % (d - 1) := (Nat.div_add_mod y (d - 1)).symm
      have hxr : x % (d - 1) < d - 1 := Nat.mod_lt x hd1
      have hyr : y % (d - 1) < d - 1 := Nat.mod_lt y hd1
      by_cases hqeq : x / (d - 1) = y / (d - 1)
      · rw [hqeq] at hxd ⊢; omega
      · have hqlt : x / (d - 1) < y / (d - 1) := by
          by_contra hge
          have hgt : y / (d - 1) + 1 ≤ x / (d - 1) := by omega
          have hmul : (d - 1) * (y / (d - 1) + 1) ≤ (d - 1) * (x / (d - 1)) := Nat.mul_le_mul_left _ hgt
          rw [Nat.mul_add, Nat.mul_one] at hmul; omega
        have hmul : (x / (d - 1) + 1) * d ≤ (y / (d - 1)) * d := Nat.mul_le_mul_right d (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  refine ⟨hlift_lt, hlift_avoid, hlift_mono, ?_⟩
  intro x hx y hy
  set n1 := q * (d - 1) + 1
  set n2 := q * d + 1
  set lx := circulantLift q d x
  set ly := circulantLift q d y
  have hlx : lx < n2 := hlift_lt x hx
  have hly : ly < n2 := hlift_lt y hy
  -- Key counting lemma: for `x < y < n1`, `ly - lx = (y - x) + (y/(d-1) - x/(d-1))`
  -- where the number of skipped multiples `{0, d, ..., (q-1)*d}` in `(lx, ly)` is `y/(d-1) - x/(d-1)`!
  -- Specifically, `lx = x + (x / (d - 1)) + 1` for `x < q*(d-1)` and `q*d = q*(d-1) + q` for `x = q*(d-1)`.
  have hformula : ∀ z < n1, circulantLift q d z = z + (z / (d - 1)) + (if z = q * (d - 1) then 0 else 1) := by
    intro z hz; unfold circulantLift
    split_ifs with heq
    · subst heq
      have hdiv_eq : (q * (d - 1)) / (d - 1) = q := Nat.mul_div_cancel q hd1
      rw [hdiv_eq]
      have hqd : q * (d - 1) + q = q * d := by
        rw [show q * d = q * ((d - 1) + 1) by congr 1; omega, Nat.mul_add, Nat.mul_one]
      omega
    · have hzd : z = (d - 1) * (z / (d - 1)) + z % (d - 1) := (Nat.div_add_mod z (d - 1)).symm
      have hmul : (z / (d - 1)) * d = (d - 1) * (z / (d - 1)) + z / (d - 1) := by
        calc (z / (d - 1)) * d = (z / (d - 1)) * ((d - 1) + 1) := by congr 1; omega
          _ = (d - 1) * (z / (d - 1)) + z / (d - 1) := by ring
      omega
  have hfx : lx = x + (x / (d - 1)) + (if x = q * (d - 1) then 0 else 1) := hformula x hx
  have hfy : ly = y + (y / (d - 1)) + (if y = q * (d - 1) then 0 else 1) := hformula y hy
  -- Helper: cyclic distance `(b + m - a) % m` for `a, b < m`!
  have hcyc : ∀ {m a b : ℕ}, a < m → b < m →
      (b + m - a) % m = if a ≤ b then b - a else b + m - a := by
    intro m a b ha hb
    split_ifs with hle
    · rw [show b + m - a = (b - a) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  unfold circulantD
  simp only [hx, hy, hlx, hly, true_and, decide_eq_decide]
  rw [hcyc hlx hly, hcyc hx hy]
  -- Split into `x = y`, `x < y`, and `y < x`!
  by_cases hxy_eq : x = y
  · subst hxy_eq; simp [lx, ly]
  · by_cases hxy : x < y
    · have hlxy : lx < ly := hlift_mono x hx y hy hxy
      simp only [show x ≤ y by omega, show lx ≤ ly by omega, ↓reduceIte]
      have hqx_le : x / (d - 1) ≤ y / (d - 1) := Nat.div_le_div_right (by omega)
      have hxd : x = (d - 1) * (x / (d - 1)) + x % (d - 1) := (Nat.div_add_mod x (d - 1)).symm
      have hyd : y = (d - 1) * (y / (d - 1)) + y % (d - 1) := (Nat.div_add_mod y (d - 1)).symm
      have hxr : x % (d - 1) < d - 1 := Nat.mod_lt x hd1
      have hyr : y % (d - 1) < d - 1 := Nat.mod_lt y hd1
      have hstep : y - x ≤ d - 1 ↔ y / (d - 1) ≤ x / (d - 1) + 1 ∧
          (y / (d - 1) = x / (d - 1) + 1 → y % (d - 1) ≤ x % (d - 1)) := by
        constructor
        · intro hle
          have h1 : y / (d - 1) ≤ x / (d - 1) + 1 := by
            by_contra hgt
            have h2 : (d - 1) * (x / (d - 1) + 2) ≤ (d - 1) * (y / (d - 1)) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_add] at h2; omega
          refine ⟨h1, fun heq => ?_⟩
          rw [heq, Nat.mul_add, Nat.mul_one] at hyd; omega
        · rintro ⟨h1, h2⟩
          by_cases heq : y / (d - 1) = x / (d - 1)
          · rw [heq] at hyd; omega
          · have h1' : y / (d - 1) = x / (d - 1) + 1 := by omega
            have hr := h2 h1'
            rw [h1', Nat.mul_add, Nat.mul_one] at hyd; omega
      have hq_y : y = q * (d - 1) → y / (d - 1) = q ∧ y % (d - 1) = 0 := fun h => by
        subst h; exact ⟨Nat.mul_div_cancel q hd1, Nat.mul_mod_left q (d - 1)⟩
      have hx_ne : x ≠ q * (d - 1) := by omega
      simp only [hx_ne, ↓reduceIte] at hfx
      by_cases hy_eq : y = q * (d - 1)
      · obtain ⟨hyq, hyr0⟩ := hq_y hy_eq
        simp only [hy_eq, ↓reduceIte] at hfy
        rw [← hy_eq, hyq] at hfy
        have hdiff : ly - lx = (y - x) + (q - x / (d - 1)) - 1 := by omega
        constructor
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          have hxq_ge : x / (d - 1) = q - 1 := by
            by_contra hne
            have hle2 : x / (d - 1) + 2 ≤ q := by
              have := hdiv x (by omega); omega
            have hmul : (d - 1) * (x / (d - 1) + 2) ≤ (d - 1) * q := Nat.mul_le_mul_left _ hle2
            rw [Nat.mul_add] at hmul
            have : y = (d - 1) * q := by rw [hy_eq, mul_comm]
            omega
          have : y = (d - 1) * (q - 1) + (d - 1) := by
            calc y = (d - 1) * q := by rw [hy_eq, mul_comm]
              _ = (d - 1) * ((q - 1) + 1) := by congr 1; omega
              _ = (d - 1) * (q - 1) + (d - 1) := by ring
          rw [hxq_ge] at hxd; omega
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          obtain ⟨h1, _⟩ := hstep.mp hle
          omega
      · simp only [hy_eq, ↓reduceIte] at hfy
        -- `ly - lx = (y - x) + (y/(d-1) - x/(d-1))`
        constructor
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          rw [hstep]
          by_cases hgap : y / (d - 1) ≤ x / (d - 1) + 1
          · refine ⟨hgap, fun heq => ?_⟩
            rw [heq, Nat.mul_add, Nat.mul_one] at hyd; omega
          · have hmul : (d - 1) * (x / (d - 1) + 2) ≤ (d - 1) * (y / (d - 1)) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.mul_add] at hmul; omega
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          obtain ⟨h1, _⟩ := hstep.mp hle
          omega
    · -- `y < x` (wrap-around arc!)
      have hyx : y < x := by omega
      have hlyx : ly < lx := hlift_mono y hy x hx hyx
      simp only [show ¬(x ≤ y) by omega, show ¬(lx ≤ ly) by omega, ↓reduceIte]
      -- Wrap-around distance: `y + n1 - x` vs `ly + n2 - lx`!
      -- Notice `n2 - n1 = q`!
      have hn_diff : n2 = n1 + q := by
        dsimp only [n1, n2]
        rw [show q * d = q * ((d - 1) + 1) by congr 1; omega, Nat.mul_add, Nat.mul_one]; omega
      set qx := x / (d - 1)
      set qy := y / (d - 1)
      have hqy_le : qy ≤ qx := Nat.div_le_div_right (by omega)
      have hxd : x = (d - 1) * qx + x % (d - 1) := (Nat.div_add_mod x (d - 1)).symm
      have hyd : y = (d - 1) * qy + y % (d - 1) := (Nat.div_add_mod y (d - 1)).symm
      have hxr : x % (d - 1) < d - 1 := Nat.mod_lt x hd1
      have hyr : y % (d - 1) < d - 1 := Nat.mod_lt y hd1
      have hy_ne : y ≠ q * (d - 1) := by omega
      simp only [hy_ne, ↓reduceIte] at hfy
      have hqd_n1 : q * (d - 1) = n1 - 1 := by omega
      by_cases hx_eq : x = q * (d - 1)
      · simp only [hx_eq, ↓reduceIte] at hfx
        have hxq : qx = q := by dsimp only [qx]; rw [hx_eq]; exact Nat.mul_div_cancel q hd1
        rw [← hx_eq] at hfx
        change lx = x + qx + 0 at hfx
        change ly = y + qy + 1 at hfy
        have hdist1 : y + n1 - x = y + 1 := by omega
        have hdist2 : ly + n2 - lx = y + qy + 2 := by omega
        rw [hdist1, hdist2]
        constructor
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          by_cases hy0 : qy = 0
          · omega
          · have hqy1 : 1 ≤ qy := Nat.pos_of_ne_zero hy0
            have hmul : (d - 1) * 1 ≤ (d - 1) * qy := Nat.mul_le_mul_left (d - 1) hqy1
            rw [Nat.mul_one] at hmul
            have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
            linarith
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          have hy0 : qy = 0 := Nat.div_eq_of_lt (by omega)
          omega
      · simp only [hx_eq, ↓reduceIte] at hfx
        change lx = x + qx + 1 at hfx
        change ly = y + qy + 1 at hfy
        have hxq : qx < q := hdiv x (by omega)
        have hgap : qx - qy ≤ q - 1 := Nat.sub_le_of_le_add (by have : qx ≤ q - 1 := Nat.le_sub_one_of_lt hxq; linarith)
        have hdist2 : ly + n2 - lx = (y + n1 - x) + (q - (qx - qy)) := by
          have h2 : x ≤ y + n1 := by omega
          have h3 : qx - qy ≤ q := by omega
          have h4 : ly + n2 = ((y + n1 - x) + (q - (qx - qy))) + lx := by
            have ha1 : qy + (qx - qy) = qx := Nat.add_sub_cancel' hqy_le
            have ha2 : (qx - qy) + (q - (qx - qy)) = q := Nat.add_sub_cancel' h3
            have ha3 : x + (y + n1 - x) = y + n1 := Nat.add_sub_cancel' h2
            linarith
          exact Nat.sub_eq_of_eq_add h4
        rw [hdist2]
        constructor
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          have hq1 : 1 ≤ q - (qx - qy) := by
            have h3 : qx - qy ≤ q := by omega
            have ha2 : (qx - qy) + (q - (qx - qy)) = q := Nat.add_sub_cancel' h3
            have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
            linarith
          have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
          linarith
        · rintro ⟨_, hle⟩
          refine ⟨by omega, ?_⟩
          have hdiff_ge : q - 1 ≤ qx - qy := by
            by_contra hlt
            have hle2 : qx ≤ qy + (q - 2) := by
              have ha1 : qy + (qx - qy) = qx := Nat.add_sub_cancel' hqy_le
              have : qx - qy ≤ q - 2 := by omega
              linarith
            have hmul : (d - 1) * qx ≤ (d - 1) * (qy + (q - 2)) :=
              Nat.mul_le_mul_left _ hle2
            rw [Nat.mul_add] at hmul
            have hq2 : (d - 1) * (q - 2) + 2 * (d - 1) = q * (d - 1) := by
              calc (d - 1) * (q - 2) + 2 * (d - 1) = (d - 1) * ((q - 2) + 2) := by ring
                _ = q * (d - 1) := by rw [show q - 2 + 2 = q by omega, mul_comm]
            have hx_le : x + (y + n1 - x) = y + n1 := Nat.add_sub_cancel' (by omega)
            have hn1_eq : n1 = q * (d - 1) + 1 := rfl
            have hyr0 : 0 ≤ y % (d - 1) := Nat.zero_le _
            linarith
          have h3 : qx - qy ≤ q := by omega
          have ha2 : (qx - qy) + (q - (qx - qy)) = q := Nat.add_sub_cancel' h3
          have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
          have hd_eq : d - 1 + 1 = d := Nat.sub_add_cancel (by omega)
          linarith

/-! ### Section 4: `Trade` Funnel-Tail Zeroing Reduction (`p[s] = 0`) -/

/-- Extending a vector `p` by `0` at a vertex `s`. -/
def zeroAt (p : ℕ → ℝ) (s : ℕ) : ℕ → ℝ := fun i => if i = s then 0 else p i

/-- **Theorem G2-3 (`trade_funnel_tail_zero_realDual`):**
Given ANY `RealDual q E (V.erase s) 1 p` on the 1-vertex puncture `V.erase s` (`s ∈ V`), extending
`p` by `p' s = 0` (`zeroAt p s`) annihilates EVERY arc leaving `s` (e.g. all `B_1 → B_0` funnel
cross-arcs!) and automatically satisfies `realCol q E V p' j ≤ 1` for EVERY `j ∈ V.erase s`!
Therefore, bounding the **single column** `realCol q E V p' s ≤ 1` is sufficient to certify
`RealDual q E V 1 p'` (and hence `SmallRow q E V`)! -/
theorem trade_funnel_tail_zero_realDual {q : ℕ} {E : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hsV : s ∈ V) {p : ℕ → ℝ} (hdual : RealDual q E (V.erase s) 1 p)
    (hcol_s : realCol q E V (zeroAt p s) s ≤ 1) :
    RealDual q E V 1 (zeroAt p s) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Nonnegativity on `V`
    intro i hiV
    unfold zeroAt
    by_cases his : i = s
    · simp [his]
    · simp [his, hdual.nonneg i (mem_erase.mpr ⟨his, hiV⟩)]
  · -- Unit mass on `V`
    have hmass : realMass V (zeroAt p s) = realMass (V.erase s) p := by
      unfold realMass
      rw [← add_sum_erase V (zeroAt p s) hsV]
      have h0 : zeroAt p s s = 0 := by simp [zeroAt]
      rw [h0, zero_add]
      refine sum_congr rfl fun i hi => ?_
      simp [zeroAt, (mem_erase.mp hi).1]
    rw [hmass]
    exact hdual.normalized
  · -- Column cap `≤ 1` on every `j ∈ V`
    intro j hjV
    by_cases hjs : j = s
    · exact hjs ▸ hcol_s
    · have hjU : j ∈ V.erase s := mem_erase.mpr ⟨hjs, hjV⟩
      have hcol_eq : realCol q E V (zeroAt p s) j = realCol q E (V.erase s) p j := by
        unfold realCol realInW
        have hself : zeroAt p s j = p j := by simp [zeroAt, hjs]
        rw [hself]
        congr 2
        rw [← add_sum_erase V (fun i => if E i j = true then zeroAt p s i else 0) hsV]
        have hs0 : (if E s j = true then zeroAt p s s else 0) = 0 := by simp [zeroAt]
        rw [hs0, zero_add]
        refine sum_congr rfl fun i hi => ?_
        simp [zeroAt, (mem_erase.mp hi).1]
      rw [hcol_eq]
      exact hdual.columns j hjU

/-! ### Section 5: Axiom Audits -/

ch_catalog_axioms rev_edit
ch_catalog_axioms edit_smallCol_of_smaller
ch_catalog_axioms smallRow_of_proper_outClosed
ch_catalog_axioms m2_dist_U_Vin
ch_catalog_axioms m2_U_disjoint_Vin
ch_catalog_axioms m2_q4_no_arc_U_to_Vin
ch_catalog_axioms m2_q4_outClosed_U_smallRow
ch_catalog_axioms circulant_induced_descent
ch_catalog_axioms trade_funnel_tail_zero_realDual

end LeanCH.BR.Closure.DualGateAndAllQM2Closure

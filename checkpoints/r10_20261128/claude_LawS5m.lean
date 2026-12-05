import checkpoints.laws_external_20261130.results.ext_uniform_far_engine
-- claude: module-path copy of claude_LawS5.lean (the original imports bare oleans).

/-!
# Law S, part 7 (claude, 1 Dec): the general clean-reach engine, the general fan lemma,
and the layer-to-layer step for unit-excess profiles.

Imports checkpoints/laws_external_20261130/results/ext_uniform_far_engine.lean.

* `far_level_pos`, `clean_reach`: the closed-core far engine with the base "no clean vertex of
  `Y (k-1)` within `β - 1`" in place of "a far vertex of a narrow top". Output: a vertex of the core
  `Y (k-1)` without in-core heads (a clean vertex of `L (k-1)` once the core is closed), reached
  within `β - 1`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS5
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar

/-- Base of the clean-reach bound: `pos` (every core vertex reached within `m < β` has an
in-core head) forces `β - m` core vertices above it. -/
theorem far_base_pos {D : CH.Digraph} {V Y : Finset ℕ} {β y : ℕ} {hY : ℕ → ℕ}
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, D a b = true → hY a < hY b)
    (pos : ∀ w ∈ Y, ∀ m, Near D V y m w → m + 1 ≤ β → (outN D V w ∩ Y).Nonempty) :
    ∀ c, ∀ w ∈ Y, ∀ m, Near D V y m w → m + c + 1 = β → c + 1 ≤ (above hY Y w).card := by
  classical
  intro c
  induction c with
  | zero =>
    intro w wY m nw hm
    have := Y_in_le hr (V := V) wY
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega
  | succ c ih =>
    intro w wY m nw hm
    obtain ⟨w', w'Y, nw', -, le⟩ := Y_descend hr wY nw (pos w wY m nw (by omega))
    have := ih w' w'Y (m+1) nw' (by omega)
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega

theorem far_level_pos {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y j : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 1 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (coreFloor : ∀ m, j < m → m ≤ k - 1 →
      (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ))
    (pos : ∀ v ∈ Y (k - 1), ∀ n, Near D V y n v → n + 1 ≤ β → (outN D V v ∩ Y (k - 1)).Nonempty) :
    ∀ i ℓ, ℓ + i = k - 1 → j ≤ ℓ → ∀ v ∈ Y ℓ, ∀ n, Near D V y n v →
      ((β : ℤ) - (n : ℤ) - (i : ℤ) - suffixExcess L r ℓ k ≤ ((above (h ℓ) (Y ℓ) v).card : ℤ)) ∧
      (1 ≤ i → (β : ℤ) - (n : ℤ) - (i : ℤ) - suffixExcess L r ℓ k ≤ ((outN D V v ∩ Y ℓ).card : ℤ)) := by
  classical
  have k1 : 1 ≤ k := by omega
  have base := far_base_pos (hr (k - 1) (by omega) le_rfl) pos
  intro i
  induction i with
  | zero =>
    intro ℓ hℓ hj v vm n nv
    have eℓ : ℓ = k - 1 := by omega
    subst eℓ
    refine ⟨?_, fun h1 => by omega⟩
    rw [suffixExcess_self L r k k1]
    by_cases hn : n + 1 ≤ β
    · have hb := base (β - n - 1) v vm n nv (by omega)
      omega
    · omega
  | succ i ih =>
    intro ℓ hℓ hj v vm n nv
    have hℓ1 : ℓ + 1 + i = k - 1 := by omega
    have hℓlt : ℓ + 1 ≤ k - 1 := by omega
    have hse := suffixExcess_step L r ℓ k hℓlt
    set S := outN D V v ∩ Y (ℓ + 1) with hS
    set F := L (ℓ + 1) \ Y (ℓ + 1) with hF
    -- Bound on `S` from IH at `ℓ + 1` (using `above_count` if `S` nonempty, `coreFloor` if empty)
    have Sbig : (S.card : ℤ) + ((β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k) ≤
        ((Y (ℓ + 1)).card : ℤ) := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]
        have hcf := coreFloor (ℓ + 1) (by omega) hℓlt
        have hkm : (k - (ℓ + 1) : ℕ) = i + 1 := by omega
        rw [hkm] at hcf
        omega
      · by_cases hpos : 0 ≤ (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k
        · set M : ℕ := ((β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k).toNat
          have hMz : (M : ℤ) = (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k :=
            Int.toNat_of_nonneg hpos
          have hac : S.card + M ≤ (Y (ℓ + 1)).card := by
            refine above_count (h := h (ℓ + 1)) inter_subset_right ne ?_
            intro w wm
            have hw := (ih (ℓ + 1) hℓ1 (by omega) w (mem_inter.mp wm).2 (n + 1)
              (nv.next (mem_inter.mp wm).1)).1
            omega
          omega
        · have hle : S.card ≤ (Y (ℓ + 1)).card := card_le_card (inter_subset_right : S ⊆ Y (ℓ + 1))
          omega
    -- Partition `outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F)`; note `|Y (ℓ+1)| + |F| = |L (ℓ+1)|`
    have sp : outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F) := by
      intro z zm
      rcases mem_union.mp (Ycl ℓ hj (by omega) v vm zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · by_cases zY : z ∈ Y (ℓ + 1)
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨zm, zY⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h1, zY⟩))
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ Y ℓ) (S ∪ F)
    have c3 := card_union_le S F
    have hsplit : F.card + (Y (ℓ + 1)).card = (L (ℓ + 1)).card :=
      card_sdiff_add_card_eq_card (YL (ℓ + 1) (by omega) hℓlt)
    have hq := qY ℓ hj (by omega) v vm
    have hin : (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r ℓ k ≤
        ((outN D V v ∩ Y ℓ).card : ℤ) := by
      omega
    have hab := Y_in_le (hr ℓ hj (by omega)) (V := V) vm
    exact ⟨by omega, fun _ => hin⟩

/-- **Clean reach (the general fan engine).** Closed cores `Y ℓ` on `L j … L (k-1)` (acyclic, heads in
`Y ℓ ∪ L (ℓ+1)`, out-degree `≥ r`), Core-Floor at budget `β` for the index `k`, and the triangular range
condition at `j ≤ k - 2`. Then `y ∈ Y j` reaches, within `β - 1`, a vertex of `Y (k-1)` with no head in
`Y (k-1)`. No width condition on any layer. -/
theorem clean_reach {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y j C : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 2 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ) (YV : Y (k - 1) ⊆ V)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (coreFloor : ∀ m, j < m → m ≤ k - 1 →
      (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Y m).card : ℤ))
    (yj : y ∈ Y j)
    (hC : (C : ℤ) ≤ (β : ℤ) - ((k - 1 - j : ℕ) : ℤ) - suffixExcess L r j k)
    (big : 2 * (Y j).card ≤ C * (C + 1)) :
    ∃ v ∈ Y (k-1), Near D V y (β - 1) v ∧ ∀ x ∈ Y (k-1), ¬ D v x = true := by
  classical
  by_contra hno
  push Not at hno
  have pos : ∀ v ∈ Y (k-1), ∀ n, Near D V y n v → n + 1 ≤ β → (outN D V v ∩ Y (k-1)).Nonempty := by
    intro v vm n nv hn
    obtain ⟨x, xm, xa⟩ := hno v vm (nv.mono (by omega))
    exact ⟨x, mem_inter.mpr ⟨mem_outN.mpr ⟨YV xm, xa⟩, xm⟩⟩
  have lv := far_level_pos h (by omega) hr YL Ycl qY coreFloor pos (k - 1 - j) j (by omega) le_rfl
  have td := tri_descent (C := C) (hr j le_rfl (by omega)) (fun v vm n nv => by
    have hlv := (lv v vm n nv).2 (by omega)
    omega) C 0 (by omega) y yj ⟨0, le_rfl, .refl y⟩
  have top := above_card_lt (h := h j) yj
  omega

#print axioms clean_reach


/-! ## Unit-excess BFS prefixes: the layer invariant -/

/-- The closed core of a layer: its non-tails (all heads in the layer or the next one). -/
def coreY (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (ℓ : ℕ) : Finset ℕ :=
  (L ℓ).filter (fun v => outN D V v ⊆ L ℓ ∪ L (ℓ+1))

theorem mem_coreY {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {ℓ x : ℕ} :
    x ∈ coreY D V L ℓ ↔ x ∈ L ℓ ∧ outN D V x ⊆ L ℓ ∪ L (ℓ+1) := mem_filter

/-- BFS layers `L 0 = {u}, L 1, …, L k` of a `q`-free digraph with out-degree `≥ r`; the layers
`L 1 … L (k-1)` have width `r` or `r + 1` (unit excess), the top `L k` has width `≤ r`, slack `≥ 3`. -/
structure UP (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  q3 : r + 3 ≤ q
  kq : k + 1 ≤ q
  k2 : 2 ≤ k
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  lo : ∀ i, 1 ≤ i → i ≤ k - 1 → r ≤ (L i).card
  hi : ∀ i, 1 ≤ i → i ≤ k - 1 → (L i).card ≤ r + 1
  narrow : (L k).card ≤ r
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  pred : ∀ i, 2 ≤ i → i ≤ k → ∀ x ∈ L i, ∃ p ∈ L (i-1), D p x = true
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)

/-- No arc from `L m` into a tail of `L ℓ`. -/
def NoInto (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (ℓ m : ℕ) : Prop :=
  ∀ x ∈ L m, ∀ c ∈ L ℓ, c ∉ coreY D V L ℓ → ¬ D x c = true

/-- **Inv P**: tails of `L ℓ` receive no arc from `L ℓ, …, L P` (only from below). -/
def Inv (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (P : ℕ) : Prop :=
  ∀ ℓ m, 1 ≤ ℓ → ℓ ≤ m → m ≤ P → NoInto D V L ℓ m

/-- **Flo P**: the cores of `L 1 … L P` have at least `r - 1` vertices. -/
def Flo (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (r P : ℕ) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P → r ≤ (coreY D V L ℓ).card + 1

theorem Inv.mono {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {P P' : ℕ}
    (h : Inv D V L P) (le : P' ≤ P) : Inv D V L P' :=
  fun ℓ m a b c => h ℓ m a b (c.trans le)

theorem Flo.mono {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {r P P' : ℕ}
    (h : Flo D V L r P) (le : P' ≤ P) : Flo D V L r P' :=
  fun ℓ a b => h ℓ a (b.trans le)

namespace UP
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem uniq (H : UP D V L q r k u) {i j x : ℕ} (xi : x ∈ L i) (xj : x ∈ L j) : i = j := by
  by_contra h
  exact disjoint_left.mp (H.disj i j h) xi xj

theorem noRoot (H : UP D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := BRq3.walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- A tail of `L ℓ` has a back head in `L 1 … L (ℓ-1)`. -/
theorem tail_back (H : UP D V L q r k u) {ℓ c : ℕ} (l1 : 1 ≤ ℓ) (lk : ℓ ≤ k)
    (cm : c ∈ L ℓ) (ct : c ∉ coreY D V L ℓ) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j < ℓ ∧ w ∈ L j := by
  have ct' : ¬ outN D V c ⊆ L ℓ ∪ L (ℓ+1) := fun h => ct (mem_coreY.mpr ⟨cm, h⟩)
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct'
  obtain ⟨j, jle, wj⟩ := H.step ℓ l1 lk c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot l1 lk cm wo)
    · exact e
  · by_contra hc
    rcases (show j = ℓ ∨ j = ℓ + 1 by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- Under `Inv P` a tail of `L ℓ` (`ℓ ≤ P`) has a back head in a core. -/
theorem back_core (H : UP D V L q r k u) {P ℓ c : ℕ} (inv : Inv D V L P) (l1 : 1 ≤ ℓ)
    (lP : ℓ ≤ P) (Pk : P ≤ k) (cm : c ∈ L ℓ) (ct : c ∉ coreY D V L ℓ) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j < ℓ ∧ w ∈ coreY D V L j := by
  obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back l1 (by omega) cm ct
  refine ⟨w, wo, j, j1, jl, ?_⟩
  by_contra hw
  exact inv j ℓ j1 (by omega) lP c cm w wj hw (mem_outN.mp wo).2

/-- Under `Inv P` the cores of `L 1 … L P` are closed. -/
theorem core_closed (H : UP D V L q r k u) {P ℓ v : ℕ} (inv : Inv D V L P) (l1 : 1 ≤ ℓ)
    (lP : ℓ ≤ P) (vY : v ∈ coreY D V L ℓ) : outN D V v ⊆ coreY D V L ℓ ∪ L (ℓ+1) := by
  obtain ⟨vL, vnt⟩ := mem_coreY.mp vY
  intro x xo
  rcases mem_union.mp (vnt xo) with xL | xL
  · refine mem_union_left _ ?_
    by_contra hx
    exact inv ℓ ℓ l1 le_rfl lP v vL x xL hx (mem_outN.mp xo).2
  · exact mem_union_right _ xL

theorem core_card (H : UP D V L q r k u) {ℓ : ℕ} (l1 : 1 ≤ ℓ) (lk : ℓ ≤ k - 1) :
    (coreY D V L ℓ).card ≤ r + 1 :=
  (card_le_card (filter_subset _ _)).trans (H.hi ℓ l1 lk)

theorem core_rank (H : UP D V L q r k u) :
    ∃ h : ℕ → ℕ → ℕ, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ a ∈ coreY D V L ℓ, ∀ b ∈ coreY D V L ℓ, D a b = true → h ℓ a < h ℓ b := by
  classical
  have ex : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ a ∈ coreY D V L ℓ, ∀ b ∈ coreY D V L ℓ, D a b = true → g a < g b := by
    intro ℓ
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ k - 1
    · have q3 := H.q3
      obtain ⟨g, hg⟩ := exists_rank (D := D) (coreY D V L ℓ)
        (H.free.mono_set ((filter_subset _ _).trans (H.sub ℓ)))
        (by have := H.core_card hl.1 hl.2; omega)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ hl⟩
  choose h hh using ex
  exact ⟨h, hh⟩

/-- Predecessor chains: every `x ∈ L m` is reached from some `b ∈ L ℓ` in exactly `m - ℓ` steps
(`1 ≤ ℓ ≤ m ≤ k`). -/
theorem chain (H : UP D V L q r k u) : ∀ d ℓ m, m = ℓ + d → 1 ≤ ℓ → m ≤ k → ∀ x ∈ L m,
    ∃ b ∈ L ℓ, Walk D V b x d := by
  intro d
  induction d with
  | zero => intro ℓ m e _ _ x xm; subst e; exact ⟨x, xm, .refl x⟩
  | succ d ih =>
    intro ℓ m e l1 mk x xm
    obtain ⟨p, pm, px⟩ := H.pred m (by omega) mk x xm
    obtain ⟨b, bm, wk⟩ := ih ℓ (m-1) (by omega) l1 (by omega) p pm
    exact ⟨b, bm, wk.snoc (H.sub _ xm) px⟩


theorem suffix_nonneg (H : UP D V L q r k u) {m t : ℕ} (tk : t ≤ k) :
    0 ≤ suffixExcess L r m t := by
  unfold suffixExcess
  apply sum_nonneg
  intro i hi
  rw [mem_Icc] at hi
  have := H.lo i (by omega) (by omega)
  omega

theorem suffix_le (H : UP D V L q r k u) {m t : ℕ} (tk : t ≤ k) :
    suffixExcess L r m t ≤ suffixExcess L r 0 k := by
  unfold suffixExcess
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi; rw [mem_Icc] at hi ⊢; omega
  · intro i hi _
    rw [mem_Icc] at hi
    have := H.lo i (by omega) (by omega)
    omega

/-- **Clean reach in a unit-excess prefix.** Under `Inv t`, `Flo t` and the range condition, a core
vertex `y` of `L j` (`1 ≤ j ≤ t ≤ k - 1`) reaches within `r` a core vertex `σ` of `L t` with all heads
in `L (t+1)`; within `r - 1` if `j < t`. -/
theorem reach (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    {t j y : ℕ} (t1 : 1 ≤ t) (tk : t ≤ k - 1) (inv : Inv D V L t) (flo : Flo D V L r t)
    (j1 : 1 ≤ j) (jt : j ≤ t) (yY : y ∈ coreY D V L j) :
    ∃ σ ∈ coreY D V L t, Near D V y (if j < t then r - 1 else r) σ ∧ outN D V σ ⊆ L (t+1) := by
  classical
  have r3 := H.r3; have k2 := H.k2
  have clean : ∀ σ ∈ coreY D V L t, (∀ x ∈ coreY D V L t, ¬ D σ x = true) → outN D V σ ⊆ L (t+1) := by
    intro σ σY sk x xo
    rcases mem_union.mp (H.core_closed inv t1 le_rfl σY xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · exact h1
  obtain ⟨h, hh⟩ := H.core_rank
  rcases eq_or_lt_of_le jt with e | lt
  · subst e
    obtain ⟨σ, σR, nσ, sk⟩ := Rch_sink (P := coreY D V L j) ((filter_subset _ _).trans (H.sub j)) (hh j j1 tk) yY
    refine ⟨σ, Rch_sub σR, ?_, clean σ (Rch_sub σR) sk⟩
    rw [ite_eq_right (lt_irrefl j)]
    refine nσ.mono ?_
    have := card_le_card (Rch_sub (D := D) (P := coreY D V L j) (w := y))
    have := H.core_card j1 tk
    omega
  · obtain ⟨σ, σY, nσ, sk⟩ := clean_reach (L := L) (Y := coreY D V L) (k := t+1) (β := r) (C := C) h
      (by omega)
      (fun ℓ a b => hh ℓ (by omega) (by omega))
      (fun ℓ _ _ => filter_subset _ _)
      (by rw [show t + 1 - 1 = t by omega]; exact (filter_subset _ _).trans (H.sub t))
      (fun ℓ a b v vY => H.core_closed inv (by omega) (by omega) vY)
      (fun ℓ a b v vY => H.quota ℓ (by omega) (by omega) v (filter_subset _ _ vY))
      (by
        intro m a b
        have := H.suffix_nonneg (m := m) (t := t+1) (by omega)
        have := flo m (by omega) (by omega)
        have : 1 ≤ t + 1 - m := by omega
        push_cast
        omega)
      yY
      (by
        have := H.suffix_le (m := j) (t := t+1) (by omega)
        have : t + 1 - 1 - j ≤ k - 2 := by omega
        push_cast at rng ⊢
        omega)
      (by have := H.core_card j1 (by omega); omega)
    rw [show t + 1 - 1 = t by omega] at σY sk
    exact ⟨σ, σY, by rw [ite_eq_left lt]; exact nσ, clean σ σY sk⟩

/-- **The general fan lemma (unit-excess prefixes).** A vertex `c ∈ L P` with a core head `w` in a lower
layer `L j`: under `Inv (P-1)`, `Flo (P-1)` and the range condition, `w` reaches within `r - 1` a clean core
vertex `σ` of `L (P-1)` that misses `c`; hence `L P` has width `r + 1` and `σ` points to all of `L P \ {c}`. -/
theorem fan (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    {P c w j : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1))
    (cm : c ∈ L P) (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jP : j ≤ P - 1) (wY : w ∈ coreY D V L j) :
    ∃ σ ∈ coreY D V L (P-1), Near D V w (r-1) σ ∧ ¬ D σ c = true ∧ (L P).card = r + 1 ∧
      ∀ x ∈ L P, x ≠ c → D σ x = true := by
  classical
  have r3 := H.r3; have q3 := H.q3; have kq := H.kq
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  have wV := (mem_outN.mp wo).1
  obtain ⟨σ, σY, nσ, hσ⟩ : ∃ σ ∈ coreY D V L (P-1), Near D V w (r-1) σ ∧ outN D V σ ⊆ L P := by
    rcases lt_or_eq_of_le jP with lt | e
    · obtain ⟨σ, σY, nσ, hσ⟩ := H.reach rng big (t := P-1) (by omega) (by omega) inv flo j1 (by omega) wY
      rw [ite_eq_left lt] at nσ
      rw [show P - 1 + 1 = P by omega] at hσ
      exact ⟨σ, σY, nσ, hσ⟩
    · subst e
      obtain ⟨h, hh⟩ := H.core_rank
      have hr := hh (P-1) j1 (by omega)
      obtain ⟨p, pm, pc⟩ := H.pred P (by omega) (by omega) c cm
      have pR : p ∉ Rch D (coreY D V L (P-1)) w := by
        intro hp
        obtain ⟨n, hn, wk⟩ := Rch_short hr wY hp
        have := H.core_card (ℓ := P-1) j1 (by omega)
        exact H.free c (n+1+1) (by omega) (by omega)
          (.step wV cw ((wk.mono ((filter_subset _ _).trans (H.sub _))).snoc cV pc))
      have Rsub : Rch D (coreY D V L (P-1)) w ⊆ (L (P-1)).erase p := fun x xm =>
        mem_erase.mpr ⟨fun e => pR (e ▸ xm), filter_subset _ _ (Rch_sub xm)⟩
      have Rc := card_le_card Rsub
      rw [card_erase_of_mem pm] at Rc
      have := H.hi (P-1) j1 (by omega)
      obtain ⟨σ, σR, nσ, sk⟩ := Rch_sink (P := coreY D V L (P-1))
        ((filter_subset _ _).trans (H.sub _)) hr wY
      refine ⟨σ, Rch_sub σR, nσ.mono (by omega), ?_⟩
      intro x xo
      rcases mem_union.mp (H.core_closed inv j1 le_rfl (Rch_sub σR) xo) with h1 | h1
      · exact absurd (mem_outN.mp xo).2 (sk x h1)
      · rwa [show P - 1 + 1 = P by omega] at h1
  obtain ⟨n, hn, wk⟩ := nσ
  have nc : ¬ D σ c = true := fun arc =>
    H.free c (n+1+1) (by omega) (by omega) (.step wV cw (wk.snoc cV arc))
  have sub : outN D V σ ⊆ (L P).erase c := fun x xo =>
    mem_erase.mpr ⟨fun e => nc (e ▸ (mem_outN.mp xo).2), hσ xo⟩
  have qs := H.quota (P-1) (by omega) (by omega) σ (filter_subset _ _ σY)
  have hiP := H.hi P (by omega) Pk
  have c1 := card_le_card sub
  rw [card_erase_of_mem cm] at c1
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem cm]; omega)
  refine ⟨σ, σY, ⟨n, hn, wk⟩, nc, by omega, fun x xm xc => ?_⟩
  have : x ∈ outN D V σ := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
  exact (mem_outN.mp this).2

/-- **(S1) No arc from `L P` into a tail of a lower layer** (needs the zone condition: a wide layer
`L ℓ` lies within `q - r - 1` layers of the top). -/
theorem noLower (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    {P x c ℓ : ℕ} (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1))
    (xm : x ∈ L P) (l1 : 1 ≤ ℓ) (lP : ℓ < P) (cm : c ∈ L ℓ) (ct : c ∉ coreY D V L ℓ)
    (arc : D x c = true) : False := by
  have r3 := H.r3; have q3 := H.q3; have kq := H.kq
  obtain ⟨w, wo, j, j1, jl, wY⟩ := H.back_core inv l1 (by omega) (by omega) cm ct
  obtain ⟨σ, -, ⟨n, hn, wk⟩, nc, wide, fanσ⟩ := H.fan rng big (P := ℓ) (by omega) (by omega)
    (inv.mono (by omega)) (flo.mono (by omega)) cm wo j1 (by omega) wY
  have zn := zone ℓ l1 (by omega) wide
  obtain ⟨b, bm, wkb⟩ := H.chain (P - ℓ) ℓ P (by omega) l1 (by omega) x xm
  have cV := H.sub _ cm
  by_cases bc : b = c
  · subst bc
    exact H.free b (P - ℓ + 1) (by omega) (by omega) (wkb.snoc cV arc)
  have σb := fanσ b bm bc
  exact H.free c ((n + 1 + (P - ℓ)) + 1 + 1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      ((((wk.snoc (H.sub _ bm) σb).append wkb).snoc cV arc)))

/-- **(S2) No arc inside `L P` into a tail of `L P`.** -/
theorem noInW (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    {P x c : ℕ} (P1 : 1 ≤ P) (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1))
    (xm : x ∈ L P) (cm : c ∈ L P) (ct : c ∉ coreY D V L P) (arc : D x c = true) : False := by
  have r3 := H.r3; have q3 := H.q3; have kq := H.kq
  obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back P1 (by omega) cm ct
  have wY : w ∈ coreY D V L j := by
    by_contra hw
    exact H.noLower rng big zone Pk inv flo cm j1 jl wj hw (mem_outN.mp wo).2
  obtain ⟨σ, -, ⟨n, hn, wk⟩, -, -, fanσ⟩ := H.fan rng big (P := P) (by omega) Pk
    inv flo cm wo j1 (by omega) wY
  have cV := H.sub _ cm
  by_cases xc : x = c
  · subst xc; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
  exact H.free c (n + 1 + 1 + 1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      (((wk.snoc (H.sub _ xm) (fanσ x xm xc)).snoc cV arc)))

/-- Tails of `L P` have core back heads (from `noLower`). -/
theorem tail_core (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    {P c : ℕ} (P1 : 1 ≤ P) (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1))
    (cm : c ∈ L P) (ct : c ∉ coreY D V L P) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j < P ∧ w ∈ coreY D V L j := by
  obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back P1 (by omega) cm ct
  refine ⟨w, wo, j, j1, jl, ?_⟩
  by_contra hw
  exact H.noLower rng big zone Pk inv flo cm j1 jl wj hw (mem_outN.mp wo).2

/-- A tail of `L P` with a deep core back head (`≤ L (P-2)`) excludes two further tails. -/
theorem deep_kill (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    {P ca cb cc wa ja : ℕ} (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1))
    (cam : ca ∈ L P) (cbm : cb ∈ L P) (ccm : cc ∈ L P)
    (tb : cb ∉ coreY D V L P) (tc : cc ∉ coreY D V L P)
    (nab : ca ≠ cb) (nac : ca ≠ cc) (nbc : cb ≠ cc)
    (wao : wa ∈ outN D V ca) (ja1 : 1 ≤ ja) (jaP : ja + 2 ≤ P) (waY : wa ∈ coreY D V L ja) : False := by
  classical
  have r3 := H.r3; have q3 := H.q3; have kq := H.kq
  obtain ⟨σ', σ'Y, ⟨n, hn, wk⟩, hσ'⟩ := H.reach rng big (t := P-2) (by omega) (by omega)
    (inv.mono (by omega)) (flo.mono (by omega)) ja1 (by omega) waY
  have hn' : n ≤ r := by split_ifs at hn <;> omega
  rw [show P - 2 + 1 = P - 1 by omega] at hσ'
  set E := (L (P-1)).filter (fun e => D e ca = true) with hE
  have sub : outN D V σ' ⊆ L (P-1) \ E := by
    intro x xo
    refine mem_sdiff.mpr ⟨hσ' xo, fun xE => ?_⟩
    exact H.free ca (n + 1 + 1 + 1) (by omega) (by omega)
      (.step (mem_outN.mp wao).1 (mem_outN.mp wao).2
        ((wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2).snoc (H.sub _ cam) (mem_filter.mp xE).2))
  have qs := H.quota (P-2) (by omega) (by omega) σ' (filter_subset _ _ σ'Y)
  have Esub : E ⊆ L (P-1) := filter_subset _ _
  have c1 := card_le_card sub
  rw [card_sdiff_of_subset Esub] at c1
  have hi := H.hi (P-1) (by omega) (by omega)
  have Ec : E.card ≤ 1 := by
    have := card_le_card Esub; omega
  obtain ⟨wb, wbo, jb, jb1, jbP, wbY⟩ := H.tail_core rng big zone (by omega) Pk inv flo cbm tb
  obtain ⟨wc, wco, jc, jc1, jcP, wcY⟩ := H.tail_core rng big zone (by omega) Pk inv flo ccm tc
  obtain ⟨σb, σbY, -, nb, -, fb⟩ := H.fan rng big (by omega) Pk inv flo cbm wbo jb1 (by omega) wbY
  obtain ⟨σc, σcY, -, nc, -, fc⟩ := H.fan rng big (by omega) Pk inv flo ccm wco jc1 (by omega) wcY
  have bE : σb ∈ E := mem_filter.mpr ⟨filter_subset _ _ σbY, fb ca cam nab⟩
  have cE : σc ∈ E := mem_filter.mpr ⟨filter_subset _ _ σcY, fc ca cam nac⟩
  have eq := card_le_one.mp Ec σb bE σc cE
  rw [eq] at fb
  exact nc (fb cc ccm (Ne.symm nbc))

/-- Three tails of `L P` with back heads in the core of `L (P-1)` are impossible: their reach sets in
that core are pairwise disjoint, so two of them are small, and their sinks close a short cycle. -/
theorem mutual3 (H : UP D V L q r k u) {P c1 c2 c3 w1 w2 w3 : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (inv : Inv D V L (P - 1)) (wide : (L P).card = r + 1)
    (c1m : c1 ∈ L P) (c2m : c2 ∈ L P) (c3m : c3 ∈ L P) (n12 : c1 ≠ c2) (n13 : c1 ≠ c3) (n23 : c2 ≠ c3)
    (w1o : w1 ∈ outN D V c1) (w2o : w2 ∈ outN D V c2) (w3o : w3 ∈ outN D V c3)
    (w1Y : w1 ∈ coreY D V L (P - 1)) (w2Y : w2 ∈ coreY D V L (P - 1)) (w3Y : w3 ∈ coreY D V L (P - 1)) :
    False := by
  classical
  have r3 := H.r3; have q3 := H.q3; have kq := H.kq
  set Y := coreY D V L (P-1) with hYdef
  have YV : Y ⊆ V := (filter_subset _ _).trans (H.sub _)
  have Yc : Y.card ≤ r + 1 := H.core_card (by omega) (by omega)
  have Yc2 : (coreY D V L (P-1)).card ≤ r + 1 := H.core_card (by omega) (by omega)
  obtain ⟨h, hh⟩ := H.core_rank
  have hr := hh (P-1) (by omega) (by omega)
  have miss : ∀ {c w : ℕ}, c ∈ L P → w ∈ outN D V c → w ∈ Y →
      ∀ v ∈ Rch D Y w, ¬ D v c = true := by
    intro c w cm wo wY v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wY vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono YV).snoc (H.sub _ cm) vc))
  have clean : ∀ σ ∈ Y, (∀ x ∈ Y, ¬ D σ x = true) → outN D V σ ⊆ L P := by
    intro σ σY sk x xo
    rcases mem_union.mp (H.core_closed inv (by omega) le_rfl σY xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · rwa [show P - 1 + 1 = P by omega] at h1
  have disjR : ∀ {c1 c2 w1 w2 : ℕ}, c1 ∈ L P → c2 ∈ L P → c1 ≠ c2 → w1 ∈ outN D V c1 →
      w2 ∈ outN D V c2 → w1 ∈ Y → w2 ∈ Y → Disjoint (Rch D Y w1) (Rch D Y w2) := by
    intro c1 c2 w1 w2 c1m c2m ne w1o w2o w1Y w2Y
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h (P-1))
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σY := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L P).erase c1).erase c2 := by
      intro x xm
      have xW := clean σ σY (fun x xY arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xY arc, Rch_closed σ2 xY arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2Y σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1Y σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m, wide] at this
    have := H.quota (P-1) (by omega) (by omega) σ (filter_subset _ _ σY)
    omega
  have d12 := disjR c1m c2m n12 w1o w2o w1Y w2Y
  have d13 := disjR c1m c3m n13 w1o w3o w1Y w3Y
  have d23 := disjR c2m c3m n23 w2o w3o w2Y w3Y
  have sumR : (Rch D Y w1).card + (Rch D Y w2).card + (Rch D Y w3).card ≤ r + 1 := by
    rw [← card_union_of_disjoint d12, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩)]
    exact (card_le_card (union_subset (union_subset Rch_sub Rch_sub) Rch_sub)).trans Yc
  have pos3 := card_pos.mpr ⟨w3, Rch_self (D := D) w3Y⟩
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1Y⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2Y⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L P → w ∈ outN D V c → w ∈ Y →
      ∃ s ∈ Y, Near D V w ((Rch D Y w).card - 1) s ∧ ∀ x ∈ L P, x ≠ c → D s x = true := by
    intro c w cm wo wY
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink YV hr wY
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L P).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, clean s (Rch_sub sm) sk xm⟩
      rintro rfl; exact miss cm wo wY s sm (mem_outN.mp xm).2
    have qs := H.quota (P-1) (by omega) (by omega) s (filter_subset _ _ (Rch_sub sm))
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, wide]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1Y
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2Y
  have a12 := f1 c2 c2m (Ne.symm n12)
  have a21 := f2 c1 c1m n12
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

/-- **(S3) Core floor at `L P`**: `L P` has at most one tail fewer than its excess plus one
(none if flat, at most two if wide), so its core has `≥ r - 1` vertices. -/
theorem floor (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    {P : ℕ} (P1 : 1 ≤ P) (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1)) :
    r ≤ (coreY D V L P).card + 1 := by
  classical
  have r3 := H.r3
  set T := (L P).filter (fun v => ¬ outN D V v ⊆ L P ∪ L (P+1)) with hT
  have split : (coreY D V L P).card + T.card = (L P).card :=
    card_filter_add_card_filter_not (s := L P) (fun v => outN D V v ⊆ L P ∪ L (P+1))
  have lo := H.lo P P1 Pk
  have memT : ∀ {c}, c ∈ T → c ∈ L P ∧ c ∉ coreY D V L P := by
    intro c cT
    obtain ⟨cm, ct⟩ := mem_filter.mp cT
    exact ⟨cm, fun h => ct (mem_coreY.mp h).2⟩
  rcases T.eq_empty_or_nonempty with e | ⟨c0, c0T⟩
  · rw [e, card_empty] at split; omega
  obtain ⟨c0m, c0t⟩ := memT c0T
  obtain ⟨w0, w0o, j0, j01, j0P, w0Y⟩ := H.tail_core rng big zone P1 Pk inv flo c0m c0t
  obtain ⟨-, -, -, -, wide, -⟩ := H.fan rng big (by omega) Pk inv flo c0m w0o j01 (by omega) w0Y
  by_contra hc
  obtain ⟨c1, c1T, c2, c2T, c3, c3T, n12, n13, n23⟩ := two_lt_card.mp (show 2 < T.card by omega)
  obtain ⟨c1m, t1⟩ := memT c1T
  obtain ⟨c2m, t2⟩ := memT c2T
  obtain ⟨c3m, t3⟩ := memT c3T
  obtain ⟨w1, w1o, j1, j11, j1P, w1Y⟩ := H.tail_core rng big zone P1 Pk inv flo c1m t1
  obtain ⟨w2, w2o, j2, j21, j2P, w2Y⟩ := H.tail_core rng big zone P1 Pk inv flo c2m t2
  obtain ⟨w3, w3o, j3, j31, j3P, w3Y⟩ := H.tail_core rng big zone P1 Pk inv flo c3m t3
  rcases (show j1 + 2 ≤ P ∨ j1 = P - 1 by omega) with d1 | e1
  · exact H.deep_kill rng big zone Pk inv flo c1m c2m c3m t2 t3 n12 n13 n23 w1o j11 d1 w1Y
  rcases (show j2 + 2 ≤ P ∨ j2 = P - 1 by omega) with d2 | e2
  · exact H.deep_kill rng big zone Pk inv flo c2m c1m c3m t1 t3 (Ne.symm n12) n23 n13 w2o j21 d2 w2Y
  rcases (show j3 + 2 ≤ P ∨ j3 = P - 1 by omega) with d3 | e3
  · exact H.deep_kill rng big zone Pk inv flo c3m c1m c2m t1 t2 (Ne.symm n13) (Ne.symm n23) n12 w3o j31 d3 w3Y
  rw [e1] at w1Y; rw [e2] at w2Y; rw [e3] at w3Y
  exact H.mutual3 (by omega) Pk inv wide c1m c2m c3m n12 n13 n23 w1o w2o w3o w1Y w2Y w3Y

/-- **The layer-to-layer step `Inv (P-1) ∧ Flo (P-1) ⇒ Inv P ∧ Flo P`** (`1 ≤ P ≤ k - 1`). -/
theorem inv_step (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    {P : ℕ} (P1 : 1 ≤ P) (Pk : P ≤ k - 1) (inv : Inv D V L (P - 1)) (flo : Flo D V L r (P - 1)) :
    Inv D V L P ∧ Flo D V L r P := by
  refine ⟨fun ℓ m l1 lm mP => ?_, fun ℓ l1 lP => ?_⟩
  · rcases (show m ≤ P - 1 ∨ m = P by omega) with h | h
    · exact inv ℓ m l1 lm h
    · subst h
      intro x xm c cm ct arc
      rcases (show ℓ < m ∨ ℓ = m by omega) with h' | h'
      · exact H.noLower rng big zone Pk inv flo xm l1 h' cm ct arc
      · subst h'
        exact H.noInW rng big zone P1 Pk inv flo xm cm ct arc
  · rcases (show ℓ ≤ P - 1 ∨ ℓ = P by omega) with h | h
    · exact flo ℓ l1 h
    · subst h; exact H.floor rng big zone P1 Pk inv flo

/-- **The invariant on the whole prefix `L 1 … L (k-1)`.** -/
theorem inv_all (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q) :
    ∀ P, P ≤ k - 1 → Inv D V L P ∧ Flo D V L r P := by
  intro P
  induction P with
  | zero => intro _; exact ⟨fun ℓ m a b c => by omega, fun ℓ a b => by omega⟩
  | succ P ih =>
    intro hP
    obtain ⟨i, f⟩ := ih (by omega)
    exact H.inv_step rng big zone (by omega) hP (by simpa using i) (by simpa using f)

/-- One escape certificate for `uniform_cv_step` (budget `β = r`, a walk of length `1` or `2` into a
core vertex of `L j'`, `1 ≤ j' ≤ k - 2`). -/
theorem esc (H : UP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (flo : Flo D V L r (k - 1))
    {a y' d j' : ℕ} (j1 : 1 ≤ j') (jk : j' ≤ k - 2) (ym : y' ∈ coreY D V L j')
    (wk : Walk D V a y' d) (d1 : 1 ≤ d) (d2 : d ≤ 2) :
    ∃ (j'' y'' d' β C' : ℕ), 1 ≤ j'' ∧ j'' ≤ k - 2 ∧ y'' ∈ coreY D V L j'' ∧
      Walk D V a y'' d' ∧ 1 ≤ d' ∧ d' + β ≤ q ∧
      (∀ m, j'' < m → m ≤ k - 1 →
        (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((coreY D V L m).card : ℤ)) ∧
      (C' : ℤ) ≤ (β : ℤ) - ((k - 1 - j'' : ℕ) : ℤ) - suffixExcess L r j'' k ∧
      2 * (coreY D V L j'').card ≤ C' * (C' + 1) := by
  have q3 := H.q3
  refine ⟨j', y', d, r, C, j1, jk, ym, wk, d1, by omega, ?_, ?_, ?_⟩
  · intro m a b
    have := H.suffix_nonneg (m := m) (t := k) le_rfl
    have := flo m (by omega) b
    have : 1 ≤ k - m := by omega
    push_cast
    omega
  · have := H.suffix_le (m := j') (t := k) le_rfl
    have : k - 1 - j' ≤ k - 2 := by omega
    push_cast at rng ⊢
    omega
  · have := H.core_card j1 (by omega); omega

end UP

/-- **CV-S for unit-excess profiles (Law S, clean-vertex regime).** BFS layers `L 0 = {u}, …, L k` of a
`q`-free digraph with out-degree `≥ r` (`UP`): `r ≥ 3`, `q ≥ r + 3`, `k + 1 ≤ q`, every layer
`L 1 … L (k-1)` of width `r` or `r + 1`, top `|L k| ≤ r`. Hypotheses:
* `zone`: every wide layer `L ℓ` satisfies `k + 1 + r ≤ ℓ + q` (it lies within `q - r - 1` layers of the
  top; in particular `E_{k-1} ≤ q - r - 1`);
* range: some `C` with `C + (k - 2) + E_{k-1} ≤ r` and `2 (r + 1) ≤ C (C + 1)`.
Then some `z ∈ L k` has all heads in `L (k+1)`, so `|L (k+1)| ≥ r`.
Proof: `UP.inv_all` (tails receive arcs only from below, cores of size `≥ r - 1`), then
`ExtUniformFar.uniform_cv_step` with the non-tail cores; escapes go through core back heads. -/
theorem cvS_unit {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : UP D V L q r k u)
    (zone : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (L ℓ).card = r + 1 → k + 1 + r ≤ ℓ + q)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r) (big : 2 * (r + 1) ≤ C * (C + 1))
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have k2 := H.k2; have q3 := H.q3; have kq := H.kq; have r3 := H.r3
  obtain ⟨inv, flo⟩ := H.inv_all rng big zone (k-1) le_rfl
  have P : ClosedCorePrefix D V L (coreY D V L) q r k u :=
    { free := H.free, sub := H.sub, r3 := H.r3, rq := by omega, k2 := k2, kq := by omega,
      depth := H.depth
      topPrevLo := H.lo (k-1) (by omega) le_rfl
      topPrevHi := by have := H.hi (k-1) (by omega) le_rfl; omega
      narrow := H.narrow
      disj := H.disj (k-1) k (by omega)
      quota := H.quota
      step := H.step
      YL := fun ℓ _ _ => filter_subset _ _
      Ysmall := fun ℓ l1 lk => by have := H.core_card l1 lk; omega
      Ycl := fun ℓ l1 lk v vY => H.core_closed inv l1 lk vY }
  exact ExtUniformFar.uniform_cv_step P ne
    (by
      intro z zm y yo j j1 jk yj
      by_cases yc : y ∈ coreY D V L j
      · exact H.esc rng big flo j1 jk yc (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y))
          le_rfl (by omega)
      · obtain ⟨w, wo, j', j'1, j'j, wY⟩ := H.back_core inv j1 (by omega) (by omega) yj yc
        exact H.esc rng big flo j'1 (by omega) wY
          (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2
            (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega) le_rfl)
    (by
      intro x xm s sm arc
      obtain ⟨sW, sc⟩ := mem_sdiff.mp sm
      obtain ⟨w, wo, j', j'1, j'j, wY⟩ := H.back_core inv (by omega) le_rfl (by omega) sW sc
      exact H.esc rng big flo j'1 (by omega) wY
        (.step (H.sub _ sW) arc (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)))
        (by omega) le_rfl)

#print axioms UP.chain
#print axioms UP.reach
#print axioms UP.fan
#print axioms UP.noLower
#print axioms UP.noInW

#print axioms UP.deep_kill
#print axioms UP.mutual3

#print axioms UP.floor
#print axioms UP.inv_all

#print axioms cvS_unit

end LeanCH.BR.ClaudeLawS5

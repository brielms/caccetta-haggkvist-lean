import checkpoints.r10_20261128.claude_LawS5m
import checkpoints.r10_20261128.claude_LawS6m
-- claude: module-path copy of claude_LawS8.lean (the original imports bare oleans).

/-!
# Law S, part 10 (claude, 1 Dec): the general fan lemma with tail closures.

* `walk_set`: in a ranked (acyclic) set, a walk `a ⇝ c` of length `t` has `t + 1` distinct vertices, each
  later one reaching `c` in fewer steps.
* `miss_all` (generic): if a vertex set `N ⊆ Lp` with `|Lp| ≤ |N| + e` is forbidden to reach `c` within `e`
  steps, it cannot reach `c` at all (a shortest offending walk avoids `N` after its start, so it is short).
* `fan_general`: in a general-width prefix (`GP`) with closure floors below `P`, a vertex `c ∈ L P` with a
  core head `w ∈ Yc j` (`j ≤ P-1`) has a clean core vertex `σ` of `L (P-1)` (all heads in `L P`) hitting no
  vertex of the in-layer backward reach set `Rm c` of `c`; hence `|Rm c| + r ≤ |L P|` (`fan_card`).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS8
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6

theorem walk_set {D : CH.Digraph} {W : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ a ∈ W, ∀ b ∈ W, D a b = true → h a < h b) {c : ℕ} :
    ∀ {a t : ℕ}, Walk D W a c t → a ∈ W → ∃ S ⊆ W, S.card = t + 1 ∧ a ∈ S ∧ (∀ y ∈ S, h a ≤ h y) ∧
      ∀ y ∈ S, y ≠ a → ∃ m, m < t ∧ Walk D W y c m := by
  classical
  intro a t wk
  induction wk with
  | refl a =>
    intro aW
    exact ⟨{a}, by simpa using aW, card_singleton a, mem_singleton_self a,
      fun y hy => by rw [mem_singleton.mp hy], fun y hy hne => absurd (mem_singleton.mp hy) hne⟩
  | @step a b c' k hb hab w ih =>
    intro aW
    obtain ⟨S, SW, Sc, bS, Srk, Sw⟩ := ih hb
    have hab' := hr a aW b hb hab
    have aS : a ∉ S := fun h => by have := Srk a h; omega
    refine ⟨insert a S, insert_subset aW SW, by rw [card_insert_of_notMem aS, Sc], mem_insert_self a S, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact le_rfl
      · have := Srk y hy; omega
    · intro y hy hne
      rcases mem_insert.mp hy with rfl | hy
      · exact absurd rfl hne
      · by_cases yb : y = b
        · subst yb; exact ⟨k, by omega, w⟩
        · obtain ⟨m, hm, wm⟩ := Sw y hy yb
          exact ⟨m, by omega, wm⟩

/-- **Miss-all.** A set `N ⊆ Lp` (`|Lp| ≤ |N| + e`, `Lp` ranked) none of whose vertices reaches `c` inside
`Lp` within `e` steps reaches `c` in no number of steps. -/
theorem miss_all {D : CH.Digraph} {Lp N : Finset ℕ} {c e : ℕ} {h : ℕ → ℕ}
    (hr : ∀ a ∈ Lp, ∀ b ∈ Lp, D a b = true → h a < h b) (NL : N ⊆ Lp) (hN : Lp.card ≤ N.card + e)
    (A : ∀ x ∈ N, ∀ t, t ≤ e → Walk D Lp x c t → False) :
    ∀ x ∈ N, ∀ t, Walk D Lp x c t → False := by
  classical
  intro x0 x0N t0 w0
  have ex : ∃ t, ∃ x ∈ N, Walk D Lp x c t := ⟨t0, x0, x0N, w0⟩
  obtain ⟨x, xN, wx⟩ := Nat.find_spec ex
  set t := Nat.find ex with ht
  obtain ⟨S, SL, Sc, xS, -, Sw⟩ := walk_set hr wx (NL xN)
  have dis : Disjoint (S.erase x) N := by
    rw [disjoint_left]
    intro y hy yN
    obtain ⟨yne, yS⟩ := mem_erase.mp hy
    obtain ⟨m, hm, wm⟩ := Sw y yS yne
    exact Nat.find_min ex hm ⟨y, yN, wm⟩
  have hc := card_union_of_disjoint dis
  have hsub : S.erase x ∪ N ⊆ Lp := union_subset ((erase_subset _ _).trans SL) NL
  have := card_le_card hsub
  rw [hc, card_erase_of_mem xS, Sc] at this
  exact A x xN t (by omega) wx

/-- In-layer backward reach set of `c`. -/
noncomputable def Rm (D : CH.Digraph) (L : ℕ → Finset ℕ) (P c : ℕ) : Finset ℕ := by
  classical exact (L P).filter (fun x => ∃ t, Walk D (L P) x c t)

theorem mem_Rm {D : CH.Digraph} {L : ℕ → Finset ℕ} {P c x : ℕ} :
    x ∈ Rm D L P c ↔ x ∈ L P ∧ ∃ t, Walk D (L P) x c t := by
  classical unfold Rm; exact mem_filter

end LeanCH.BR.ClaudeLawS8

namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem Yc_sub {ℓ : ℕ} : Yc D V L ℓ ⊆ L ℓ := sdiff_subset

theorem layer_rank (H : GP D V L q r k u) {ℓ : ℕ} (l1 : 1 ≤ ℓ) (lk : ℓ ≤ k - 1) :
    ∃ g : ℕ → ℕ, ∀ a ∈ L ℓ, ∀ b ∈ L ℓ, D a b = true → g a < g b :=
  exists_rank (D := D) (L ℓ) (H.free.mono_set (H.sub ℓ)) (by have := H.width_le l1 lk; omega)

theorem pair_excess (H : GP D V L q r k u) {P : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1) :
    ((L (P-1)).card : ℤ) - r + (((L P).card : ℤ) - r) ≤ suffixExcess L r 0 k := by
  unfold suffixExcess
  have hs : ({P-1, P} : Finset ℕ) ⊆ Icc (0+1) (k-1) := by
    intro i hi; rw [mem_insert, mem_singleton] at hi; rw [mem_Icc]; omega
  have := sum_le_sum_of_subset_of_nonneg (f := fun m => ((L m).card : ℤ) - (r : ℤ)) hs (by
    intro i hi _; rw [mem_Icc] at hi; have := H.lo i (by omega) (by omega); omega)
  rw [sum_pair (show P - 1 ≠ P by omega)] at this
  exact this

theorem core_rank (H : GP D V L q r k u) :
    ∃ h : ℕ → ℕ → ℕ, ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ a ∈ Yc D V L ℓ, ∀ b ∈ Yc D V L ℓ, D a b = true → h ℓ a < h ℓ b := by
  classical
  have ex : ∀ ℓ, ∃ g : ℕ → ℕ, 1 ≤ ℓ → ℓ ≤ k - 1 →
      ∀ a ∈ Yc D V L ℓ, ∀ b ∈ Yc D V L ℓ, D a b = true → g a < g b := by
    intro ℓ
    by_cases hl : 1 ≤ ℓ ∧ ℓ ≤ k - 1
    · obtain ⟨g, hg⟩ := H.layer_rank hl.1 hl.2
      exact ⟨g, fun _ _ a am b bm => hg a (Yc_sub am) b (Yc_sub bm)⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ hl⟩
  choose h hh using ex
  exact ⟨h, hh⟩

/-- **The general fan lemma (tail closures).** `c ∈ L P` (`2 ≤ P ≤ k-1`) with a core head `w ∈ Yc j`,
`1 ≤ j ≤ P-1`; closure floors `|Yc ℓ| ≥ r - 1` below `P`; the range condition. Then some clean core vertex
`σ ∈ Yc (P-1)` (all heads in `L P`) hits no vertex of `L P` that reaches `c` inside `L P`. -/
theorem fan_general (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    {P c w j : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (flo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → r ≤ (Yc D V L ℓ).card + 1)
    (cm : c ∈ L P) (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jP : j ≤ P - 1) (wY : w ∈ Yc D V L j) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P ∧ ∀ x ∈ L P, ∀ t, Walk D (L P) x c t → ¬ D σ x = true := by
  classical
  have r3 := H.r3; have bud := H.budget; have kq := H.kq
  have cw := (mem_outN.mp wo).2
  have wV := (mem_outN.mp wo).1
  have cV := H.sub _ cm
  obtain ⟨h, hh⟩ := H.core_rank
  have clean : ∀ σ ∈ Yc D V L (P-1), (∀ x ∈ Yc D V L (P-1), ¬ D σ x = true) → outN D V σ ⊆ L P := by
    intro σ σY sk x xo
    rcases mem_union.mp (Yc_closed σY xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · rwa [show P - 1 + 1 = P by omega] at h1
  -- a clean σ reached from `w` within `ρ`, `ρ + 1 ≤ |L (P-1)|` or `ρ + 1 ≤ r`
  obtain ⟨σ, σY, ρ, hρ, wkρ, hσ⟩ : ∃ σ ∈ Yc D V L (P-1), ∃ ρ, ρ + 1 ≤ max r (L (P-1)).card ∧
      Walk D V w σ ρ ∧ outN D V σ ⊆ L P := by
    rcases lt_or_eq_of_le jP with lt | e
    · obtain ⟨σ, σY, ⟨n, hn, wk⟩, sk⟩ := LeanCH.BR.ClaudeLawS5.clean_reach (L := L) (Y := Yc D V L) (k := P) (β := r) (C := C) h
        (by omega)
        (fun ℓ a b => hh ℓ (by omega) (by omega))
        (fun ℓ _ _ => Yc_sub)
        (Yc_sub.trans (H.sub _))
        (fun ℓ _ _ v vY => Yc_closed vY)
        (fun ℓ a b v vY => H.quota ℓ (by omega) (by omega) v (Yc_sub vY))
        (by
          intro m a b
          have := H.suffix_nonneg (m := m) (t := P) (by omega)
          have := flo m (by omega) b
          have : 1 ≤ P - m := by omega
          omega)
        wY
        (by
          have := H.suffix_le (m := j) (t := P) (by omega)
          have : P - 1 - j ≤ k - 2 := by omega
          omega)
        (by have := card_le_card (Yc_sub (D := D) (V := V) (L := L) (ℓ := j)); have := big j j1 (by omega); omega)
      exact ⟨σ, σY, n, by have := le_max_left r (L (P-1)).card; omega, wk, clean σ σY sk⟩
    · subst e
      have hr := hh (P-1) j1 (by omega)
      obtain ⟨σ, σR, ⟨n, hn, wk⟩, sk⟩ := Rch_sink (P := Yc D V L (P-1)) (Yc_sub.trans (H.sub _)) hr wY
      have := card_le_card (Rch_sub (D := D) (P := Yc D V L (P-1)) (w := w))
      have := card_le_card (Yc_sub (D := D) (V := V) (L := L) (ℓ := P-1))
      have := card_pos.mpr ⟨w, Rch_self (D := D) wY⟩
      exact ⟨σ, Rch_sub σR, n, by have := le_max_right r (L (P-1)).card; omega, wk, clean σ (Rch_sub σR) sk⟩
  -- every head of σ fails to reach `c` inside `L P`
  obtain ⟨g, hg⟩ := H.layer_rank (ℓ := P) (by omega) Pk
  have qs := H.quota (P-1) (by omega) (by omega) σ (Yc_sub σY)
  have wl := H.width_le (j := P) (by omega) Pk
  have pe := H.pair_excess P2 Pk
  have lo := H.lo P (by omega) Pk
  have ma := miss_all (D := D) (Lp := L P) (N := outN D V σ) (c := c) (e := (L P).card - r) hg hσ
    (by omega) (by
      intro x xN t te wk
      have hx := mem_outN.mp xN
      have cyc : Walk D V w w (ρ + 1 + t + 1) :=
        ((wkρ.snoc hx.1 hx.2).append (wk.mono (H.sub P))).snoc wV cw
      refine H.free w (ρ + 1 + t + 1) (by omega) ?_ cyc
      rcases le_total r (L (P-1)).card with h1 | h1
      · rw [max_eq_right h1] at hρ; omega
      · rw [max_eq_left h1] at hρ; omega)
  refine ⟨σ, σY, hσ, fun x xm t wk arc => ma x (mem_outN.mpr ⟨H.sub _ xm, arc⟩) t wk⟩

/-- **Fan count.** Under the hypotheses of `fan_general`, the backward reach set of `c` inside `L P` has at
most `|L P| - r` vertices: `|Rm c| + r ≤ |L P|`. -/
theorem fan_card (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    {P c w j : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (flo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → r ≤ (Yc D V L ℓ).card + 1)
    (cm : c ∈ L P) (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jP : j ≤ P - 1) (wY : w ∈ Yc D V L j) :
    (Rm D L P c).card + r ≤ (L P).card := by
  classical
  obtain ⟨σ, σY, hσ, miss⟩ := H.fan_general rng big P2 Pk flo cm wo j1 jP wY
  have dis : Disjoint (Rm D L P c) (outN D V σ) := by
    rw [disjoint_left]
    intro x xR xN
    obtain ⟨xL, t, wk⟩ := mem_Rm.mp xR
    exact miss x xL t wk (mem_outN.mp xN).2
  have := card_le_card (union_subset (filter_subset _ _) hσ : Rm D L P c ∪ outN D V σ ⊆ L P)
  rw [card_union_of_disjoint dis] at this
  have := H.quota (P-1) (by omega) (by omega) σ (Yc_sub σY)
  omega

end LeanCH.BR.ClaudeLawS6.GP

namespace LeanCH.BR.ClaudeLawS8
open LeanCH.BR.ClaudeLawS6

#print axioms miss_all
#print axioms GP.fan_general
#print axioms GP.fan_card

end LeanCH.BR.ClaudeLawS8

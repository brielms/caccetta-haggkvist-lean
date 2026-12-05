import checkpoints.r10_20261128.claude_LawS5m
import checkpoints.r10_20261128.claude_LawS6m
import checkpoints.r10_20261128.claude_LawS8m
-- claude: module-path copy of claude_LawS9.lean (the original imports bare oleans).

/-!
# Law S, part 11 (claude, 2 Dec): chained escape (no `noLow`).

A closure vertex `y ∈ Tl j` walks inside `Tl j` to a tail, takes its back arc, and if that lands in a lower
closure repeats. Layers strictly decrease and `L 1` has no tails, so the chain ends in a lower core after
`≤ TS j = Σ_{i ≤ j} |Tl i|` steps (`chain_escape`).

* `cvS_chain`: `cvS_reduce` with `noLow` and `tq` replaced by the single sum condition `TS (k-1) + r + 1 ≤ q`.
* `fan_chain`/`fan_chain_card`: the fan lemma for any tail `c ∈ L P` (back head anywhere below), given
  `TS (P-1) + |L P| + 1 ≤ q`.
Under `|Tl ℓ| ≤ e_ℓ` both sum conditions follow from the budget `E + r + 1 ≤ q`: no slack is lost.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS9
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8

/-- Cumulative closure size `Σ_{i=1}^{j} |Tl i|`. -/
noncomputable def TS (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Icc 1 j, (Tl D V L i).card

theorem TS_mono {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {a b : ℕ} (ab : a ≤ b) :
    TS D V L a ≤ TS D V L b := by
  unfold TS
  exact sum_le_sum_of_subset_of_nonneg (fun i hi => by rw [mem_Icc] at hi ⊢; omega) (fun _ _ _ => Nat.zero_le _)

theorem TS_add {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {a b : ℕ} (ab : a < b) (b1 : 1 ≤ b) :
    TS D V L a + (Tl D V L b).card ≤ TS D V L b := by
  unfold TS
  have hn : b ∉ Icc 1 a := fun h => by rw [mem_Icc] at h; omega
  have hs := sum_le_sum_of_subset_of_nonneg (f := fun i => (Tl D V L i).card) (s := insert b (Icc 1 a))
    (t := Icc 1 b) (fun i hi => by
      rcases mem_insert.mp hi with rfl | hi
      · rw [mem_Icc]; omega
      · rw [mem_Icc] at hi ⊢; omega) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hn] at hs
  omega

end LeanCH.BR.ClaudeLawS9

namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Chained escape.** A closure vertex `y ∈ Tl j` (`1 ≤ j ≤ k-1`) walks in `n` steps, `1 ≤ n ≤ TS j`,
to a core vertex of a lower layer. No `noLow`. -/
theorem chain_escape (H : GP D V L q r k u) :
    ∀ j, 1 ≤ j → j ≤ k - 1 → ∀ y ∈ Tl D V L j,
      ∃ w j' n, 1 ≤ j' ∧ j' < j ∧ w ∈ Yc D V L j' ∧ 1 ≤ n ∧ n ≤ TS D V L j ∧ Walk D V y w n := by
  classical
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro j1 jk y yT
  obtain ⟨yL, x, xL, n0, wk0, xt⟩ := mem_Tl.mp yT
  have wkT := walk_Tl wk0 xL xt
  have TV : Tl D V L j ⊆ V := Tl_sub.trans (H.sub j)
  obtain ⟨h, hh⟩ := exists_rank (D := D) (Tl D V L j) (H.free.mono_set TV)
    (by have := card_le_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := j)); have := H.width_le j1 jk; omega)
  have xR : x ∈ Rch D (Tl D V L j) y := mem_Rch.mpr ⟨mem_Tl.mpr ⟨xL, x, xL, 0, .refl x, xt⟩, n0, wkT⟩
  obtain ⟨n, hn, wk⟩ := Rch_short hh yT xR
  obtain ⟨w, wo, j', j'1, j'j, wj⟩ := H.tail_back j1 (by omega) xL xt
  have wk1 : Walk D V y w (n + 1) := (wk.mono TV).snoc (mem_outN.mp wo).1 (mem_outN.mp wo).2
  have hT0 : TS D V L 0 + (Tl D V L j).card ≤ TS D V L j := TS_add (by omega) j1
  by_cases wT : w ∈ Tl D V L j'
  · obtain ⟨w', j'', n', a1, a2, a3, a4, a5, a6⟩ := ih j' j'j j'1 (by omega) w wT
    have := TS_add (D := D) (V := V) (L := L) j'j j1
    exact ⟨w', j'', n + 1 + n', a1, by omega, a3, by omega, by omega, wk1.append a6⟩
  · exact ⟨w, j', n + 1, j'1, j'j, mem_sdiff.mpr ⟨wj, wT⟩, by omega, by omega, wk1⟩

/-- **Fan from a core arrival.** `c ∈ L P` walks in `d` steps to a core vertex `w' ∈ Yc j'`, `j' ≤ P-2`, and
`d + |L P| ≤ q`. Then a clean core vertex `σ ∈ Yc (P-1)` hits nothing that reaches `c` inside `L P`. -/
theorem fan_core (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    {P c w d j : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (flo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → r ≤ (Yc D V L ℓ).card + 1)
    (wkd : Walk D V c w d) (d1 : 1 ≤ d) (dq : d + (L P).card ≤ q)
    (j1 : 1 ≤ j) (jP : j + 2 ≤ P) (wY : w ∈ Yc D V L j) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P ∧ ∀ x ∈ L P, ∀ t, Walk D (L P) x c t → ¬ D σ x = true := by
  classical
  have r3 := H.r3; have bud := H.budget; have kq := H.kq
  obtain ⟨h, hh⟩ := H.core_rank
  have clean : ∀ σ ∈ Yc D V L (P-1), (∀ x ∈ Yc D V L (P-1), ¬ D σ x = true) → outN D V σ ⊆ L P := by
    intro σ σY sk x xo
    rcases mem_union.mp (Yc_closed σY xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · rwa [show P - 1 + 1 = P by omega] at h1
  obtain ⟨σ, σY, ⟨ρ, hρ, wkρ⟩, sk⟩ := LeanCH.BR.ClaudeLawS5.clean_reach (L := L) (Y := Yc D V L) (k := P) (β := r) (C := C) h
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
  have hσ := clean σ σY sk
  obtain ⟨g, hg⟩ := H.layer_rank (ℓ := P) (by omega) Pk
  have qs := H.quota (P-1) (by omega) (by omega) σ (Yc_sub σY)
  have lo := H.lo P (by omega) Pk
  have ma := miss_all (D := D) (Lp := L P) (N := outN D V σ) (c := c) (e := (L P).card - r) hg hσ
    (by omega) (by
      intro x xN t te wk
      have hx := mem_outN.mp xN
      have cyc : Walk D V w w (ρ + 1 + t + d) :=
        ((wkρ.snoc hx.1 hx.2).append (wk.mono (H.sub P))).append wkd
      exact H.free w (ρ + 1 + t + d) (by omega) (by omega) cyc)
  exact ⟨σ, σY, hσ, fun x xm t wk arc => ma x (mem_outN.mpr ⟨H.sub _ xm, arc⟩) t wk⟩

/-- **Fan lemma for any tail (chained).** A tail `c ∈ L P` (a head off `L P ∪ L (P+1)`), closure floors below
`P`, and `TS (P-1) + |L P| + 1 ≤ q`. Then a clean core vertex `σ ∈ Yc (P-1)` hits nothing reaching `c` in `L P`. -/
theorem fan_chain (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    {P c : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (flo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → r ≤ (Yc D V L ℓ).card + 1)
    (tqS : TS D V L (P - 1) + (L P).card + 1 ≤ q)
    (cm : c ∈ L P) (ct : ¬ outN D V c ⊆ L P ∪ L (P+1)) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P ∧ ∀ x ∈ L P, ∀ t, Walk D (L P) x c t → ¬ D σ x = true := by
  classical
  obtain ⟨w, wo, j, j1, jP, wj⟩ := H.tail_back (by omega) (by omega) cm ct
  by_cases wT : w ∈ Tl D V L j
  · obtain ⟨w', j', n, a1, a2, a3, a4, a5, a6⟩ := H.chain_escape j j1 (by omega) w wT
    have := TS_mono (D := D) (V := V) (L := L) (show j ≤ P - 1 by omega)
    exact H.fan_core rng big P2 Pk flo (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 a6) (by omega)
      (by omega) a1 (by omega) a3
  · exact H.fan_general rng big P2 Pk flo cm wo j1 (by omega) (mem_sdiff.mpr ⟨wj, wT⟩)

/-- **Fan count for any tail.** `|Rm c| + r ≤ |L P|`. -/
theorem fan_chain_card (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    {P c : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (flo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → r ≤ (Yc D V L ℓ).card + 1)
    (tqS : TS D V L (P - 1) + (L P).card + 1 ≤ q)
    (cm : c ∈ L P) (ct : ¬ outN D V c ⊆ L P ∪ L (P+1)) :
    (Rm D L P c).card + r ≤ (L P).card := by
  classical
  obtain ⟨σ, σY, hσ, miss⟩ := H.fan_chain rng big P2 Pk flo tqS cm ct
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

namespace LeanCH.BR.ClaudeLawS9
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8

/-- **CV-S reduction, chained (no `noLow`).** `GP`, the range condition, closure floors (`core ≥ r-1`) and the
single sum condition `Σ_{ℓ ≤ k-1} |Tl ℓ| + r + 1 ≤ q` give a clean vertex `z ∈ L k`, so `|L (k+1)| ≥ r`. -/
theorem cvS_chain {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : GP D V L q r k u)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (floor : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → r + (Tl D V L ℓ).card ≤ (L ℓ).card + 1)
    (tqS : TS D V L (k - 1) + r + 1 ≤ q)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have k2 := H.k2; have kq := H.kq; have r3 := H.r3; have bud := H.budget
  have P : ClosedCorePrefix D V L (Yc D V L) q r k u :=
    { free := H.free, sub := H.sub, r3 := H.r3, rq := by have := H.suffix_nonneg (m := 0) (t := k) le_rfl; omega,
      k2 := k2, kq := by omega
      depth := H.depth
      topPrevLo := H.lo (k-1) (by omega) le_rfl
      topPrevHi := by have := H.width_le (j := k-1) (by omega) le_rfl; omega
      narrow := H.narrow
      disj := H.disj (k-1) k (by omega)
      quota := H.quota
      step := H.step
      YL := fun ℓ _ _ => sdiff_subset
      Ysmall := fun ℓ l1 lk => by
        have := card_le_card (sdiff_subset (s := L ℓ) (t := Tl D V L ℓ))
        have := H.width_le l1 lk; unfold Yc; omega
      Ycl := fun ℓ _ _ v vY => Yc_closed vY }
  have viaT : ∀ a y j, 1 ≤ j → j ≤ k - 1 → y ∈ Tl D V L j → y ∈ outN D V a →
      ∃ (j'' y'' d' β C' : ℕ), 1 ≤ j'' ∧ j'' ≤ k - 2 ∧ y'' ∈ Yc D V L j'' ∧
      Walk D V a y'' d' ∧ 1 ≤ d' ∧ d' + β ≤ q ∧
      (∀ m, j'' < m → m ≤ k - 1 →
        (β : ℤ) - ((k - m : ℕ) : ℤ) - suffixExcess L r m k ≤ ((Yc D V L m).card : ℤ)) ∧
      (C' : ℤ) ≤ (β : ℤ) - ((k - 1 - j'' : ℕ) : ℤ) - suffixExcess L r j'' k ∧
      2 * (Yc D V L j'').card ≤ C' * (C' + 1) := by
    intro a y j j1 jk yT yo
    obtain ⟨w, j', n, j'1, j'j, wY, n1, hn, wk⟩ := H.chain_escape j j1 jk y yT
    have := TS_mono (D := D) (V := V) (L := L) jk
    exact H.esc rng big floor j'1 (by omega) wY (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk)
      (by omega) (by omega)
  exact ExtUniformFar.uniform_cv_step P ne
    (by
      intro z zm y yo j j1 jk yj
      by_cases yT : y ∈ Tl D V L j
      · exact viaT z y j j1 (by omega) yT yo
      · exact H.esc rng big floor j1 jk (mem_sdiff.mpr ⟨yj, yT⟩)
          (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y)) le_rfl
          (by have := H.suffix_nonneg (m := 0) (t := k) le_rfl; omega))
    (by
      intro x xm s sm arc
      obtain ⟨sW, sc⟩ := mem_sdiff.mp sm
      have sT : s ∈ Tl D V L (k-1) := by
        by_contra h; exact sc (mem_sdiff.mpr ⟨sW, h⟩)
      exact viaT x s (k-1) (by omega) le_rfl sT (mem_outN.mpr ⟨H.sub _ sW, arc⟩))

#print axioms GP.chain_escape
#print axioms GP.fan_core
#print axioms GP.fan_chain
#print axioms GP.fan_chain_card
#print axioms cvS_chain

end LeanCH.BR.ClaudeLawS9

import LeanCH.BR.BRFiniteDual

/-!
# Fisher's losing density and missing edges

For a target `z`, let `S` and `B` be its first and exact second in-neighborhoods,
and let `R` be their complement. Summing the losing-game inequalities over `R`
cancels all internal arcs. Only missing pairs between `R` and `S` can pay for
a positive deficit. The directed four-cycle attains the resulting square bound.

D. C. Fisher, *Squaring a tournament: a proof of Dean's conjecture* (1996).
-/

namespace LeanCH.Fisher
open Finset
open LeanCH.BR.FiniteDual
open Classical
noncomputable section

variable {V : Type*} [Fintype V]

/-- Exact distance two, excluding both the root and its direct out-neighbors. -/
def Second (A : V → V → Prop) (u z : V) : Prop :=
  u ≠ z ∧ ¬ A u z ∧ ∃ v, A u v ∧ A v z

def Missing (A : V → V → Prop) (u v : V) : Prop :=
  u ≠ v ∧ ¬ A u v ∧ ¬ A v u

def bit (P : Prop) : ℝ := if P then 1 else 0

/-- The weight of vertices satisfying a predicate. -/
def weight (p : V → ℝ) (P : V → Prop) : ℝ := ∑ v, p v * bit (P v)

def skew (A : V → V → Prop) (u v : V) : ℝ :=
  bit (A u v) - bit (A v u)

/-- With rows pointing out, Fisher's losing density has at least as much mass
on the out-neighborhood of every vertex as on its in-neighborhood. -/
def Losing (A : V → V → Prop) (p : V → ℝ) : Prop :=
  ∀ v, weight p (fun u => A u v) ≤ weight p (A v)

omit [Fintype V] in
theorem self_skew (A : V → V → Prop) (p : V → ℝ) (U : Finset V) :
    (∑ u ∈ U, p u * (∑ v ∈ U, p v * skew A u v)) = 0 := by
  have h : (∑ u ∈ U, ∑ v ∈ U, p u * (p v * skew A u v)) =
      -(∑ u ∈ U, ∑ v ∈ U, p u * (p v * skew A u v)) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    unfold skew
    ring
  simp only [mul_sum]
  linarith only [h]

theorem exists_losing (A : V → V → Prop) [Nonempty V] :
    ∃ p ∈ simplex, Losing A p := by
  let M := fun u v => skew A v u
  obtain ⟨w, hw, p, hp, saddle⟩ := exists_saddle M
  have hself : payoff M w w = 0 := by
    simpa only [payoff, row, M, mul_comm (skew A _ _) _, skew, mul_sub,
      sum_sub_distrib, sub_mul, mul_comm] using self_skew (fun i j => A j i) w univ
  refine ⟨p, hp, fun v => ?_⟩
  have h := saddle (point v) (point_mem v) w hw
  rw [hself, payoff_point_left] at h
  simpa only [col, M, skew, mul_sub, sum_sub_distrib, sub_nonneg, weight] using h

/-- Vertices reaching the target in neither one nor exactly two steps. -/
def remainder (A : V → V → Prop) (z : V) : Finset V :=
  univ.filter (fun v => ¬ A v z ∧ ¬ Second A v z)

/-- Ordered missing-pair mass from the remainder into the first in-neighborhood. -/
def missingCut (A : V → V → Prop) (p : V → ℝ) (z : V) : ℝ :=
  ∑ u ∈ remainder A z, p u * (∑ v, p v * bit (A v z) * bit (Missing A u v))

private theorem cut_entry {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {z u : V} (hu : u ∈ remainder A z) (v : V) :
    skew A u v ≤ (if v ∈ remainder A z then skew A u v else 0) +
      (bit (Second A v z) - bit (A v z)) + bit (A v z) * bit (Missing A u v) := by
  obtain ⟨huz, htwo⟩ := (mem_filter.mp hu).2
  by_cases hs : A v z
  · have hv : v ∉ remainder A z := fun h => (mem_filter.mp h).2.1 hs
    have hb : ¬ Second A v z := fun h => h.2.1 hs
    have huv : ¬ A u v := by
      intro e
      by_cases heq : u = z
      · subst u
        exact ori _ _ hs e
      · exact htwo ⟨heq, huz, v, e, hs⟩
    have hne : u ≠ v := fun h => huz (h ▸ hs)
    by_cases hvu : A v u <;> simp [skew, bit, Missing, hv, hb, hs, huv, hvu, hne]
  · by_cases hb : Second A v z
    · have hv : v ∉ remainder A z := fun h => (mem_filter.mp h).2.2 hb
      simp only [hv, ite_false, hs, hb, bit, ite_true, zero_mul, add_zero, zero_add, sub_zero]
      unfold skew
      by_cases h : A u v <;> by_cases h' : A v u <;> norm_num [bit, h, h']
    · have hv : v ∈ remainder A z := mem_filter.mpr ⟨mem_univ _, hs, hb⟩
      simp [hv, hs, hb, bit]

/-- A losing strategy can lose a Seymour column only through missing pairs
between the unreached part and the first in-neighborhood of that column. -/
theorem fisher_cut_defect {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {p : V → ℝ} (hp : ∀ u, 0 ≤ p u) (hl : Losing A p) (z : V) :
    (∑ u ∈ remainder A z, p u) *
      (weight p (fun v => A v z) - weight p (fun v => Second A v z)) ≤ missingCut A p z := by
  let R := remainder A z
  have inner (u : V) (hu : u ∈ R) :
      (∑ v, p v * skew A u v) ≤ (∑ v ∈ R, p v * skew A u v) +
        (weight p (fun v => Second A v z) - weight p (fun v => A v z)) +
        ∑ v, p v * bit (A v z) * bit (Missing A u v) := by
    have h := sum_le_sum (s := univ) (fun v _ =>
      mul_le_mul_of_nonneg_left (cut_entry ori hu v) (hp v))
    simpa only [R, remainder, weight, sum_filter, mem_filter, mem_univ, true_and,
      mul_add, mul_sub, mul_ite, mul_zero, sum_add_distrib, sum_sub_distrib, mul_assoc] using h
  have hnon : 0 ≤ ∑ u ∈ R, p u * (∑ v, p v * skew A u v) := by
    apply sum_nonneg
    intro u _
    apply mul_nonneg (hp u)
    simpa only [skew, mul_sub, sum_sub_distrib, sub_nonneg, weight] using hl u
  have h := sum_le_sum (fun u hu => mul_le_mul_of_nonneg_left (inner u hu) (hp u))
  simp only [mul_add, sum_add_distrib, self_skew, zero_add, ← sum_mul] at h
  change _ ≤ ∑ u ∈ R, p u * _
  linarith only [h, hnon]

private theorem deficit_le_remainder {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {p : V → ℝ} (hp : ∀ u, 0 ≤ p u) (hl : Losing A p) (z : V) :
    weight p (fun v => A v z) - weight p (fun v => Second A v z) ≤
      ∑ u ∈ remainder A z, p u := by
  have h (v : V) : bit (A z v) ≤ bit (Second A v z) +
      (if ¬ A v z ∧ ¬ Second A v z then 1 else 0) := by
    by_cases hb : Second A v z <;> by_cases hs : A v z <;> by_cases ho : A z v
    all_goals first | exact (ori _ _ hs ho).elim | norm_num [bit, *]
  have bound := sum_le_sum (s := univ) (fun v _ => mul_le_mul_of_nonneg_left (h v) (hp v))
  simp only [mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero] at bound
  have hlz := hl z
  unfold weight at hlz ⊢
  simp only [remainder, sum_filter]
  linarith only [bound, hlz]

/-- The positive column deficit squared is at most the missing cut mass. -/
theorem fisher_square_defect {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {p : V → ℝ} (hp : ∀ u, 0 ≤ p u) (hl : Losing A p) (z : V) :
    (max 0 (weight p (fun v => A v z) - weight p (fun v => Second A v z)))^2 ≤
      missingCut A p z := by
  by_cases h : 0 ≤ weight p (fun v => A v z) - weight p (fun v => Second A v z)
  · rw [max_eq_right h, pow_two]
    exact (mul_le_mul_of_nonneg_right (deficit_le_remainder ori hp hl z) h).trans
      (fisher_cut_defect ori hp hl z)
  · rw [max_eq_left (le_of_not_ge h)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    apply sum_nonneg
    intro u _
    apply mul_nonneg (hp u)
    apply sum_nonneg
    intro v _
    have bit_nonneg (P : Prop) : 0 ≤ bit P := by unfold bit; split <;> norm_num
    exact mul_nonneg (mul_nonneg (hp v) (bit_nonneg _)) (bit_nonneg _)

/-- A losing density supported on pairwise adjacent vertices certifies every column
even when the rest of the graph has missing edges. -/
theorem dual_of_clique_support {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {p : V → ℝ} (hp : ∀ u, 0 ≤ p u) (hl : Losing A p)
    (hc : ∀ u v, 0 < p u → 0 < p v → u ≠ v → A u v ∨ A v u) (z : V) :
    weight p (fun v => A v z) ≤ weight p (fun v => Second A v z) := by
  have cut : missingCut A p z = 0 := by
    apply sum_eq_zero
    intro u _
    by_cases hu : p u = 0
    · rw [hu, zero_mul]
    · apply mul_eq_zero_of_right
      apply sum_eq_zero
      intro v _
      by_cases hv : p v = 0
      · simp [hv]
      · have h : ¬ Missing A u v := by
          rintro ⟨hne, hn, hn'⟩
          exact (hc u v (lt_of_le_of_ne (hp u) (Ne.symm hu))
            (lt_of_le_of_ne (hp v) (Ne.symm hv)) hne).elim hn hn'
        simp [bit, h]
  have h := fisher_square_defect ori hp hl z
  rw [cut] at h
  have hmax := le_max_right 0 (weight p (fun v => A v z) - weight p (fun v => Second A v z))
  nlinarith only [h, hmax, sq_nonneg (max 0
    (weight p (fun v => A v z) - weight p (fun v => Second A v z)))]

/-- The extra incoming term has coefficient zero for Seymour and one for Sullivan. -/
def payoffEntry (A : V → V → Prop) (c : ℝ) (u v : V) : ℝ :=
  bit (Second A u v) - bit (A u v) + c * (bit (A v u) - bit (A u v))

theorem pointwise_iff_dual [Nonempty V] (M : V → V → ℝ) :
    (∀ w : V → ℝ, (∀ v, 0 ≤ w v) → ∃ v, 0 ≤ row M w v) ↔
      ∃ p ∈ simplex, ∀ z, 0 ≤ col M p z := by
  constructor
  · intro good
    apply fair_of_no_bad
    rintro ⟨w, hw, bad⟩
    obtain ⟨v, hv⟩ := good w hw.1
    exact (not_lt_of_ge hv) (bad v)
  · rintro ⟨p, hp, good⟩ w hw
    by_contra! hn
    obtain ⟨u, hu⟩ : ∃ u, 0 < p u := by
      by_contra! hz
      have he := sum_eq_zero (s := univ) (fun i _ => le_antisymm (hz i) (hp.1 i))
      linarith only [he, hp.2]
    have hneg := sum_lt_sum (s := univ)
      (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 i) (hn i).le)
      ⟨u, mem_univ u, mul_neg_of_pos_of_neg hu (hn u)⟩
    have hnon := sum_nonneg (s := univ) (fun j _ => mul_nonneg (hw j) (good j))
    rw [← payoff_transpose] at hnon
    exact (not_lt_of_ge hnon) (by simpa only [sum_const_zero, payoff] using hneg)

theorem col_entry (A : V → V → Prop) (c : ℝ) (p : V → ℝ) (z : V) :
    col (payoffEntry A c) p z = weight p (fun u => Second A u z) -
      weight p (fun u => A u z) + c * (weight p (A z) - weight p (fun u => A u z)) := by
  calc
    _ = ∑ u, ((p u * bit (Second A u z) - p u * bit (A u z)) +
            c * (p u * bit (A z u) - p u * bit (A u z))) := by
      apply sum_congr rfl
      intro u _
      unfold payoffEntry
      ring
    _ = _ := by simp only [weight, sum_add_distrib, ← mul_sum, sum_sub_distrib]

theorem row_entry (A : V → V → Prop) (c : ℝ) (w : V → ℝ) (v : V) :
    row (payoffEntry A c) w v = weight w (Second A v) - weight w (A v) +
      c * (weight w (fun z => A z v) - weight w (A v)) := by
  calc
    _ = ∑ z, ((w z * bit (Second A v z) - w z * bit (A v z)) +
            c * (w z * bit (A z v) - w z * bit (A v z))) := by
      apply sum_congr rfl
      intro z _
      unfold payoffEntry
      ring
    _ = _ := by simp only [weight, sum_add_distrib, ← mul_sum, sum_sub_distrib]

theorem weighted_of_clique_support {A : V → V → Prop} [Nonempty V]
    (ori : ∀ u v, A u v → ¬ A v u) {p : V → ℝ} (hp : p ∈ simplex) (hl : Losing A p)
    (hc : ∀ u v, 0 < p u → 0 < p v → u ≠ v → A u v ∨ A v u)
    {c : ℝ} (hc0 : 0 ≤ c) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ u, (1+c) * weight w (A u) ≤ weight w (Second A u) + c * weight w (fun z => A z u) := by
  have cert (z : V) : 0 ≤ col (payoffEntry A c) p z := by
    rw [col_entry]
    exact add_nonneg (sub_nonneg.mpr (dual_of_clique_support ori hp.1 hl hc z))
      (mul_nonneg hc0 (sub_nonneg.mpr (hl z)))
  obtain ⟨u, hu⟩ := (pointwise_iff_dual _).mpr ⟨p, hp, cert⟩ w hw
  rw [row_entry] at hu
  exact ⟨u, by linarith only [hu]⟩

/-- Fisher's tournament theorem for all nonnegative real vertex weights. -/
theorem weighted_seymour_of_tournament {A : V → V → Prop} [Nonempty V]
    (ori : ∀ u v, A u v → ¬ A v u) (complete : ∀ u v, u ≠ v → A u v ∨ A v u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ u, weight w (A u) ≤ weight w (Second A u) := by
  obtain ⟨p, hp, hl⟩ := exists_losing A
  simpa using weighted_of_clique_support ori hp hl (fun u v _ _ => complete u v)
    (c := 0) le_rfl w hw

theorem weighted_sullivan_of_tournament {A : V → V → Prop} [Nonempty V]
    (ori : ∀ u v, A u v → ¬ A v u) (complete : ∀ u v, u ≠ v → A u v ∨ A v u)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ u, 2 * weight w (A u) ≤ weight w (Second A u) + weight w (fun z => A z u) := by
  obtain ⟨p, hp, hl⟩ := exists_losing A
  simpa [one_add_one_eq_two] using weighted_of_clique_support ori hp hl (fun u v _ _ => complete u v)
    (c := 1) zero_le_one w hw

/-- On a tournament the same losing strategy bounds both sides of the zero-sum
game. In particular the optimal margin is exactly zero for both neighborhood laws. -/
theorem tournament_saddle {A : V → V → Prop} [Nonempty V]
    (ori : ∀ u v, A u v → ¬ A v u) (complete : ∀ u v, u ≠ v → A u v ∨ A v u)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ p ∈ simplex, Losing A p ∧ (∀ z, 0 ≤ col (payoffEntry A c) p z) ∧
      ∀ u, row (payoffEntry A c) p u ≤ 0 := by
  obtain ⟨p, hp, hl⟩ := exists_losing A
  refine ⟨p, hp, hl, fun z => ?_, fun u => ?_⟩
  · rw [col_entry]
    exact add_nonneg (sub_nonneg.mpr (dual_of_clique_support ori hp.1 hl
      (fun x y _ _ => complete x y) z)) (mul_nonneg hc (sub_nonneg.mpr (hl z)))
  · have hsub : weight p (Second A u) ≤ weight p (fun z => A z u) := by
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hp.1 v)
      by_cases h : Second A u v
      · have e := (complete u v h.1).resolve_left h.2.1
        simp [bit, h, e]
      · by_cases e : A v u <;> simp [bit, h, e]
    rw [row_entry]
    exact add_nonpos (sub_nonpos.mpr (hsub.trans (hl u)))
      (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (hl u)))

variable {W : Type*} [Fintype W]

/-- Sum the weights of all vertices in each fiber. For an injection this is extension by zero. -/
def pushWeight (f : V → W) (p : V → ℝ) (z : W) : ℝ := ∑ u, if f u = z then p u else 0

theorem sum_push (f : V → W) (p : V → ℝ) (g : W → ℝ) :
    (∑ y, pushWeight f p y * g y) = ∑ x, p x * g (f x) := by
  simp only [pushWeight, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [ite_mul]

theorem pushWeight_mem_simplex (f : V → W) {p : V → ℝ} (hp : p ∈ simplex) :
    pushWeight f p ∈ simplex := by
  refine ⟨fun _ => sum_nonneg (fun x _ => by split <;> simp [hp.1 x]), ?_⟩
  exact (by simpa using sum_push f p (fun _ => 1) :
    (∑ y, pushWeight f p y) = ∑ x, p x).trans hp.2

omit [Fintype V] [Fintype W] in
/-- An independent blow-up preserves exact two-step reachability in both directions. -/
theorem second_pullback {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {f : W → V} (surj : Function.Surjective f) (x y : W) :
    Second (fun u v => A (f u) (f v)) x y ↔ Second A (f x) (f y) := by
  constructor
  · rintro ⟨_, hn, b, e, e'⟩
    refine ⟨?_, hn, f b, e, e'⟩
    intro heq
    rw [heq] at e
    exact ori _ _ e e'
  · rintro ⟨hne, hn, b, e, e'⟩
    obtain ⟨t, rfl⟩ := surj b
    exact ⟨fun h => hne (congrArg f h), hn, t, e, e'⟩

/-- Every split of a quotient distribution over independent twins has exactly the
same column slack, for both Seymour and Sullivan. -/
theorem col_independent_blowup {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {f : W → V} (surj : Function.Surjective f) (c : ℝ) (p : W → ℝ) (z : W) :
    col (payoffEntry (fun u v => A (f u) (f v)) c) p z =
      col (payoffEntry A c) (pushWeight f p) (f z) := by
  unfold col
  rw [sum_push]
  apply sum_congr rfl
  intro x _
  simp only [payoffEntry, second_pullback ori surj x z]

/-- For a certificate on an induced subgraph, zero-extension succeeds precisely when
all added target columns pass. Adding vertices can only create new second neighbors
among the retained pairs. -/
theorem zero_extension_iff {A : W → W → Prop} (f : V ↪ W) {c : ℝ}
    {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (good : ∀ z, 0 ≤ col (payoffEntry (fun u v => A (f u) (f v)) c) p z) :
    (∀ z, 0 ≤ col (payoffEntry A c) (pushWeight f p) z) ↔
      ∀ z, (∀ v, f v ≠ z) → 0 ≤ ∑ v, p v * payoffEntry A c (f v) z := by
  have transfer (z : W) : col (payoffEntry A c) (pushWeight f p) z =
      ∑ v, p v * payoffEntry A c (f v) z := sum_push f p _
  constructor
  · intro h z _
    exact transfer z ▸ h z
  · intro h z
    rw [transfer]
    by_cases covered : ∃ u, f u = z
    · obtain ⟨u, rfl⟩ := covered
      apply (good u).trans
      apply sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (hp v)
      have mono : bit (Second (fun i j => A (f i) (f j)) v u) ≤ bit (Second A (f v) (f u)) := by
        by_cases old : Second (fun i j => A (f i) (f j)) v u
        · obtain ⟨i, hi, hi'⟩ := old.2.2
          have new : Second A (f v) (f u) := ⟨fun e => old.1 (f.injective e), old.2.1, f i, hi, hi'⟩
          simp [bit, old, new]
        · by_cases new : Second A (f v) (f u) <;> simp [bit, old, new]
      unfold payoffEntry
      linarith only [mono]
    · exact h z (fun v e => covered ⟨v, e⟩)

/-- A terminal induced tournament in an arbitrary oriented graph supplies a single
distribution certifying both neighborhood laws. All its mass stays on that tournament. -/
theorem dual_of_terminal_tournament {A : W → W → Prop} [Nonempty V] (f : V ↪ W)
    (ori : ∀ u v, A u v → ¬ A v u)
    (complete : ∀ u v, u ≠ v → A (f u) (f v) ∨ A (f v) (f u))
    (closed : ∀ u z, (∀ v, f v ≠ z) → ¬ A (f u) z) :
    ∃ p ∈ simplex, ∀ c : ℝ, 0 ≤ c → ∀ z, 0 ≤ col (payoffEntry A c) (pushWeight f p) z := by
  let T := fun u v => A (f u) (f v)
  obtain ⟨p, hp, hl⟩ := exists_losing T
  refine ⟨p, hp, fun c hc => ?_⟩
  have old (z : V) : 0 ≤ col (payoffEntry T c) p z := by
    rw [col_entry]
    exact add_nonneg (sub_nonneg.mpr (dual_of_clique_support
      (A := T) (fun u v => ori (f u) (f v)) hp.1 hl (fun u v _ _ => complete u v) z))
      (mul_nonneg hc (sub_nonneg.mpr (hl z)))
  apply (zero_extension_iff f hp.1 old).mpr
  intro z hz
  apply sum_nonneg
  intro v _
  apply mul_nonneg (hp.1 v)
  have h := closed v z hz
  by_cases hs : Second A (f v) z <;> by_cases hi : A z (f v) <;>
    simp [payoffEntry, bit, h, hs, hi, hc]
  linarith only [hc]

/-- The directed six-cycle with the additional arc from five to two. -/
def sixArc (x y : Fin 6) : Prop := y = x + 1 ∨ (x = 5 ∧ y = 2)

theorem six_oriented_triangle_free :
    (∀ x y, sixArc x y → ¬ sixArc y x) ∧
      (∀ x y z, sixArc x y → sixArc y z → ¬ sixArc z x) := by
  unfold sixArc
  decide +kernel

private theorem six_separator (x : Fin 6) :
    5 * skew sixArc 0 x + 6 * skew sixArc 2 x + skew sixArc 3 x + 9 * skew sixArc 4 x +
      payoffEntry sixArc 0 x 1 + 2 * payoffEntry sixArc 0 x 5 = -1 := by
  fin_cases x <;> norm_num [skew, payoffEntry, bit, Second, sixArc, Fin.exists_fin_succ]

/-- No choice of Fisher equilibrium supplies a Seymour dual on this triangle-free graph. -/
theorem six_no_losing_seymour :
    ¬ ∃ p ∈ simplex, Losing sixArc p ∧
      ∀ z, weight p (fun u => sixArc u z) ≤ weight p (fun u => Second sixArc u z) := by
  rintro ⟨p, hp, hl, hs⟩
  have game (z : Fin 6) : 0 ≤ ∑ x, p x * skew sixArc z x := by
    simpa only [skew, mul_sub, sum_sub_distrib, weight, sub_nonneg] using hl z
  have seymour (z : Fin 6) : 0 ≤ ∑ x, p x * payoffEntry sixArc 0 x z := by
    change 0 ≤ col (payoffEntry sixArc 0) p z
    simpa only [col_entry, zero_mul, add_zero, sub_nonneg] using hs z
  have h (x : Fin 6) :
      5 * (p x * skew sixArc 0 x) + 6 * (p x * skew sixArc 2 x) + p x * skew sixArc 3 x +
        9 * (p x * skew sixArc 4 x) + p x * payoffEntry sixArc 0 x 1 +
        2 * (p x * payoffEntry sixArc 0 x 5) = -p x := by
    linear_combination p x * six_separator x
  have total := sum_congr (s₁ := univ) rfl (fun x _ => h x)
  simp only [sum_add_distrib, ← mul_sum, sum_neg_distrib, hp.2] at total
  linarith only [total, game 0, game 2, game 3, game 4, seymour 1, seymour 5]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.exists_losing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.exists_losing

/-- info: 'LeanCH.Fisher.pointwise_iff_dual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.pointwise_iff_dual

/-- info: 'LeanCH.Fisher.fisher_cut_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.fisher_cut_defect

/-- info: 'LeanCH.Fisher.fisher_square_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.fisher_square_defect

/-- info: 'LeanCH.Fisher.dual_of_clique_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.dual_of_clique_support

/-- info: 'LeanCH.Fisher.weighted_of_clique_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.weighted_of_clique_support

/-- info: 'LeanCH.Fisher.weighted_seymour_of_tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.weighted_seymour_of_tournament

/-- info: 'LeanCH.Fisher.weighted_sullivan_of_tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.weighted_sullivan_of_tournament

/-- info: 'LeanCH.Fisher.tournament_saddle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.tournament_saddle

/-- info: 'LeanCH.Fisher.pushWeight_mem_simplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.pushWeight_mem_simplex

/-- info: 'LeanCH.Fisher.second_pullback' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.second_pullback

/-- info: 'LeanCH.Fisher.col_independent_blowup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.col_independent_blowup

/-- info: 'LeanCH.Fisher.zero_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.zero_extension_iff

/-- info: 'LeanCH.Fisher.dual_of_terminal_tournament' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.dual_of_terminal_tournament

/-- info: 'LeanCH.Fisher.six_no_losing_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.six_no_losing_seymour

/-- info: 'LeanCH.Fisher.six_oriented_triangle_free' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.six_oriented_triangle_free

/-- info: 'LeanCH.Fisher.sum_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.sum_push

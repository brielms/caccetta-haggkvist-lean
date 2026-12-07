import checkpoints.subdiagonal.BallWalkCH45
import checkpoints.subdiagonal.BallQuadratic

/-!
# Ball-quadratic laws in the corpus definitions
(`checkpoints/subdiagonal/BallQuadraticBridge.lean`)

Restates `BallQuadratic.lean` with `CHdegAt`, `puncture` and `revPuncture`:

* `chAt_iff_chdegAt`: `CHAt` is `CHdegAt`.
* `reach_eq_puncture`, `coreach_eq_revPuncture`: in a `k`-free digraph the reach sets are the punctured balls.
* `weighted_pair_puncture`, `quad_eq_puncture`: the weighted pair law and the quadratic form on punctured balls.
* `chdegAt_layered_ring`: ring induction with `CHdegAt` hypotheses.
* `chdegAt_of_weights`: a weight with `Q_sym > -1/2` on every digraph gives `CHdegAt q r`.
* `chdegAt_one`: the out-degree-one instance.
-/

set_option autoImplicit false

namespace LeanCH.BallQuadratic

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Subdiagonal

variable {D : CH.Digraph} {V : Finset ℕ}

theorem chAt_iff_chdegAt (q d : ℕ) : CHAt q d ↔ CHdegAt q d := Iff.rfl

/-- In a `k`-free digraph the vertices reached in `1..k` steps are the punctured ball of radius `k`. -/
theorem reach_eq_puncture {u k : ℕ} (hu : u ∈ V) (free : QFree D V k) :
    reach D V u k = puncture D V u k := by
  ext w
  constructor
  · intro hw
    obtain ⟨hwV, j, h1, h2, wk⟩ := mem_reach.mp hw
    have hb : w ∈ ball D V u k := mem_ball.mpr ⟨hwV, j, h2, wk⟩
    rw [ball_eq_insert_puncture hu k] at hb
    rcases mem_insert.mp hb with h | h
    · subst h
      exact absurd wk (free _ j h1 h2)
    · exact h
  · intro hw
    have hb : w ∈ ball D V u k := by
      rw [ball_eq_insert_puncture hu k]
      exact mem_insert_of_mem hw
    obtain ⟨hwV, j, hj, wk⟩ := mem_ball.mp hb
    refine mem_reach.mpr ⟨hwV, j, ?_, hj, wk⟩
    by_contra h0
    have hj0 : j = 0 := by omega
    subst hj0
    cases wk
    exact root_not_mem_puncture hw

/-- In a `k`-free digraph the vertices reaching `u` in `1..k` steps are the reverse punctured ball. -/
theorem coreach_eq_revPuncture {u k : ℕ} (hu : u ∈ V) (free : QFree D V k) :
    coreach D V u k = revPuncture D V u k := by
  ext w
  constructor
  · intro hw
    obtain ⟨hwV, j, h1, h2, wk⟩ := mem_coreach.mp hw
    refine mem_filter.mpr ⟨hwV, ?_⟩
    rw [← reach_eq_puncture hwV free]
    exact mem_reach.mpr ⟨hu, j, h1, h2, wk⟩
  · intro hw
    obtain ⟨hwV, h⟩ := mem_filter.mp hw
    rw [← reach_eq_puncture hwV free] at h
    exact mem_coreach.mpr ⟨hwV, (mem_reach.mp h).2⟩

section Semiring

variable {R : Type*} [CommSemiring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weighted pair law on punctured balls. -/
theorem weighted_pair_puncture {a b u : ℕ} {ψ : ℕ → R} (free : QFree D V (a + b)) (hu : u ∈ V)
    (hψ : ∀ v ∈ V, 0 ≤ ψ v) :
    ψ u + ∑ w ∈ puncture D V u b, ψ w + ∑ w ∈ revPuncture D V u a, ψ w ≤ ∑ w ∈ V, ψ w := by
  rw [← reach_eq_puncture hu (free.mono_bound (Nat.le_add_left b a)),
    ← coreach_eq_revPuncture hu (free.mono_bound (Nat.le_add_right a b))]
  exact weighted_pair free hu hψ

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The quadratic form on punctured balls. -/
theorem quad_eq_puncture {ψ : ℕ → R} {k q : ℕ} (hk : k ≤ q) (free : QFree D V q) :
    quad D V ψ k = ∑ u ∈ V, ∑ w ∈ puncture D V u k, ψ u * ψ w := by
  unfold quad
  exact sum_congr rfl fun u hu => by rw [reach_eq_puncture hu (free.mono_bound hk)]

end Semiring

/-- Ring induction with `CHdegAt` hypotheses. -/
theorem chdegAt_layered_ring {ι : Type*} [Fintype ι] {q r : ℕ} {W : Finset ℕ} (σ : Equiv.Perm ι)
    (B : ι → Finset ℕ) (IH : ∀ d, 1 ≤ d → d < r → CHdegAt q d)
    (free : QFree D W q) (hsub : ∀ i, B i ⊆ W) (hB : ∀ i, (B i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hdeg : ∀ i, ∀ v ∈ B i, r ≤ (outN D (B i ∪ B (σ i)) v).card)
    (hm : q + 1 ≤ Fintype.card ι) :
    q * r < W.card :=
  layered_ring σ B IH free hsub hB hdisj hdeg hm

/-- A weight with `Q_sym > -1/2` on every `q`-free digraph of minimum out-degree `r` gives `CHdegAt q r`. -/
theorem chdegAt_of_weights {q r a b : ℕ} (hab : a + b = q)
    (H : ∀ (D : CH.Digraph) (V : Finset ℕ), V.Nonempty →
      (∀ v ∈ V, r ≤ (outN D V v).card) → QFree D V q →
      ∃ ψ : ℕ → ℝ, (∀ v ∈ V, 0 ≤ ψ v) ∧
        (((q * r : ℕ) : ℝ) - 1) * (∑ v ∈ V, ψ v) ^ 2
          < (V.card : ℝ) * (quad D V ψ a + quad D V ψ b)) :
    CHdegAt q r := by
  subst hab
  intro D V hne hout free
  obtain ⟨ψ, hψ, h⟩ := H D V hne hout free
  exact ch_of_quad free hψ h

/-- The out-degree-one instance, through the uniform criterion. -/
theorem chdegAt_one (q : ℕ) : CHdegAt q 1 :=
  fun _ _ hne hout free => ch_degree_one hne free hout

end LeanCH.BallQuadratic

/-- info: 'LeanCH.BallQuadratic.weighted_pair_puncture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.weighted_pair_puncture

/-- info: 'LeanCH.BallQuadratic.chdegAt_layered_ring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.chdegAt_layered_ring

/-- info: 'LeanCH.BallQuadratic.chdegAt_of_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BallQuadratic.chdegAt_of_weights

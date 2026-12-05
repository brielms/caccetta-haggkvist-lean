import LeanCH.BR.BRq3Base
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Law S, part 24 (claude, 30 Nov): the two-source closure lemma (height-free, generic in `q`, `g`).

Setting: `F` is a closed walk of period `g` (`g = q + δ`, the shortest `Hd`-cycle of WTF') in a digraph with no
closed walk of length `1..q` inside `V`.

* `win` (window): a walk `F i ⇝ F n` (`i, n < g`) of length `e ≤ q` lands at forward distance `d` with
  `1 ≤ d` and `d + q + 1 ≤ e + g` (i.e. `d ≤ e + δ - 1`).
* `two_source` (**two-source closure**): let `X` be a vertex set with `3 ≤ |X| ≤ q`, and `F i`, `F j` two cycle
  vertices at cyclic gaps `j - i ≥ δ + 2` and `g - (j - i) ≥ δ + 2`. If `F i` hits every vertex of `X` except
  possibly `m`, `F j` hits every vertex of `X` except possibly `m'`, and every vertex of `X` with no head on the
  cycle has a head in `X`, then `False`.
  Proof: `Y` = vertices of `X` reached within two steps from both sources; windows `(i, i+δ+2]`, `(j, j+δ+2]`
  are disjoint, so `Y` has no cycle heads, hence a head in `X`, which again lies in `Y`; `Y` has no sink.
No layers are used: this is the height-free core of (S) at `h = 3` (cases (B) of the 30 Nov paper proof).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS22
open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

variable {D : CH.Digraph} {V : Finset ℕ} {F : ℕ → ℕ} {q g : ℕ}

theorem walkF (arc : ∀ n, F (n + 1) ∈ V ∧ D (F n) (F (n + 1)) = true) (a d : ℕ) :
    Walk D V (F a) (F (a + d)) d := by
  induction d with
  | zero => exact .refl _
  | succ d ih =>
    have := (arc (a + d))
    exact ih.snoc this.1 this.2

theorem perk (per : ∀ n, F (n + g) = F n) (a k : ℕ) : F (a + g * k) = F a := by
  induction k with
  | zero => simp
  | succ k ih => rw [show a + g * (k+1) = (a + g * k) + g by ring, per, ih]

theorem Fmod (per : ∀ n, F (n + g) = F n) (n : ℕ) : F (n % g) = F n := by
  have := perk per (n % g) (n / g)
  rw [Nat.mod_add_div] at this
  exact this.symm

theorem memF (g1 : 1 ≤ g) (per : ∀ n, F (n + g) = F n) (arc : ∀ n, F (n + 1) ∈ V ∧ D (F n) (F (n + 1)) = true)
    (n : ℕ) : F n ∈ V := by
  have := (arc (n + g - 1)).1
  rwa [show n + g - 1 + 1 = n + g by omega, per] at this

/-- Detour bound (copy of `ClaudeLawS21.iso_gen`). -/
theorem iso_gen (free : QFree D V q) (perg : ∀ n, F (n + g) = F n)
    (arc : ∀ n, F (n + 1) ∈ V ∧ D (F n) (F (n + 1)) = true)
    {a d e : ℕ} (dg : d < g) (wk : Walk D V (F a) (F (a + d)) e) : d + q + 1 ≤ e + g := by
  by_contra h
  have back := walkF arc (a + d) (g - d)
  rw [show a + d + (g - d) = a + g by omega, perg] at back
  exact free _ _ (by omega) (by omega) (back.append wk)

/-- **Window.** A walk of length `1 ≤ e ≤ q` from `F i` to `F n` (`i, n < g`) ends at forward distance
`d ≥ 1` with `d + q + 1 ≤ e + g`. -/
theorem win (free : QFree D V q) (perg : ∀ n, F (n + g) = F n)
    (arc : ∀ n, F (n + 1) ∈ V ∧ D (F n) (F (n + 1)) = true)
    {i n e : ℕ} (ig : i < g) (ng : n < g) (e1 : 1 ≤ e) (eq : e ≤ q) (wk : Walk D V (F i) (F n) e) :
    ∃ d, 1 ≤ d ∧ d + q + 1 ≤ e + g ∧ (n = i + d ∨ n + g = i + d) := by
  rcases lt_trichotomy i n with h | h | h
  · refine ⟨n - i, by omega, ?_, Or.inl (by omega)⟩
    have wk' : Walk D V (F i) (F (i + (n - i))) e := by rw [show i + (n - i) = n by omega]; exact wk
    exact iso_gen free perg arc (by omega) wk'
  · subst h; exact absurd wk (free _ _ e1 eq)
  · refine ⟨n + g - i, by omega, ?_, Or.inr (by omega)⟩
    have wk' : Walk D V (F i) (F (i + (n + g - i))) e := by
      rw [show i + (n + g - i) = n + g by omega, perg]; exact wk
    exact iso_gen free perg arc (by omega) wk'

theorem gap_arith {q g i j k e1 e2 d1 d2 : ℕ} (q3 : 3 ≤ q) (ij : i < j)
    (gap1 : g - q + 2 ≤ j - i) (gap2 : (j - i) + (g - q + 2) ≤ g) (e1b : e1 ≤ 2) (e2b : e2 ≤ 2)
    (d1a : 1 ≤ d1) (d1b : d1 + q + 1 ≤ e1 + 1 + g) (d2a : 1 ≤ d2) (d2b : d2 + q + 1 ≤ e2 + 1 + g)
    (h1 : k = i + d1 ∨ k + g = i + d1) (h2 : k = j + d2 ∨ k + g = j + d2) : False := by
  omega

/-- **Two-source closure** (height-free). -/
theorem two_source (free : QFree D V q) (perg : ∀ n, F (n + g) = F n)
    (arc : ∀ n, F (n + 1) ∈ V ∧ D (F n) (F (n + 1)) = true) (q3 : 3 ≤ q)
    {X : Finset ℕ} (XV : X ⊆ V) (Xq : X.card ≤ q) (X3 : 3 ≤ X.card)
    {i j m m' : ℕ} (ij : i < j) (jg : j < g)
    (gap1 : g - q + 2 ≤ j - i) (gap2 : (j - i) + (g - q + 2) ≤ g)
    (hitA : ∀ v ∈ X, v ≠ m → D (F i) v = true) (hitB : ∀ v ∈ X, v ≠ m' → D (F j) v = true)
    (head : ∀ v ∈ X, (∀ n, ¬ D v (F n) = true) → ∃ w ∈ X, D v w = true) : False := by
  classical
  have g1 : 1 ≤ g := by omega
  have loop : ∀ v, v ∈ V → ¬ D v v = true := fun v vV h =>
    free v 1 le_rfl (by omega) (.step vV h (.refl v))
  -- reach within two steps from a source
  have reach2 : ∀ (s mm : ℕ), (∀ v ∈ X, v ≠ mm → D (F s) v = true) → ∀ v ∈ X,
      (v ≠ mm ∨ ∃ w ∈ X, w ≠ mm ∧ D w v = true) → ∃ e, 1 ≤ e ∧ e ≤ 2 ∧ Walk D V (F s) v e := by
    intro s mm hit v vX hv
    rcases hv with h | ⟨w, wX, wm, wv⟩
    · exact ⟨1, le_rfl, by omega, .step (XV vX) (hit v vX h) (.refl v)⟩
    · exact ⟨2, by omega, le_rfl, .step (XV wX) (hit w wX wm) (.step (XV vX) wv (.refl v))⟩
  set Y := X.filter (fun v => (v ≠ m ∨ ∃ w ∈ X, w ≠ m ∧ D w v = true) ∧
    (v ≠ m' ∨ ∃ w ∈ X, w ≠ m' ∧ D w v = true)) with hY
  have YX : Y ⊆ X := filter_subset _ _
  -- vertices of `Y` have no head on the cycle
  have blind : ∀ v ∈ Y, ∀ n, ¬ D v (F n) = true := by
    intro v vY n hn
    obtain ⟨vX, hA, hB⟩ := mem_filter.mp vY
    rw [← Fmod perg n] at hn
    have ng : n % g < g := Nat.mod_lt _ (by omega)
    have FV := memF g1 perg arc (n % g)
    obtain ⟨e1, e1a, e1b, w1⟩ := reach2 i m hitA v vX hA
    obtain ⟨e2, e2a, e2b, w2⟩ := reach2 j m' hitB v vX hB
    obtain ⟨d1, d1a, d1b, h1⟩ := win free perg arc (by omega) ng (by omega) (by omega) (w1.snoc FV hn)
    obtain ⟨d2, d2a, d2b, h2⟩ := win free perg arc jg ng (by omega) (by omega) (w2.snoc FV hn)
    exact gap_arith q3 ij gap1 gap2 e1b e2b d1a d1b d2a d2b h1 h2
  have closed : ∀ v ∈ Y, ∃ w ∈ Y, D v w = true := by
    intro v vY
    obtain ⟨vX, -, -⟩ := mem_filter.mp vY
    obtain ⟨w, wX, vw⟩ := head v vX (blind v vY)
    have wv : w ≠ v := fun e => loop v (XV vX) (by rw [e] at vw; exact vw)
    refine ⟨w, mem_filter.mpr ⟨wX, ?_, ?_⟩, vw⟩
    · by_cases h : w = m
      · exact Or.inr ⟨v, vX, by rw [← h]; exact wv.symm, vw⟩
      · exact Or.inl h
    · by_cases h : w = m'
      · exact Or.inr ⟨v, vX, by rw [← h]; exact wv.symm, vw⟩
      · exact Or.inl h
  have Yne : Y.Nonempty := by
    have c : 0 < ((X.erase m).erase m').card := by
      have := Finset.pred_card_le_card_erase (s := X) (a := m)
      have := Finset.pred_card_le_card_erase (s := X.erase m) (a := m')
      omega
    obtain ⟨v, hv⟩ := card_pos.mp c
    have h1 := ne_of_mem_erase hv
    have h2 := mem_erase.mp (mem_of_mem_erase hv)
    exact ⟨v, mem_filter.mpr ⟨h2.2, Or.inl h2.1, Or.inl h1⟩⟩
  obtain ⟨t, tY, ht⟩ := exists_sink (free.mono_set (YX.trans XV)) Yne ((card_le_card YX).trans Xq)
  obtain ⟨w, wY, tw⟩ := closed t tY
  exact ht w wY tw

end LeanCH.BR.ClaudeLawS22

open LeanCH.BR.ClaudeLawS22 in
#print axioms win
open LeanCH.BR.ClaudeLawS22 in
#print axioms two_source

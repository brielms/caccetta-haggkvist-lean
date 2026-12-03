import LeanCH.BR.CH.Conjecture
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Exact Finite-`n` Flag-Algebra Sum-of-Squares Engine

For any finite loopless triangle-free oriented graph `G` on `n ≥ 1` vertices,
every `N`-tuple `τ : Fin N → Fin n` (including tuples with repeated vertices)
induces a loopless triangle-free oriented graph `induced G τ` on `Fin N`.

Consequently, for any family of integer-valued flag weights `w` (with type size `t`
and free-vertex count `m` satisfying `t + 2m = N`) and any integer-valued out-degree
multipliers `y` on `(N - 1)`-vertex graphs, the exact finite-`n` sum over all
`τ : Fin N → Fin n` equals a non-negative sum of squares plus an exact out-degree
excess sum — with **zero** `o(1)` asymptotic error for every finite `n ≥ 1`.

Combining this with an exact `q`-fold blow-up and excess-arc deletion (which turns
minimum out-degree `≥ (p/q) n` into exact out-regularity `d⁺(v) = p n` on `q n`
vertices while preserving triangle-freeness) yields a pure-integer finite-`n`
contradiction whenever the `S_N`-symmetrized certificate evaluates strictly negative
on every `N`-vertex triangle-free oriented graph.
-/

namespace LeanCH.FlagSOS

open Finset

/-- An adjacency relation on `Fin N`. -/
@[ext]
structure FinDigraph (N : ℕ) where
  adj : Fin N → Fin N → Bool

/-- A `FinDigraph N` is loopless, oriented (no 2-cycles), and triangle-free (no 3-cycles). -/
def FinDigraph.TriFree {N : ℕ} (H : FinDigraph N) : Prop :=
  (∀ i, H.adj i i = false) ∧
  (∀ i j, H.adj i j = true → H.adj j i = false) ∧
  (∀ i j k, H.adj i j = true → H.adj j k = true → H.adj k i = false)

/-- Induced `FinDigraph N` along a tuple `τ : Fin N → Fin n` (repeats allowed). -/
def induced {N n : ℕ} (G : CH.Digraph) (τ : Fin N → Fin n) : FinDigraph N :=
  ⟨fun i j => G (τ i).val (τ j).val⟩

/-- Pullback of a `FinDigraph N` along a vertex permutation `σ`. -/
def FinDigraph.permute {N : ℕ} (H : FinDigraph N) (σ : Equiv.Perm (Fin N)) : FinDigraph N :=
  ⟨fun i j => H.adj (σ i) (σ j)⟩

lemma FinDigraph.permute_permute {N : ℕ} (H : FinDigraph N)
    (π σ : Equiv.Perm (Fin N)) :
    (H.permute π).permute σ = H.permute (π * σ) := by
  ext i j
  rfl

lemma FinDigraph.permute_one {N : ℕ} (H : FinDigraph N) :
    H.permute 1 = H := by
  ext i j
  rfl

lemma induced_comp_perm {N n : ℕ} (G : CH.Digraph) (τ : Fin N → Fin n)
    (σ : Equiv.Perm (Fin N)) :
    induced G (τ ∘ σ) = (induced G τ).permute σ :=
  rfl

/-- Every tuple `τ : Fin N → Fin n` in a loopless triangle-free digraph induces a
loopless, oriented, triangle-free `FinDigraph N` (even when `τ` has repeated vertices). -/
theorem induced_triFree {N n : ℕ} {G : CH.Digraph}
    (hloop : CH.Loopless G n)
    (hno3 : ¬ CH.HasDirectedCycleAtMost G n 3)
    (τ : Fin N → Fin n) :
    (induced G τ).TriFree := by
  have h1 : ∀ i, G (τ i).val (τ i).val = false :=
    fun i => hloop (τ i).val (τ i).isLt
  have h2 : ∀ i j, G (τ i).val (τ j).val = true → G (τ j).val (τ i).val = false := by
    intro i j hij
    cases hji : G (τ j).val (τ i).val with
    | false => rfl
    | true =>
      exfalso
      apply hno3
      have hne : (τ i).val ≠ (τ j).val := by
        intro heq
        rw [heq] at hij
        rw [h1 j] at hij
        exact Bool.noConfusion hij
      refine ⟨[(τ i).val, (τ j).val], ?_, by simp⟩
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · simp [hne]
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact (τ i).isLt
        · exact (τ j).isLt
      · exact ⟨hij, trivial⟩
      · exact hji
  have h3 : ∀ i j k, G (τ i).val (τ j).val = true → G (τ j).val (τ k).val = true →
      G (τ k).val (τ i).val = false := by
    intro i j k hij hjk
    cases hki : G (τ k).val (τ i).val with
    | false => rfl
    | true =>
      exfalso
      apply hno3
      have hne_ij : (τ i).val ≠ (τ j).val := by
        intro heq; rw [heq, h1 j] at hij; exact Bool.noConfusion hij
      have hne_jk : (τ j).val ≠ (τ k).val := by
        intro heq; rw [heq, h1 k] at hjk; exact Bool.noConfusion hjk
      have hne_ik : (τ i).val ≠ (τ k).val := by
        intro heq; rw [heq, h1 k] at hki; exact Bool.noConfusion hki
      refine ⟨[(τ i).val, (τ j).val, (τ k).val], ?_, by simp⟩
      refine ⟨by simp, ?_, ?_, ?_, ?_⟩
      · simp [hne_ij, hne_ik, hne_jk]
      · intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact (τ i).isLt
        · exact (τ j).isLt
        · exact (τ k).isLt
      · exact ⟨hij, hjk, trivial⟩
      · exact hki
  exact ⟨h1, h2, h3⟩

/-- `S_N`-symmetrization of a graph functional `F : FinDigraph N → ℤ`. -/
def symmetrize {N : ℕ} (F : FinDigraph N → ℤ) (H : FinDigraph N) : ℤ :=
  ∑ σ : Equiv.Perm (Fin N), F (H.permute σ)

/-- `symmetrize F` is invariant under arbitrary vertex relabeling. -/
theorem symmetrize_permute {N : ℕ} (F : FinDigraph N → ℤ)
    (H : FinDigraph N) (π : Equiv.Perm (Fin N)) :
    symmetrize F (H.permute π) = symmetrize F H := by
  unfold symmetrize
  refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ (fun σ => ?_)
  simp [FinDigraph.permute_permute]

/-- Summing over all tuples `τ : Fin N → Fin n` is invariant under permuting coordinates. -/
theorem sum_induced_permute {N n : ℕ} (G : CH.Digraph)
    (σ : Equiv.Perm (Fin N)) (F : FinDigraph N → ℤ) :
    ∑ τ : Fin N → Fin n, F ((induced G τ).permute σ) =
    ∑ τ : Fin N → Fin n, F (induced G τ) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) _ _ (fun τ => ?_)
  rfl

/-- Summing `symmetrize F (induced G τ)` over all `τ` multiplies the unsymmetrized sum by `N!`. -/
theorem sum_symmetrize {N n : ℕ} (G : CH.Digraph) (F : FinDigraph N → ℤ) :
    ∑ τ : Fin N → Fin n, symmetrize F (induced G τ) =
    (Fintype.card (Equiv.Perm (Fin N)) : ℤ) * ∑ τ : Fin N → Fin n, F (induced G τ) := by
  unfold symmetrize
  rw [Finset.sum_comm]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      ∑ τ : Fin N → Fin n, F ((induced G τ).permute σ) =
      ∑ τ : Fin N → Fin n, F (induced G τ) :=
    fun σ => sum_induced_permute G σ F
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-! ### Exact Finite-`n` Cauchy–Schwarz Sum-of-Squares Identity -/

/-- Left index embedding `Fin (t + m) → Fin N` for `t + m + m = N`. -/
def leftIdx {t m N : ℕ} (hN : t + m + m = N) (i : Fin (t + m)) : Fin N :=
  ⟨i.val, by omega⟩

/-- Right index embedding `Fin (t + m) → Fin N` for `t + m + m = N`, fixing `0..t-1`
and shifting `t..t+m-1` to `t+m..t+2m-1`. -/
def rightIdx {t m N : ℕ} (hN : t + m + m = N) (i : Fin (t + m)) : Fin N :=
  if h : i.val < t then ⟨i.val, by omega⟩ else ⟨i.val + m, by omega⟩

/-- Left `(t + m)`-vertex induced subgraph of `H : FinDigraph N`. -/
def subLeft {t m N : ℕ} (hN : t + m + m = N) (H : FinDigraph N) : FinDigraph (t + m) :=
  ⟨fun i j => H.adj (leftIdx hN i) (leftIdx hN j)⟩

/-- Right `(t + m)`-vertex induced subgraph of `H : FinDigraph N`. -/
def subRight {t m N : ℕ} (hN : t + m + m = N) (H : FinDigraph N) : FinDigraph (t + m) :=
  ⟨fun i j => H.adj (rightIdx hN i) (rightIdx hN j)⟩

/-- Split `Fin N → Fin n` into `(Fin t → Fin n) × (Fin m → Fin n) × (Fin m → Fin n)`. -/
def splitTupleEquiv {t m N n : ℕ} (hN : t + m + m = N) :
    (Fin N → Fin n) ≃ (Fin t → Fin n) × (Fin m → Fin n) × (Fin m → Fin n) where
  toFun τ :=
    (fun i => τ ⟨i.val, by omega⟩,
     fun j => τ ⟨t + j.val, by omega⟩,
     fun k => τ ⟨t + m + k.val, by omega⟩)
  invFun p := fun i =>
    if h1 : i.val < t then p.1 ⟨i.val, h1⟩
    else if h2 : i.val < t + m then p.2.1 ⟨i.val - t, by omega⟩
    else p.2.2 ⟨i.val - (t + m), by omega⟩
  left_inv τ := by
    funext i
    by_cases h1 : i.val < t
    · simp [h1]
    · by_cases h2 : i.val < t + m
      · simp only [h1, ↓reduceDIte, h2]
        congr 1; apply Fin.ext; dsimp; omega
      · simp only [h1, ↓reduceDIte, h2]
        congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, x, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      simp [i.isLt]
    · funext j
      have h1 : ¬ (t + j.val < t) := by omega
      have h2 : t + j.val < t + m := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1; apply Fin.ext; dsimp; omega
    · funext k
      have h1 : ¬ (t + m + k.val < t) := by omega
      have h2 : ¬ (t + m + k.val < t + m) := by omega
      simp only [h1, ↓reduceDIte, h2]
      congr 1; apply Fin.ext; dsimp; omega

/-- Glue root tuple `u : Fin t → Fin n` and free tuple `x : Fin m → Fin n`. -/
def glueTuple {t m n : ℕ} (u : Fin t → Fin n) (x : Fin m → Fin n) : Fin (t + m) → Fin n :=
  fun i => if h : i.val < t then u ⟨i.val, h⟩ else x ⟨i.val - t, by omega⟩

/-- Exact finite-`n` sum-of-squares identity: for any integer flag weight `w`,
the sum of `w(subLeft τ) * w(subRight τ)` over all `τ : Fin N → Fin n` is a sum of
squares, hence non-negative for every finite `n`. -/
theorem sum_sos_eq_sum_sq {t m N n : ℕ} (hN : t + m + m = N) (G : CH.Digraph)
    (w : FinDigraph (t + m) → ℤ) :
    ∑ τ : Fin N → Fin n,
      w (subLeft hN (induced G τ)) * w (subRight hN (induced G τ)) =
    ∑ u : Fin t → Fin n,
      (∑ x : Fin m → Fin n, w (induced G (glueTuple u x))) ^ 2 := by
  have heq :
      ∑ τ : Fin N → Fin n,
        w (subLeft hN (induced G τ)) * w (subRight hN (induced G τ)) =
      ∑ p : (Fin t → Fin n) × (Fin m → Fin n) × (Fin m → Fin n),
        w (induced G (glueTuple p.1 p.2.1)) * w (induced G (glueTuple p.1 p.2.2)) := by
    refine Fintype.sum_equiv (splitTupleEquiv hN) _ _ (fun τ => ?_)
    have hidxL : ∀ k : Fin (t + m),
        glueTuple (splitTupleEquiv hN τ).1 (splitTupleEquiv hN τ).2.1 k = τ (leftIdx hN k) := by
      intro k
      by_cases hk : k.val < t
      · simp [glueTuple, splitTupleEquiv, leftIdx, hk]
      · simp only [glueTuple, splitTupleEquiv, leftIdx, Equiv.coe_fn_mk, hk, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    have hidxR : ∀ k : Fin (t + m),
        glueTuple (splitTupleEquiv hN τ).1 (splitTupleEquiv hN τ).2.2 k = τ (rightIdx hN k) := by
      intro k
      by_cases hk : k.val < t
      · simp [glueTuple, splitTupleEquiv, rightIdx, hk]
      · simp only [glueTuple, splitTupleEquiv, rightIdx, Equiv.coe_fn_mk, hk, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
    have hL : subLeft hN (induced G τ) =
        induced G (glueTuple (splitTupleEquiv hN τ).1 (splitTupleEquiv hN τ).2.1) := by
      ext i j; simp [subLeft, induced, hidxL]
    have hR : subRight hN (induced G τ) =
        induced G (glueTuple (splitTupleEquiv hN τ).1 (splitTupleEquiv hN τ).2.2) := by
      ext i j; simp [subRight, induced, hidxR]
    rw [hL, hR]
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Fintype.sum_prod_type, sq, Finset.sum_mul_sum]

theorem sum_sos_nonneg {t m N n : ℕ} (hN : t + m + m = N) (G : CH.Digraph)
    (w : FinDigraph (t + m) → ℤ) :
    0 ≤ ∑ τ : Fin N → Fin n,
      w (subLeft hN (induced G τ)) * w (subRight hN (induced G τ)) := by
  rw [sum_sos_eq_sum_sq hN G w]
  exact Finset.sum_nonneg (fun u _ => sq_nonneg _)

/-! ### Exact Finite-`n` Out-Degree Excess Identity -/

/-- Out-degree of vertex `v` inside `Fin n`. -/
def outDeg (G : CH.Digraph) (n : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w : Fin n => G v.val w.val = true)).card

/-- Restrict `H : FinDigraph N` to its first `N - 1` vertices `0..N-2`. -/
def subInit {N : ℕ} (H : FinDigraph N) : FinDigraph (N - 1) :=
  ⟨fun i j => H.adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩⟩

/-- Split `Fin N → Fin n` into `(Fin (N - 1) → Fin n) × Fin n` when `1 ≤ N`. -/
def splitLastEquiv {N n : ℕ} (hN : 1 ≤ N) :
    (Fin N → Fin n) ≃ (Fin (N - 1) → Fin n) × Fin n where
  toFun τ := (fun i => τ ⟨i.val, by omega⟩, τ ⟨N - 1, by omega⟩)
  invFun p := fun i => if h : i.val < N - 1 then p.1 ⟨i.val, h⟩ else p.2
  left_inv τ := by
    funext i
    by_cases h : i.val < N - 1
    · simp [h]
    · simp only [h, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨τ', z⟩
    refine Prod.ext ?_ ?_
    · funext i
      simp [i.isLt]
    · simp

/-- Exact finite-`n` out-degree identity: summing `y(subInit τ) * (q * 1_{τ(0)→τ(N-1)} - p)`
over all `τ : Fin N → Fin n` equals `∑ τ', y(τ') * (q * d⁺(τ'(0)) - p * n)`. -/
theorem sum_out_eq {N n : ℕ} (hN : 2 ≤ N) (G : CH.Digraph)
    (p q : ℤ) (y : FinDigraph (N - 1) → ℤ) :
    ∑ τ : Fin N → Fin n,
      y (subInit (induced G τ)) *
        (q * (if G (τ ⟨0, by omega⟩).val (τ ⟨N - 1, by omega⟩).val = true then 1 else 0) - p) =
    ∑ τ' : Fin (N - 1) → Fin n,
      y (induced G τ') * (q * (outDeg G n (τ' ⟨0, by omega⟩) : ℤ) - p * (n : ℤ)) := by
  have heq :
      ∑ τ : Fin N → Fin n,
        y (subInit (induced G τ)) *
          (q * (if G (τ ⟨0, by omega⟩).val (τ ⟨N - 1, by omega⟩).val = true then 1 else 0) - p) =
      ∑ pair : (Fin (N - 1) → Fin n) × Fin n,
        y (induced G pair.1) *
          (q * (if G (pair.1 ⟨0, by omega⟩).val pair.2.val = true then 1 else 0) - p) := by
    refine Fintype.sum_equiv (splitLastEquiv (by omega : 1 ≤ N)) _ _ (fun τ => ?_)
    rfl
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun τ' _ => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 :
      (∑ z : Fin n, (if G (τ' ⟨0, by omega⟩).val z.val = true then (1 : ℤ) else 0)) =
      (outDeg G n (τ' ⟨0, by omega⟩) : ℤ) := by
    unfold outDeg
    rw [Finset.sum_boole]
  have h2 : (∑ _z : Fin n, p) = p * (n : ℤ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  rw [h1, h2]

theorem sum_out_nonneg {N n : ℕ} (hN : 2 ≤ N) (G : CH.Digraph)
    (p q : ℤ) (y : FinDigraph (N - 1) → ℤ)
    (hy : ∀ H, 0 ≤ y H)
    (hdeg : ∀ v : Fin n, p * (n : ℤ) ≤ q * (outDeg G n v : ℤ)) :
    0 ≤ ∑ τ : Fin N → Fin n,
      y (subInit (induced G τ)) *
        (q * (if G (τ ⟨0, by omega⟩).val (τ ⟨N - 1, by omega⟩).val = true then 1 else 0) - p) := by
  rw [sum_out_eq hN G p q y]
  refine Finset.sum_nonneg (fun τ' _ => mul_nonneg (hy _) ?_)
  have := hdeg (τ' ⟨0, by omega⟩)
  linarith

theorem sum_out_eq_zero_of_regular {N n : ℕ} (hN : 2 ≤ N) (G : CH.Digraph)
    (p q : ℤ) (y : FinDigraph (N - 1) → ℤ)
    (hreg : ∀ v : Fin n, q * (outDeg G n v : ℤ) = p * (n : ℤ)) :
    ∑ τ : Fin N → Fin n,
      y (subInit (induced G τ)) *
        (q * (if G (τ ⟨0, by omega⟩).val (τ ⟨N - 1, by omega⟩).val = true then 1 else 0) - p) = 0 := by
  rw [sum_out_eq hN G p q y]
  refine Finset.sum_eq_zero (fun τ' _ => ?_)
  rw [hreg (τ' ⟨0, by omega⟩), sub_self, mul_zero]

/-! ### Exact Finite-`n` `q`-Blow-up + Excess Arc Deletion to Out-Regularity -/

/-- Exact `q`-fold blow-up of `G`: vertex `u` represents `(u / q, u % q)`. -/
def blowup (G : CH.Digraph) (q : ℕ) : CH.Digraph :=
  fun u w => G (u / q) (w / q)

private lemma blowup_loopless {G : CH.Digraph} {n q : ℕ}
    (hloop : CH.Loopless G n) : CH.Loopless (blowup G q) (q * n) := by
  intro u hu
  unfold blowup
  exact hloop (u / q) (Nat.div_lt_of_lt_mul (mul_comm q n ▸ hu))

private lemma blowup_no_tri {G : CH.Digraph} {n q : ℕ}
    (hloop : CH.Loopless G n) (hno3 : ¬ CH.HasDirectedCycleAtMost G n 3) :
    ¬ CH.HasDirectedCycleAtMost (blowup G q) (q * n) 3 := by
  rintro ⟨verts, hcyc, hlen⟩
  cases verts with
  | nil => exact hcyc
  | cons a rest =>
    cases rest with
    | nil => exact hcyc.1 rfl
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        rcases hcyc with ⟨_, _, hlt, ⟨hab, _⟩, hba⟩
        dsimp [List.getLastD] at hba
        have ha : a / q < n := Nat.div_lt_of_lt_mul (mul_comm q n ▸ hlt a (by simp))
        have hb : b / q < n := Nat.div_lt_of_lt_mul (mul_comm q n ▸ hlt b (by simp))
        have hne : a / q ≠ b / q := by
          intro heq
          unfold blowup at hab
          rw [heq, hloop (b / q) hb] at hab
          exact Bool.noConfusion hab
        apply hno3
        refine ⟨[a / q, b / q], ?_, by simp⟩
        refine ⟨by simp, by simp [hne], ?_, ⟨hab, trivial⟩, hba⟩
        intro v hv
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl <;> assumption
      | cons c rest3 =>
        cases rest3 with
        | nil =>
          rcases hcyc with ⟨_, _, hlt, ⟨hab, hbc, _⟩, hca⟩
          dsimp [List.getLastD] at hca
          have ha : a / q < n := Nat.div_lt_of_lt_mul (mul_comm q n ▸ hlt a (by simp))
          have hb : b / q < n := Nat.div_lt_of_lt_mul (mul_comm q n ▸ hlt b (by simp))
          have hc : c / q < n := Nat.div_lt_of_lt_mul (mul_comm q n ▸ hlt c (by simp))
          have hne_ab : a / q ≠ b / q := by
            intro heq; unfold blowup at hab; rw [heq, hloop (b / q) hb] at hab; exact Bool.noConfusion hab
          have hne_bc : b / q ≠ c / q := by
            intro heq; unfold blowup at hbc; rw [heq, hloop (c / q) hc] at hbc; exact Bool.noConfusion hbc
          have hne_ac : a / q ≠ c / q := by
            intro heq; unfold blowup at hca; rw [← heq, hloop (a / q) ha] at hca; exact Bool.noConfusion hca
          apply hno3
          refine ⟨[a / q, b / q, c / q], ?_, by simp⟩
          refine ⟨by simp, by simp [hne_ab, hne_ac, hne_bc], ?_, ⟨hab, hbc, trivial⟩, hca⟩
          intro v hv
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl <;> assumption
        | cons d rest4 =>
          simp at hlen

private lemma blowup_outDeg_ge {G : CH.Digraph} {n r q : ℕ} (hq : 0 < q)
    (hdeg : CH.MinOutdegreeAtLeast G n r) (u : Fin (q * n)) :
    q * r ≤ outDeg (blowup G q) (q * n) u := by
  have huq : u.val / q < n := Nat.div_lt_of_lt_mul u.isLt
  obtain ⟨l, hlen, hnodup, hin⟩ := hdeg (u.val / q) huq
  let f : { p // p ∈ l.toFinset ×ˢ Finset.range q } → Fin (q * n) := fun p =>
    ⟨p.1.1 * q + p.1.2, by
      have hp := Finset.mem_product.mp p.2
      have hw : p.1.1 < n := (hin p.1.1 (List.mem_toFinset.mp hp.1)).1
      have hc : p.1.2 < q := Finset.mem_range.mp hp.2
      have h1 : p.1.1 * q + p.1.2 < (p.1.1 + 1) * q := by nlinarith
      have h2 : (p.1.1 + 1) * q ≤ n * q := Nat.mul_le_mul_right q hw
      have h3 : n * q = q * n := mul_comm n q
      omega⟩
  let S : Finset (Fin (q * n)) := (l.toFinset ×ˢ Finset.range q).attach.image f
  have hsub : S ⊆ Finset.univ.filter (fun w : Fin (q * n) => blowup G q u.val w.val = true) := by
    intro w hw
    simp only [S, f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
    rcases hw with ⟨⟨v, c⟩, hvc, rfl⟩
    have hp := Finset.mem_product.mp hvc
    have hv : G (u.val / q) v = true := (hin v (List.mem_toFinset.mp hp.1)).2
    have hc : c < q := Finset.mem_range.mp hp.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold blowup
    have hdiv : (v * q + c) / q = v := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hc, Nat.zero_add]
    rw [hdiv]
    exact hv
  have hinj : ∀ a ∈ (l.toFinset ×ˢ Finset.range q).attach,
      ∀ b ∈ (l.toFinset ×ˢ Finset.range q).attach, f a = f b → a = b := by
    intro a _ b _ hab
    have hval : a.1.1 * q + a.1.2 = b.1.1 * q + b.1.2 := congrArg Fin.val hab
    have ha2 : a.1.2 < q := Finset.mem_range.mp (Finset.mem_product.mp a.2).2
    have hb2 : b.1.2 < q := Finset.mem_range.mp (Finset.mem_product.mp b.2).2
    have hdiv_a : (a.1.1 * q + a.1.2) / q = a.1.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt ha2, Nat.zero_add]
    have hdiv_b : (b.1.1 * q + b.1.2) / q = b.1.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt hb2, Nat.zero_add]
    have h1 : a.1.1 = b.1.1 := by rw [← hdiv_a, ← hdiv_b, hval]
    have h2 : a.1.2 = b.1.2 := by rw [h1] at hval; omega
    apply Subtype.ext
    exact Prod.ext h1 h2
  have hcard : S.card = q * r := by
    rw [Finset.card_image_of_injOn hinj]
    rw [Finset.card_attach, Finset.card_product, List.toFinset_card_of_nodup hnodup, hlen,
        Finset.card_range, mul_comm]
  calc q * r = S.card := hcard.symm
    _ ≤ outDeg (blowup G q) (q * n) u := Finset.card_le_card hsub

/-- Exact finite-`n` out-regularization: any loopless triangle-free digraph on `n ≥ 1`
vertices with minimum out-degree `r` satisfying `p * n ≤ q * r` (`q > 0`) admits a
loopless triangle-free digraph `G'` on `n' = q * n ≥ 1` vertices where every vertex has
exact out-degree `p * n` (so `q * outDeg G' n' v = p * n'`). -/
theorem exists_out_regular_blowup {n r p q : ℕ} {G : CH.Digraph}
    (hq : 0 < q) (hbound : p * n ≤ q * r)
    (hloop : CH.Loopless G n) (hno3 : ¬ CH.HasDirectedCycleAtMost G n 3)
    (hdeg : CH.MinOutdegreeAtLeast G n r) :
    ∃ G' : CH.Digraph,
      CH.Loopless G' (q * n) ∧
      ¬ CH.HasDirectedCycleAtMost G' (q * n) 3 ∧
      ∀ v : Fin (q * n), (q : ℤ) * (outDeg G' (q * n) v : ℤ) = (p : ℤ) * ((q * n : ℕ) : ℤ) := by
  have hpick : ∀ u : Fin (q * n),
      ∃ S : Finset (Fin (q * n)),
        S ⊆ Finset.univ.filter (fun w : Fin (q * n) => blowup G q u.val w.val = true) ∧
        S.card = p * n := by
    intro u
    exact Finset.exists_subset_card_eq (le_trans hbound (blowup_outDeg_ge hq hdeg u))
  choose S hSsub hScard using hpick
  let G' : CH.Digraph := fun u w =>
    if hu : u < q * n then
      if hw : w < q * n then decide (⟨w, hw⟩ ∈ S ⟨u, hu⟩) else false
    else false
  have hsub_edge : ∀ u w, G' u w = true → blowup G q u w = true := by
    intro u w h
    dsimp only [G'] at h
    split_ifs at h with hu hw
    · have hmem : ⟨w, hw⟩ ∈ S ⟨u, hu⟩ := of_decide_eq_true h
      exact (Finset.mem_filter.mp (hSsub ⟨u, hu⟩ hmem)).2
  refine ⟨G', ?_, ?_, ?_⟩
  · intro u hu
    cases h : G' u u with
    | false => rfl
    | true =>
      have hb := hsub_edge u u h
      rw [blowup_loopless hloop u hu] at hb
      exact Bool.noConfusion hb
  · intro hcyc
    apply blowup_no_tri hloop hno3
    rcases hcyc with ⟨verts, hc, hlen⟩
    refine ⟨verts, ?_, hlen⟩
    cases verts with
    | nil => exact hc
    | cons a rest =>
      rcases hc with ⟨hne, hnd, hlt, hedges, hlast⟩
      refine ⟨hne, hnd, hlt, ?_, hsub_edge _ _ hlast⟩
      have hwalk : ∀ prev l, CH.EdgesFrom G' prev l → CH.EdgesFrom (blowup G q) prev l := by
        intro prev l
        induction l generalizing prev with
        | nil => intro _; trivial
        | cons x xs ih =>
          intro ⟨h1, h2⟩
          exact ⟨hsub_edge _ _ h1, ih x h2⟩
      exact hwalk a rest hedges
  · intro v
    have hdeg_eq : outDeg G' (q * n) v = p * n := by
      unfold outDeg
      have hset : Finset.univ.filter (fun w : Fin (q * n) => G' v.val w.val = true) = S v := by
        ext w
        simp [G', v.isLt]
      rw [hset, hScard v]
    rw [hdeg_eq]
    push_cast
    ring

/-! ### Master Finite-`n` Contradiction Principle -/

/-- If `F` has non-negative tuple sum over `Fin N → Fin n` (`n > 0`) while `symmetrize F H < 0`
for every triangle-free oriented graph `H : FinDigraph N`, then `False`. -/
theorem false_of_sum_nonneg_of_symmetrize_neg {N n : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hloop : CH.Loopless G n) (hno3 : ¬ CH.HasDirectedCycleAtMost G n 3)
    (F : FinDigraph N → ℤ)
    (hnonneg : 0 ≤ ∑ τ : Fin N → Fin n, F (induced G τ))
    (hneg : ∀ H : FinDigraph N, H.TriFree → symmetrize F H < 0) :
    False := by
  have h1 : 0 ≤ ∑ τ : Fin N → Fin n, symmetrize F (induced G τ) := by
    rw [sum_symmetrize]
    exact mul_nonneg (Nat.cast_nonneg _) hnonneg
  have hne : (Finset.univ : Finset (Fin N → Fin n)).Nonempty :=
    ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
  have h2 : ∑ τ : Fin N → Fin n, symmetrize F (induced G τ) < 0 := by
    have := Finset.sum_lt_sum_of_nonempty hne (f := fun τ : Fin N → Fin n => symmetrize F (induced G τ))
      (g := fun _ => (0 : ℤ)) (fun τ _ => hneg (induced G τ) (induced_triFree hloop hno3 τ))
    simpa using this
  linarith

end LeanCH.FlagSOS

/-
  LeanCH/DATG/MEQC2AndLinialShoshani.lean
  Wave 10 Strike #1 (`DATG v10-HR`, Lead `L21`) — Modular Leaf Module:
  - **`E1` (Exact Finite Cyclic-Block Equivalence `EQC(2) ⇔ M-EQC2`):**
    Defines `MEQC2`, `WeightedMEQC2`, and `meqc2Psi`, proves the exact finite cyclic-block
    equivalence `unweighted_eulerian_eqc2_iff_meqc2` (plus the `QFree(q)` DAG lift
    `unweighted_eulerian_eqc2_implies_dag_meqc2`) and `meqc2_implies_weightedEulerianCH4`.
  - **`E2` (Arc-Minimal Deletion `L-DEL1` & 6-Line Linial–Shoshani Poset Cut Theorem):**
    Proves `meqc2_deficit_sub_arcs`, `meqc2_L_DEL1` (`e(Δ, Σ) = 0`),
    `linial_shoshani_poset_large_cut` (`2 ∑ min(d^+, d^-) ≤ |A|` and `∃ cut, |A| ≤ 2 e(B, U)`),
    and `weighted_linial_shoshani_poset_cut` via `HalfRadius.rat_ker_dense_in_real_ker`.
  - **`E3` (Infinite-Family `EQC(2)` & `CH(4)` Closures):**
    - `E3(a)`: `ttFree_weighted_eqc2` & `ttFree_qfree4_weightedEulerianCH4`
    - `E3(b)`: `maxDeg2_eulerian_eqc2`
    - `E3(c)`: `dRegular_qfree_pred_eqc2` (`∀ d ≥ 3`) & `five_regular_CH4_unconditional` (`21 ≤ n`)
  - **`E4` (`E_{1/2}` Dual Bridge on `QFree(4)`):**
    Defines `symCoreMat` and `eLambdaMat`, proves `qfree4_two_eHalf_ge`
    (`2 E_{1/2} ≥ I + 3A + Aᵀ - J`), and `qfree4_eHalf_implies_ch4_and_ch3`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.HalfRadius

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.16B. `EQC(2) ⇔ M-EQC2`, Linial–Shoshani Poset Cut, Infinite Families,
            and the `E_{1/2}` Dual Bridge (`Wave 10 Strike #1`)
    ========================================================================== -/

/-! ### Part 1 — Theorem `E1`: Exact Equivalence `EQC(2) ⇔ M-EQC2` -/

/-- Exact integer `M-EQC2` functional `Ψ(D) = 2 ∑ min(d⁺, d⁻) - |H_2|`. -/
def OrientedDigraph.meqc2Psi {n : ℕ} (D : OrientedDigraph n) : ℤ :=
  2 * (∑ v : Fin n, (min (D.outNbrs v).card (D.inNbrs v).card : ℤ)) - (D.twoBallCount : ℤ)

/-- Unweighted non-Eulerian `M-EQC2` on `QFree(m)` digraphs. -/
def MEQC2 (m : ℕ) : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
    2 * ∑ v : Fin n, min (D.outNbrs v).card (D.inNbrs v).card ≤ D.twoBallCount

/-- Weighted non-Eulerian `M-EQC2` on `QFree(m)` digraphs. -/
def WeightedMEQC2 (m : ℕ) : Prop :=
  ∀ (n : ℕ) (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
    ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
      2 * ∑ v : Fin n, w v * min (∑ j ∈ D.outNbrs v, w j) (∑ j ∈ D.inNbrs v, w j) ≤
        ∑ i : Fin n, ∑ j : Fin n, w i * D.twoBallMat i j * w j

/-- Exact `ℤ` identity: `Ψ(D) = 2 |A| - |H_2| - ∑ |d⁺ - d⁻|`. -/
lemma meqc2Psi_eq_two_arc_sub_twoBall_sub_imbal {n : ℕ} (D : OrientedDigraph n) :
    D.meqc2Psi =
      2 * (arcCount D : ℤ) - (D.twoBallCount : ℤ) -
        ∑ v : Fin n, |((D.outNbrs v).card : ℤ) - ((D.inNbrs v).card : ℤ)| := by
  have hsum_out : ∑ v : Fin n, (D.outNbrs v).card = arcCount D := by
    rw [arcCount_eq_sum_ite]
    exact Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
  have hsum_in : ∑ v : Fin n, (D.inNbrs v).card = arcCount D := by
    rw [arcCount_eq_sum_ite, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
  have hmin : ∀ a b : ℤ, 2 * min a b = a + b - |a - b| := fun a b => by
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring
  unfold OrientedDigraph.meqc2Psi
  have h1 : 2 * ∑ v : Fin n, (min (D.outNbrs v).card (D.inNbrs v).card : ℤ) =
      ∑ v : Fin n, ((D.outNbrs v).card : ℤ) + ∑ v : Fin n, ((D.inNbrs v).card : ℤ) -
        ∑ v : Fin n, |((D.outNbrs v).card : ℤ) - ((D.inNbrs v).card : ℤ)| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by
      simpa [Nat.cast_min] using hmin ((D.outNbrs v).card : ℤ) ((D.inNbrs v).card : ℤ)
  have ho : ∑ v : Fin n, ((D.outNbrs v).card : ℤ) = (arcCount D : ℤ) := by exact_mod_cast hsum_out
  have hi : ∑ v : Fin n, ((D.inNbrs v).card : ℤ) = (arcCount D : ℤ) := by exact_mod_cast hsum_in
  linarith

/-- For any finite digraph `B` with no directed cycles (DAG), `hasDirectedCycleLe` fails for all `q`. -/
def OrientedDigraph.IsAcyclic {n : ℕ} (B : OrientedDigraph n) : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ v : Fin n, ¬B.hasWalk k v v

/-- Elementary cyclic-shift identities on `Fin M` (avoiding `Nat.mod` blindspots in `omega`). -/
private lemma meqc2_circ_add (M a r : ℕ) (_ : 0 < M) (ha : a < M) (hr : r < M) :
    ((a + r) % M + M - a) % M = r := by
  by_cases h1 : a + r < M
  · rw [Nat.mod_eq_of_lt h1, show a + r + M - a = r + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · rw [show a + r = (a + r - M) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a + r - M < M by omega),
      show a + r - M + M - a = r by omega, Nat.mod_eq_of_lt hr]

private lemma meqc2_circ_sub (M b r : ℕ) (_ : 0 < M) (hb : b < M) (hr : r < M) :
    (b + M - (b + M - r) % M) % M = r := by
  by_cases h1 : r ≤ b
  · rw [show b + M - r = (b - r) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show b - r < M by omega), show b + M - (b - r) = r + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · rw [Nat.mod_eq_of_lt (show b + M - r < M by omega),
      show b + M - (b + M - r) = r by omega, Nat.mod_eq_of_lt hr]

private lemma meqc2_circ_step (M a b : ℕ) (_ : 0 < M) (ha : a < M) (hb : b < M) :
    (a + (b + M - a) % M) % M = b := by
  by_cases h1 : a ≤ b
  · rw [show b + M - a = (b - a) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show b - a < M by omega), show a + (b - a) = b by omega, Nat.mod_eq_of_lt hb]
  · rw [Nat.mod_eq_of_lt (show b + M - a < M by omega), show a + (b + M - a) = b + M by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

private lemma meqc2_circ_inj_r (M a x y : ℕ) (hM : 0 < M) (ha : a < M) (hx : x < M) (hy : y < M)
    (heq : (x + M - a) % M = (y + M - a) % M) : x = y := by
  rw [← meqc2_circ_step M a x hM ha hx, heq, meqc2_circ_step M a y hM ha hy]

private lemma meqc2_circ_inj_l (M b x y : ℕ) (hM : 0 < M) (hb : b < M) (hx : x < M) (hy : y < M)
    (heq : (b + M - x) % M = (b + M - y) % M) : x = y := by
  rw [← meqc2_circ_sub M b x hM hb hx, heq, meqc2_circ_sub M b y hM hb hy]

private lemma meqc2_shift_interval_card (h bound : ℕ) (hh : 0 < h) (hb : bound < h) (t1 : Fin h) :
    (Finset.univ.filter fun t2 : Fin h =>
      1 ≤ (t2.val + h - t1.val) % h ∧ (t2.val + h - t1.val) % h ≤ bound).card = bound := by
  refine (Finset.card_bij (fun t2 _ => (t2.val + h - t1.val) % h - 1)
    (fun t2 ht2 => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht2).2; omega))
    (fun a ha b hb' heq => Fin.ext (by
      have ha' := (Finset.mem_filter.mp ha).2; have hb'' := (Finset.mem_filter.mp hb').2
      exact meqc2_circ_inj_r h t1.val a.val b.val hh t1.isLt a.isLt b.isLt (by omega)))
    (fun s hs => by
      have hs_lt : s < bound := Finset.mem_range.mp hs
      let t2 : Fin h := ⟨(t1.val + (s + 1)) % h, Nat.mod_lt _ hh⟩
      have hsh : (t2.val + h - t1.val) % h = s + 1 :=
        meqc2_circ_add h t1.val (s + 1) hh t1.isLt (by omega)
      exact ⟨t2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩)).trans
    (Finset.card_range bound)

private lemma meqc2_shift_in_interval_card (h bound : ℕ) (hh : 0 < h) (hb : bound < h) (t2 : Fin h) :
    (Finset.univ.filter fun t1 : Fin h =>
      1 ≤ (t2.val + h - t1.val) % h ∧ (t2.val + h - t1.val) % h ≤ bound).card = bound := by
  refine (Finset.card_bij (fun t1 _ => (t2.val + h - t1.val) % h - 1)
    (fun t1 ht1 => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp ht1).2; omega))
    (fun a ha b hb' heq => Fin.ext (by
      have ha' := (Finset.mem_filter.mp ha).2; have hb'' := (Finset.mem_filter.mp hb').2
      exact meqc2_circ_inj_l h t2.val a.val b.val hh t2.isLt a.isLt b.isLt (by omega)))
    (fun s hs => by
      have hs_lt : s < bound := Finset.mem_range.mp hs
      let t1 : Fin h := ⟨(t2.val + h - (s + 1)) % h, Nat.mod_lt _ hh⟩
      have hsh : (t2.val + h - t1.val) % h = s + 1 :=
        meqc2_circ_sub h t2.val (s + 1) hh t2.isLt (by omega)
      exact ⟨t1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩, by omega⟩)).trans
    (Finset.card_range bound)

private lemma meqc2_triple_card_eq {h m N : ℕ}
    (e : (Fin h × Fin m × Fin N) ≃ Fin (Fintype.card (Fin h × Fin m × Fin N)))
    (P : Fin h × Fin m × Fin N → Prop) [DecidablePred P] :
    (Finset.univ.filter fun y : Fin (Fintype.card (Fin h × Fin m × Fin N)) => P (e.symm y)).card =
      ∑ t : Fin h, ∑ j : Fin m, (Finset.univ.filter fun b : Fin N => P (t, j, b)).card := by
  have h1 : (Finset.univ.filter fun y : Fin (Fintype.card (Fin h × Fin m × Fin N)) => P (e.symm y)).card =
      (Finset.univ.filter P).card :=
    Finset.card_bij (fun y _ => e.symm y)
      (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
      (fun _ _ _ _ heq => e.symm.injective heq)
      (fun v hv => ⟨e v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hv).2⟩,
        e.symm_apply_apply v⟩)
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm

private lemma meqc2_circ_lt_row (N cap : ℕ) (hN : 0 < N) (hcap : cap ≤ N) (a : Fin N) :
    (Finset.univ.filter fun b : Fin N => decide ((b.val + N - a.val) % N < cap) = true).card = cap := by
  have hbij : (Finset.univ.filter fun b : Fin N => decide ((b.val + N - a.val) % N < cap) = true).card =
      (Finset.univ.filter fun r : Fin N => r.val < cap).card :=
    Finset.card_bij (fun b _ => (⟨(b.val + N - a.val) % N, Nat.mod_lt _ hN⟩ : Fin N))
      (fun b hb => Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (Finset.mem_filter.mp hb).2⟩)
      (fun b1 _ b2 _ heq => Fin.ext (meqc2_circ_inj_r N a.val b1.val b2.val hN a.isLt b1.isLt b2.isLt
        (by simpa using congrArg Fin.val heq)))
      (fun r hr => by
        have hr_lt : r.val < cap := (Finset.mem_filter.mp hr).2
        have heq_r := meqc2_circ_add N a.val r.val hN a.isLt r.isLt
        exact ⟨⟨(a.val + r.val) % N, Nat.mod_lt _ hN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (by dsimp only; rwa [heq_r])⟩,
          Fin.ext heq_r⟩)
  rw [hbij]
  exact (Finset.card_bij (fun (r : Fin N) _ => r.val)
    (fun _ hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ heq => Fin.ext heq)
    (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hcap⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans
    (Finset.card_range _)

private lemma meqc2_circ_lt_col (N cap : ℕ) (hN : 0 < N) (hcap : cap ≤ N) (b : Fin N) :
    (Finset.univ.filter fun a : Fin N => decide ((b.val + N - a.val) % N < cap) = true).card = cap := by
  have hbij : (Finset.univ.filter fun a : Fin N => decide ((b.val + N - a.val) % N < cap) = true).card =
      (Finset.univ.filter fun r : Fin N => r.val < cap).card :=
    Finset.card_bij (fun a _ => (⟨(b.val + N - a.val) % N, Nat.mod_lt _ hN⟩ : Fin N))
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true (Finset.mem_filter.mp ha).2⟩)
      (fun a1 _ a2 _ heq => Fin.ext (meqc2_circ_inj_l N b.val a1.val a2.val hN b.isLt a1.isLt a2.isLt
        (by simpa using congrArg Fin.val heq)))
      (fun r hr => by
        have hr_lt : r.val < cap := (Finset.mem_filter.mp hr).2
        have heq_r := meqc2_circ_sub N b.val r.val hN b.isLt r.isLt
        exact ⟨⟨(b.val + N - r.val) % N, Nat.mod_lt _ hN⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (by dsimp only; rwa [heq_r])⟩,
          Fin.ext heq_r⟩)
  rw [hbij]
  exact (Finset.card_bij (fun (r : Fin N) _ => r.val)
    (fun _ hr => Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ heq => Fin.ext heq)
    (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hcap⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans
    (Finset.card_range _)

private lemma meqc2_sum_erase_ite {α : Type*} [Fintype α] [DecidableEq α]
    (x : α) (P : α → Prop) [DecidablePred P] (hPx : ¬P x) (a b : ℕ) :
    ∑ y ∈ Finset.univ.erase x, (if y = x then a else if P y then b else 0) =
      (Finset.univ.filter P).card * b := by
  have h1 : ∑ y ∈ Finset.univ.erase x, (if y = x then a else if P y then b else 0) =
      ∑ y : α, if P y then b else 0 := by
    rw [← Finset.add_sum_erase Finset.univ (fun y => if P y then b else 0) (Finset.mem_univ x)]
    simp only [hPx, ↓reduceIte, zero_add]
    exact Finset.sum_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
  rw [h1, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]

private lemma meqc2_cyclic_shift_twoBallCount {m h N k : ℕ}
    (B : OrientedDigraph m)
    (e : (Fin h × Fin m × Fin N) ≃ Fin (Fintype.card (Fin h × Fin m × Fin N)))
    (D : OrientedDigraph (Fintype.card (Fin h × Fin m × Fin N)))
    (hh : 0 < h) (h2kh : 2 * k < h)
    (hD_ball2 : ∀ (t1 t2 : Fin h) (i j : Fin m) (a b : Fin N),
      D.cumBall 2 (e (t1, i, a)) (e (t2, j, b)) = true ↔
        if t1 = t2 then B.cumBall 2 i j = true
        else 1 ≤ (t2.val + h - t1.val) % h ∧ (t2.val + h - t1.val) % h ≤ 2 * k) :
    (D.twoBallCount : ℤ) =
      (h : ℤ) * ((N : ℤ) ^ 2 * (B.twoBallCount : ℤ) + 2 * (k : ℤ) * (m : ℤ) ^ 2 * (N : ℤ) ^ 2) := by
  let shift : Fin h → Fin h → ℕ := fun t1 t2 => (t2.val + h - t1.val) % h
  have hshift_self : ∀ t : Fin h, shift t t = 0 := fun t => by
    dsimp [shift]; rw [show t.val + h - t.val = h by have := t.isLt; omega, Nat.mod_self]
  have hshift2_card := meqc2_shift_interval_card h (2 * k) hh h2kh
  have hcard_V := meqc2_triple_card_eq e
  rw [OrientedDigraph.twoBallCount_eq_sum_card,
    show ∑ x : Fin (Fintype.card (Fin h × Fin m × Fin N)), (D.kOutBall 2 x).card =
      ∑ v : Fin h × Fin m × Fin N, (D.kOutBall 2 (e v)).card from (Equiv.sum_comp e _).symm,
    Fintype.sum_prod_type]
  have hrow : ∀ t1 i a,
      (D.kOutBall 2 (e (t1, i, a))).card = (B.kOutBall 2 i).card * N + 2 * k * (m * N) := by
    intro t1 i a
    change (Finset.univ.filter fun y => D.cumBall 2 (e (t1, i, a)) y = true).card = _
    have heq_f : (Finset.univ.filter fun y => D.cumBall 2 (e (t1, i, a)) y = true) =
        Finset.univ.filter fun y => D.cumBall 2 (e (t1, i, a)) (e (e.symm y)) = true := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply]
    rw [heq_f, hcard_V (fun v => D.cumBall 2 (e (t1, i, a)) (e v) = true)]
    have hterm : ∀ t2 : Fin h,
        ∑ j : Fin m, (Finset.univ.filter fun b : Fin N =>
          D.cumBall 2 (e (t1, i, a)) (e (t2, j, b)) = true).card =
          if t2 = t1 then (B.kOutBall 2 i).card * N
          else if 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ 2 * k then m * N else 0 := fun t2 => by
      simp_rw [hD_ball2 t1 t2 i]
      by_cases ht : t2 = t1
      · subst ht; simp only [↓reduceIte]
        calc ∑ j : Fin m, (Finset.univ.filter fun _ : Fin N => B.cumBall 2 i j = true).card
            = ∑ j : Fin m, if B.cumBall 2 i j = true then N else 0 :=
                Finset.sum_congr rfl fun j _ => by by_cases hb : B.cumBall 2 i j = true <;> simp [hb]
          _ = (B.kOutBall 2 i).card * N := by
                rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
      · simp only [Ne.symm ht, ↓reduceIte, ht]
        by_cases hs : 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ 2 * k
        · dsimp only [shift] at hs ⊢
          simp only [hs, and_self, ↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
            Finset.sum_const, smul_eq_mul]
        · dsimp only [shift] at hs ⊢
          simp only [hs, ↓reduceIte, Finset.filter_false, Finset.card_empty, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun t2 _ => hterm t2,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t1)]
    simp only [↓reduceIte]; congr 1
    rw [meqc2_sum_erase_ite t1 (fun t2 => 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ 2 * k)
      (by rw [hshift_self t1]; omega), hshift2_card t1]
  rw [Nat.cast_sum]
  have hinner : ∀ t : Fin h,
      ((∑ p : Fin m × Fin N, (D.kOutBall 2 (e (t, p))).card : ℕ) : ℤ) =
        (N : ℤ) ^ 2 * (B.twoBallCount : ℤ) + 2 * (k : ℤ) * (m : ℤ) ^ 2 * (N : ℤ) ^ 2 := fun t => by
    rw [Fintype.sum_prod_type]
    simp_rw [hrow t]
    rw [B.twoBallCount_eq_sum_card]
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [Finset.sum_congr rfl fun t _ => hinner t,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Core finite cyclic-block embedding for `Theorem E1`:
    given `B` on `m` vertices (`QFree(2)`, or acyclic for arbitrary `q ≥ 2`), constructs an
    unweighted Eulerian `QFree(q)` digraph `D` with exact identity
    `2 |A(D)| - |H_2(D)| = h * N^2 * Ψ(B)` for explicit positive `h, N`. -/
theorem meqc2_cyclic_block_embedding {m q : ℕ} (hq : 2 ≤ q) (B : OrientedDigraph m)
    (hacyc : q = 2 ∨ B.IsAcyclic) :
    ∃ (M : ℕ) (D : OrientedDigraph M) (h N : ℕ),
      0 < h ∧ 0 < N ∧ ¬D.hasDirectedCycleLe q ∧ D.IsEulerian ∧
      2 * (arcCount D : ℤ) - (D.twoBallCount : ℤ) = (h : ℤ) * (N : ℤ) ^ 2 * B.meqc2Psi := by
  let u : Fin m → ℤ := fun i => ((B.outNbrs i).card : ℤ) - ((B.inNbrs i).card : ℤ)
  let up : Fin m → ℕ := fun i => (u i).toNat
  let un : Fin m → ℕ := fun i => (-u i).toNat
  have hsum_u : ∑ i : Fin m, u i = 0 := by
    have ho : ∑ i : Fin m, (B.outNbrs i).card = arcCount B := by
      rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
    have hi : ∑ i : Fin m, (B.inNbrs i).card = arcCount B := by
      rw [arcCount_eq_sum_ite, Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
    simp only [u, Finset.sum_sub_distrib]
    have hoZ : ∑ i : Fin m, ((B.outNbrs i).card : ℤ) = (arcCount B : ℤ) := by exact_mod_cast ho
    have hiZ : ∑ i : Fin m, ((B.inNbrs i).card : ℤ) = (arcCount B : ℤ) := by exact_mod_cast hi
    linarith
  let Up : ℕ := ∑ i : Fin m, up i
  have hsum_up_eq_un : ∑ i : Fin m, un i = Up := by
    have hpt : ∀ i : Fin m, (up i : ℤ) - (un i : ℤ) = u i := fun i => by
      dsimp [up, un]; omega
    have hsub : ((∑ i : Fin m, up i : ℕ) : ℤ) - ((∑ i : Fin m, un i : ℕ) : ℤ) = 0 := by
      rw [Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
      simpa [hpt] using hsum_u
    omega
  have hsum_abs : ∑ i : Fin m, |u i| = 2 * (Up : ℤ) := by
    have hpt : ∀ i : Fin m, |u i| = (up i : ℤ) + (un i : ℤ) := fun i => by
      dsimp [up, un]
      rcases le_or_gt 0 (u i) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    calc ∑ i : Fin m, |u i|
        = ∑ i : Fin m, ((up i : ℤ) + (un i : ℤ)) := Finset.sum_congr rfl fun i _ => hpt i
      _ = (∑ i : Fin m, (up i : ℤ)) + ∑ i : Fin m, (un i : ℤ) := Finset.sum_add_distrib
      _ = (Up : ℤ) + (Up : ℤ) := by
            have h1 : ∑ i : Fin m, (up i : ℤ) = (Up : ℤ) := by exact_mod_cast rfl
            have h2 : ∑ i : Fin m, (un i : ℤ) = (Up : ℤ) := by exact_mod_cast hsum_up_eq_un
            rw [h1, h2]
      _ = 2 * (Up : ℤ) := by ring
  by_cases hUp0 : Up = 0
  · refine ⟨m, B, 1, 1, Nat.one_pos, Nat.one_pos, ?_, ?_, ?_⟩
    · rcases hacyc with rfl | ha
      · exact B.not_hasDirectedCycleLe_two
      · rintro ⟨k, hk1, _, v, hv⟩; exact ha k hk1 v hv
    · intro v
      have h0 : |u v| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (u i)).mp
          (by rw [hsum_abs, hUp0]; simp) v (Finset.mem_univ v)
      have huv : u v = 0 := abs_eq_zero.mp h0
      dsimp [u] at huv; omega
    · rw [meqc2Psi_eq_two_arc_sub_twoBall_sub_imbal,
        show ∑ v : Fin m, |((B.outNbrs v).card : ℤ) - ((B.inNbrs v).card : ℤ)| = 2 * (Up : ℤ) from hsum_abs,
        hUp0]
      simp
  · have hUp_pos : 0 < Up := Nat.pos_of_ne_zero hUp0
    let k : ℕ := 4 * Up
    let N : ℕ := 4 * k * Up
    let h : ℕ := q * k + 1
    let d : Fin m → Fin m → ℕ := fun i j => 4 * up i * un j
    have hk_pos : 0 < k := by omega
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hh_pos : 0 < h := by omega
    have hN_eq : N = 16 * Up * Up := by dsimp [N, k]; ring
    have hd_le : ∀ i j : Fin m, 4 * d i j ≤ N := fun i j => by
      have h1 : up i ≤ Up := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : un j ≤ Up := by
        rw [← hsum_up_eq_un]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      dsimp [d]; rw [hN_eq]; nlinarith
    have hd_diag : ∀ i : Fin m, d i i = 0 := fun i => by
      dsimp [d, up, un]
      by_cases hpos : 0 < u i
      · have : (-u i).toNat = 0 := by omega
        simp [this]
      · have : (u i).toNat = 0 := by omega
        simp [this]
    have hd_out_sum : ∀ i : Fin m, ∑ j : Fin m, d i j = 4 * up i * Up := fun i => by
      dsimp [d]; rw [← Finset.mul_sum, hsum_up_eq_un]
    have hd_in_sum : ∀ j : Fin m, ∑ i : Fin m, d i j = 4 * Up * un j := fun j => by
      dsimp [d]; rw [← Finset.sum_mul, show ∑ i : Fin m, 4 * up i = 4 * Up from by
        rw [← Finset.mul_sum]]
    have hd_total : ∑ i : Fin m, ∑ j : Fin m, d i j = 4 * Up * Up := by
      rw [Finset.sum_congr rfl fun i _ => hd_out_sum i]
      calc ∑ i : Fin m, 4 * up i * Up
          = (∑ i : Fin m, up i) * (4 * Up) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = 4 * Up * Up := by dsimp [Up]; ring
    let Zbin : Fin m → Fin N → Fin m → Fin N → Bool :=
      fun i a j b => decide ((b.val + N - a.val) % N < d i j)
    let Mbin : Fin m → Fin N → Fin m → Fin N → Bool :=
      fun i a j b => !Zbin i a j b
    -- Exact circulant arithmetic helpers (reusing top-level private lemmas).
    have hcirc_add := meqc2_circ_add
    have hcirc_sub := meqc2_circ_sub
    have hcirc_step := meqc2_circ_step
    have hcirc_inj_r := meqc2_circ_inj_r
    have hcirc_inj_l := meqc2_circ_inj_l
    have h2kh_top : 2 * k < h := by
      have : 2 * k ≤ q * k := Nat.mul_le_mul_right k hq
      omega
    have hkh_top : k < h := by omega
    -- Exact circulant degree: `|{b | Zbin i a j b}| = d i j` and `|{a | Zbin i a j b}| = d i j`.
    have hZ_row : ∀ i a j, (Finset.univ.filter fun b : Fin N => Zbin i a j b = true).card = d i j :=
      fun i a j => meqc2_circ_lt_row N (d i j) hN_pos (by have := hd_le i j; omega) a
    have hZ_col : ∀ i j b, (Finset.univ.filter fun a : Fin N => Zbin i a j b = true).card = d i j :=
      fun i j b => meqc2_circ_lt_col N (d i j) hN_pos (by have := hd_le i j; omega) b
    have hM_row : ∀ i a j, (Finset.univ.filter fun b : Fin N => Mbin i a j b = true).card = N - d i j := by
      intro i a j
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun b => Zbin i a j b = true)
      have heq : (Finset.univ.filter fun b : Fin N => Mbin i a j b = true) =
          Finset.univ.filter fun b : Fin N => ¬(Zbin i a j b = true) := by
        ext b; simp [Mbin]
      rw [heq]; rw [hZ_row i a j, Finset.card_univ, Fintype.card_fin] at hc; omega
    have hM_col : ∀ i j b, (Finset.univ.filter fun a : Fin N => Mbin i a j b = true).card = N - d i j := by
      intro i j b
      have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
        (p := fun a => Zbin i a j b = true)
      have heq : (Finset.univ.filter fun a : Fin N => Mbin i a j b = true) =
          Finset.univ.filter fun a : Fin N => ¬(Zbin i a j b = true) := by
        ext a; simp [Mbin]
      rw [heq]; rw [hZ_col i j b, Finset.card_univ, Fintype.card_fin] at hc; omega
    have hM_exists : ∀ i j b, ∃ c : Fin N, Mbin i c j b = true := fun i j b => by
      have hpos : 0 < (Finset.univ.filter fun c : Fin N => Mbin i c j b = true).card := by
        rw [hM_col i j b]; have := hd_le i j; omega
      obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
    let V := Fin h × Fin m × Fin N
    let e := Fintype.equivFin V
    let shift : Fin h → Fin h → ℕ := fun t1 t2 => (t2.val + h - t1.val) % h
    have hshift_zero : ∀ t1 t2 : Fin h, shift t1 t2 = 0 ↔ t1 = t2 := fun t1 t2 => by
      dsimp [shift]; have h1 := t1.isLt; have h2 := t2.isLt
      constructor
      · intro hs; apply Fin.ext
        by_cases hle : t1.val ≤ t2.val
        · rw [show t2.val + h - t1.val = (t2.val - t1.val) + h by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hs; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hs; omega
      · rintro rfl; rw [show t1.val + h - t1.val = h by omega, Nat.mod_self]
    have hshift_anti : ∀ t1 t2 : Fin h, 1 ≤ shift t1 t2 → shift t1 t2 ≤ k →
        ¬(1 ≤ shift t2 t1 ∧ shift t2 t1 ≤ k) := by
      intro t1 t2 h1 h2 ⟨h3, h4⟩
      have hsum : (shift t1 t2 + shift t2 t1) % h = 0 := by
        have ht1 := t1.isLt; have ht2 := t2.isLt
        have hs1 := hcirc_step h t1.val t2.val hh_pos ht1 ht2
        have hs2 := hcirc_step h t2.val t1.val hh_pos ht2 ht1
        calc (shift t1 t2 + shift t2 t1) % h
            = ((t1.val + (shift t1 t2 + shift t2 t1)) % h + h - t1.val) % h :=
                (hcirc_add h t1.val ((shift t1 t2 + shift t2 t1) % h) hh_pos ht1 (Nat.mod_lt _ hh_pos)).symm
                  |>.trans (by congr 1; congr 1; congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
          _ = (t1.val + h - t1.val) % h := by
                have hstep12 : (t1.val + (shift t1 t2 + shift t2 t1)) % h = t1.val := by
                  rw [← add_assoc, ← Nat.mod_add_mod]
                  change ((t1.val + (t2.val + h - t1.val) % h) % h + shift t2 t1) % h = t1.val
                  rw [hs1]; exact hs2
                rw [hstep12]
          _ = 0 := by rw [show t1.val + h - t1.val = h by omega, Nat.mod_self]
      have hlt : shift t1 t2 + shift t2 t1 < h := by
        have : h = q * k + 1 := rfl
        have : 2 * k < h := by nlinarith
        omega
      rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    let adjV : V → V → Bool := fun ⟨t1, i, a⟩ ⟨t2, j, b⟩ =>
      if t1 = t2 then B.adj i j
      else if 1 ≤ shift t1 t2 && shift t1 t2 ≤ k then Mbin i a j b
      else false
    let D : OrientedDigraph (Fintype.card V) :=
      { adj := fun x y => adjV (e.symm x) (e.symm y)
        irrefl := fun x => by rcases e.symm x with ⟨t, i, a⟩; simp [adjV, B.irrefl]
        antisymm := fun x y hxy => by
          rcases hx : e.symm x with ⟨t1, i, a⟩
          rcases hy : e.symm y with ⟨t2, j, b⟩
          change adjV (e.symm x) (e.symm y) = true at hxy
          rw [hx, hy] at hxy
          by_cases ht : t1 = t2
          · subst ht; simp [adjV, B.antisymm i j (by simpa [adjV] using hxy)]
          · simp only [adjV, ht, Ne.symm ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hxy ⊢
            split_ifs at hxy with hs
            · simp only [show ¬(1 ≤ shift t2 t1 ∧ shift t2 t1 ≤ k) from
                fun hs' => hshift_anti t1 t2 hs.1 hs.2 hs', ↓reduceIte] }
    have hD_free : ¬D.hasDirectedCycleLe q := by
      have hwalk_shift : ∀ (L : ℕ) (x y : V),
          (∀ (r : ℕ), r ≤ L → True) →
          D.hasWalk L (e x) (e y) →
          ∃ s : ℕ, s ≤ L * k ∧ (x.1.val + s) % h = y.1.val ∧ (s = 0 → B.hasWalk L x.2.1 y.2.1) := by
        intro L; induction L with
        | zero =>
            intro x y _ hw; change e x = e y at hw
            have heq := e.injective hw; subst heq
            exact ⟨0, by simp, Nat.mod_eq_of_lt x.1.isLt, fun _ => rfl⟩
        | succ L ih =>
            intro ⟨t1, i, a⟩ y _ ⟨w, hxw, hwy⟩
            rcases hw_eq : e.symm w with ⟨t', i', a'⟩
            have hxw' : adjV (t1, i, a) (t', i', a') = true := by
              simpa [D, e, hw_eq] using hxw
            have hw' : D.hasWalk L (e (t', i', a')) (e y) := by
              have : e (t', i', a') = w := by rw [← hw_eq, e.apply_symm_apply]
              rwa [this]
            obtain ⟨s2, hs2_le, hs2_mod, hs2_B⟩ := ih (t', i', a') y (fun _ _ => trivial) hw'
            by_cases ht : t1 = t'
            · subst ht
              have hB1 : B.adj i i' = true := by simpa [adjV] using hxw'
              exact ⟨s2, by nlinarith, hs2_mod, fun hs0 => ⟨i', hB1, hs2_B hs0⟩⟩
            · simp only [adjV, ht, ↓reduceIte] at hxw'
              split_ifs at hxw' with hs1
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs1
                refine ⟨shift t1 t' + s2, by nlinarith [hs1.2], ?_, fun h0 => by omega⟩
                have hstep : (t1.val + shift t1 t') % h = t'.val :=
                  hcirc_step h t1.val t'.val hh_pos t1.isLt t'.isLt
                calc (t1.val + (shift t1 t' + s2)) % h
                    = ((t1.val + shift t1 t') % h + s2) % h := by
                        rw [← add_assoc, Nat.mod_add_mod]
                  _ = (t'.val + s2) % h := by rw [hstep]
                  _ = y.1.val := hs2_mod
      rintro ⟨L, hL1, hLq, v, hv⟩
      have hv' : D.hasWalk L (e (e.symm v)) (e (e.symm v)) := by simpa using hv
      obtain ⟨s, hs_le, hs_mod, hs_B⟩ := hwalk_shift L (e.symm v) (e.symm v) (fun _ _ => trivial) hv'
      have hs0 : s = 0 := by
        have hlt : s < h := by have : L * k ≤ q * k := Nat.mul_le_mul_right k hLq; omega
        have hsh : ((e.symm v).1.val + s) % h = (e.symm v).1.val := hs_mod
        have h0 := hcirc_add h (e.symm v).1.val s hh_pos (e.symm v).1.isLt hlt
        rw [hsh, show (e.symm v).1.val + h - (e.symm v).1.val = h by
          have := (e.symm v).1.isLt; omega, Nat.mod_self] at h0
        exact h0.symm
      have hBcyc : B.hasWalk L (e.symm v).2.1 (e.symm v).2.1 := hs_B hs0
      rcases hacyc with rfl | ha
      · exact B.not_hasDirectedCycleLe_two ⟨L, hL1, hLq, (e.symm v).2.1, hBcyc⟩
      · exact ha L hL1 (e.symm v).2.1 hBcyc
    -- Helper to sum over `Fin (Fintype.card V)` as triple sum over `(t, j, b)`.
    have hcard_V := meqc2_triple_card_eq e
    have hshift_card : ∀ t1 : Fin h,
        (Finset.univ.filter fun t2 : Fin h => 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k).card = k :=
      meqc2_shift_interval_card h k hh_pos hkh_top
    have hshift_in_card : ∀ t2 : Fin h,
        (Finset.univ.filter fun t1 : Fin h => 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k).card = k :=
      meqc2_shift_in_interval_card h k hh_pos hkh_top
    have hD_out : ∀ t1 i a,
        (D.outNbrs (e (t1, i, a))).card =
          (B.outNbrs i).card * N + k * (m * N - ∑ j : Fin m, d i j) := by
      intro t1 i a
      have hfeq : D.outNbrs (e (t1, i, a)) =
          Finset.univ.filter fun y => adjV (t1, i, a) (e.symm y) = true := by
        ext y
        simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        change adjV (e.symm (e (t1, i, a))) (e.symm y) = true ↔ adjV (t1, i, a) (e.symm y) = true
        rw [e.symm_apply_apply]
      rw [hfeq, hcard_V (fun v => adjV (t1, i, a) v = true)]
      have hterm : ∀ t2 : Fin h,
          ∑ j : Fin m, (Finset.univ.filter fun b : Fin N => adjV (t1, i, a) (t2, j, b) = true).card =
            if t2 = t1 then (B.outNbrs i).card * N
            else if 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k then m * N - ∑ j : Fin m, d i j
            else 0 := fun t2 => by
        by_cases ht : t2 = t1
        · subst ht
          simp only [adjV, ↓reduceIte]
          calc ∑ j : Fin m, (Finset.univ.filter fun _ : Fin N => B.adj i j = true).card
              = ∑ j : Fin m, if B.adj i j = true then N else 0 :=
                  Finset.sum_congr rfl fun j _ => by by_cases hB : B.adj i j = true <;> simp [hB]
            _ = (B.outNbrs i).card * N := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        · by_cases hs : 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k
          · have hbool : (decide (1 ≤ shift t1 t2) && decide (shift t1 t2 ≤ k)) = true := by
              simp [hs.1, hs.2]
            have hstep : ∀ j : Fin m,
                (Finset.univ.filter fun b : Fin N => adjV (t1, i, a) (t2, j, b) = true).card =
                  N - d i j := fun j => by
              have : (Finset.univ.filter fun b : Fin N => adjV (t1, i, a) (t2, j, b) = true) =
                  Finset.univ.filter fun b : Fin N => Mbin i a j b = true := by
                ext b; simp [adjV, Ne.symm ht, hbool]
              rw [this, hM_row i a j]
            rw [ite_eq_right ht, ite_eq_left hs, Finset.sum_congr rfl fun j _ => hstep j]
            have hle_sum : ∑ j : Fin m, d i j ≤ m * N := by
              calc ∑ j : Fin m, d i j ≤ ∑ _j : Fin m, N :=
                      Finset.sum_le_sum fun j _ => by have := hd_le i j; omega
                _ = m * N := by simp
            have hz : ((∑ j : Fin m, (N - d i j) : ℕ) : ℤ) = ((m * N - ∑ j : Fin m, d i j : ℕ) : ℤ) := by
              rw [Nat.cast_sum, Finset.sum_congr rfl fun j _ =>
                Nat.cast_sub (show d i j ≤ N by have := hd_le i j; omega),
                Finset.sum_sub_distrib, Nat.cast_sub hle_sum, Nat.cast_sum]
              simp
            exact_mod_cast hz
          · have hbool : (decide (1 ≤ shift t1 t2) && decide (shift t1 t2 ≤ k)) = false := by
              by_cases h1 : 1 ≤ shift t1 t2
              · have h2 : ¬shift t1 t2 ≤ k := fun h => hs ⟨h1, h⟩
                simp [h1, h2]
              · simp [h1]
            rw [ite_eq_right ht, ite_eq_right hs]
            exact Finset.sum_eq_zero fun j _ => by
              simp [adjV, Ne.symm ht, hbool]
      rw [Finset.sum_congr rfl fun t2 _ => hterm t2,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t1)]
      simp only [↓reduceIte]
      congr 1
      rw [meqc2_sum_erase_ite t1 (fun t2 => 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k)
        (by have := (hshift_zero t1 t1).mpr rfl; omega), hshift_card t1]
    have hD_in : ∀ t2 j b,
        (D.inNbrs (e (t2, j, b))).card =
          (B.inNbrs j).card * N + k * (m * N - ∑ i : Fin m, d i j) := by
      intro t2 j b
      have hfeq : D.inNbrs (e (t2, j, b)) =
          Finset.univ.filter fun x => adjV (e.symm x) (t2, j, b) = true := by
        ext x
        simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        change adjV (e.symm x) (e.symm (e (t2, j, b))) = true ↔ adjV (e.symm x) (t2, j, b) = true
        rw [e.symm_apply_apply]
      rw [hfeq, hcard_V (fun v => adjV v (t2, j, b) = true)]
      have hterm : ∀ t1 : Fin h,
          ∑ i : Fin m, (Finset.univ.filter fun a : Fin N => adjV (t1, i, a) (t2, j, b) = true).card =
            if t1 = t2 then (B.inNbrs j).card * N
            else if 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k then m * N - ∑ i : Fin m, d i j
            else 0 := fun t1 => by
        by_cases ht : t1 = t2
        · subst ht
          simp only [adjV, ↓reduceIte]
          calc ∑ i : Fin m, (Finset.univ.filter fun _ : Fin N => B.adj i j = true).card
              = ∑ i : Fin m, if B.adj i j = true then N else 0 :=
                  Finset.sum_congr rfl fun i _ => by by_cases hB : B.adj i j = true <;> simp [hB]
            _ = (B.inNbrs j).card * N := by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
        · by_cases hs : 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k
          · have hbool : (decide (1 ≤ shift t1 t2) && decide (shift t1 t2 ≤ k)) = true := by
              simp [hs.1, hs.2]
            have hstep : ∀ i : Fin m,
                (Finset.univ.filter fun a : Fin N => adjV (t1, i, a) (t2, j, b) = true).card =
                  N - d i j := fun i => by
              have : (Finset.univ.filter fun a : Fin N => adjV (t1, i, a) (t2, j, b) = true) =
                  Finset.univ.filter fun a : Fin N => Mbin i a j b = true := by
                ext a; simp [adjV, ht, hbool]
              rw [this, hM_col i j b]
            rw [ite_eq_right ht, ite_eq_left hs, Finset.sum_congr rfl fun i _ => hstep i]
            have hle_sum : ∑ i : Fin m, d i j ≤ m * N := by
              calc ∑ i : Fin m, d i j ≤ ∑ _i : Fin m, N :=
                      Finset.sum_le_sum fun i _ => by have := hd_le i j; omega
                _ = m * N := by simp
            have hz : ((∑ i : Fin m, (N - d i j) : ℕ) : ℤ) = ((m * N - ∑ i : Fin m, d i j : ℕ) : ℤ) := by
              rw [Nat.cast_sum, Finset.sum_congr rfl fun i _ =>
                Nat.cast_sub (show d i j ≤ N by have := hd_le i j; omega),
                Finset.sum_sub_distrib, Nat.cast_sub hle_sum, Nat.cast_sum]
              simp
            exact_mod_cast hz
          · have hbool : (decide (1 ≤ shift t1 t2) && decide (shift t1 t2 ≤ k)) = false := by
              by_cases h1 : 1 ≤ shift t1 t2
              · have h2 : ¬shift t1 t2 ≤ k := fun h => hs ⟨h1, h⟩
                simp [h1, h2]
              · simp [h1]
            rw [ite_eq_right ht, ite_eq_right hs]
            exact Finset.sum_eq_zero fun i _ => by
              simp [adjV, ht, hbool]
      rw [Finset.sum_congr rfl fun t1 _ => hterm t1,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ t2)]
      simp only [↓reduceIte]
      congr 1
      rw [meqc2_sum_erase_ite t2 (fun t1 => 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ k)
        (by have := (hshift_zero t2 t2).mpr rfl; omega), hshift_in_card t2]
    have hD_eul : D.IsEulerian := fun x => by
      rcases hx : e.symm x with ⟨t, i, a⟩
      have hx' : x = e (t, i, a) := by rw [← hx, e.apply_symm_apply]
      rw [hx', hD_out t i a, hD_in t i a]
      have hle_out : ∑ j : Fin m, d i j ≤ m * N :=
        (Finset.sum_le_sum (f := fun j => d i j) (g := fun _ => N)
          fun j _ => by have := hd_le i j; omega).trans_eq (by simp)
      have hle_in : ∑ j : Fin m, d j i ≤ m * N :=
        (Finset.sum_le_sum (f := fun j => d j i) (g := fun _ => N)
          fun j _ => by have := hd_le j i; omega).trans_eq (by simp)
      have hbal : (k : ℤ) * ((∑ j : Fin m, d i j : ℤ) - (∑ j : Fin m, d j i : ℤ)) = (N : ℤ) * u i := by
        rw [show (∑ j : Fin m, d i j : ℤ) = (4 * up i * Up : ℕ) from by exact_mod_cast hd_out_sum i,
          show (∑ j : Fin m, d j i : ℤ) = (4 * Up * un i : ℕ) from by exact_mod_cast hd_in_sum i]
        push_cast
        have hpt : (up i : ℤ) - (un i : ℤ) = u i := by dsimp [up, un]; omega
        have hkZ : (k : ℤ) = 4 * (Up : ℤ) := by exact_mod_cast rfl
        have hNZ : (N : ℤ) = 16 * (Up : ℤ) * (Up : ℤ) := by exact_mod_cast hN_eq
        rw [hkZ, hNZ]
        nlinarith [hpt]
      have hz : ((B.outNbrs i).card * N + k * (m * N - ∑ j : Fin m, d i j) : ℤ) =
          ((B.inNbrs i).card * N + k * (m * N - ∑ j : Fin m, d j i) : ℤ) := by
        have hbal' : (k : ℤ) * (((∑ j : Fin m, d i j : ℕ) : ℤ) - ((∑ j : Fin m, d j i : ℕ) : ℤ)) =
            (N : ℤ) * u i := by simpa [Nat.cast_sum] using hbal
        have hdiff : ((B.outNbrs i).card : ℤ) - ((B.inNbrs i).card : ℤ) = u i := rfl
        have hsub_o : ((m * N - ∑ j : Fin m, d i j : ℕ) : ℤ) =
            (m : ℤ) * (N : ℤ) - ((∑ j : Fin m, d i j : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle_out, Nat.cast_mul]
        have hsub_i : ((m * N - ∑ j : Fin m, d j i : ℕ) : ℤ) =
            (m : ℤ) * (N : ℤ) - ((∑ j : Fin m, d j i : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle_in, Nat.cast_mul]
        linarith [hsub_o, hsub_i, hbal', hdiff]
      exact_mod_cast hz
    have hD_adj_e : ∀ x y : V, D.adj (e x) (e y) = adjV x y := fun x y => by
      change adjV (e.symm (e x)) (e.symm (e y)) = adjV x y
      rw [e.symm_apply_apply, e.symm_apply_apply]
    -- Exact `cumBall 2` characterization on `D`.
    have hD_ball2 : ∀ (t1 t2 : Fin h) (i j : Fin m) (a b : Fin N),
        D.cumBall 2 (e (t1, i, a)) (e (t2, j, b)) = true ↔
          if t1 = t2 then B.cumBall 2 i j = true
          else 1 ≤ shift t1 t2 ∧ shift t1 t2 ≤ 2 * k := by
      intro t1 t2 i j a b
      have h2kh : 2 * k < h := by dsimp [h]; nlinarith
      rw [D.cumBall_two_eq_true_iff]
      by_cases ht : t1 = t2
      · subst ht
        simp only [↓reduceIte, B.cumBall_two_eq_true_iff]
        constructor
        · rintro (h1 | ⟨w, hw1, z, hw2, hzw⟩)
          · rw [hD_adj_e] at h1; exact Or.inl (by simpa [adjV] using h1)
          · change z = e (t1, j, b) at hzw; subst z
            have hw_inv : w = e (e.symm w) := (e.apply_symm_apply w).symm
            rw [hw_inv] at hw1 hw2
            rw [hD_adj_e] at hw1
            rw [hD_adj_e] at hw2
            rcases hwe : e.symm w with ⟨t', r, c⟩
            rw [hwe] at hw1 hw2
            have htt : t' = t1 := by
              by_contra hne
              simp only [adjV, Ne.symm hne, hne, ↓reduceIte] at hw1 hw2
              by_cases hs1 : 1 ≤ shift t1 t' ∧ shift t1 t' ≤ k
              · by_cases hs2 : 1 ≤ shift t' t1 ∧ shift t' t1 ≤ k
                · exact hshift_anti t1 t' hs1.1 hs1.2 hs2
                · have hb2 : (decide (1 ≤ shift t' t1) && decide (shift t' t1 ≤ k)) = false := by
                    by_cases ha : 1 ≤ shift t' t1
                    · simp [ha, show ¬shift t' t1 ≤ k from fun hb => hs2 ⟨ha, hb⟩]
                    · simp [ha]
                  simp [hb2] at hw2
              · have hb1 : (decide (1 ≤ shift t1 t') && decide (shift t1 t' ≤ k)) = false := by
                  by_cases ha : 1 ≤ shift t1 t'
                  · simp [ha, show ¬shift t1 t' ≤ k from fun hb => hs1 ⟨ha, hb⟩]
                  · simp [ha]
                simp [hb1] at hw1
            subst htt
            exact Or.inr ⟨r, by simpa [adjV] using hw1, j, by simpa [adjV] using hw2, rfl⟩
        · rintro (h1 | ⟨r, h1, z, h2, hzj⟩)
          · exact Or.inl (by rw [hD_adj_e]; simpa [adjV] using h1)
          · change z = j at hzj; subst z
            exact Or.inr ⟨e (t1, r, ⟨0, hN_pos⟩), by rw [hD_adj_e]; simpa [adjV] using h1,
              e (t1, j, b), by rw [hD_adj_e]; simpa [adjV] using h2, rfl⟩
      · simp only [ht, ↓reduceIte]
        constructor
        · rintro (h1 | ⟨w, hw1, z, hw2, hzw⟩)
          · rw [hD_adj_e] at h1
            simp only [adjV, ht, ↓reduceIte] at h1
            split_ifs at h1 with hs
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact ⟨hs.1, by omega⟩
          · change z = e (t2, j, b) at hzw; subst z
            have hw_inv : w = e (e.symm w) := (e.apply_symm_apply w).symm
            rw [hw_inv] at hw1 hw2
            rw [hD_adj_e] at hw1
            rw [hD_adj_e] at hw2
            rcases hwe : e.symm w with ⟨t', r, c⟩
            rw [hwe] at hw1 hw2
            by_cases h1t : t1 = t'
            · subst h1t
              simp only [adjV, ht, ↓reduceIte] at hw2
              split_ifs at hw2 with hs
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact ⟨hs.1, by omega⟩
            · by_cases h2t : t' = t2
              · subst h2t
                simp only [adjV, ht, ↓reduceIte] at hw1
                split_ifs at hw1 with hs
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at hs; exact ⟨hs.1, by omega⟩
              · simp only [adjV, h1t, h2t, ↓reduceIte] at hw1 hw2
                by_cases hs1 : 1 ≤ shift t1 t' ∧ shift t1 t' ≤ k
                · by_cases hs2 : 1 ≤ shift t' t2 ∧ shift t' t2 ≤ k
                  · have hstep1 := hcirc_step h t1.val t'.val hh_pos t1.isLt t'.isLt
                    have hstep2 := hcirc_step h t'.val t2.val hh_pos t'.isLt t2.isLt
                    have hadd_eq : (t1.val + (shift t1 t' + shift t' t2)) % h = t2.val := by
                      rw [← add_assoc, ← Nat.mod_add_mod]
                      change ((t1.val + (t'.val + h - t1.val) % h) % h + shift t' t2) % h = t2.val
                      rw [hstep1]; exact hstep2
                    have hlt_sum : shift t1 t' + shift t' t2 < h := by omega
                    have hsum_eq : shift t1 t' + shift t' t2 = shift t1 t2 := by
                      have h1 := hcirc_add h t1.val (shift t1 t' + shift t' t2) hh_pos t1.isLt hlt_sum
                      rw [hadd_eq] at h1
                      exact h1.symm
                    omega
                  · have hb2 : (decide (1 ≤ shift t' t2) && decide (shift t' t2 ≤ k)) = false := by
                      by_cases ha : 1 ≤ shift t' t2
                      · simp [ha, show ¬shift t' t2 ≤ k from fun hb => hs2 ⟨ha, hb⟩]
                      · simp [ha]
                    simp [hb2] at hw2
                · have hb1 : (decide (1 ≤ shift t1 t') && decide (shift t1 t' ≤ k)) = false := by
                    by_cases ha : 1 ≤ shift t1 t'
                    · simp [ha, show ¬shift t1 t' ≤ k from fun hb => hs1 ⟨ha, hb⟩]
                    · simp [ha]
                  simp [hb1] at hw1
        · rintro ⟨hs1, hs2⟩
          by_cases hsk : shift t1 t2 ≤ k
          · by_cases hM : Mbin i a j b = true
            · refine Or.inl ?_
              rw [hD_adj_e]; simp [adjV, ht, hs1, hsk, hM]
            · have hZ : Zbin i a j b = true := by simpa [Mbin] using hM
              have hlt_d : (b.val + N - a.val) % N < d i j := of_decide_eq_true hZ
              have hd_pos : 0 < d i j := by omega
              have hup_pos : 0 < up i := by
                dsimp [d] at hd_pos; by_contra h0; push Not at h0; simp [Nat.le_zero.mp h0] at hd_pos
              have hout_pos : 0 < (B.outNbrs i).card := by dsimp [up, u] at hup_pos; omega
              obtain ⟨i', hi'⟩ := Finset.card_pos.mp hout_pos
              have hBi : B.adj i i' = true := (Finset.mem_filter.mp hi').2
              obtain ⟨c, hc⟩ := hM_exists i' j b
              exact Or.inr ⟨e (t1, i', c), by rw [hD_adj_e]; simp [adjV, hBi],
                e (t2, j, b), by rw [hD_adj_e]; simp [adjV, ht, hs1, hsk, hc], rfl⟩
          · -- `k + 1 ≤ shift t1 t2 ≤ 2k`: split as `k + (shift - k)`.
            let s2 : ℕ := shift t1 t2 - k
            let t' : Fin h := ⟨(t1.val + k) % h, Nat.mod_lt _ hh_pos⟩
            have hkh : k < h := by dsimp [h]; nlinarith
            have hsh1 : shift t1 t' = k := hcirc_add h t1.val k hh_pos t1.isLt hkh
            have hsh2 : shift t' t2 = s2 := by
              have hstep1 := hcirc_step h t1.val t'.val hh_pos t1.isLt t'.isLt
              have hstep2 := hcirc_step h t'.val t2.val hh_pos t'.isLt t2.isLt
              have hadd_mod : (k + shift t' t2) % h = shift t1 t2 := by
                have h1 := hcirc_add h t1.val ((k + shift t' t2) % h) hh_pos t1.isLt (Nat.mod_lt _ hh_pos)
                calc (k + shift t' t2) % h
                    = ((t1.val + (k + shift t' t2)) % h + h - t1.val) % h := by
                        rw [← h1]; congr 1; congr 1; congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                  _ = (t2.val + h - t1.val) % h := by
                        have hst : (t1.val + (k + shift t' t2)) % h = t2.val := by
                          rw [← add_assoc, ← Nat.mod_add_mod, ← hsh1]
                          change ((t1.val + (t'.val + h - t1.val) % h) % h + shift t' t2) % h = t2.val
                          rw [hstep1]; exact hstep2
                        rw [hst]
              have hlt : k + shift t' t2 < h := by
                have : shift t' t2 < h := Nat.mod_lt _ hh_pos
                by_contra hge; push Not at hge
                have hsub_lt : k + shift t' t2 - h < h := by omega
                have heq : k + shift t' t2 - h = shift t1 t2 := by
                  have hm : (k + shift t' t2) % h = k + shift t' t2 - h := by
                    calc (k + shift t' t2) % h
                        = ((k + shift t' t2 - h) + h) % h := by
                            congr 1; omega
                      _ = (k + shift t' t2 - h) % h := Nat.add_mod_right _ _
                      _ = k + shift t' t2 - h := Nat.mod_eq_of_lt hsub_lt
                  exact hm.symm.trans hadd_mod
                omega
              rw [Nat.mod_eq_of_lt hlt] at hadd_mod; omega
            have ht1_ne : t1 ≠ t' := fun heq => by
              have := (hshift_zero t1 t').mpr heq; omega
            have ht'_ne : t' ≠ t2 := fun heq => by
              have := (hshift_zero t' t2).mpr heq; omega
            obtain ⟨c, hc⟩ := hM_exists i j b
            have hMii : Mbin i a i c = true := by
              simp [Mbin, Zbin, hd_diag i]
            exact Or.inr ⟨e (t', i, c),
              by rw [hD_adj_e]; simp [adjV, ht1_ne, hsh1, show 1 ≤ k by omega, hMii],
              e (t2, j, b),
              by rw [hD_adj_e]; simp [adjV, ht'_ne, hsh2, show 1 ≤ s2 by omega, show s2 ≤ k by omega, hc],
              rfl⟩
    -- Exact counts `arcCount D` and `D.twoBallCount`.
    have hD_arc : (arcCount D : ℤ) =
        (h : ℤ) * ((N : ℤ) ^ 2 * (arcCount B : ℤ) +
          (k : ℤ) * ((m : ℤ) ^ 2 * (N : ℤ) ^ 2 - (N : ℤ) * (4 * (Up : ℤ) ^ 2))) := by
      have hsum : arcCount D = ∑ x : Fin (Fintype.card V), (D.outNbrs x).card := by
        rw [arcCount_eq_sum_ite]
        exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
      rw [hsum, show ∑ x : Fin (Fintype.card V), (D.outNbrs x).card =
          ∑ v : V, (D.outNbrs (e v)).card from (Equiv.sum_comp e _).symm,
        Fintype.sum_prod_type]
      have hinner : ∀ t : Fin h,
          ((∑ p : Fin m × Fin N, (D.outNbrs (e (t, p))).card : ℕ) : ℤ) =
            (N : ℤ) ^ 2 * (arcCount B : ℤ) +
              (k : ℤ) * ((m : ℤ) ^ 2 * (N : ℤ) ^ 2 - (N : ℤ) * (4 * (Up : ℤ) ^ 2)) := by
        intro t
        rw [Fintype.sum_prod_type]
        simp_rw [hD_out t]
        have hsum_outB : ∑ i : Fin m, (B.outNbrs i).card = arcCount B := by
          rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun i _ => Finset.card_filter _ _
        have hcast : ∀ i : Fin m,
            (((B.outNbrs i).card * N + k * (m * N - ∑ j : Fin m, d i j) : ℕ) : ℤ) =
              ((B.outNbrs i).card : ℤ) * (N : ℤ) +
                (k : ℤ) * ((m : ℤ) * (N : ℤ) - ∑ j : Fin m, (d i j : ℤ)) := fun i => by
          have hle : ∑ j : Fin m, d i j ≤ m * N :=
            (Finset.sum_le_sum (f := fun j => d i j) (g := fun _ => N)
              fun j _ => by have := hd_le i j; omega).trans_eq (by simp)
          rw [Nat.cast_add, Nat.cast_mul ((B.outNbrs i).card) N, Nat.cast_mul k (m * N - ∑ j : Fin m, d i j),
            Nat.cast_sub hle, Nat.cast_mul m N, Nat.cast_sum]
        have hstepN : ((∑ i : Fin m, ∑ _a : Fin N,
            ((B.outNbrs i).card * N + k * (m * N - ∑ j : Fin m, d i j)) : ℕ) : ℤ) =
            (N : ℤ) * ∑ i : Fin m,
              (((B.outNbrs i).card * N + k * (m * N - ∑ j : Fin m, d i j) : ℕ) : ℤ) := by
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.cast_mul]
        rw [hstepN, Finset.sum_congr rfl fun i _ => hcast i, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib]
        have hoZ : ∑ i : Fin m, ((B.outNbrs i).card : ℤ) = (arcCount B : ℤ) := by exact_mod_cast hsum_outB
        have hdtZ : ∑ i : Fin m, ∑ j : Fin m, (d i j : ℤ) = 4 * (Up : ℤ) ^ 2 := by
          have : ((∑ i : Fin m, ∑ j : Fin m, d i j : ℕ) : ℤ) = ((4 * Up * Up : ℕ) : ℤ) := by
            exact_mod_cast hd_total
          push_cast at this; linarith
        rw [hoZ, hdtZ]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      have hcast_sum : ((∑ t : Fin h, ∑ p : Fin m × Fin N, (D.outNbrs (e (t, p))).card : ℕ) : ℤ) =
          ∑ _t : Fin h, ((N : ℤ) ^ 2 * (arcCount B : ℤ) +
            (k : ℤ) * ((m : ℤ) ^ 2 * (N : ℤ) ^ 2 - (N : ℤ) * (4 * (Up : ℤ) ^ 2))) := by
        rw [Nat.cast_sum]
        exact Finset.sum_congr rfl fun t _ => hinner t
      rw [hcast_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hD_two : (D.twoBallCount : ℤ) =
        (h : ℤ) * ((N : ℤ) ^ 2 * (B.twoBallCount : ℤ) + 2 * (k : ℤ) * (m : ℤ) ^ 2 * (N : ℤ) ^ 2) :=
      meqc2_cyclic_shift_twoBallCount B e D hh_pos h2kh_top hD_ball2
    refine ⟨Fintype.card V, D, h, N, hh_pos, hN_pos, hD_free, hD_eul, ?_⟩
    rw [hD_arc, hD_two, meqc2Psi_eq_two_arc_sub_twoBall_sub_imbal,
      show ∑ v : Fin m, |((B.outNbrs v).card : ℤ) - ((B.inNbrs v).card : ℤ)| = 2 * (Up : ℤ) from hsum_abs]
    have hkZ : (k : ℤ) = 4 * (Up : ℤ) := by exact_mod_cast rfl
    have hNZ : (N : ℤ) = 16 * (Up : ℤ) * (Up : ℤ) := by exact_mod_cast hN_eq
    rw [hkZ, hNZ]
    ring

/-- **Theorem `E1` (Exact Equivalence `EQC(2) ⇔ M-EQC2` on `QFree(2)`):** -/
theorem unweighted_eulerian_eqc2_iff_meqc2 :
    UnweightedEulerianEQC2 2 ↔ MEQC2 2 := by
  constructor
  · intro hU m B _
    obtain ⟨M, D, h, N, hh, hN, hfree, heul, hid⟩ :=
      meqc2_cyclic_block_embedding le_rfl B (Or.inl rfl)
    have hle : 2 * (arcCount D : ℤ) - (D.twoBallCount : ℤ) ≤ 0 := by
      have := hU M D hfree heul; omega
    have hpos : (0 : ℤ) < (h : ℤ) * (N : ℤ) ^ 2 := by positivity
    have hpsi : B.meqc2Psi ≤ 0 := by nlinarith
    unfold OrientedDigraph.meqc2Psi at hpsi
    have hcast : ∑ v : Fin m, (min (B.outNbrs v).card (B.inNbrs v).card : ℤ) =
        ((∑ v : Fin m, min (B.outNbrs v).card (B.inNbrs v).card : ℕ) : ℤ) := by
      rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun v _ => by exact_mod_cast rfl
    rw [hcast] at hpsi
    exact_mod_cast (by omega : 2 * ∑ v : Fin m, min (B.outNbrs v).card (B.inNbrs v).card ≤ B.twoBallCount)
  · intro hM n D hfree heul
    have h := hM n D hfree
    have hmin : ∑ v : Fin n, min (D.outNbrs v).card (D.inNbrs v).card = arcCount D := by
      rw [arcCount_eq_sum_ite]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← heul v, min_self, OrientedDigraph.outNbrs, Finset.card_filter]
    rwa [hmin] at h

/-- **Theorem `E1` (Part 2 — `QFree(q)` Implies `M-EQC2` on ALL Finite DAGs):** -/
theorem unweighted_eulerian_eqc2_implies_dag_meqc2 {q : ℕ} (hq : 2 ≤ q)
    (hU : UnweightedEulerianEQC2 q) {m : ℕ} (B : OrientedDigraph m) (hacyc : B.IsAcyclic) :
    2 * ∑ v : Fin m, min (B.outNbrs v).card (B.inNbrs v).card ≤ B.twoBallCount := by
  obtain ⟨M, D, h, N, hh, hN, hfree, heul, hid⟩ :=
    meqc2_cyclic_block_embedding hq B (Or.inr hacyc)
  have hle : 2 * (arcCount D : ℤ) - (D.twoBallCount : ℤ) ≤ 0 := by
    have := hU M D hfree heul; omega
  have hpos : (0 : ℤ) < (h : ℤ) * (N : ℤ) ^ 2 := by positivity
  have hpsi : B.meqc2Psi ≤ 0 := by nlinarith
  unfold OrientedDigraph.meqc2Psi at hpsi
  have hcast : ∑ v : Fin m, (min (B.outNbrs v).card (B.inNbrs v).card : ℤ) =
      ((∑ v : Fin m, min (B.outNbrs v).card (B.inNbrs v).card : ℕ) : ℤ) := by
    rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun v _ => by exact_mod_cast rfl
  rw [hcast] at hpsi
  exact_mod_cast (by omega : 2 * ∑ v : Fin m, min (B.outNbrs v).card (B.inNbrs v).card ≤ B.twoBallCount)

/-- Chaining `M-EQC2` with `HalfRadius` (`v10-B1` + `v10-B2`) yields Weighted-Eulerian `CH(4)`. -/
theorem meqc2_implies_weightedEulerianCH4 (hM : MEQC2 4)
    {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  have hU : UnweightedEulerianEQC2 4 := fun m E hEf hEe => by
    have h := hM m E hEf
    have hmin : ∑ v : Fin m, min (E.outNbrs v).card (E.inNbrs v).card = arcCount E := by
      rw [arcCount_eq_sum_ite]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← hEe v, min_self, OrientedDigraph.outNbrs, Finset.card_filter]
    rwa [hmin] at h
  exact unweighted_eulerian_eqc2_implies_weightedEulerianCH4 hU hn D hfree x hx_nn hx_sum heul

/-! ### Part 2 — Theorem `E2`: Arc-Minimal `L-DEL1` & 6-Line Linial–Shoshani Poset Cut -/

/-- Exact arc-subset deletion subdigraph `D \ F` (keeping `D.adj u v && decide ((u, v) ∉ F)`). -/
def OrientedDigraph.delArcs {n : ℕ} (D : OrientedDigraph n) (F : Finset (Fin n × Fin n)) :
    OrientedDigraph n where
  adj := fun u v => D.adj u v && decide ((u, v) ∉ F)
  irrefl := fun u => by simp [D.irrefl]
  antisymm := fun u v huv => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at huv
    simp [D.antisymm u v huv.1]

/-- Exact deletion law for `meqc2Psi`:
    `Ψ(D \ F) = Ψ(D) - δ_min + δ_H2` with `δ_min, δ_H2 ≥ 0`. -/
theorem meqc2_deficit_sub_arcs {n : ℕ} (D : OrientedDigraph n) (F : Finset (Fin n × Fin n)) :
    let D' := D.delArcs F
    let δmin : ℤ := 2 * ∑ v : Fin n,
      ((min (D.outNbrs v).card (D.inNbrs v).card : ℤ) -
        (min (D'.outNbrs v).card (D'.inNbrs v).card : ℤ))
    let δH2 : ℤ := (D.twoBallCount : ℤ) - (D'.twoBallCount : ℤ)
    0 ≤ δmin ∧ 0 ≤ δH2 ∧ D'.meqc2Psi = D.meqc2Psi - δmin + δH2 := by
  intro D' δmin δH2
  have hsub : ∀ u v, D'.adj u v = true → D.adj u v = true := fun u v h =>
    (Bool.and_eq_true _ _ |>.mp h).1
  have hout_le : ∀ v, (D'.outNbrs v).card ≤ (D.outNbrs v).card := fun v =>
    Finset.card_le_card fun w hw => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub v w (Finset.mem_filter.mp hw).2⟩
  have hin_le : ∀ v, (D'.inNbrs v).card ≤ (D.inNbrs v).card := fun v =>
    Finset.card_le_card fun w hw => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hsub w v (Finset.mem_filter.mp hw).2⟩
  have hmin_nn : 0 ≤ δmin := by
    dsimp [δmin]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun v _ => ?_)
    have : min (D'.outNbrs v).card (D'.inNbrs v).card ≤ min (D.outNbrs v).card (D.inNbrs v).card :=
      min_le_min (hout_le v) (hin_le v)
    omega
  have hwalk_sub : ∀ (k : ℕ) (u v : Fin n), D'.hasWalk k u v → D.hasWalk k u v := by
    intro k; induction k with
    | zero => intro u v h; exact h
    | succ k ih => intro u v ⟨w, huw, hwv⟩; exact ⟨w, hsub u w huw, ih w v hwv⟩
  have hH2_le : D'.twoBallCount ≤ D.twoBallCount := by
    rw [D'.twoBallCount_eq_sum_card, D.twoBallCount_eq_sum_card]
    refine Finset.sum_le_sum fun v _ => Finset.card_le_card fun w hw => ?_
    obtain ⟨t, ht1, ht2, hwk⟩ := (D'.cumBall_eq_true_iff 2 v w).mp (Finset.mem_filter.mp hw).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 v w).mpr ⟨t, ht1, ht2, hwalk_sub t v w hwk⟩⟩
  refine ⟨hmin_nn, by dsimp [δH2]; omega, ?_⟩
  dsimp [OrientedDigraph.meqc2Psi, δmin, δH2]
  rw [Finset.sum_sub_distrib]; ring

/-- **`L-DEL1` (Universal Deficit-to-Surplus Deletion Law):**
    Deleting an arc `(u, v)` with `d⁺(u) > d⁻(u)` and `d⁺(v) < d⁻(v)` never decreases `meqc2Psi`,
    so every arc-minimal `M-EQC2` counterexample satisfies `e(Δ, Σ) = 0`. -/
theorem meqc2_L_DEL1 {n : ℕ} (D : OrientedDigraph n)
    (hmin : ∀ D' : OrientedDigraph n, arcCount D' < arcCount D → D'.meqc2Psi ≤ 0)
    (hce : 0 < D.meqc2Psi)
    (u v : Fin n) (huv : D.adj u v = true)
    (hu : (D.inNbrs u).card < (D.outNbrs u).card)
    (hv : (D.outNbrs v).card < (D.inNbrs v).card) : False := by
  let D' := D.delArcs {(u, v)}
  have hsub : ∀ a b, D'.adj a b = true → D.adj a b = true := fun a b h =>
    (Bool.and_eq_true _ _ |>.mp h).1
  have huv_ne : u ≠ v := fun h => by subst h; rw [D.irrefl] at huv; cases huv
  have harc_lt : arcCount D' < arcCount D := by
    rw [arcCount_eq_sum_ite, arcCount_eq_sum_ite]
    refine Finset.sum_lt_sum (fun a _ => Finset.sum_le_sum fun b _ => by
      by_cases h : D'.adj a b = true
      · rw [ite_eq_left h, ite_eq_left (hsub a b h)]
      · rw [ite_eq_right h]; exact Nat.zero_le _)
      ⟨u, Finset.mem_univ u, Finset.sum_lt_sum (fun b _ => by
        by_cases h : D'.adj u b = true
        · rw [ite_eq_left h, ite_eq_left (hsub u b h)]
        · rw [ite_eq_right h]; exact Nat.zero_le _)
        ⟨v, Finset.mem_univ v, by simp [D', OrientedDigraph.delArcs, huv]⟩⟩
  have hmin_eq : ∀ w : Fin n,
      min (D'.outNbrs w).card (D'.inNbrs w).card = min (D.outNbrs w).card (D.inNbrs w).card := by
    intro w
    by_cases hwu : w = u
    · subst hwu
      have ho : D'.outNbrs w = (D.outNbrs w).erase v := by
        ext z; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, D', OrientedDigraph.delArcs, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_singleton, Prod.mk.injEq, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      have hi : D'.inNbrs w = D.inNbrs w := by
        ext z; simp [OrientedDigraph.inNbrs, D', OrientedDigraph.delArcs, huv_ne]
      have hv_mem : v ∈ D.outNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
      rw [ho, hi, Finset.card_erase_of_mem hv_mem]
      omega
    · by_cases hwv : w = v
      · subst hwv
        have ho : D'.outNbrs w = D.outNbrs w := by
          ext z; simp [OrientedDigraph.outNbrs, D', OrientedDigraph.delArcs, Ne.symm huv_ne]
        have hi : D'.inNbrs w = (D.inNbrs w).erase u := by
          ext z; simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, D', OrientedDigraph.delArcs, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_singleton, Prod.mk.injEq, and_true]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
        have hu_mem : u ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩
        rw [ho, hi, Finset.card_erase_of_mem hu_mem]
        omega
      · have ho : D'.outNbrs w = D.outNbrs w := by
          ext z; simp [OrientedDigraph.outNbrs, D', OrientedDigraph.delArcs, hwu]
        have hi : D'.inNbrs w = D.inNbrs w := by
          ext z; simp [OrientedDigraph.inNbrs, D', OrientedDigraph.delArcs, hwv]
        rw [ho, hi]
  obtain ⟨_, hH2_nn, heq⟩ := meqc2_deficit_sub_arcs D {(u, v)}
  have hδ0 : (2 * ∑ w : Fin n,
      ((min (D.outNbrs w).card (D.inNbrs w).card : ℤ) -
        (min (D'.outNbrs w).card (D'.inNbrs w).card : ℤ))) = 0 := by
    rw [Finset.sum_eq_zero fun w _ => by have := hmin_eq w; omega, mul_zero]
  have hle := hmin D' harc_lt
  linarith

/-- Predicate for a finite transitive oriented digraph (strict partial order / poset). -/
def OrientedDigraph.IsTransitive {n : ℕ} (P : OrientedDigraph n) : Prop :=
  ∀ u v w : Fin n, P.adj u v = true → P.adj v w = true → P.adj u w = true

/-- **Theorem `E2(2)` — 6-Line Proof of Linial & Shoshani (2025) Poset Cut Theorem:**
    Every finite poset `P` obeys `2 ∑ min(d⁺, d⁻) ≤ |A(P)|` (equivalently `|A(P)| ≤ ∑ |d⁺ - d⁻|`)
    and admits a cut `(B, Bᶜ)` with `|A(P)| ≤ 2 * e(B, Bᶜ)`. -/
theorem linial_shoshani_poset_large_cut :
    ∀ {n : ℕ} (P : OrientedDigraph n), P.IsTransitive →
      2 * ∑ v : Fin n, min (P.outNbrs v).card (P.inNbrs v).card ≤ arcCount P ∧
      ∃ B : Finset (Fin n),
        arcCount P ≤ 2 * (∑ u ∈ B, ∑ v ∈ Bᶜ, if P.adj u v = true then 1 else 0) := by
  have hmain : ∀ (m : ℕ) {n : ℕ} (P : OrientedDigraph n), P.IsTransitive →
      arcCount P = m → 2 * ∑ v : Fin n, min (P.outNbrs v).card (P.inNbrs v).card ≤ arcCount P := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro n P htr hm
      by_cases hm0 : m = 0
      · subst hm0
        have hall0 : ∀ v : Fin n, (P.outNbrs v).card = 0 := fun v => by
          have : ∑ u : Fin n, (P.outNbrs u).card = 0 := by
            rw [← hm, arcCount_eq_sum_ite]
            exact Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
          exact (Finset.sum_eq_zero_iff.mp this) v (Finset.mem_univ v)
        simp [hall0]
      · -- Strict monotonicity of `d⁺ - d⁻` along any arc `u → v` in a poset.
        have hmono : ∀ u v : Fin n, P.adj u v = true →
            (P.outNbrs v).card < (P.outNbrs u).card ∧ (P.inNbrs u).card < (P.inNbrs v).card := by
          intro u v huv
          constructor
          · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr u v w huv (Finset.mem_filter.mp hw).2⟩,
              fun heq => by
                have : v ∈ P.outNbrs v := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩
                have := (Finset.mem_filter.mp this).2; rw [P.irrefl] at this; cases this⟩)
          · refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr w u v (Finset.mem_filter.mp hw).2 huv⟩,
              fun heq => by
                have : u ∈ P.inNbrs u := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩
                have := (Finset.mem_filter.mp this).2; rw [P.irrefl] at this; cases this⟩)
        -- Helper: deleting a cover relation preserves transitivity!
        have hcover_tr : ∀ u v : Fin n, P.adj u v = true →
            (¬∃ w : Fin n, P.adj u w = true ∧ P.adj w v = true) →
            (P.delArcs {(u, v)}).IsTransitive := fun u v _ hcov a b c hab hbc => by
          simp only [OrientedDigraph.delArcs, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_singleton, Prod.mk.injEq] at hab hbc ⊢
          refine ⟨htr a b c hab.1 hbc.1, fun ⟨ha, hc⟩ => ?_⟩
          subst ha; subst hc; exact hcov ⟨b, hab.1, hbc.1⟩
        have hex_arc : ∃ u v : Fin n, P.adj u v = true := by
          by_contra hall; push Not at hall
          have h0 : arcCount P = 0 := by
            rw [arcCount_eq_sum_ite]
            exact Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
              simp [hall u v]
          omega
        -- Take a cover relation starting in `Δ` and ending in `Σ`, OR a 2-cover path `Δ → Λ → Σ`.
        -- Construct by climbing strictly upwards from any arc to a maximal chain!
        have hclimb_up : ∀ (fuel : ℕ) (x : Fin n),
            (P.outNbrs x).card ≤ fuel →
            ((P.inNbrs x).card < (P.outNbrs x).card →
              ∃ a b : Fin n, P.adj a b = true ∧ (¬∃ w, P.adj a w = true ∧ P.adj w b = true) ∧
                ((P.inNbrs a).card < (P.outNbrs a).card) ∧
                (((P.outNbrs b).card < (P.inNbrs b).card) ∨
                  ((P.outNbrs b).card = (P.inNbrs b).card ∧
                    ∃ c : Fin n, P.adj b c = true ∧ (¬∃ w, P.adj b w = true ∧ P.adj w c = true) ∧
                      (P.outNbrs c).card < (P.inNbrs c).card))) := by
          intro fuel
          induction fuel with
          | zero =>
              intro x h0 hlt
              have : (P.outNbrs x).card = 0 := Nat.le_zero.mp h0
              omega
          | succ fuel ih =>
              intro x hle hxDel
              have hne : (P.outNbrs x).Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨b, hbO, hb_max⟩ := Finset.exists_max_image (P.outNbrs x) (fun y => (P.outNbrs y).card) hne
              have hxb : P.adj x b = true := (Finset.mem_filter.mp hbO).2
              have hxb_cov : ¬∃ w : Fin n, P.adj x w = true ∧ P.adj w b = true := fun ⟨w, hxw, hwb⟩ => by
                have hwO : w ∈ P.outNbrs x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩
                have := hb_max w hwO; have := (hmono w b hwb).1; omega
              by_cases hbSig : (P.outNbrs b).card < (P.inNbrs b).card
              · exact ⟨x, b, hxb, hxb_cov, hxDel, Or.inl hbSig⟩
              · by_cases hbDel : (P.inNbrs b).card < (P.outNbrs b).card
                · exact ih b (by have := (hmono x b hxb).1; omega) hbDel
                · have hbLam : (P.outNbrs b).card = (P.inNbrs b).card := by omega
                  have hb_ne : (P.outNbrs b).Nonempty := Finset.card_pos.mp (by
                    have := (hmono x b hxb).2; omega)
                  obtain ⟨c, hcO, hc_max⟩ := Finset.exists_max_image (P.outNbrs b) (fun y => (P.outNbrs y).card) hb_ne
                  have hbc : P.adj b c = true := (Finset.mem_filter.mp hcO).2
                  have hbc_cov : ¬∃ w : Fin n, P.adj b w = true ∧ P.adj w c = true := fun ⟨w, hbw, hwc⟩ => by
                    have hwO : w ∈ P.outNbrs b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbw⟩
                    have := hc_max w hwO; have := (hmono w c hwc).1; omega
                  have hcSig : (P.outNbrs c).card < (P.inNbrs c).card := by
                    have ⟨h1, h2⟩ := hmono b c hbc; omega
                  exact ⟨x, b, hxb, hxb_cov, hxDel, Or.inr ⟨hbLam, c, hbc, hbc_cov, hcSig⟩⟩
        -- Start at a vertex `x0 ∈ Δ` (exists since `∑ d⁺ = ∑ d⁻` and `m > 0` gives some `d⁺ ≠ d⁻`).
        have hex_Del : ∃ x0 : Fin n, (P.inNbrs x0).card < (P.outNbrs x0).card := by
          obtain ⟨u, v, huv⟩ := hex_arc
          by_contra hall; push Not at hall
          have hsum_out : ∑ w : Fin n, (P.outNbrs w).card = arcCount P := by
            rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
          have hsum_in : ∑ w : Fin n, (P.inNbrs w).card = arcCount P := by
            rw [arcCount_eq_sum_ite, Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ => Finset.card_filter _ _
          have heq_all : ∀ w : Fin n, (P.outNbrs w).card = (P.inNbrs w).card := fun w => by
            have := Finset.sum_eq_sum_iff_of_le (fun z _ => hall z) |>.mp (by rw [hsum_out, hsum_in])
            exact (this w (Finset.mem_univ w))
          have ⟨h1, h2⟩ := hmono u v huv
          have := heq_all u; have := heq_all v; omega
        obtain ⟨x0, hx0⟩ := hex_Del
        obtain ⟨a, b, hab, hab_cov, haDel, hcase⟩ := hclimb_up (P.outNbrs x0).card x0 le_rfl hx0
        have hab_ne : a ≠ b := fun h => by subst h; rw [P.irrefl] at hab; cases hab
        rcases hcase with hbSig | ⟨hbLam, c, hbc, hbc_cov, hcSig⟩
        · -- Case 1: cover `a → b` with `a ∈ Δ, b ∈ Σ`! Delete `{(a, b)}`.
          let P' := P.delArcs {(a, b)}
          have hP'_tr := hcover_tr a b hab hab_cov
          have harc_eq : arcCount P' + 1 = arcCount P := by
            have h1 : arcCount P' = ∑ x : Fin n, (P'.outNbrs x).card := by
              rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
            have h2 : arcCount P = ∑ x : Fin n, (P.outNbrs x).card := by
              rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
            rw [h1, h2, ← Finset.add_sum_erase Finset.univ (fun x => (P'.outNbrs x).card) (Finset.mem_univ a),
              ← Finset.add_sum_erase Finset.univ (fun x => (P.outNbrs x).card) (Finset.mem_univ a)]
            have hrest : ∑ x ∈ Finset.univ.erase a, (P'.outNbrs x).card =
                ∑ x ∈ Finset.univ.erase a, (P.outNbrs x).card :=
              Finset.sum_congr rfl fun x hx => by
                congr 1; ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                  (Finset.mem_erase.mp hx).1]
            have ho : P'.outNbrs a = (P.outNbrs a).erase b := by
              ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                Finset.mem_singleton, Prod.mk.injEq, true_and, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
            have hmem : b ∈ P.outNbrs a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
            have hpos : 0 < (P.outNbrs a).card := Finset.card_pos.mpr ⟨b, hmem⟩
            rw [hrest, ho, Finset.card_erase_of_mem hmem]; omega
          have hmin_eq : ∀ w : Fin n,
              min (P'.outNbrs w).card (P'.inNbrs w).card = min (P.outNbrs w).card (P.inNbrs w).card := by
            intro w
            by_cases hwa : w = a
            · subst hwa
              have ho : P'.outNbrs w = (P.outNbrs w).erase b := by
                ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                  Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                  Finset.mem_singleton, Prod.mk.injEq, true_and, Finset.mem_erase]
                exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
              have hi : P'.inNbrs w = P.inNbrs w := by
                ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs, hab_ne]
              have hv_mem : b ∈ P.outNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
              rw [ho, hi, Finset.card_erase_of_mem hv_mem]; omega
            · by_cases hwb : w = b
              · subst hwb
                have ho : P'.outNbrs w = P.outNbrs w := by
                  ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs, Ne.symm hab_ne]
                have hi : P'.inNbrs w = (P.inNbrs w).erase a := by
                  ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs,
                    Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                    Finset.mem_singleton, Prod.mk.injEq, and_true, Finset.mem_erase]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
                have hu_mem : a ∈ P.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
                rw [ho, hi, Finset.card_erase_of_mem hu_mem]; omega
              · have ho : P'.outNbrs w = P.outNbrs w := by
                  ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs, hwa]
                have hi : P'.inNbrs w = P.inNbrs w := by
                  ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs, hwb]
                rw [ho, hi]
          have hih := ih (arcCount P') (by omega) P' hP'_tr rfl
          simp_rw [hmin_eq] at hih; omega
        · -- Case 2: 2-cover path `a → b → c` with `a ∈ Δ, b ∈ Λ, c ∈ Σ`! Delete `{(a, b), (b, c)}`.
          let P' := P.delArcs {(a, b), (b, c)}
          have hbc_ne : b ≠ c := fun h => by subst h; rw [P.irrefl] at hbc; cases hbc
          have hac_ne : a ≠ c := fun h => by subst h; rw [P.antisymm a b hab] at hbc; cases hbc
          have hP'_tr : P'.IsTransitive := fun x y z hxy hyz => by
            simp only [P', OrientedDigraph.delArcs, Bool.and_eq_true, decide_eq_true_eq,
              Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hxy hyz ⊢
            refine ⟨htr x y z hxy.1 hyz.1, ?_, ?_⟩
            · rintro ⟨hx, hz⟩; subst hx; subst hz; exact hab_cov ⟨y, hxy.1, hyz.1⟩
            · rintro ⟨hx, hz⟩; subst hx; subst hz; exact hbc_cov ⟨y, hxy.1, hyz.1⟩
          have harc_eq : arcCount P' + 2 = arcCount P := by
            have h1 : arcCount P' = ∑ x : Fin n, (P'.outNbrs x).card := by
              rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
            have h2 : arcCount P = ∑ x : Fin n, (P.outNbrs x).card := by
              rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
            rw [h1, h2,
              ← Finset.add_sum_erase Finset.univ (fun x => (P'.outNbrs x).card) (Finset.mem_univ a),
              ← Finset.add_sum_erase Finset.univ (fun x => (P.outNbrs x).card) (Finset.mem_univ a),
              ← Finset.add_sum_erase (Finset.univ.erase a) (fun x => (P'.outNbrs x).card)
                (Finset.mem_erase.mpr ⟨Ne.symm hab_ne, Finset.mem_univ b⟩),
              ← Finset.add_sum_erase (Finset.univ.erase a) (fun x => (P.outNbrs x).card)
                (Finset.mem_erase.mpr ⟨Ne.symm hab_ne, Finset.mem_univ b⟩)]
            have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, (P'.outNbrs x).card =
                ∑ x ∈ (Finset.univ.erase a).erase b, (P.outNbrs x).card :=
              Finset.sum_congr rfl fun x hx => by
                have hxb : x ≠ b := (Finset.mem_erase.mp hx).1
                have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                congr 1; ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs, hxa, hxb]
            have ho_a : P'.outNbrs a = (P.outNbrs a).erase b := by
              ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, true_and,
                hab_ne, false_and, not_false_eq_true, and_true, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
            have ho_b : P'.outNbrs b = (P.outNbrs b).erase c := by
              ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, true_and,
                Ne.symm hab_ne, false_and, not_false_eq_true, true_and, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
            have hmb : b ∈ P.outNbrs a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
            have hmc : c ∈ P.outNbrs b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩
            have hpb : 0 < (P.outNbrs a).card := Finset.card_pos.mpr ⟨b, hmb⟩
            have hpc : 0 < (P.outNbrs b).card := Finset.card_pos.mpr ⟨c, hmc⟩
            rw [hrest, ho_a, ho_b, Finset.card_erase_of_mem hmb, Finset.card_erase_of_mem hmc]; omega
          have hmin_sum : ∑ w : Fin n, min (P.outNbrs w).card (P.inNbrs w).card =
              (∑ w : Fin n, min (P'.outNbrs w).card (P'.inNbrs w).card) + 1 := by
            have hpt : ∀ w : Fin n,
                min (P.outNbrs w).card (P.inNbrs w).card =
                  min (P'.outNbrs w).card (P'.inNbrs w).card + if w = b then 1 else 0 := by
              intro w
              by_cases hwb : w = b
              · subst hwb
                have ho : P'.outNbrs w = (P.outNbrs w).erase c := by
                  ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                    Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, true_and,
                    Ne.symm hab_ne, false_and, not_false_eq_true, true_and, Finset.mem_erase]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
                have hi : P'.inNbrs w = (P.inNbrs w).erase a := by
                  ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs,
                    Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, and_true,
                    hbc_ne, and_false, not_false_eq_true, and_true, Finset.mem_erase]
                  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
                have hc_mem : c ∈ P.outNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩
                have ha_mem : a ∈ P.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
                rw [ho, hi, Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem ha_mem]
                have := Finset.card_pos.mpr ⟨c, hc_mem⟩
                simp; omega
              · simp only [hwb, ↓reduceIte, add_zero]
                by_cases hwa : w = a
                · subst hwa
                  have ho : P'.outNbrs w = (P.outNbrs w).erase b := by
                    ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                      Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, true_and,
                      hab_ne, false_and, not_false_eq_true, and_true, Finset.mem_erase]
                    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
                  have hi : P'.inNbrs w = P.inNbrs w := by
                    ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs, hab_ne, hac_ne]
                  have hb_mem : b ∈ P.outNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
                  rw [ho, hi, Finset.card_erase_of_mem hb_mem]
                  omega
                · by_cases hwc : w = c
                  · subst hwc
                    have ho : P'.outNbrs w = P.outNbrs w := by
                      ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs,
                        Ne.symm hac_ne, Ne.symm hbc_ne]
                    have hi : P'.inNbrs w = (P.inNbrs w).erase b := by
                      ext z; simp only [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs,
                        Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, decide_eq_true_eq,
                        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, and_true,
                        Ne.symm hbc_ne, and_false, not_false_eq_true, true_and, Finset.mem_erase]
                      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
                    have hb_mem : b ∈ P.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩
                    rw [ho, hi, Finset.card_erase_of_mem hb_mem]
                    omega
                  · have ho : P'.outNbrs w = P.outNbrs w := by
                      ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.outNbrs, hwa, hwb]
                    have hi : P'.inNbrs w = P.inNbrs w := by
                      ext z; simp [P', OrientedDigraph.delArcs, OrientedDigraph.inNbrs, hwb, hwc]
                    rw [ho, hi]
            rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_add_distrib]
            simp
          have hih := ih (arcCount P') (by omega) P' hP'_tr rfl
          rw [hmin_sum]; omega
  intro n P htr
  have h1 := hmain (arcCount P) P htr rfl
  refine ⟨h1, ?_⟩
  let B : Finset (Fin n) := Finset.univ.filter fun v => (P.inNbrs v).card < (P.outNbrs v).card
  refine ⟨B, ?_⟩
  have hcut : (∑ u ∈ B, ∑ v ∈ Bᶜ, if P.adj u v = true then (1 : ℤ) else 0) -
      (∑ u ∈ Bᶜ, ∑ v ∈ B, if P.adj u v = true then (1 : ℤ) else 0) =
      ∑ u ∈ B, (((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)) := by
    have hsplit_out : ∀ u : Fin n, ((P.outNbrs u).card : ℤ) =
        (∑ v ∈ B, if P.adj u v = true then (1 : ℤ) else 0) +
        (∑ v ∈ Bᶜ, if P.adj u v = true then (1 : ℤ) else 0) := fun u => by
      have hc : (P.outNbrs u).card = ∑ v : Fin n, if P.adj u v = true then 1 else 0 :=
        Finset.card_filter _ _
      rw [hc, ← Finset.sum_add_sum_compl B]; push_cast; rfl
    have hsplit_in : ∀ u : Fin n, ((P.inNbrs u).card : ℤ) =
        (∑ v ∈ B, if P.adj v u = true then (1 : ℤ) else 0) +
        (∑ v ∈ Bᶜ, if P.adj v u = true then (1 : ℤ) else 0) := fun u => by
      have hc : (P.inNbrs u).card = ∑ v : Fin n, if P.adj v u = true then 1 else 0 :=
        Finset.card_filter _ _
      rw [hc, ← Finset.sum_add_sum_compl B]; push_cast; rfl
    simp_rw [hsplit_out, hsplit_in, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hBB : ∑ u ∈ B, ∑ v ∈ B, (if P.adj u v = true then (1 : ℤ) else 0) =
        ∑ u ∈ B, ∑ v ∈ B, (if P.adj v u = true then (1 : ℤ) else 0) := Finset.sum_comm
    have hBC : ∑ u ∈ B, ∑ v ∈ Bᶜ, (if P.adj v u = true then (1 : ℤ) else 0) =
        ∑ v ∈ Bᶜ, ∑ u ∈ B, (if P.adj v u = true then (1 : ℤ) else 0) := Finset.sum_comm
    linarith
  have hsum_abs : 2 * ∑ u ∈ B, (((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)) =
      ∑ u : Fin n, |((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)| := by
    have hsum_u : ∑ u : Fin n, (((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)) = 0 := by
      have ho : ∑ u : Fin n, (P.outNbrs u).card = arcCount P := by
        rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
      have hi : ∑ u : Fin n, (P.inNbrs u).card = arcCount P := by
        rw [arcCount_eq_sum_ite, Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
      rw [Finset.sum_sub_distrib]
      have hoZ : ∑ u : Fin n, ((P.outNbrs u).card : ℤ) = (arcCount P : ℤ) := by exact_mod_cast ho
      have hiZ : ∑ u : Fin n, ((P.inNbrs u).card : ℤ) = (arcCount P : ℤ) := by exact_mod_cast hi
      linarith
    rw [← Finset.sum_add_sum_compl B (fun u => |((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)|),
      ← Finset.sum_add_sum_compl B (fun u => ((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ))] at *
    have hB : ∑ u ∈ B, |((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)| =
        ∑ u ∈ B, (((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)) :=
      Finset.sum_congr rfl fun u hu => abs_of_pos (by
        have := (Finset.mem_filter.mp hu).2; omega)
    have hBc : ∑ u ∈ Bᶜ, |((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)| =
        -∑ u ∈ Bᶜ, (((P.outNbrs u).card : ℤ) - ((P.inNbrs u).card : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun u hu => abs_of_nonpos (by
        have : ¬((P.inNbrs u).card < (P.outNbrs u).card) := by
          simpa [B] using Finset.mem_compl.mp hu
        omega)
    linarith
  have htwo_ball : P.twoBallCount = arcCount P := by
    rw [OrientedDigraph.twoBallCount, arcCount_eq_sum_ite]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hiff : P.cumBall 2 u v = true ↔ P.adj u v = true := by
      rw [P.cumBall_two_eq_true_iff]
      exact ⟨fun h => h.elim id fun ⟨w, huw, z, hwz, hzv⟩ => htr u w v huw (by change z = v at hzv; rwa [← hzv]),
        Or.inl⟩
    by_cases ha : P.adj u v = true
    · simp [ha, hiff.mpr ha]
    · simp [ha, show P.cumBall 2 u v ≠ true from fun h => ha (hiff.mp h)]
  have hpsi : P.meqc2Psi ≤ 0 := by
    unfold OrientedDigraph.meqc2Psi
    rw [htwo_ball]
    have h1Z : 2 * ∑ v : Fin n, min ((P.outNbrs v).card : ℤ) ((P.inNbrs v).card : ℤ) ≤
        (arcCount P : ℤ) := by
      simpa [Nat.cast_min] using (Int.ofNat_le.mpr h1)
    linarith
  rw [meqc2Psi_eq_two_arc_sub_twoBall_sub_imbal, htwo_ball] at hpsi
  have hrev_nn : 0 ≤ ∑ u ∈ Bᶜ, ∑ v ∈ B, if P.adj u v = true then (1 : ℤ) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hZ : (arcCount P : ℤ) ≤ 2 * ∑ u ∈ B, ∑ v ∈ Bᶜ, if P.adj u v = true then (1 : ℤ) else 0 := by
    linarith
  exact_mod_cast hZ

/-- **Theorem `E2(2)` (Weighted Poset Lift via Rational Density + Antichain Blowup):** -/
theorem weighted_linial_shoshani_poset_cut {n : ℕ} (P : OrientedDigraph n) (htr : P.IsTransitive)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    2 * ∑ v : Fin n, w v * min (∑ j ∈ P.outNbrs v, w j) (∑ j ∈ P.inNbrs v, w j) ≤
      ∑ i : Fin n, ∑ j : Fin n, w i * P.adjMat i j * w j := by
  by_cases hsum0 : ∑ i : Fin n, w i = 0
  · have hw0 : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw_nn j).mp hsum0 i (Finset.mem_univ i)
    simp [hw0]
  · have hsum_pos : 0 < ∑ i : Fin n, w i := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hw_nn i) (Ne.symm hsum0)
    -- Suffices to prove for nonnegative rational weights `q : Fin n → ℚ`!
    have hrat : ∀ q : Fin n → ℚ, (∀ i, 0 ≤ q i) →
        2 * ∑ v : Fin n, (q v : ℝ) * min (∑ j ∈ P.outNbrs v, (q j : ℝ)) (∑ j ∈ P.inNbrs v, (q j : ℝ)) ≤
          ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * P.adjMat i j * (q j : ℝ) := by
      intro q hq_nn
      let K : ℕ := ∏ i : Fin n, (q i).den
      have hK_pos : 0 < K := Finset.prod_pos fun i _ => (q i).den_pos
      let mult : Fin n → ℕ := fun i => ((q i) * (K : ℚ)).num.toNat
      have hmult_eq : ∀ i : Fin n, (mult i : ℚ) = q i * (K : ℚ) := fun i => by
        have hdiv : (q i).den ∣ K := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        obtain ⟨c, hc⟩ := hdiv
        have hqK : q i * (K : ℚ) = ((q i).num * (c : ℤ) : ℚ) := by
          have hdne : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_pos.ne'
          calc q i * (K : ℚ) = (((q i).num : ℚ) / ((q i).den : ℚ)) * (((q i).den : ℚ) * (c : ℚ)) := by
                rw [Rat.num_div_den, hc, Nat.cast_mul]
            _ = ((q i).num : ℚ) * (c : ℚ) := by field_simp [hdne]
            _ = ((q i).num * (c : ℤ) : ℚ) := by push_cast; rfl
        have hnn : 0 ≤ (q i).num * (c : ℤ) := by
          have : 0 ≤ q i * (K : ℚ) := mul_nonneg (hq_nn i) (by positivity)
          rw [hqK] at this; exact_mod_cast this
        rw [show mult i = ((q i).num * (c : ℤ)).toNat by dsimp [mult]; rw [hqK]; norm_cast]
        rw [hqK]; exact_mod_cast Int.toNat_of_nonneg hnn
      let B := indepBlowup P mult
      let eB : Fin (∑ i : Fin n, mult i) ≃ Σ i : Fin n, Fin (mult i) :=
        (Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma, Fintype.card_fin])).symm
      have hB_tr : B.IsTransitive := fun u v z huv hvz =>
        htr (eB u).1 (eB v).1 (eB z).1 huv hvz
      have hLS := (linial_shoshani_poset_large_cut B hB_tr).1
      have hsum_B : ∀ f : Fin n → ℕ, ∑ u : Fin (∑ i : Fin n, mult i), f (eB u).1 = ∑ i : Fin n, f i * mult i :=
        fun f => by
          calc _ = ∑ s : Σ i : Fin n, Fin (mult i), f s.1 := Equiv.sum_comp eB _
            _ = ∑ i : Fin n, ∑ _a : Fin (mult i), f i := Fintype.sum_sigma _
            _ = ∑ i : Fin n, f i * mult i := Finset.sum_congr rfl fun i _ => by simp [Finset.sum_const, mul_comm]
      have hLHS : ∑ u : Fin (∑ i : Fin n, mult i), min (B.outNbrs u).card (B.inNbrs u).card =
          ∑ i : Fin n, mult i * min (∑ j ∈ P.outNbrs i, mult j) (∑ j ∈ P.inNbrs i, mult j) := by
        have hout : ∀ u, (B.outNbrs u).card = ∑ j ∈ P.outNbrs (eB u).1, mult j := fun u => by
          rw [OrientedDigraph.outNbrs, Finset.card_filter]
          calc _ = ∑ j : Fin n, (if P.adj (eB u).1 j = true then 1 else 0) * mult j :=
                  hsum_B (fun j => if P.adj (eB u).1 j = true then 1 else 0)
            _ = ∑ j ∈ P.outNbrs (eB u).1, mult j := by
                  simp [OrientedDigraph.outNbrs, Finset.sum_filter]
        have hin : ∀ u, (B.inNbrs u).card = ∑ j ∈ P.inNbrs (eB u).1, mult j := fun u => by
          rw [OrientedDigraph.inNbrs, Finset.card_filter]
          calc _ = ∑ j : Fin n, (if P.adj j (eB u).1 = true then 1 else 0) * mult j :=
                  hsum_B (fun j => if P.adj j (eB u).1 = true then 1 else 0)
            _ = ∑ j ∈ P.inNbrs (eB u).1, mult j := by
                  simp [OrientedDigraph.inNbrs, Finset.sum_filter]
        simp_rw [hout, hin]
        rw [hsum_B (fun i => min (∑ j ∈ P.outNbrs i, mult j) (∑ j ∈ P.inNbrs i, mult j))]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have hRHS : arcCount B = ∑ i : Fin n, ∑ j : Fin n, (if P.adj i j = true then 1 else 0) * mult i * mult j := by
        rw [arcCount_eq_sum_ite]
        calc _ = ∑ u : Fin (∑ i : Fin n, mult i), ∑ j : Fin n,
                  (if P.adj (eB u).1 j = true then 1 else 0) * mult j :=
                Finset.sum_congr rfl fun u _ => hsum_B _
          _ = ∑ j : Fin n, ∑ u : Fin (∑ i : Fin n, mult i),
                (if P.adj (eB u).1 j = true then 1 else 0) * mult j := Finset.sum_comm
          _ = ∑ j : Fin n, ∑ i : Fin n,
                (if P.adj i j = true then 1 else 0) * mult j * mult i :=
                Finset.sum_congr rfl fun j _ =>
                  hsum_B (fun i => (if P.adj i j = true then 1 else 0) * mult j)
          _ = ∑ i : Fin n, ∑ j : Fin n,
                (if P.adj i j = true then 1 else 0) * mult i * mult j := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hLHS, hRHS] at hLS
      have hR : 2 * ∑ i : Fin n, (mult i : ℝ) * min (∑ j ∈ P.outNbrs i, (mult j : ℝ)) (∑ j ∈ P.inNbrs i, (mult j : ℝ)) ≤
          ∑ i : Fin n, ∑ j : Fin n, (mult i : ℝ) * P.adjMat i j * (mult j : ℝ) := by
        have hc : (2 : ℝ) * ((∑ i : Fin n, mult i * min (∑ j ∈ P.outNbrs i, mult j) (∑ j ∈ P.inNbrs i, mult j) : ℕ) : ℝ) ≤
            ((∑ i : Fin n, ∑ j : Fin n, (if P.adj i j = true then 1 else 0) * mult i * mult j : ℕ) : ℝ) := by
          exact_mod_cast hLS
        convert hc using 2
        · push_cast; rfl
        · push_cast; exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            simp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
      have hmr : ∀ i : Fin n, (mult i : ℝ) = (q i : ℝ) * (K : ℝ) := fun i => by exact_mod_cast hmult_eq i
      simp_rw [hmr] at hR
      have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
      have hK2_pos : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hK_posR
      have hL_sc : ∑ i : Fin n, ((q i : ℝ) * (K : ℝ)) *
            min (∑ j ∈ P.outNbrs i, (q j : ℝ) * (K : ℝ)) (∑ j ∈ P.inNbrs i, (q j : ℝ) * (K : ℝ)) =
          (K : ℝ) ^ 2 * ∑ i : Fin n, (q i : ℝ) * min (∑ j ∈ P.outNbrs i, (q j : ℝ)) (∑ j ∈ P.inNbrs i, (q j : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← min_mul_of_nonneg _ _ (le_of_lt hK_posR)]; ring
      have hR_sc : ∑ i : Fin n, ∑ j : Fin n, ((q i : ℝ) * (K : ℝ)) * P.adjMat i j * ((q j : ℝ) * (K : ℝ)) =
          (K : ℝ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * P.adjMat i j * (q j : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hL_sc, hR_sc] at hR
      nlinarith
    -- Lift from `ℚ≥0` to `ℝ≥0` by coordinatewise rational approximation!
    by_contra hlt; push Not at hlt
    set δ : ℝ := (2 * ∑ v : Fin n, w v * min (∑ j ∈ P.outNbrs v, w j) (∑ j ∈ P.inNbrs v, w j)) -
      ∑ i : Fin n, ∑ j : Fin n, w i * P.adjMat i j * w j
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    set W : ℝ := ∑ i : Fin n, w i + 1
    have hW_pos : 0 < W := by positivity
    let ε : ℝ := min 1 (δ / (4 * (n : ℝ) ^ 2 * W + 1))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_bd : (4 * (n : ℝ) ^ 2 * W + 1) * ε ≤ δ := by
      have hle : ε ≤ δ / (4 * (n : ℝ) ^ 2 * W + 1) := min_le_right _ _
      exact (le_div_iff₀' (by positivity : (0 : ℝ) < 4 * (n : ℝ) ^ 2 * W + 1)).mp hle
    have hex_q : ∀ i : Fin n, ∃ q : ℚ, 0 ≤ q ∧ w i ≤ (q : ℝ) ∧ (q : ℝ) < w i + ε := fun i => by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show w i < w i + ε by linarith)
      exact ⟨q, by exact_mod_cast (le_trans (hw_nn i) (le_of_lt h1)), le_of_lt h1, h2⟩
    choose q hq_nn hq_ge hq_lt using hex_q
    have hq_ineq := hrat q hq_nn
    have hLHS_le : ∑ v : Fin n, w v * min (∑ j ∈ P.outNbrs v, w j) (∑ j ∈ P.inNbrs v, w j) ≤
        ∑ v : Fin n, (q v : ℝ) * min (∑ j ∈ P.outNbrs v, (q j : ℝ)) (∑ j ∈ P.inNbrs v, (q j : ℝ)) :=
      Finset.sum_le_sum fun v _ => mul_le_mul (hq_ge v)
        (min_le_min (Finset.sum_le_sum fun j _ => hq_ge j) (Finset.sum_le_sum fun j _ => hq_ge j))
        (le_min (Finset.sum_nonneg fun j _ => hw_nn j) (Finset.sum_nonneg fun j _ => hw_nn j))
        (by exact_mod_cast hq_nn v)
    have hRHS_diff : (∑ i : Fin n, ∑ j : Fin n, (q i : ℝ) * P.adjMat i j * (q j : ℝ)) -
        (∑ i : Fin n, ∑ j : Fin n, w i * P.adjMat i j * w j) ≤
        2 * (n : ℝ) ^ 2 * W * ε + (n : ℝ) ^ 2 * ε ^ 2 := by
      have hterm : ∀ i j : Fin n,
          (q i : ℝ) * P.adjMat i j * (q j : ℝ) - w i * P.adjMat i j * w j ≤
            (w i + w j) * ε + ε ^ 2 := fun i j => by
        have hA0 := P.adjMat_nonneg i j
        have hA1 := P.adjMat_le_one i j
        have hdiff_nn : 0 ≤ (q i : ℝ) * (q j : ℝ) - w i * w j := by
          nlinarith [hq_ge i, hq_ge j, hw_nn i, hw_nn j]
        have h1 : (q i : ℝ) * (q j : ℝ) - w i * w j ≤ (w i + w j) * ε + ε ^ 2 := by
          nlinarith [hq_lt i, hq_lt j, hq_ge i, hq_ge j, hw_nn i, hw_nn j]
        nlinarith
      calc _ = ∑ i : Fin n, ∑ j : Fin n, ((q i : ℝ) * P.adjMat i j * (q j : ℝ) - w i * P.adjMat i j * w j) := by
              simp_rw [← Finset.sum_sub_distrib]
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (2 * W * ε + ε ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
                have hiW : w i ≤ W := by
                  have := Finset.single_le_sum (fun k _ => hw_nn k) (Finset.mem_univ i)
                  dsimp [W]; linarith
                have hjW : w j ≤ W := by
                  have := Finset.single_le_sum (fun k _ => hw_nn k) (Finset.mem_univ j)
                  dsimp [W]; linarith
                nlinarith [hterm i j, hε_pos, hiW, hjW]
        _ = 2 * (n : ℝ) ^ 2 * W * ε + (n : ℝ) ^ 2 * ε ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hε_sq : ε ^ 2 ≤ ε := by nlinarith
    have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hW_ge1 : (1 : ℝ) ≤ W := by dsimp [W]; linarith
    have hlt_δ : 2 * (n : ℝ) ^ 2 * W * ε + (n : ℝ) ^ 2 * ε ^ 2 < δ := by nlinarith
    linarith [hδ_pos, hq_ineq, hLHS_le, hRHS_diff, hlt_δ]

/-! ### Part 3 — Theorem `E3`: Infinite-Family `EQC(2)` & `CH(4)` Closures -/

/-- Predicate: `D` is transitive-triple-free (`u → v ∧ v → w ⇒ ¬(u → w)`). -/
def OrientedDigraph.IsTTFree {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ u v w : Fin n, D.adj u v = true → D.adj v w = true → D.adj u w = false

/-- **`Theorem E3(a)` (All Weighted-Eulerian TT-Free Oriented Graphs Satisfy Weighted `EQC(2)`):**
    4-line proof using `t ≥ 1 + log t`! Closes unconditional all-`n` Weighted-Eulerian & Regular
    `CH(4)` on ALL TT-free `QFree(4)` digraphs! -/
theorem ttFree_weighted_eqc2 {n : ℕ} (D : OrientedDigraph n) (htt : D.IsTTFree)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i)
    (heul : ∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    2 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤
      ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j := by
  let d : Fin n → ℝ := fun u => ∑ v ∈ D.outNbrs u, x v
  let d2 : Fin n → ℝ := fun u => ∑ w ∈ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false), x w
  have hd_nn : ∀ u, 0 ≤ d u := fun u => Finset.sum_nonneg fun v _ => hx_nn v
  have hd2_nn : ∀ u, 0 ≤ d2 u := fun u => Finset.sum_nonneg fun w _ => hx_nn w
  have hlocal : ∀ u : Fin n, d u * d2 u ≥ ∑ v ∈ D.outNbrs u, x v * d v := by
    intro u
    calc ∑ v ∈ D.outNbrs u, x v * d v
        = ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs v, x v * x w :=
            Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
      _ = ∑ v ∈ D.outNbrs u, ∑ w ∈ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false),
            if D.adj v w = true then x v * x w else 0 :=
            Finset.sum_congr rfl fun v hv => by
              have huv : D.adj u v = true := (Finset.mem_filter.mp hv).2
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, OrientedDigraph.outNbrs]
              exact ⟨fun h => ⟨⟨(D.cumBall_two_eq_true_iff u w).mpr
                (Or.inr ⟨v, huv, w, h, rfl⟩), htt u v w huv h⟩, h⟩, fun ⟨_, h⟩ => h⟩
      _ = ∑ w ∈ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false),
            ∑ v ∈ D.outNbrs u, if D.adj v w = true then x v * x w else 0 := Finset.sum_comm
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false), d u * x w :=
            Finset.sum_le_sum fun w _ => by
              calc _ ≤ ∑ v ∈ D.outNbrs u, x v * x w :=
                      Finset.sum_le_sum fun v _ => by
                        split_ifs
                        · exact le_rfl
                        · exact mul_nonneg (hx_nn v) (hx_nn w)
                _ = d u * x w := (Finset.sum_mul _ _ _).symm
      _ = d u * d2 u := (Finset.mul_sum _ _ _).symm
  -- Note `d u = 0 ⇒ ∑_{v ∈ O_u} x_v = 0 ⇒ x_v = 0` for all `v ∈ O_u` with `x_u * x_v = 0`.
  have hlog_step : ∀ u v : Fin n, D.adj u v = true →
      x u * x v * (1 + Real.log (d v) - Real.log (d u)) ≤
        if 0 < d u ∧ 0 < d v then x u * x v * (d v / d u) else 0 := by
    intro u v huv
    by_cases hdu : 0 < d u
    · by_cases hdv : 0 < d v
      · simp only [hdu, hdv, and_self, ↓reduceIte]
        have h := Real.log_le_sub_one_of_pos (div_pos hdv hdu)
        rw [Real.log_div (ne_of_gt hdv) (ne_of_gt hdu)] at h
        have hnn : 0 ≤ x u * x v := mul_nonneg (hx_nn u) (hx_nn v)
        nlinarith
      · have hxv : x v = 0 ∨ d v = 0 := by
          have : d v = 0 := le_antisymm (not_lt.mp hdv) (hd_nn v); exact Or.inr this
        -- Actually if `x v > 0`, then `u ∈ I(v)`, so `∑_{w ∈ I(v)} x w ≥ x u`, so `d v = ∑_{w ∈ I(v)} x w ≥ x u`!
        by_cases hxu : x u = 0
        · simp [hxu, hdv]
        · have hxu_pos : 0 < x u := lt_of_le_of_ne (hx_nn u) (Ne.symm hxu)
          have hdv_pos : 0 < d v := by
            dsimp [d]; rw [heul v]
            exact lt_of_lt_of_le hxu_pos (Finset.single_le_sum (fun w _ => hx_nn w)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv⟩))
          exact False.elim (hdv hdv_pos)
    · by_cases hxv : x v = 0
      · simp [hxv, hdu]
      · have hxv_pos : 0 < x v := lt_of_le_of_ne (hx_nn v) (Ne.symm hxv)
        have hdu_pos : 0 < d u :=
          lt_of_lt_of_le hxv_pos (Finset.single_le_sum (fun w _ => hx_nn w)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩))
        exact False.elim (hdu hdu_pos)
  have hmain : ∑ u : Fin n, x u * d u ≤ ∑ u : Fin n, x u * d2 u := by
    have hlog_cancel : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v * (Real.log (d v) - Real.log (d u)) = 0 := by
      have h1 : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v * Real.log (d v) =
          ∑ v : Fin n, x v * Real.log (d v) * (∑ u ∈ D.inNbrs v, x u) := by
        calc _ = ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then x u * x v * Real.log (d v) else 0 :=
                Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
          _ = ∑ v : Fin n, ∑ u : Fin n, if D.adj u v = true then x u * x v * Real.log (d v) else 0 :=
                Finset.sum_comm
          _ = ∑ v : Fin n, ∑ u ∈ D.inNbrs v, x v * Real.log (d v) * x u :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter]
                  exact Finset.sum_congr rfl fun u _ => by ring
          _ = ∑ v : Fin n, x v * Real.log (d v) * ∑ u ∈ D.inNbrs v, x u :=
                Finset.sum_congr rfl fun v _ => (Finset.mul_sum _ _ _).symm
      have h2 : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v * Real.log (d u) =
          ∑ u : Fin n, x u * Real.log (d u) * (∑ v ∈ D.outNbrs u, x v) :=
        Finset.sum_congr rfl fun u _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      simp_rw [mul_sub, Finset.sum_sub_distrib, h1, h2]
      have h3 : ∑ v : Fin n, x v * Real.log (d v) * (∑ u ∈ D.inNbrs v, x u) =
          ∑ v : Fin n, x v * Real.log (d v) * (∑ u ∈ D.outNbrs v, x u) :=
        Finset.sum_congr rfl fun v _ => by rw [heul v]
      linarith
    have hpt_u : ∀ u : Fin n,
        ∑ v ∈ D.outNbrs u, (if 0 < d u ∧ 0 < d v then x u * x v * (d v / d u) else 0) ≤ x u * d2 u := by
      intro u
      by_cases hdu : 0 < d u
      · calc ∑ v ∈ D.outNbrs u, (if 0 < d u ∧ 0 < d v then x u * x v * (d v / d u) else 0)
            ≤ ∑ v ∈ D.outNbrs u, x u * x v * (d v / d u) :=
                Finset.sum_le_sum fun v _ => by
                  split_ifs
                  · exact le_rfl
                  · exact mul_nonneg (mul_nonneg (hx_nn u) (hx_nn v)) (div_nonneg (hd_nn v) (le_of_lt hdu))
          _ = (x u / d u) * ∑ v ∈ D.outNbrs u, x v * d v := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
          _ ≤ (x u / d u) * (d u * d2 u) :=
                mul_le_mul_of_nonneg_left (hlocal u) (div_nonneg (hx_nn u) (le_of_lt hdu))
          _ = x u * d2 u := by field_simp [ne_of_gt hdu]
      · simp only [hdu, false_and, ↓reduceIte, Finset.sum_const_zero]
        exact mul_nonneg (hx_nn u) (hd2_nn u)
    calc ∑ u : Fin n, x u * d u
        = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v :=
            Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
      _ = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v * (1 + Real.log (d v) - Real.log (d u)) := by
            have h := hlog_cancel
            have hadd : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v * (1 + Real.log (d v) - Real.log (d u)) =
                (∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v) +
                (∑ u : Fin n, ∑ v ∈ D.outNbrs u, x u * x v * (Real.log (d v) - Real.log (d u))) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun u _ => by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun v _ => by ring
            linarith
      _ ≤ ∑ u : Fin n, ∑ v ∈ D.outNbrs u,
            (if 0 < d u ∧ 0 < d v then x u * x v * (d v / d u) else 0) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
              hlog_step u v (Finset.mem_filter.mp hv).2
      _ ≤ ∑ u : Fin n, x u * d2 u := Finset.sum_le_sum fun u _ => hpt_u u
  have hA_eq : ∑ u : Fin n, x u * d u = ∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j :=
    Finset.sum_congr rfl fun u _ => by
      dsimp [d]; rw [← D.adjMat_mulVec_eq_sum_outNbrs x u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by ring
  have hH_eq : ∑ i : Fin n, ∑ j : Fin n, x i * D.twoBallMat i j * x j =
      (∑ u : Fin n, x u * d u) + (∑ u : Fin n, x u * d2 u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_add]
    have hsum_u : ∑ w : Fin n, x u * D.twoBallMat u w * x w =
        x u * ∑ w : Fin n, D.twoBallMat u w * x w := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    rw [hsum_u]; congr 1
    dsimp [d, d2]
    rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [OrientedDigraph.twoBallMat, Matrix.of_apply]
    by_cases ha : D.adj u w = true
    · simp [ha, (D.cumBall_two_eq_true_iff u w).mpr (Or.inl ha)]
    · by_cases hb : D.cumBall 2 u w = true <;> simp [ha, hb]
  linarith

/-- **Corollary of `E3(a)` + `HalfRadius` (`v10-B1`):**
    Unconditional all-`n` Weighted-Eulerian `CH(4)` on ALL TT-free `QFree(4)` digraphs! -/
theorem ttFree_qfree4_weightedEulerianCH4 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (htt : D.IsTTFree)
    (x : Fin n → ℝ) (hx_nn : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1)
    (heul : ∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) :
    ((∑ i : Fin n, (x i) ^ 2) +
      4 * (∑ i : Fin n, ∑ j : Fin n, x i * D.adjMat i j * x j) ≤ 1) ∧
    (∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  have heul' : ∀ i, ∑ j : Fin n, D.adjMat i j * x j = ∑ j : Fin n, D.adjMat j i * x j := fun i => by
    rw [D.adjMat_mulVec_eq_sum_outNbrs, D.adjMat_transpose_mulVec_eq_sum_inNbrs, heul i]
  have heqc := ttFree_weighted_eqc2 D htt x hx_nn heul
  exact ⟨qfree4_weighted_eqc2_implies_weightedEulerianCH4 D hfree x hx_nn hx_sum heul' heqc,
    qfree4_weighted_eqc2_implies_row_le_one hn D hfree x hx_nn hx_sum heul' heqc⟩

/-- **`Theorem E3(b)` (All Unweighted Eulerian `Δ ≤ 2` Oriented Graphs Satisfy `EQC(2)`):** -/
theorem maxDeg2_eulerian_eqc2 {n : ℕ} (D : OrientedDigraph n)
    (heul : D.IsEulerian) (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2) :
    2 * arcCount D ≤ D.twoBallCount := by
  -- For every `u`, `d(u) * d^{++}(u) ≥ ∑_{v ∈ O(u)} d(v)`!
  let d2 : Fin n → ℕ := fun u =>
    (Finset.univ.filter fun w => D.cumBall 2 u w = true ∧ D.adj u w = false).card
  have hlocal : ∀ u : Fin n,
      (D.outNbrs u).card * d2 u ≥ ∑ v ∈ D.outNbrs u, (D.outNbrs v).card := by
    intro u
    have hcard_le := hmax u
    interval_cases hd : (D.outNbrs u).card
    · simp [Finset.card_eq_zero.mp hd]
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hd
      have hv_mem : v ∈ D.outNbrs u := by rw [hv]; exact Finset.mem_singleton_self v
      have huv : D.adj u v = true := (Finset.mem_filter.mp hv_mem).2
      rw [hv, Finset.sum_singleton, one_mul]
      refine Finset.card_le_card fun w hw => ?_
      have hvw : D.adj v w = true := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, huv, w, hvw, rfl⟩), ?_⟩
      by_contra h
      have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
      have hwv : w = v := by
        have hm : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
        rw [hv] at hm; exact Finset.mem_singleton.mp hm
      subst hwv; rw [D.irrefl] at hvw; cases hvw
    · obtain ⟨v1, v2, hne, hset⟩ := Finset.card_eq_two.mp hd
      have hv1_mem : v1 ∈ D.outNbrs u := by rw [hset]; simp
      have hv2_mem : v2 ∈ D.outNbrs u := by rw [hset]; simp
      have hu1 : D.adj u v1 = true := (Finset.mem_filter.mp hv1_mem).2
      have hu2 : D.adj u v2 = true := (Finset.mem_filter.mp hv2_mem).2
      rw [hset, Finset.sum_pair hne]
      by_cases h12 : D.adj v1 v2 = true
      · -- `u, v1 ∈ I(v2)` ⇒ `d(v2) = 2`, and `O(v2) ⊆ N^{++}(u)`!
        have hin2 : 2 ≤ (D.inNbrs v2).card := by
          have : ({u, v1} : Finset (Fin n)) ⊆ D.inNbrs v2 := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | h
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
          have hne_u1 : u ≠ v1 := fun h => by subst h; rw [D.irrefl] at hu1; cases hu1
          calc 2 = ({u, v1} : Finset (Fin n)).card := (Finset.card_pair hne_u1).symm
            _ ≤ (D.inNbrs v2).card := Finset.card_le_card this
        have hd2_eq : (D.outNbrs v2).card = 2 := by have := hmax v2; have := heul v2; omega
        have hd2_sub : D.outNbrs v2 ⊆ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false) :=
          fun w hw => by
            have h2w : D.adj v2 w = true := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v2, hu2, w, h2w, rfl⟩), ?_⟩
            by_contra h
            have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
            have hm : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
            rw [hset] at hm
            rcases Finset.mem_insert.mp hm with hw1 | hw2
            · rw [hw1, D.antisymm v1 v2 h12] at h2w; cases h2w
            · rw [Finset.mem_singleton.mp hw2, D.irrefl] at h2w; cases h2w
        have hle := Finset.card_le_card hd2_sub
        change (D.outNbrs v2).card ≤ d2 u at hle
        have := hmax v1; omega
      · by_cases h21 : D.adj v2 v1 = true
        · have hin1 : 2 ≤ (D.inNbrs v1).card := by
            have : ({u, v2} : Finset (Fin n)) ⊆ D.inNbrs v1 := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | h
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩
              · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩
            have hne_u2 : u ≠ v2 := fun h => by subst h; rw [D.irrefl] at hu2; cases hu2
            calc 2 = ({u, v2} : Finset (Fin n)).card := (Finset.card_pair hne_u2).symm
              _ ≤ (D.inNbrs v1).card := Finset.card_le_card this
          have hd1_eq : (D.outNbrs v1).card = 2 := by have := hmax v1; have := heul v1; omega
          have hd1_sub : D.outNbrs v1 ⊆ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false) :=
            fun w hw => by
              have h1w : D.adj v1 w = true := (Finset.mem_filter.mp hw).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v1, hu1, w, h1w, rfl⟩), ?_⟩
              by_contra h
              have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
              have hm : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
              rw [hset] at hm
              rcases Finset.mem_insert.mp hm with rfl | hw2
              · rw [D.irrefl] at h1w; cases h1w
              · rw [Finset.mem_singleton.mp hw2, D.antisymm v2 v1 h21] at h1w; cases h1w
          have hle := Finset.card_le_card hd1_sub
          change (D.outNbrs v1).card ≤ d2 u at hle
          have := hmax v2; omega
        · -- No arc between `v1` and `v2`: both `O(v1), O(v2) ⊆ N^{++}(u)`!
          have hs1 : D.outNbrs v1 ⊆ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false) :=
            fun w hw => by
              have h1w : D.adj v1 w = true := (Finset.mem_filter.mp hw).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v1, hu1, w, h1w, rfl⟩), ?_⟩
              by_contra h
              have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
              have hm : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
              rw [hset] at hm
              rcases Finset.mem_insert.mp hm with rfl | hw2
              · rw [D.irrefl] at h1w; cases h1w
              · rw [Finset.mem_singleton.mp hw2] at h1w; exact h12 h1w
          have hs2 : D.outNbrs v2 ⊆ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false) :=
            fun w hw => by
              have h2w : D.adj v2 w = true := (Finset.mem_filter.mp hw).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v2, hu2, w, h2w, rfl⟩), ?_⟩
              by_contra h
              have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
              have hm : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
              rw [hset] at hm
              rcases Finset.mem_insert.mp hm with rfl | hw2
              · exact h21 h2w
              · rw [Finset.mem_singleton.mp hw2, D.irrefl] at h2w; cases h2w
          have h1 := Finset.card_le_card hs1; have h2 := Finset.card_le_card hs2
          change (D.outNbrs v1).card ≤ d2 u at h1; change (D.outNbrs v2).card ≤ d2 u at h2; omega
  -- Apply `d2 u ≥ avg_{v ∈ O(u)} d(v)` with `d(u) ∈ {0, 1, 2}` via `d2 u ≥ (∑_{v ∈ O(u)} (1 + ln d(v) - ln d(u)))`!
  rw [two_mul_arcCount_le_twoBallCount_iff]
  have hsum_d2 : ∑ u : Fin n, d2 u =
      ∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0 :=
    Finset.sum_congr rfl fun u _ => Finset.card_filter _ _
  have hsum_A : arcCount D = ∑ u : Fin n, (D.outNbrs u).card := by
    rw [arcCount_eq_sum_ite]; exact Finset.sum_congr rfl fun u _ => (Finset.card_filter _ _).symm
  rw [← hsum_d2, hsum_A]
  suffices hR : (∑ u : Fin n, ((D.outNbrs u).card : ℝ)) ≤ ∑ u : Fin n, (d2 u : ℝ) by exact_mod_cast hR
  have hlog_cancel : ∑ u : Fin n, ∑ v ∈ D.outNbrs u,
      (Real.log ((D.outNbrs v).card : ℝ) - Real.log ((D.outNbrs u).card : ℝ)) = 0 := by
    have h1 : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, Real.log ((D.outNbrs v).card : ℝ) =
        ∑ v : Fin n, Real.log ((D.outNbrs v).card : ℝ) * ((D.inNbrs v).card : ℝ) := by
      calc _ = ∑ u : Fin n, ∑ v : Fin n, if D.adj u v = true then Real.log ((D.outNbrs v).card : ℝ) else 0 :=
              Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
        _ = ∑ v : Fin n, ∑ u : Fin n, if D.adj u v = true then Real.log ((D.outNbrs v).card : ℝ) else 0 :=
              Finset.sum_comm
        _ = ∑ v : Fin n, Real.log ((D.outNbrs v).card : ℝ) * ((D.inNbrs v).card : ℝ) :=
              Finset.sum_congr rfl fun v _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl
    have h2 : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, Real.log ((D.outNbrs u).card : ℝ) =
        ∑ u : Fin n, Real.log ((D.outNbrs u).card : ℝ) * ((D.outNbrs u).card : ℝ) :=
      Finset.sum_congr rfl fun u _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp_rw [Finset.sum_sub_distrib, h1, h2]
    have h3 : ∑ v : Fin n, Real.log ((D.outNbrs v).card : ℝ) * ((D.inNbrs v).card : ℝ) =
        ∑ v : Fin n, Real.log ((D.outNbrs v).card : ℝ) * ((D.outNbrs v).card : ℝ) :=
      Finset.sum_congr rfl fun v _ => by rw [heul v]
    linarith
  calc ∑ u : Fin n, ((D.outNbrs u).card : ℝ)
      = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (1 + Real.log ((D.outNbrs v).card : ℝ) - Real.log ((D.outNbrs u).card : ℝ)) := by
          have hadd : ∑ u : Fin n, ∑ v ∈ D.outNbrs u,
              (1 + Real.log ((D.outNbrs v).card : ℝ) - Real.log ((D.outNbrs u).card : ℝ)) =
              (∑ u : Fin n, ((D.outNbrs u).card : ℝ)) +
              (∑ u : Fin n, ∑ v ∈ D.outNbrs u,
                (Real.log ((D.outNbrs v).card : ℝ) - Real.log ((D.outNbrs u).card : ℝ))) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun u _ => by
              rw [show ((D.outNbrs u).card : ℝ) = ∑ _v ∈ D.outNbrs u, (1 : ℝ) by simp,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
          linarith
    _ ≤ ∑ u : Fin n, (d2 u : ℝ) := Finset.sum_le_sum fun u _ => by
          by_cases hdu : 0 < (D.outNbrs u).card
          · have hduR : (0 : ℝ) < ((D.outNbrs u).card : ℝ) := by exact_mod_cast hdu
            calc ∑ v ∈ D.outNbrs u,
                    (1 + Real.log ((D.outNbrs v).card : ℝ) - Real.log ((D.outNbrs u).card : ℝ))
                ≤ ∑ v ∈ D.outNbrs u, ((D.outNbrs v).card : ℝ) / ((D.outNbrs u).card : ℝ) :=
                    Finset.sum_le_sum fun v hv => by
                      have huv : D.adj u v = true := (Finset.mem_filter.mp hv).2
                      have hdv : 0 < (D.outNbrs v).card := by
                        rw [heul v]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
                      have hdvR : (0 : ℝ) < ((D.outNbrs v).card : ℝ) := by exact_mod_cast hdv
                      have h := Real.log_le_sub_one_of_pos (div_pos hdvR hduR)
                      rw [Real.log_div (ne_of_gt hdvR) (ne_of_gt hduR)] at h; linarith
              _ = (∑ v ∈ D.outNbrs u, ((D.outNbrs v).card : ℝ)) / ((D.outNbrs u).card : ℝ) :=
                    (Finset.sum_div _ _ _).symm
              _ ≤ (d2 u : ℝ) := by
                    rw [div_le_iff₀ hduR]
                    exact_mod_cast (by linarith [hlocal u] : ∑ v ∈ D.outNbrs u, (D.outNbrs v).card ≤ d2 u * (D.outNbrs u).card)
          · have he : D.outNbrs u = ∅ := Finset.card_eq_zero.mp (by omega)
            rw [he, Finset.sum_empty]; exact Nat.cast_nonneg _

/-- Helper: every nonempty finite digraph with `∀ v ∈ S, ∃ w ∈ S, D.adj v w = true`
    contains a directed closed walk of length in `[1, S.card]`. -/
lemma exists_cycle_of_min_outdeg_pos {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hS : S.Nonempty) (hdeg : ∀ v ∈ S, ∃ w ∈ S, D.adj v w = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ S.card ∧ ∃ v : Fin n, D.hasWalk k v v := by
  obtain ⟨v0, hv0⟩ := hS
  have hwalk : ∀ t : ℕ, ∃ f : Fin (t + 1) → Fin n,
      (∀ i, f i ∈ S) ∧ ∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true := by
    intro t; induction t with
    | zero => exact ⟨fun _ => v0, fun _ => hv0, fun i => Fin.elim0 i⟩
    | succ t ih =>
        obtain ⟨f, hfS, hfA⟩ := ih
        obtain ⟨w, hwS, hfw⟩ := hdeg (f (Fin.last t)) (hfS _)
        refine ⟨Fin.snoc f w, fun i => ?_, fun i => ?_⟩
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa using hwS
          · simpa using hfS j
        · refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last,
              Fin.snoc_castSucc]; exact hfw
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hfA j
  obtain ⟨f, hfS, hfA⟩ := hwalk S.card
  have hnot_inj : ¬Function.Injective f := fun hinj => by
    have hcard := Fintype.card_le_of_injective (fun i : Fin (S.card + 1) => (⟨f i, hfS i⟩ : S))
      (fun a b h => hinj (congrArg Subtype.val h))
    simp [Fintype.card_fin] at hcard
  unfold Function.Injective at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hfij, hij⟩ := hnot_inj
  have hpath : ∀ (a b : ℕ) (hba : a ≤ b) (hb : b ≤ S.card),
      D.hasWalk (b - a) (f ⟨a, by omega⟩) (f ⟨b, by omega⟩) := by
    intro a b hba hb
    induction hdiff : b - a generalizing a with
    | zero =>
        have : a = b := by omega
        subst this; rfl
    | succ d ih =>
        have ha_lt : a < S.card := by omega
        have hstep : D.adj (f ⟨a, by omega⟩) (f ⟨a + 1, by omega⟩) = true := hfA ⟨a, ha_lt⟩
        exact ⟨f ⟨a + 1, by omega⟩, hstep, ih (a + 1) (by omega) (by omega)⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · refine ⟨j.val - i.val, by omega, by omega, f i, ?_⟩
    have := hpath i.val j.val (by omega) (by omega)
    simpa [hfij] using this
  · refine ⟨i.val - j.val, by omega, by omega, f j, ?_⟩
    have := hpath j.val i.val (by omega) (by omega)
    simpa [hfij] using this

/-- **`Theorem E3(c)` (ALL `d`-Regular `QFree(d - 1)` Digraphs Satisfy `EQC(2)` for ALL `d ≥ 3`):**
    10-line double-counting proof! Yields unconditional `5`-regular `CH(4)` (`n ≥ 21`)! -/
theorem dRegular_qfree_pred_eqc2 {n d : ℕ} (hd : 3 ≤ d) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (d - 1)) (hreg : D.DoublyRegular d) :
    2 * arcCount D ≤ D.twoBallCount := by
  let d2 : Fin n → ℕ := fun u =>
    (Finset.univ.filter fun w => D.cumBall 2 u w = true ∧ D.adj u w = false).card
  let Sneg : Finset (Fin n) := Finset.univ.filter fun u => d2 u ≤ d - 1
  let Spos : Finset (Fin n) := Finset.univ.filter fun v => d + 1 ≤ d2 v
  -- Every `u ∈ Sneg` has `d2 u = d - 1`, `D[O(u)]` a chordless spanning `d`-cycle,
  -- `O(u) ⊆ Spos`, and every `v ∈ O(u)` has an in-neighbor inside `O(u) ⊆ Spos`!
  have hSneg_prop : ∀ u ∈ Sneg,
      d2 u = d - 1 ∧
      (∀ v ∈ D.outNbrs u, v ∈ Spos) ∧
      (∀ v ∈ D.outNbrs u, ∃ v' ∈ D.outNbrs u, D.adj v' v = true) := by
    intro u hu
    have hdu2 : d2 u ≤ d - 1 := (Finset.mem_filter.mp hu).2
    -- Every `v ∈ O(u)` has an out-neighbor in `O(u)` (else `O(v) ⊆ N^{++}(u)` gives `d2 u ≥ d`).
    have hO_out_pos : ∀ v ∈ D.outNbrs u, ∃ w ∈ D.outNbrs u, D.adj v w = true := by
      intro v hv
      have huv : D.adj u v = true := (Finset.mem_filter.mp hv).2
      by_contra hno; push Not at hno
      have hsub : D.outNbrs v ⊆ Finset.univ.filter (fun w => D.cumBall 2 u w = true ∧ D.adj u w = false) :=
        fun w hw => by
          have hvw : D.adj v w = true := (Finset.mem_filter.mp hw).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, huv, w, hvw, rfl⟩), ?_⟩
          by_contra h
          have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
          exact hno w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩) hvw
      have hc := Finset.card_le_card hsub
      have hdv : (D.outNbrs v).card = d := hreg.1 v
      rw [hdv] at hc; change d ≤ d2 u at hc; omega
    -- Extract a spanning directed `d`-cycle inside `D[O(u)]` by pigeonhole on a walk of length `d`!
    have hO_ne : (D.outNbrs u).Nonempty := Finset.card_pos.mp (by
      have hdu : (D.outNbrs u).card = d := hreg.1 u; omega)
    have hcyc_in_O : ∃ f : Fin d → Fin n,
        Function.Injective f ∧ (∀ i, f i ∈ D.outNbrs u) ∧
        ∀ i : Fin d, D.adj (f i) (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = true := by
      obtain ⟨v0, hv0⟩ := hO_ne
      have hstep : ∀ t : ℕ, ∃ p : Fin (t + 1) → Fin n,
          (∀ i, p i ∈ D.outNbrs u) ∧
          ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := by
        intro t; induction t with
        | zero => exact ⟨fun _ => v0, fun _ => hv0, fun i => Fin.elim0 i⟩
        | succ t ih =>
            obtain ⟨p, hpO, hpA⟩ := ih
            obtain ⟨w, hwO, hpw⟩ := hO_out_pos (p (Fin.last t)) (hpO _)
            refine ⟨Fin.snoc p w,
              fun i => Fin.lastCases (by simpa using hwO) (fun j => by simpa using hpO j) i,
              fun i => Fin.lastCases (by
                  rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last,
                    Fin.snoc_castSucc]; exact hpw)
                (fun j => by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hpA j) i⟩
      obtain ⟨p, hpO, hpA⟩ := hstep d
      have hpath : ∀ (a b : ℕ) (hba : a ≤ b) (hb : b ≤ d),
          D.hasWalk (b - a) (p ⟨a, by omega⟩) (p ⟨b, by omega⟩) := by
        intro a b hba hb
        induction hd' : b - a generalizing a with
        | zero =>
            have hba_eq : (⟨a, by omega⟩ : Fin (d + 1)) = ⟨b, by omega⟩ :=
              Fin.ext (show a = b by omega)
            rw [hba_eq]; rfl
        | succ k ih =>
            exact ⟨p ⟨a + 1, by omega⟩, hpA ⟨a, by omega⟩, ih (a + 1) (by omega) (by omega)⟩
      -- Any two indices `i < j` with `p i = p j` must have `j - i = d`, i.e., `i = 0, j = d`!
      have heq_ends : ∀ (i j : Fin (d + 1)), i.val < j.val → p i = p j → i.val = 0 ∧ j.val = d := by
        intro i j hlt hpij
        by_contra hnot
        have hlen : j.val - i.val ≤ d - 1 := by omega
        have hw := hpath i.val j.val (by omega) (by omega)
        have hcyc : D.hasWalk (j.val - i.val) (p i) (p i) := by simpa [hpij] using hw
        exact hfree ⟨j.val - i.val, by omega, hlen, p i, hcyc⟩
      have hnot_inj : ¬Function.Injective p := fun hinj => by
        have hc := Fintype.card_le_of_injective (fun i : Fin (d + 1) => (⟨p i, hpO i⟩ : D.outNbrs u))
          (fun a b h => hinj (congrArg Subtype.val h))
        have hdu : (D.outNbrs u).card = d := hreg.1 u
        rw [Fintype.card_fin, Fintype.card_coe, hdu] at hc; omega
      unfold Function.Injective at hnot_inj; push Not at hnot_inj
      obtain ⟨i, j, hpij, hij⟩ := hnot_inj
      have hp0d : p 0 = p (Fin.last d) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · obtain ⟨h1, h2⟩ := heq_ends i j hlt hpij
          simpa [show i = 0 from Fin.ext h1, show j = Fin.last d from Fin.ext h2] using hpij
        · obtain ⟨h1, h2⟩ := heq_ends j i hgt hpij.symm
          simpa [show j = 0 from Fin.ext h1, show i = Fin.last d from Fin.ext h2] using hpij.symm
      refine ⟨fun i : Fin d => p i.castSucc, fun i j heq => ?_, fun i => hpO i.castSucc, fun i => ?_⟩
      · by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · obtain ⟨_, h2⟩ := heq_ends i.castSucc j.castSucc hlt heq; simp at h2; omega
        · obtain ⟨_, h2⟩ := heq_ends j.castSucc i.castSucc hgt heq.symm; simp at h2; omega
      · by_cases hlast : i.val + 1 = d
        · have hmod : (i.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
          have h1 : D.adj (p i.castSucc) (p i.succ) = true := hpA i
          have hs : i.succ = Fin.last d := Fin.ext (by simp [hlast])
          have h0 : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d).castSucc = 0 :=
            Fin.ext (by simp [hmod])
          rw [hs, ← hp0d, ← h0] at h1; exact h1
        · have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have h1 : D.adj (p i.castSucc) (p i.succ) = true := hpA i
          have hs : i.succ = (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d).castSucc :=
            Fin.ext (by simp [hmod])
          rwa [hs] at h1
    obtain ⟨f, hfinj, hfO, hfc⟩ := hcyc_in_O
    have hO_eq_img : D.outNbrs u = Finset.univ.image f :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hfO i)
        (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
            have hdu : (D.outNbrs u).card = d := hreg.1 u; omega) |>.symm
    -- Every `f i` has `next i` as its UNIQUE out-neighbor in `O(u)` (else chord creates cycle `≤ d - 1`).
    have huniq_out : ∀ i j : Fin d, D.adj (f i) (f j) = true → j = ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
      intro i j hij
      by_contra hne
      have hdist_pos : 0 < (i.val + d - j.val) % d := by
        have := i.isLt; have := j.isLt; by_contra h0
        have heq_ij : i = j := Fin.ext (by
          by_cases hle : j.val ≤ i.val
          · rw [show i.val + d - j.val = (i.val - j.val) + d by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h0; omega
          · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega)
        subst heq_ij; rw [D.irrefl] at hij; cases hij
      have hdist_le : (i.val + d - j.val) % d ≤ d - 2 := by
        have hi := i.isLt; have hj := j.isLt
        have hlt_d : (i.val + d - j.val) % d < d := Nat.mod_lt _ (by omega)
        have hne_val : j.val ≠ (i.val + 1) % d := fun h => hne (Fin.ext h)
        have hne_d1 : (i.val + d - j.val) % d ≠ d - 1 := fun hd1 => by
          apply hne_val
          by_cases h1 : i.val + 1 < d
          · rw [Nat.mod_eq_of_lt h1]
            by_cases hle : j.val ≤ i.val
            · rw [show i.val + d - j.val = (i.val - j.val) + d by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd1; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hd1; omega
          · rw [show i.val + 1 = d by omega, Nat.mod_self]
            by_cases hle : j.val ≤ i.val
            · rw [show i.val + d - j.val = (i.val - j.val) + d by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hd1; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at hd1; omega
        omega
      have hwalk_arc : ∀ (t : ℕ) (a : Fin d),
          D.hasWalk t (f a) (f ⟨(a.val + t) % d, Nat.mod_lt _ (by omega)⟩) := by
        intro t; induction t with
        | zero => intro a; simp only [add_zero, Nat.mod_eq_of_lt a.isLt, Fin.eta]; rfl
        | succ t ih =>
            intro a
            have h1 := hfc a
            have h2 := ih ⟨(a.val + 1) % d, Nat.mod_lt _ (by omega)⟩
            have hmod : ((a.val + 1) % d + t) % d = (a.val + (t + 1)) % d := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_comm 1 t]
            have h3 : D.hasWalk (1 + t) (f a) (f ⟨((a.val + 1) % d + t) % d, Nat.mod_lt _ (by omega)⟩) :=
              D.hasWalk_trans ⟨f ⟨(a.val + 1) % d, Nat.mod_lt _ (by omega)⟩, h1, rfl⟩ h2
            rw [show 1 + t = t + 1 by omega] at h3
            convert h3 using 2; exact Fin.ext hmod.symm
      have hback := hwalk_arc ((i.val + d - j.val) % d) j
      have hmod : (j.val + (i.val + d - j.val) % d) % d = i.val := by
        have hi := i.isLt; have hj := j.isLt
        by_cases hle : j.val ≤ i.val
        · rw [show i.val + d - j.val = (i.val - j.val) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show i.val - j.val < d by omega),
            show j.val + (i.val - j.val) = i.val by omega, Nat.mod_eq_of_lt hi]
        · rw [Nat.mod_eq_of_lt (show i.val + d - j.val < d by omega),
            show j.val + (i.val + d - j.val) = i.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hback' : D.hasWalk ((i.val + d - j.val) % d) (f j) (f i) := by
        convert hback using 2; exact Fin.ext hmod.symm
      exact hfree ⟨1 + (i.val + d - j.val) % d, by omega, by omega, f i,
        D.hasWalk_trans ⟨f j, hij, rfl⟩ hback'⟩
    -- Define `W := N^{++}(u)`. Then `|W| = d - 1` and `O(f i) \ {f (i+1)} = W` for all `i`!
    let W : Finset (Fin n) := Finset.univ.filter fun w => D.cumBall 2 u w = true ∧ D.adj u w = false
    have hOext_sub : ∀ i : Fin d, (D.outNbrs (f i)).erase (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) ⊆ W := by
      intro i w hw
      obtain ⟨hw_ne, hwO⟩ := Finset.mem_erase.mp hw
      have hiw : D.adj (f i) w = true := (Finset.mem_filter.mp hwO).2
      have hui : D.adj u (f i) = true := (Finset.mem_filter.mp (hfO i)).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨f i, hui, w, hiw, rfl⟩), ?_⟩
      by_contra h
      have huw : D.adj u w = true := Bool.eq_true_of_not_eq_false h
      have hm : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
      rw [hO_eq_img] at hm
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact hw_ne (congrArg f (huniq_out i j hiw))
    have hOext_card : ∀ i : Fin d,
        ((D.outNbrs (f i)).erase (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)).card = d - 1 := fun i => by
      have hmem : f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ ∈ D.outNbrs (f i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩
      have hdf : (D.outNbrs (f i)).card = d := hreg.1 (f i)
      rw [Finset.card_erase_of_mem hmem, hdf]
    have hW_card : W.card = d - 1 := by
      have h1 := Finset.card_le_card (hOext_sub ⟨0, by omega⟩)
      rw [hOext_card] at h1; change W.card ≤ d - 1 at hdu2; omega
    have hOext_eq : ∀ i : Fin d,
        (D.outNbrs (f i)).erase (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = W := fun i =>
      Finset.eq_of_subset_of_card_le (hOext_sub i) (by rw [hOext_card i, hW_card])
    -- `D[W]` has order `d - 1` and is `QFree(d - 1)`, so it contains a sink `w* ∈ W`!
    have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
    have hsink : ∃ wStar ∈ W, ∀ w ∈ W, D.adj wStar w = false := by
      by_contra hno; push Not at hno
      obtain ⟨k, hk1, hkw, v, hv⟩ := exists_cycle_of_min_outdeg_pos D W hW_ne
        (fun w hw => let ⟨z, hz, hadj⟩ := hno w hw; ⟨z, hz, Bool.eq_true_of_not_eq_false hadj⟩)
      exact hfree ⟨k, hk1, by omega, v, hv⟩
    obtain ⟨wStar, hwStarW, hwsink⟩ := hsink
    have hfw_all : ∀ j : Fin d, D.adj (f j) wStar = true := fun j => by
      rw [← hOext_eq j] at hwStarW
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hwStarW).2).2
    -- Now prove `d2 u = d - 1`, `∀ i : Fin d, f i ∈ Spos`, and predecessor in `O(u)`!
    refine ⟨hW_card, fun v hv => ?_, fun v hv => ?_⟩
    · rw [hO_eq_img] at hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      let i1 : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
      let i2 : Fin d := ⟨(i.val + 2) % d, Nat.mod_lt _ (by omega)⟩
      have hi2_ne_i : i2 ≠ i := fun h => by
        have hv' : (i.val + 2) % d = i.val := congrArg Fin.val h; have := i.isLt
        by_cases h1 : i.val + 2 < d
        · rw [Nat.mod_eq_of_lt h1] at hv'; omega
        · rw [show i.val + 2 = (i.val + 2 - d) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv'; omega
      have hi2_ne_i1 : i2 ≠ i1 := fun h => by
        have hv' : (i.val + 2) % d = (i.val + 1) % d := congrArg Fin.val h; have := i.isLt
        have hm1 : (i.val + 1) % d < d := Nat.mod_lt _ (by omega)
        have hstep : ((i.val + 1) % d + 1) % d = (i.val + 2) % d := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        rw [← hstep] at hv'
        by_cases h1 : (i.val + 1) % d + 1 < d
        · rw [Nat.mod_eq_of_lt h1] at hv'; omega
        · rw [show (i.val + 1) % d + 1 = d by omega, Nat.mod_self] at hv'; omega
      have hfi2_mem : f i2 ∈ Finset.univ.filter (fun w => D.cumBall 2 (f i) w = true ∧ D.adj (f i) w = false) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff (f i) (f i2)).mpr (Or.inr ⟨f i1, hfc i, f i2, by
            have := hfc i1
            have heq_idx : (⟨(i1.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i2 :=
              Fin.ext (by dsimp [i1, i2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc])
            rwa [heq_idx] at this, rfl⟩), ?_⟩
        by_contra h
        exact hi2_ne_i1 (huniq_out i i2 (Bool.eq_true_of_not_eq_false h))
      have hOw_sub : D.outNbrs wStar ⊆
          (Finset.univ.filter (fun w => D.cumBall 2 (f i) w = true ∧ D.adj (f i) w = false)).erase (f i2) := by
        intro z hz
        have hzw : D.adj wStar z = true := (Finset.mem_filter.mp hz).2
        have hz_not_O : ∀ j : Fin d, z ≠ f j := fun j heq => by
          subst heq; rw [D.antisymm (f j) wStar (hfw_all j)] at hzw; cases hzw
        have hz_not_W : z ∉ W := fun hW => by
          have := hwsink z hW; rw [hzw] at this; cases this
        refine Finset.mem_erase.mpr ⟨hz_not_O i2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff (f i) z).mpr (Or.inr ⟨wStar, hfw_all i, z, hzw, rfl⟩), ?_⟩⟩
        by_contra h
        have hiz : D.adj (f i) z = true := Bool.eq_true_of_not_eq_false h
        by_cases h1 : z = f i1
        · exact hz_not_O i1 h1
        · exact hz_not_W (by rw [← hOext_eq i]; exact Finset.mem_erase.mpr ⟨h1,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiz⟩⟩)
      have hc := Finset.card_le_card hOw_sub
      have hdw : (D.outNbrs wStar).card = d := hreg.1 wStar
      rw [hdw, Finset.card_erase_of_mem hfi2_mem] at hc
      have hpos := Finset.card_pos.mpr ⟨f i2, hfi2_mem⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [d2] at hc hpos ⊢; omega⟩
    · rw [hO_eq_img] at hv; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      let prev : Fin d := ⟨(j.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
      refine ⟨f prev, hfO prev, ?_⟩
      have := hfc prev
      have heq_idx : (⟨(prev.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = j := Fin.ext (by
        dsimp [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hj := j.isLt
        rw [show j.val + d - 1 + 1 = j.val + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj])
      rwa [heq_idx] at this
  -- Double-count arcs from `Sneg` to `Spos`!
  have hdisj : Disjoint Sneg Spos := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hL_eq : ∑ u ∈ Sneg, (D.outNbrs u).card = d * Sneg.card := by
    calc ∑ u ∈ Sneg, (D.outNbrs u).card = ∑ _u ∈ Sneg, d := Finset.sum_congr rfl fun u _ => hreg.1 u
      _ = d * Sneg.card := by simp [Finset.sum_const, mul_comm]
  have hcount : d * Sneg.card ≤ (d - 1) * Spos.card := by
    rw [← hL_eq]
    calc ∑ u ∈ Sneg, (D.outNbrs u).card
        = ∑ u ∈ Sneg, ∑ v ∈ Spos, if D.adj u v = true then 1 else 0 :=
            Finset.sum_congr rfl fun u hu => by
              rw [← Finset.sum_filter]
              simp only [Finset.sum_const, smul_eq_mul, mul_one]
              refine congrArg Finset.card ?_; ext v
              simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => ⟨(hSneg_prop u hu).2.1 v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩,
                fun h => h.2⟩
      _ = ∑ v ∈ Spos, ∑ u ∈ Sneg, if D.adj u v = true then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _v ∈ Spos, (d - 1) := Finset.sum_le_sum fun v _ => by
            by_cases hex : ∃ u ∈ Sneg, D.adj u v = true
            · obtain ⟨u0, hu0, hu0v⟩ := hex
              obtain ⟨v', hv'O, hv'v⟩ := (hSneg_prop u0 hu0).2.2 v
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0v⟩)
              have hv'_pos : v' ∈ Spos := (hSneg_prop u0 hu0).2.1 v' hv'O
              have hv'_not : v' ∉ Sneg := Finset.disjoint_right.mp hdisj hv'_pos
              have hsub : Sneg.filter (fun u => D.adj u v = true) ⊆ (D.inNbrs v).erase v' :=
                fun u hu => Finset.mem_erase.mpr ⟨fun heq => hv'_not (heq ▸ (Finset.mem_filter.mp hu).1),
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩⟩
              rw [← Finset.card_filter]
              calc _ ≤ ((D.inNbrs v).erase v').card := Finset.card_le_card hsub
                _ = d - 1 := by
                      have hm : v' ∈ D.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv'v⟩
                      have hi : (D.inNbrs v).card = d := hreg.2 v
                      rw [Finset.card_erase_of_mem hm, hi]
            · push Not at hex
              rw [Finset.sum_eq_zero fun u hu => by simp [hex u hu]]; exact Nat.zero_le _
      _ = (d - 1) * Spos.card := by simp [Finset.sum_const, mul_comm]
  have hSneg_le_Spos : Sneg.card ≤ Spos.card := by
    by_contra hgt; push Not at hgt
    rcases Nat.eq_zero_or_pos Spos.card with h0 | hp
    · simp only [h0, mul_zero] at hcount
      have : Sneg.card = 0 := by rcases Nat.mul_eq_zero.mp (Nat.le_zero.mp hcount) with h | h <;> omega
      omega
    · have h1 : (d - 1) * Spos.card < d * Spos.card := Nat.mul_lt_mul_of_pos_right (by omega) hp
      have h2 : d * Spos.card < d * Sneg.card := Nat.mul_lt_mul_of_pos_left hgt (by omega)
      omega
  -- Sum `d2 v` over `Sneg`, `Spos`, and `V \ (Sneg ∪ Spos)`!
  rw [two_mul_arcCount_le_twoBallCount_iff]
  have hsum_d2 : ∑ v : Fin n, d2 v =
      ∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
  have hsum_A : arcCount D = d * n := by
    rw [arcCount_eq_sum_ite]
    calc _ = ∑ v : Fin n, (D.outNbrs v).card := Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
      _ = ∑ _v : Fin n, d := Finset.sum_congr rfl fun v _ => hreg.1 v
      _ = d * n := by simp [Finset.sum_const, mul_comm]
  rw [← hsum_d2, hsum_A]
  have hpart : ∀ v : Fin n, (d2 v : ℤ) ≥ (d : ℤ) + (if v ∈ Spos then 1 else 0) - (if v ∈ Sneg then 1 else 0) := by
    intro v
    by_cases hp : v ∈ Spos
    · have hn : v ∉ Sneg := Finset.disjoint_right.mp hdisj hp
      have := (Finset.mem_filter.mp hp).2; simp [hp, hn]; omega
    · by_cases hn : v ∈ Sneg
      · have := (hSneg_prop v hn).1
        simp [hp, hn]; omega
      · have h1 : ¬(d2 v ≤ d - 1) := by simpa [Sneg] using hn
        simp [hp, hn]; omega
  have hsumZ : (d * n : ℤ) ≤ ∑ v : Fin n, (d2 v : ℤ) := by
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpart v
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have hSp : (Finset.univ.filter fun v => v ∈ Spos).card = Spos.card := by simp
    have hSn : (Finset.univ.filter fun v => v ∈ Sneg).card = Sneg.card := by simp
    rw [hSp, hSn] at h1
    have hleZ : (Sneg.card : ℤ) ≤ (Spos.card : ℤ) := by exact_mod_cast hSneg_le_Spos
    linarith
  exact_mod_cast hsumZ

/-- **Unconditional `5`-Regular `CH(4)` (`5`-regular `QFree(4)` ⇒ `21 ≤ n`)!** -/
theorem five_regular_CH4_unconditional {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular 5) :
    21 ≤ n := by
  have heqc := dRegular_qfree_pred_eqc2 (by omega) D hfree hreg
  exact qfree4_eqc2_implies_regular_bound hn D hfree hreg heqc

/-! ### Part 4 — Theorem `E4`: Symmetric-Ball Pencil `E_{1/2}` Dual Bridge on `QFree(4)` -/

/-- Pure symmetric core `E = (A + Aᵀ) - (1/2) (H_2 + H_2ᵀ)`. -/
noncomputable def OrientedDigraph.symCoreMat {n : ℕ} (D : OrientedDigraph n) :
    Matrix (Fin n) (Fin n) ℝ :=
  D.adjMat + D.adjMat.transpose - (1 / 2 : ℝ) • (D.twoBallMat + D.twoBallMat.transpose)

/-- Symmetric-ball pencil `E_λ = E + λ (A - Aᵀ)`. -/
noncomputable def OrientedDigraph.eLambdaMat {n : ℕ} (D : OrientedDigraph n) (lam : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  D.symCoreMat + lam • (D.adjMat - D.adjMat.transpose)

/-- **Theorem `E4(3)` (Exact Entrywise `QFree(4)` Bound):**
    `I + 3 A + Aᵀ - J ≤ 2 * E_{1/2}` identically on every `QFree(4)` digraph! -/
theorem qfree4_two_eHalf_ge {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (i j : Fin n) :
    (if i = j then (1 : ℝ) else 0) + 3 * D.adjMat i j + D.adjMat j i - 1 ≤
      2 * D.eLambdaMat (1 / 2) i j := by
  have hE : 2 * D.eLambdaMat (1 / 2) i j =
      3 * D.adjMat i j + D.adjMat j i - D.twoBallMat i j - D.twoBallMat j i := by
    simp only [OrientedDigraph.eLambdaMat, OrientedDigraph.symCoreMat,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hE]
  by_cases hij : i = j
  · subst hij; simp [D.adjMat_diag, D.twoBallMat_diag]
  · simp only [hij, ↓reduceIte, zero_add]
    have hb := qfree4_half_radius_matrix_bound D hfree i j hij
    linarith [hb]

/-- **Theorem `E4(3)` (Dual Bridge on `QFree(4)`):**
    If every `QFree(4)` digraph satisfies `v(E_{1/2}) ≤ 0` (`∀ x ∈ Δ_n, ∃ i, (E_{1/2} x)_i ≤ 0`),
    then simultaneously:
    1. Every weighted-Eulerian `x ∈ Δ_n` on any `QFree(4)` digraph satisfies
       `∃ i, 0 < x i ∧ x i + 4 x(O_i) ≤ 1` (Weighted-Eulerian `CH(4)`, and Regular `CH(4)` `4d + 1 ≤ n`!);
    2. Every `x ∈ Δ_n` on any `QFree(4)` digraph satisfies
       `∃ i, x i + 3 x(O_i) ≤ 1` (unrestricted `CH(3)` on `QFree(4)`)! -/
theorem qfree4_eHalf_implies_ch4_and_ch3
    (hEhalf : ∀ (m : ℕ), 0 < m → ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 →
      ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin m, ((E.eLambdaMat (1 / 2)).mulVec x) i ≤ 0) :
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        (∀ i, ∑ j ∈ D.outNbrs i, x j = ∑ j ∈ D.inNbrs i, x j) →
        ∃ i : Fin n, 0 < x i ∧ x i + 4 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 4 →
      ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin n, x i + 3 * (∑ j ∈ D.outNbrs i, x j) ≤ 1) := by
  have hrow : ∀ {m : ℕ}, 0 < m → ∀ (E : OrientedDigraph m), ¬E.hasDirectedCycleLe 4 →
      ∀ x : Fin m → ℝ, (∀ i, 0 ≤ x i) → ∑ i, x i = 1 →
        ∃ i : Fin m, x i + 3 * (∑ j ∈ E.outNbrs i, x j) + (∑ j ∈ E.inNbrs i, x j) ≤ 1 := by
    intro m hm E hfree x hx_nn hx_sum
    obtain ⟨i, hi⟩ := hEhalf m hm E hfree x hx_nn hx_sum
    refine ⟨i, ?_⟩
    have h2 : x i + 3 * (∑ j ∈ E.outNbrs i, x j) + (∑ j ∈ E.inNbrs i, x j) - 1 ≤
        2 * ((E.eLambdaMat (1 / 2)).mulVec x) i := by
      rw [← E.adjMat_mulVec_eq_sum_outNbrs, ← E.adjMat_transpose_mulVec_eq_sum_inNbrs]
      simp only [Matrix.mulVec, dotProduct]
      calc x i + 3 * ∑ j, E.adjMat i j * x j + ∑ j, E.adjMat j i * x j - 1
          = ∑ j, ((if i = j then (1 : ℝ) else 0) + 3 * E.adjMat i j + E.adjMat j i - 1) * x j := by
              simp_rw [sub_mul, add_mul, one_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
                Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx_sum, one_mul]
        _ ≤ ∑ j, (2 * E.eLambdaMat (1 / 2) i j) * x j :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_right (qfree4_two_eHalf_ge E hfree i j) (hx_nn j)
        _ = 2 * ∑ j, E.eLambdaMat (1 / 2) i j * x j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  refine ⟨fun {n} hn D hfree x hx_nn hx_sum heul => ?_, fun {n} hn D hfree x hx_nn hx_sum => ?_⟩
  · -- Restrict to support `S = {i | 0 < x i}` so the returned vertex satisfies `0 < x i`!
    let S : Finset (Fin n) := Finset.univ.filter fun i => 0 < x i
    have hS_ne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have hz : ∀ i, x i = 0 := fun i => le_antisymm (by
        have hi : i ∉ S := by simp [h]
        simpa [S] using hi) (hx_nn i)
      linarith [Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) => hz i]
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let emb : Fin S.card → Fin n := fun k => (eS k).val
    let DS : OrientedDigraph S.card :=
      { adj := fun a b => D.adj (emb a) (emb b)
        irrefl := fun a => D.irrefl (emb a)
        antisymm := fun a b h => D.antisymm (emb a) (emb b) h }
    have hwalk : ∀ (t : ℕ) (a b : Fin S.card), DS.hasWalk t a b → D.hasWalk t (emb a) (emb b) := by
      intro t; induction t with
      | zero => intro a b h; subst h; rfl
      | succ t ih => intro a b ⟨w, haw, hwb⟩; exact ⟨emb w, haw, ih w b hwb⟩
    have hDS_free : ¬DS.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, a, ha⟩ =>
      hfree ⟨t, h1, h2, emb a, hwalk t a a ha⟩
    have hx_zero : ∀ j : Fin n, j ∉ S → x j = 0 := fun j hj =>
      le_antisymm (by simpa [S] using hj) (hx_nn j)
    have hsum_emb : ∀ f : Fin n → ℝ, (∀ j, j ∉ S → f j = 0) →
        ∑ k : Fin S.card, f (emb k) = ∑ j : Fin n, f j := fun f hf => by
      calc _ = ∑ u : S, f u.val := Equiv.sum_comp eS (fun u : S => f u.val)
        _ = ∑ j ∈ S, f j := Finset.sum_coe_sort S f
        _ = ∑ j : Fin n, f j := Finset.sum_subset (Finset.subset_univ S) fun j _ hj => hf j hj
    let xS : Fin S.card → ℝ := fun k => x (emb k)
    have hxS_sum : ∑ k : Fin S.card, xS k = 1 := (hsum_emb x hx_zero).trans hx_sum
    obtain ⟨k, hk⟩ := hrow (Finset.card_pos.mpr hS_ne) DS hDS_free xS
      (fun a => hx_nn (emb a)) hxS_sum
    have hout_eq : ∑ b ∈ DS.outNbrs k, xS b = ∑ j ∈ D.outNbrs (emb k), x j := by
      rw [OrientedDigraph.outNbrs, OrientedDigraph.outNbrs, Finset.sum_filter, Finset.sum_filter]
      exact hsum_emb (fun j => if D.adj (emb k) j = true then x j else 0)
        (fun j hj => by simp [hx_zero j hj])
    have hin_eq : ∑ b ∈ DS.inNbrs k, xS b = ∑ j ∈ D.inNbrs (emb k), x j := by
      rw [OrientedDigraph.inNbrs, OrientedDigraph.inNbrs, Finset.sum_filter, Finset.sum_filter]
      exact hsum_emb (fun j => if D.adj j (emb k) = true then x j else 0)
        (fun j hj => by simp [hx_zero j hj])
    rw [hout_eq, hin_eq, ← heul (emb k)] at hk
    exact ⟨emb k, (Finset.mem_filter.mp (eS k).property).2, by linarith⟩
  · obtain ⟨i, hi⟩ := hrow hn D hfree x hx_nn hx_sum
    exact ⟨i, by linarith [Finset.sum_nonneg fun j (_ : j ∈ D.inNbrs i) => hx_nn j]⟩

end DATG.Capstone

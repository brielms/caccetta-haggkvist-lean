import checkpoints.direct_capstone.DirectCH.SeymourMinimum

/-!
# Two prices for fractional domination

A price on vertices bounds the KKT bill and an independent price on
heads charges the in-load floor. A single certificate can cover all
supports between a lower set and an upper set. In particular the
precise positive coordinates of an optimizer need not be known.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section

namespace DomPrices
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {x : V → ℝ} {T S : Finset V} {c : ℝ}

/-- Every support between T and S gives this head strictly more load
than some other head. -/
def ForcedSlack (D : V → V → Prop) [DecidableRel D] (T S : Finset V) (j : V) : Prop :=
  ∃ k, inN D k ∩ S ⊆ inN D j ∧ ∃ i ∈ T, D i j ∧ ¬ D i k

/-- The vertex prices y can be signed. Only v must be nonnegative. -/
structure Cert (D : V → V → Prop) [DecidableRel D] (T S : Finset V)
    (c : ℝ) (y v : V → ℝ) : Prop where
  off : ∀ i, i ∉ T → y i ≤ 0
  cap : ∀ j, ¬ ForcedSlack D T S j → inLoad D y j ≤ 1
  nn : ∀ j, 0 ≤ v j
  total : c ≤ ∑ j, v j
  pay : ∀ i ∈ S, outLoad D v i ≤ nonEdgeLoad D y i

/-- Cover all possible supports of feasible vectors on this one graph. -/
def Covers (D : V → V → Prop) [DecidableRel D] (c : ℝ) : Prop :=
  ∀ P : Finset V, (∀ j, (inN D j ∩ P).Nonempty) →
    ∃ T S : Finset V, T ⊆ P ∧ P ⊆ S ∧ ∃ y v, Cert D T S c y v

theorem ForcedSlack.strict {j : V} (force : ForcedSlack D T S j)
    (nn : ∀ i, 0 ≤ x i) (dom : ∀ i, 1 ≤ inLoad D x i)
    (lo : ∀ i ∈ T, 0 < x i) (hi : ∀ i, 0 < x i → i ∈ S) :
    1 < inLoad D x j := by
  obtain ⟨k, sub, i, it, ij, miss⟩ := force
  have trim : inLoad D x k = ∑ a ∈ inN D k ∩ S, x a := by
    symm
    refine sum_subset inter_subset_left fun a ha outside => ?_
    exact le_antisymm (not_lt.mp fun p => outside (mem_inter.mpr ⟨ha, hi a p⟩)) (nn a)
  have avoid : i ∉ inN D k ∩ S := fun h => miss (mem_inN.mp (mem_inter.mp h).1)
  have inc : insert i (inN D k ∩ S) ⊆ inN D j :=
    insert_subset (mem_inN.mpr ij) sub
  have bound := sum_le_sum_of_subset_of_nonneg (f := x) inc (fun a _ _ => nn a)
  rw [sum_insert avoid, ← trim] at bound
  exact ((dom k).trans_lt (lt_add_of_pos_left _ (lo i it))).trans_le bound

/-- Multiplication in the order v, x, y, μ avoids any need for v and
y to coincide or to have the same support. -/
theorem Cert.bound {y v μ : V → ℝ} (cert : Cert D T S c y v)
    (nn : ∀ i, 0 ≤ x i) (dom : ∀ i, 1 ≤ inLoad D x i)
    (lo : ∀ i ∈ T, 0 < x i) (hi : ∀ i, 0 < x i → i ∈ S)
    (mn : ∀ i, 0 ≤ μ i) (tight : ∀ i, 0 < μ i → inLoad D x i = 1)
    (lower : ∀ i, outLoad D μ i ≤ nonEdgeLoad D x i)
    (balance : ∀ i, 0 < x i → nonEdgeLoad D x i = outLoad D μ i) :
    c ≤ ∑ i, μ i := by
  calc
    c ≤ ∑ j, v j := cert.total
    _ ≤ ∑ j, v j * inLoad D x j := sum_le_sum fun j _ => by
      simpa using mul_le_mul_of_nonneg_left (dom j) (cert.nn j)
    _ = ∑ i, x i * outLoad D v i := sum_mul_inLoad_eq_outLoad D x v
    _ ≤ ∑ i, x i * nonEdgeLoad D y i := by
      refine sum_le_sum fun i _ => ?_
      rcases (nn i).eq_or_lt with z | p
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (cert.pay i (hi i p)) p.le
    _ = ∑ i, y i * nonEdgeLoad D x i := sum_mul_nonEdgeLoad_symm D y x
    _ ≤ ∑ i, y i * outLoad D μ i := by
      refine sum_le_sum fun i _ => ?_
      by_cases it : i ∈ T
      · rw [balance i (lo i it)]
      exact mul_le_mul_of_nonpos_left (lower i) (cert.off i it)
    _ = ∑ j, μ j * inLoad D y j := (sum_mul_inLoad_eq_outLoad D y μ).symm
    _ ≤ ∑ j, μ j := by
      refine sum_le_sum fun j _ => ?_
      rcases (mn j).eq_or_lt with z | p
      · simp [← z]
      have h := cert.cap j (fun b => (b.strict nn dom lo hi).ne (tight j p).symm)
      simpa using mul_le_mul_of_nonneg_left h p.le

theorem Covers.bound [Nonempty V] (proof : Covers D c)
    (nn : ∀ i, 0 ≤ x i) (dom : ∀ i, 1 ≤ inLoad D x i) :
    c ≤ nonEdgeQuad D x := by
  obtain ⟨w, wn, dw, best⟩ := fdnMinimum_exists nn dom
  obtain ⟨μ, mn, tight, lower, balance, tot⟩ := fdnMinimum_kkt best wn dw
  let P := univ.filter fun i => 0 < w i
  have mem (i) : i ∈ P ↔ 0 < w i := by simp [P]
  have hit (j) : (inN D j ∩ P).Nonempty := by
    by_contra no
    have neg : inLoad D w j ≤ 0 := sum_nonpos fun i hi =>
      not_lt.mp fun p => no ⟨i, mem_inter.mpr ⟨hi, (mem i).mpr p⟩⟩
    exact not_le_of_gt zero_lt_one ((dw j).trans neg)
  obtain ⟨T, S, lo, hi, y, v, cert⟩ := proof P hit
  have h := cert.bound wn dw (fun i it => (mem i).mp (lo it))
    (fun i ip => hi ((mem i).mpr ip)) mn tight lower balance
  exact (h.trans_eq tot).trans (best x nn dom)

theorem Covers.fdn [Nonempty V] {q : ℕ} (proof : Covers D (fdnConst q)) :
    FracDomNonedge q D := fun _ hn hd => proof.bound hn hd

/-- A graph-only sufficient condition using both prices. -/
def Full (D : V → V → Prop) [DecidableRel D] (c : ℝ) : Prop :=
  ∃ y v, Cert D univ univ c y v

theorem Full.at_minimum [Nonempty V] (proof : Full D c)
    (pos : ∀ i, 0 < x i) (dom : ∀ i, 1 ≤ inLoad D x i) (best : FDNMinimum D x) :
    c ≤ nonEdgeQuad D x := by
  obtain ⟨y, v, cert⟩ := proof
  obtain ⟨μ, mn, ht, eq, tot⟩ := fdnMinimum_multiplier best pos dom
  exact (cert.bound (fun i => (pos i).le) dom (fun i _ => pos i)
    (fun i _ => mem_univ _) mn ht (fun i => (eq i).ge) (fun i _ => eq i)).trans_eq tot

end DomPrices

/-- On the universal route only the full-support test is needed. -/
theorem averagedMin_of_domPrices {q : ℕ}
    (supply : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : V → V → Prop) [DecidableRel D], IsQFree D q → DomPrices.Full D (fdnConst q)) :
    AveragedSeymourAtMin q := by
  intro V _ _ _ D _ hf x μ pos dom best _ _ _ _ low
  exact (low.not_ge ((supply D hf).at_minimum pos dom best)).elim

theorem literal_CH_of_domPrices
    (supply : ∀ q, 3 ≤ q → ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (D : V → V → Prop) [DecidableRel D], IsQFree D q → DomPrices.Full D (fdnConst q)) :
    CH.CaccettaHaggkvistConjecture :=
  literal_CH_of_averagedMin fun q hq => averagedMin_of_domPrices (supply q hq)

end
end LeanCH.DirectCapstone

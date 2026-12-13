import checkpoints.direct_capstone.DirectCH.CrossThree

/-! # Pooling several blocks by common successors -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Pool
open UnitLoads
open scoped Classical

variable {V U : Type*} {D : V → V → Prop} {f : V → U} {q : ℕ}

/-- An arc to a block can use any one head there, provided it works
for every tail in the source block. Its witness can depend on both blocks. -/
def link (D : V → V → Prop) (f : V → U) (a b : U) : Prop :=
  ∃ y, f y = b ∧ ∀ x, f x = a → D x y

theorem lift {k : ℕ} {a b : U} (path : hasWalk (link D f) (k + 1) a b) :
    ∃ y, f y = b ∧ ∀ x, f x = a → hasWalk D (k + 1) x y := by
  induction k generalizing a with
  | zero =>
    obtain ⟨c, ⟨y, fy, hit⟩, eq⟩ := path
    exact ⟨y, fy.trans eq, fun x hx => ⟨y, hit x hx, rfl⟩⟩
  | succ k ih =>
    obtain ⟨c, ⟨z, fz, hit⟩, rest⟩ := path
    obtain ⟨y, fy, reach⟩ := ih rest
    exact ⟨y, fy, fun x hx => ⟨z, hit x hx, reach z fz⟩⟩

theorem free (hf : IsQFree D q) (f : V → U) : IsQFree (link D f) q := by
  intro k lo hi a h
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨y, fy, path⟩ := lift h
    exact hf _ lo hi y (path y fy)

variable [Fintype V] [Fintype U] [DecidableEq U] [DecidableRel D]
    {w : V → ℝ} {a : U}

def block (f : V → U) (a : U) : Finset V := univ.filter fun x => f x = a

def hits (D : V → V → Prop) (f : V → U) (a : U) : Finset V :=
  univ.filter fun y => link D f a (f y)

def mass (f : V → U) (w : V → ℝ) (a : U) := ∑ i ∈ block f a, w i

omit [Fintype U] in
lemma mem_block {x : V} : x ∈ block f a ↔ f x = a := by simp [block]

omit [Fintype U] [DecidableEq U] [DecidableRel D] in
lemma mem_hits {y : V} : y ∈ hits D f a ↔ link D f a (f y) := by simp [hits]

theorem total (f : V → U) (w : V → ℝ) : ∑ a, mass f w a = ∑ j, w j := by
  simp only [mass, block, sum_filter]
  rw [sum_comm]
  simp

omit [DecidableRel D] in
theorem exterior (D : V → V → Prop) (f : V → U) (w : V → ℝ) (a : U) :
    (∑ b ∈ outN (link D f) a, mass f w b) = ∑ j ∈ hits D f a, w j := by
  simp only [mass, block, sum_filter]
  rw [sum_comm]
  simp [mem_outN, hits, sum_filter]

omit [Fintype U] in
private lemma singleton (onto : Function.Surjective f) (nn : ∀ j, 0 ≤ w j)
    (rows : ∀ i, (∑ j, w j) < w i + q * ∑ j ∈ outN D i, w j)
    (small : ¬ 2 ≤ (block f a).card) :
    (∑ j, w j) < mass f w a + q * ∑ j ∈ hits D f a, w j := by
  obtain ⟨i, hi⟩ := onto a
  have ib := mem_block.mpr hi
  have eq : block f a = {i} := eq_singleton_iff_unique_mem.mpr ⟨ib, fun x hx =>
    card_le_one.mp (by omega : (block f a).card ≤ 1) x hx i ib⟩
  have sub : outN D i ⊆ hits D f a := by
    intro y hy
    refine mem_hits.mpr ⟨y, rfl, fun x hx => ?_⟩
    have h := mem_block.mpr hx
    rw [eq, mem_singleton] at h
    exact h.symm ▸ mem_outN.mp hy
  rw [mass, eq, sum_singleton]
  exact (rows i).trans_le (add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j)) (Nat.cast_nonneg _)) _)

/-- Any simultaneous contraction that keeps just the nonsingleton
rows strict contradicts minimality. Singletons can only gain. -/
theorem exclude [Nonempty V] (P : ShiftFirst D q) (onto : Function.Surjective f)
    (small : Fintype.card U < Fintype.card V) (pos : ∀ i, 0 < w i)
    (rows : ∀ i, (∑ j, w j) < w i + q * ∑ j ∈ outN D i, w j)
    (pay : ∀ a, 2 ≤ (block f a).card →
      (∑ j, w j) < mass f w a + q * ∑ j ∈ hits D f a, w j) : False := by
  let _ : Nonempty U := Nonempty.map f inferInstance
  apply P.least _ small
  refine shiftFailure (free P.free f) (mass f w) (fun a => ?_) (fun a => ?_)
  · obtain ⟨x, hx⟩ := onto a
    exact sum_pos (fun i _ => pos i) ⟨x, mem_block.mpr hx⟩
  rw [total, exterior]
  by_cases h : 2 ≤ (block f a).card
  · exact pay a h
  exact singleton onto (fun i => (pos i).le) rows h

variable [DecidableEq V]

/-- Compare with one old row in each block. The gain includes the
other members of every target block reached via a common successor. -/
def Pays (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ) (f : V → U) : Prop :=
  ∀ a, 2 ≤ (block f a).card → ∃ i ∈ block f a,
    q * (∑ j ∈ outN D i \ hits D f a, w j) ≤
      (∑ j ∈ (block f a).erase i, w j) + q * ∑ j ∈ hits D f a \ outN D i, w j

theorem Pays.excludes [Nonempty V] (pay : Pays D q w f) (P : ShiftFirst D q)
    (onto : Function.Surjective f) (small : Fintype.card U < Fintype.card V)
    (pos : ∀ i, 0 < w i)
    (rows : ∀ i, (∑ j, w j) < w i + q * ∑ j ∈ outN D i, w j) : False := by
  apply exclude P onto small pos rows
  intro a big
  obtain ⟨i, ib, cmp⟩ := pay a big
  have h := sum_inter_add_sum_sdiff (hits D f a) (outN D i) w
  rw [inter_comm] at h
  unfold mass
  linarith only [cmp, rows i, sum_erase_add _ w ib,
    congrArg (fun z => (q : ℝ) * z) h,
    congrArg (fun z => (q : ℝ) * z) (sum_inter_add_sum_sdiff (outN D i) (hits D f a) w)]

theorem Pays.clash [Nonempty V] (pay : Pays D q (weights D q) f)
    (P : ShiftFirst D q) (onto : Function.Surjective f)
    (small : Fintype.card U < Fintype.card V) : False := by
  apply pay.excludes P onto small (weights_positive P)
  intro i
  exact sub_pos.mp ((P.row_sum i).symm ▸ one_pos)

end Pool
end
end LeanCH.DirectCapstone.SquareRate

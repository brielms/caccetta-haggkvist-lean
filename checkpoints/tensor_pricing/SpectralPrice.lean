import checkpoints.tensor_pricing.NeighbourBudget
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Fin.Basic

/-! Finite-site spectral values over ℚ and two graph comparisons.
The price on a nonzero tensor is the full mean width times its log₂ value. -/
namespace LeanCH.TensorPricing

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators Kronecker
noncomputable section

structure SiteTensor (J : Type) where
  dim : J → ℕ
  entry : (∀ j, Fin (dim j)) → ℚ

variable {J : Type} [Fintype J] [DecidableEq J]

def directSum (A B : SiteTensor J) : SiteTensor J := by
  classical
  refine ⟨fun j => A.dim j + B.dim j, fun y => ?_⟩
  exact (∑ x : (∀ j, Fin (A.dim j)),
      if ∀ j, (x j).castAdd (B.dim j) = y j then A.entry x else 0) +
    ∑ x : (∀ j, Fin (B.dim j)),
      if ∀ j, Fin.natAdd (A.dim j) (x j) = y j then B.entry x else 0

def tensorProduct (A B : SiteTensor J) : SiteTensor J :=
  ⟨fun j => A.dim j * B.dim j, fun x =>
    A.entry (fun j => (finProdFinEquiv.symm (x j)).1) *
    B.entry (fun j => (finProdFinEquiv.symm (x j)).2)⟩

/-- A separate matrix at each site takes the input tensor to the output. -/
def Restricts (A B : SiteTensor J) : Prop :=
  ∃ L : ∀ j, Fin (B.dim j) → Fin (A.dim j) → ℚ,
    ∀ y, B.entry y = ∑ x, A.entry x * ∏ j, L j (y j) (x j)

/-- Unused sites keep a fixed zero label. -/
def sharedBit (S : Finset J) : SiteTensor J := by
  classical
  exact ⟨fun _ => 2, fun x =>
    (if ∀ j, x j = 0 then 1 else 0) +
    (if ∀ j, x j = (if j ∈ S then 1 else 0) then 1 else 0)⟩

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Gaussian support-function formula, normalized so a segment costs its length. -/
def width {d : ℕ} (x : J → Space d) (S : Finset J) (h : S.Nonempty) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g : Space d, S.sup' h (fun j => inner ℝ g (x j)) ∂(stdGaussian (Space d))

/-- A test interface for a fixed injective placement of positive diameter.
Direct-sum and product laws act on the spectral value. Normalization is on
the exponential scale, avoiding a convention for the logarithm of zero. -/
structure SpectralPrice {d : ℕ} [Nonempty J] (x : J ↪ Space d) where
  value : SiteTensor J → NNReal
  width_pos : 0 < width x univ univ_nonempty
  map_zero : ∀ A, (∀ i, A.entry i = 0) → value A = 0
  map_one : value ⟨fun _ => 1, fun _ => 1⟩ = 1
  map_sum : ∀ A B, value (directSum A B) = value A + value B
  map_product : ∀ A B, value (tensorProduct A B) = value A * value B
  monotone : ∀ {A B}, Restricts A B → value B ≤ value A
  bit_value : ∀ S (h : S.Nonempty), (value (sharedBit S) : ℝ) =
    (2 : ℝ) ^ (width x S h / width x univ univ_nonempty)

def SpectralPrice.cost {d : ℕ} [Nonempty J] {x : J ↪ Space d}
    (P : SpectralPrice x) (T : SiteTensor J) : WithBot ℝ :=
  if P.value T = 0 then ⊥ else ↑(width x univ univ_nonempty * Real.logb 2 (P.value T : ℝ))

/-- The common label used to price a packing of vertices. -/
abbrev copyLabel (m : ℕ) : SiteTensor (Fin 3) :=
  ⟨fun _ => m, fun i => if i 0 = i 1 ∧ i 1 = i 2 then 1 else 0⟩

/-- A packing of labels gives explicit local matrices at all three sites. -/
theorem restrict_copyLabel {m n : ℕ} (e : Fin m ↪ Fin n) :
    Restricts (copyLabel n) (copyLabel m) := by
  classical
  refine ⟨fun _ y z => if z = e y then 1 else 0, ?_⟩
  intro y
  change Fin 3 → Fin m at y
  dsimp only [copyLabel]
  simp only [Fintype.prod_boole]
  have eq_word (z : Fin 3 → Fin n) : (∀ j, z j = e (y j)) ↔ z = (fun j => e (y j)) :=
    funext_iff.symm
  simp [eq_word, mul_ite]

/-- The finite neighborhood packing as an inequality between actual spectral values. -/
theorem priced_two_fifths {d R : ℕ} {x : Fin 3 ↪ Space d} (P : SpectralPrice x)
    {D : CH.Digraph} {W : Finset ℕ} (ne : W.Nonempty) (pos : 0 < R)
    (free : BR.BRq2.QFree D W 3) (degree : ∀ u ∈ W, R ≤ (BR.BRq3.outN D W u).card) :
    P.value (copyLabel (5 * R + 3)) ≤ P.value (copyLabel (2 * W.card)) :=
  P.monotone (restrict_copyLabel (Fin.castLEEmb (two_fifths ne pos free degree)))

def walkTensor (D : CH.Digraph) (n : ℕ) : SiteTensor (Fin 3) :=
  ⟨fun _ => n, fun i => if D (i 0) (i 1) && D (i 1) (i 2) then 1 else 0⟩

def maskedWalk (D : CH.Digraph) (n : ℕ) : SiteTensor (Fin 3) :=
  ⟨fun _ => n, fun i =>
    if D (i 0) (i 1) && D (i 1) (i 2) && !(D (i 2) (i 0)) then 1 else 0⟩

theorem maskedWalk_eq {D : CH.Digraph} {n : ℕ}
    (hf : BR.BRq2.QFree D (range n) 3) : maskedWalk D n = walkTensor D n := by
  unfold maskedWalk walkTensor
  congr 1
  funext i
  by_cases h₁ : D (i 0) (i 1) = true
  · by_cases h₂ : D (i 1) (i 2) = true
    · have hn : D (i 2) (i 0) ≠ true := fun h₃ =>
        hf (i 0) 3 (by decide) (by decide)
          (.step (mem_range.mpr (i 1).isLt) h₁
            (.step (mem_range.mpr (i 2).isLt) h₂
              (.step (mem_range.mpr (i 0).isLt) h₃ (.refl _))))
      simp [h₁, h₂, hn]
    · simp [h₂]
  · simp [h₁]

theorem walk_value_le_of_mask_preparation {d n : ℕ} {x : Fin 3 ↪ Space d}
    (P : SpectralPrice x) (D : CH.Digraph) (hf : BR.BRq2.QFree D (range n) 3)
    (network : SiteTensor (Fin 3)) (prep : Restricts network (maskedWalk D n)) :
    P.value (walkTensor D n) ≤ P.value network := by
  rw [← maskedWalk_eq hf]
  exact P.monotone prep

/-- Consumer for a degree-derived lower bound and a strict preparation budget. -/
theorem cycle_of_walk_price_gap {d n : ℕ} {x : Fin 3 ↪ Space d}
    (P : SpectralPrice x) (D : CH.Digraph) (loopless : CH.Loopless D n)
    (threshold : NNReal) (lower : threshold ≤ P.value (walkTensor D n))
    (cheap : BR.BRq2.QFree D (range n) 3 →
      ∃ T, Restricts T (maskedWalk D n) ∧ P.value T < threshold) :
    CH.HasDirectedCycleAtMost D n 3 := by
  by_contra no
  have free := BR.BRq2.qfree_of_noShort loopless no
  obtain ⟨T, prep, less⟩ := cheap free
  exact (not_lt_of_ge (lower.trans (walk_value_le_of_mask_preparation P D free T prep))) less

/-- An open walk in an additive Cayley digraph is specified by its increments. -/
def walkWord {G : Type} [AddCommGroup G] (steps : Set G) (k : ℕ) (p : ℕ → G) : Prop :=
  ∀ i < k, p (i + 1) - p i ∈ steps

/-- Translating the step set changes an open path by independent translations
at its sites. This works for every length, over every additive commutative group. -/
theorem walkWord_translate {G : Type} [AddCommGroup G]
    (S : Set G) (c : G) (k : ℕ) (p : ℕ → G) :
    walkWord {z | z - c ∈ S} k (fun i => p i + i • c) ↔ walkWord S k p := by
  have step (i : ℕ) :
      (p (i + 1) + (i + 1) • c) - (p i + i • c) - c = p (i + 1) - p i := by
    rw [succ_nsmul]
    abel
  simp only [walkWord, Set.mem_ofPred_eq, step]

def adjacency (D : CH.Digraph) (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun u v => if D u v then 1 else 0

/-- The exposed middle arc has two copies of each endpoint. -/
def pairedCut (D : CH.Digraph) (n : ℕ) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℚ :=
  Matrix.diagonal fun p => adjacency D n p.1 p.2

theorem pairedCut_rank (D : CH.Digraph) (n : ℕ) :
    (pairedCut D n).rank = Fintype.card {p : Fin n × Fin n // D p.1 p.2 = true} := by
  classical
  simp [pairedCut, Matrix.rank_diagonal, adjacency]

/-- The actual three-step walk array, flattened as (u,w) against (v,x). -/
def walkCut (D : CH.Digraph) (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℚ :=
  fun p q => adjacency D n p.1 q.1 * adjacency D n q.1 p.2 * adjacency D n p.2 q.2

theorem walkCut_rank {n : ℕ} (D : CH.Digraph) (hinv : (adjacency D n).det ≠ 0) :
    (walkCut D n).rank = Fintype.card {p : Fin n × Fin n // D p.1 p.2 = true} := by
  classical
  let A := adjacency D n
  let Iₙ : Matrix (Fin n) (Fin n) ℚ := 1
  have factor : walkCut D n = (A ⊗ₖ Iₙ) * pairedCut D n * (Iₙ ⊗ₖ A) := by
    ext ⟨u, w⟩ ⟨v, x⟩
    rw [Matrix.mul_apply]
    simp only [pairedCut, Matrix.mul_diagonal, Fintype.sum_prod_type]
    simp [Matrix.one_apply, Iₙ, A, walkCut, mul_ite, ite_mul]
  have leftDet : (A ⊗ₖ Iₙ).det ≠ 0 := by
    simp [Matrix.det_kronecker, Iₙ, A, hinv]
  have rightDet : (Iₙ ⊗ₖ A).det ≠ 0 := by
    simp [Matrix.det_kronecker, Iₙ, A, hinv]
  rw [factor, Matrix.rank_mul_eq_left_of_det_ne_zero _ _ rightDet,
    Matrix.rank_mul_eq_right_of_det_ne_zero _ _ leftDet, pairedCut_rank]

/-- info: 'LeanCH.TensorPricing.priced_two_fifths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.priced_two_fifths
/-- info: 'LeanCH.TensorPricing.maskedWalk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.maskedWalk_eq
/-- info: 'LeanCH.TensorPricing.cycle_of_walk_price_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.cycle_of_walk_price_gap
/-- info: 'LeanCH.TensorPricing.walkWord_translate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.walkWord_translate
/-- info: 'LeanCH.TensorPricing.walkCut_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.TensorPricing.walkCut_rank

end
end LeanCH.TensorPricing

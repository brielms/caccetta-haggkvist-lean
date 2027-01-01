import LeanCH.CFZ.Relations
import LeanCH.CFZ.Symplectic
import LeanCH.CFZ.BlockMatrices
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

set_option linter.style.header false

/-!
# Theorem B: Frobenius-Ring Generalization of CFZ over `R_k = K[ε]/(ε^k)`

Original Frobenius-ring generalization extending the symplectic kernel method of
Chang–Feng–Zhao (`arXiv:2612.38920`) to any nested compatible family
`B_0 ⊆ B_1 ⊆ ... ⊆ B_{k-1}` (`A ∩ B_{k-1}ᵀ = Δ`) over the truncated polynomial ring
`R_k = K[ε]/(ε^k)`:

1. `TruncPoly K k`: the commutative `K`-algebra `R_k = K[ε]/(ε^k)` with Cauchy convolution,
   Frobenius functional `topCoeff : TruncPoly K k →ₗ[K] K`, Frobenius nondegeneracy
   (`topCoeff_mul_nondeg`), and unit criterion (`isUnit_iff_coeff_zero_ne_zero`).
2. `NestedCompatFamily A B`: compatible family with `t₁ ≤ t₂ → B t₁ ≤ B t₂`.
3. `nested_zero_leakage`: exact zero leakage `A_R * B_R ⊆ C_R`, `B_R * A_R ⊆ C_R`, and
   off-diagonal inclusions `X_R * B_R ⊆ Z_R`, `Y_R * A_R ⊆ Z_R`, `A_R * Y_R ⊆ Z_R`, `B_R * X_R ⊆ Z_R`.
4. `frobeniusSympForm`: `K`-symplectic form `ω_R((X₁, Y₁), (X₂, Y₂)) = topCoeff (tr (X₁ Y₂ - Y₁ X₂))`
   instantiating `SymplecticForm K` from `Symplectic.lean`.
5. `frobenius_lemma53` (**Theorem B**): CFZ Lemma 5.3 holds unconditionally over `R_k` for every
   nested compatible family satisfying `(E2)` and `(E4)`.
6. `frobenius_one_row_nilpotent` & `frobenius_contradiction`: every one-row kernel solution gives
   `R = X * P⁻¹` with `R.trace = 0` in `R_k`, `R α α = 0`, `R * R = 0`, and invertible `P + lam • X`;
   if every row admits a degree-0-nonzero one-row kernel solution over infinite `K`, contradiction!
7. `frobenius_concrete_instance`: concrete positive-kernel witness (`V = Fin 2`, `k = 2`, `r = 1`
   over `TruncPoly ℚ 2`, `X ≠ 0`) verifying EVERY hypothesis (including `hPhi_dim` and `hRank_le`)
   and directly invoking `frobenius_lemma53`.
-/

open scoped BigOperators
open Finset Matrix

namespace LeanCH.CFZ

/-! ### Part 1: Truncated Polynomial Ring `R_k = K[ε]/(ε^k)` as a Frobenius `K`-Algebra -/

section TruncPolyRing

/-- Elements of `R_k = K[ε]/(ε^k)` represented by their coefficient vector `Fin k → K`. -/
@[ext]
structure TruncPoly (K : Type*) (k : ℕ) where
  coeff : Fin k → K

variable {K : Type*} {k : ℕ}

namespace TruncPoly

instance [Zero K] : Zero (TruncPoly K k) := ⟨⟨0⟩⟩

instance [Add K] : Add (TruncPoly K k) := ⟨fun a b => ⟨fun i => a.coeff i + b.coeff i⟩⟩

instance [Neg K] : Neg (TruncPoly K k) := ⟨fun a => ⟨fun i => -a.coeff i⟩⟩

instance [Sub K] : Sub (TruncPoly K k) := ⟨fun a b => ⟨fun i => a.coeff i - b.coeff i⟩⟩

instance [SMul K K] : SMul K (TruncPoly K k) := ⟨fun c a => ⟨fun i => c • a.coeff i⟩⟩

@[simp] lemma zero_coeff [Zero K] (i : Fin k) : (0 : TruncPoly K k).coeff i = 0 := rfl
@[simp] lemma add_coeff [Add K] (a b : TruncPoly K k) (i : Fin k) :
    (a + b).coeff i = a.coeff i + b.coeff i := rfl
@[simp] lemma neg_coeff [Neg K] (a : TruncPoly K k) (i : Fin k) :
    (-a).coeff i = -a.coeff i := rfl
@[simp] lemma sub_coeff [Sub K] (a b : TruncPoly K k) (i : Fin k) :
    (a - b).coeff i = a.coeff i - b.coeff i := rfl
@[simp] lemma smul_coeff [SMul K K] (c : K) (a : TruncPoly K k) (i : Fin k) :
    (c • a).coeff i = c • a.coeff i := rfl

instance [AddCommGroup K] : AddCommGroup (TruncPoly K k) where
  add_assoc a b c := by ext i; simp [add_assoc]
  zero_add a := by ext i; simp
  add_zero a := by ext i; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i; simp
  add_comm a b := by ext i; simp [add_comm]
  sub_eq_add_neg a b := by ext i; simp [sub_eq_add_neg]

lemma sum_coeff {ι : Type*} [AddCommGroup K] (s : Finset ι) (f : ι → TruncPoly K k) (t : Fin k) :
    (∑ x ∈ s, f x).coeff t = ∑ x ∈ s, (f x).coeff t := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coeff, ih]

/-- Unit `1 ∈ K[ε]/(ε^k)` (coefficient `1` at degree `0`, `0` elsewhere). -/
instance [Zero K] [One K] : One (TruncPoly K k) :=
  ⟨⟨fun i => if i.val = 0 then 1 else 0⟩⟩

/-- Truncated Cauchy convolution `(a * b)_i = ∑_{j ≤ i} a_j * b_{i - j}`. -/
instance [Semiring K] : Mul (TruncPoly K k) :=
  ⟨fun a b => ⟨fun i =>
    ∑ j : Fin k, if h : j.val ≤ i.val then a.coeff j * b.coeff ⟨i.val - j.val, by omega⟩ else 0⟩⟩

@[simp] lemma one_coeff [Zero K] [One K] (i : Fin k) :
    (1 : TruncPoly K k).coeff i = if i.val = 0 then 1 else 0 := rfl

lemma mul_coeff [Semiring K] (a b : TruncPoly K k) (i : Fin k) :
    (a * b).coeff i =
      ∑ j : Fin k, if h : j.val ≤ i.val then a.coeff j * b.coeff ⟨i.val - j.val, by omega⟩ else 0 :=
  rfl

/-- Alternative symmetric double-sum form of multiplication: `∑_{u, v : u + v = i} a_u b_v`. -/
lemma mul_coeff_eq_sum_pair [Semiring K] (a b : TruncPoly K k) (i : Fin k) :
    (a * b).coeff i =
      ∑ u : Fin k, ∑ v : Fin k, if u.val + v.val = i.val then a.coeff u * b.coeff v else 0 := by
  rw [mul_coeff]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : u.val ≤ i.val
  · simp only [h, dite_true]
    symm
    rw [Finset.sum_eq_single (⟨i.val - u.val, by omega⟩ : Fin k)]
    · have : u.val + (i.val - u.val) = i.val := by omega
      simp [this]
    · intro v _ hne
      have : u.val + v.val ≠ i.val := fun heq => hne (Fin.ext (show v.val = i.val - u.val by omega))
      simp [this]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [h, dite_false]
    symm
    refine Finset.sum_eq_zero fun v _ => ?_
    have : u.val + v.val ≠ i.val := by omega
    simp [this]

instance [CommRing K] : CommRing (TruncPoly K k) where
  mul_assoc a b c := by
    ext i
    simp only [mul_coeff_eq_sum_pair]
    have hL' : ∑ x : Fin k, ∑ y : Fin k,
        (if x.val + y.val = i.val then
          (∑ u : Fin k, ∑ v : Fin k, if u.val + v.val = x.val then a.coeff u * b.coeff v else 0) * c.coeff y
        else 0) =
        ∑ u : Fin k, ∑ v : Fin k, ∑ y : Fin k,
          if u.val + v.val + y.val = i.val then a.coeff u * b.coeff v * c.coeff y else 0 := by
      have hite : ∀ x y : Fin k,
          (if x.val + y.val = i.val then
            (∑ u : Fin k, ∑ v : Fin k, if u.val + v.val = x.val then a.coeff u * b.coeff v else 0) * c.coeff y
          else 0) =
          ∑ u : Fin k, ∑ v : Fin k,
            if x.val + y.val = i.val ∧ u.val + v.val = x.val then a.coeff u * b.coeff v * c.coeff y else 0 := by
        intro x y
        split_ifs with hxy
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
          by_cases huv : u.val + v.val = x.val <;> simp [hxy, huv]
        · simp [hxy]
      simp_rw [hite]
      -- Swap order `(x, y, u, v) -> (u, v, y, x)`:
      calc ∑ x : Fin k, ∑ y : Fin k, ∑ u : Fin k, ∑ v : Fin k,
              (if x.val + y.val = i.val ∧ u.val + v.val = x.val then a.coeff u * b.coeff v * c.coeff y else 0)
          = ∑ y : Fin k, ∑ x : Fin k, ∑ u : Fin k, ∑ v : Fin k, _ := Finset.sum_comm
        _ = ∑ y : Fin k, ∑ u : Fin k, ∑ x : Fin k, ∑ v : Fin k, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ y : Fin k, ∑ u : Fin k, ∑ v : Fin k, ∑ x : Fin k, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u : Fin k, ∑ y : Fin k, ∑ v : Fin k, ∑ x : Fin k, _ := Finset.sum_comm
        _ = ∑ u : Fin k, ∑ v : Fin k, ∑ y : Fin k, ∑ x : Fin k, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun y _ => ?_
            by_cases hsum : u.val + v.val + y.val = i.val
            · simp only [hsum, ite_true]
              rw [Finset.sum_eq_single (⟨u.val + v.val, by omega⟩ : Fin k)]
              · simp [hsum]
              · intro x _ hx
                have : ¬ (x.val + y.val = i.val ∧ u.val + v.val = x.val) := fun ⟨_, h2⟩ =>
                  hx (Fin.ext h2.symm)
                simp [this]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · simp only [hsum, ite_false]
              refine Finset.sum_eq_zero fun x _ => ?_
              have : ¬ (x.val + y.val = i.val ∧ u.val + v.val = x.val) := fun ⟨h1', h2'⟩ =>
                hsum (by omega)
              simp [this]
    have hR' : ∑ u : Fin k, ∑ z : Fin k,
        (if u.val + z.val = i.val then
          a.coeff u * ∑ v : Fin k, ∑ y : Fin k, if v.val + y.val = z.val then b.coeff v * c.coeff y else 0
        else 0) =
        ∑ u : Fin k, ∑ v : Fin k, ∑ y : Fin k,
          if u.val + v.val + y.val = i.val then a.coeff u * (b.coeff v * c.coeff y) else 0 := by
      have hite : ∀ u z : Fin k,
          (if u.val + z.val = i.val then
            a.coeff u * ∑ v : Fin k, ∑ y : Fin k, if v.val + y.val = z.val then b.coeff v * c.coeff y else 0
          else 0) =
          ∑ v : Fin k, ∑ y : Fin k,
            if u.val + z.val = i.val ∧ v.val + y.val = z.val then a.coeff u * (b.coeff v * c.coeff y) else 0 := by
        intro u z
        split_ifs with huz
        · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hvy : v.val + y.val = z.val <;> simp [huz, hvy]
        · simp [huz]
      simp_rw [hite]
      refine Finset.sum_congr rfl fun u _ => ?_
      calc ∑ z : Fin k, ∑ v : Fin k, ∑ y : Fin k,
              (if u.val + z.val = i.val ∧ v.val + y.val = z.val then a.coeff u * (b.coeff v * c.coeff y) else 0)
          = ∑ v : Fin k, ∑ z : Fin k, ∑ y : Fin k, _ := Finset.sum_comm
        _ = ∑ v : Fin k, ∑ y : Fin k, ∑ z : Fin k, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases hsum : u.val + v.val + y.val = i.val
            · simp only [hsum, ite_true]
              rw [Finset.sum_eq_single (⟨v.val + y.val, by omega⟩ : Fin k)]
              · simp [show u.val + (v.val + y.val) = i.val by omega]
              · intro z _ hz
                have : ¬ (u.val + z.val = i.val ∧ v.val + y.val = z.val) := fun ⟨_, h2⟩ =>
                  hz (Fin.ext h2.symm)
                simp [this]
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · simp only [hsum, ite_false]
              refine Finset.sum_eq_zero fun z _ => ?_
              have : ¬ (u.val + z.val = i.val ∧ v.val + y.val = z.val) := fun ⟨h1', h2'⟩ =>
                hsum (by omega)
              simp [this]
    rw [hL', hR']
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  one_mul a := by
    ext i
    rw [mul_coeff_eq_sum_pair]
    rw [Finset.sum_eq_single (⟨0, i.pos⟩ : Fin k)]
    · simp only [one_coeff, ite_true, zero_add, one_mul]
      rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hv; simp [Fin.val_inj.ne.mpr hv]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro u _ hu
      have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
      refine Finset.sum_eq_zero fun v _ => ?_
      simp [one_coeff, hu0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  mul_one a := by
    ext i
    rw [mul_coeff_eq_sum_pair, Finset.sum_comm]
    rw [Finset.sum_eq_single (⟨0, i.pos⟩ : Fin k)]
    · simp only [one_coeff, ite_true, add_zero, mul_one]
      rw [Finset.sum_eq_single i]
      · simp
      · intro u _ hu; simp [Fin.val_inj.ne.mpr hu]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro v _ hv
      have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
      refine Finset.sum_eq_zero fun u _ => ?_
      simp [one_coeff, hv0]
    · intro h; exact (h (Finset.mem_univ _)).elim
  left_distrib a b c := by
    ext i
    simp only [add_coeff, mul_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  right_distrib a b c := by
    ext i
    simp only [add_coeff, mul_coeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  zero_mul a := by
    ext i; simp [mul_coeff]
  mul_zero a := by
    ext i; simp [mul_coeff]
  mul_comm a b := by
    ext i
    rw [mul_coeff_eq_sum_pair, mul_coeff_eq_sum_pair, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp [add_comm, mul_comm]

/-- Scalar algebra structure `K →+* TruncPoly K k`. -/
def scalarHom [CommRing K] : K →+* TruncPoly K k where
  toFun c := ⟨fun i => if i.val = 0 then c else 0⟩
  map_one' := rfl
  map_mul' c₁ c₂ := by
    ext i
    rw [mul_coeff_eq_sum_pair]
    by_cases hi : i.val = 0
    · simp only [hi, ite_true]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single i]
        · simp [hi]
        · intro v _ hv
          have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext (by omega))
          simp [hv0]
        · intro h; exact (h (Finset.mem_univ i)).elim
      · intro u _ hu
        have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext (by omega))
        exact Finset.sum_eq_zero fun v _ => by simp [hu0]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · simp only [hi, ite_false]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      by_cases huv : u.val + v.val = i.val
      · by_cases hu : u.val = 0
        · have hv : v.val ≠ 0 := by omega
          simp [hu, hv]
        · simp [huv, hu]
      · simp [huv]
  map_zero' := by ext i; simp
  map_add' c₁ c₂ := by
    ext i
    change (if i.val = 0 then c₁ + c₂ else 0) =
      (if i.val = 0 then c₁ else 0) + (if i.val = 0 then c₂ else 0)
    by_cases h : i.val = 0 <;> simp [h]

instance [CommRing K] : Module K (TruncPoly K k) where
  one_smul a := by ext i; simp
  mul_smul c₁ c₂ a := by ext i; simp [mul_assoc]
  smul_zero c := by ext i; simp
  smul_add c a b := by ext i; simp [mul_add]
  add_smul c₁ c₂ a := by ext i; simp [add_mul]
  zero_smul a := by ext i; simp

instance [CommRing K] : Algebra K (TruncPoly K k) where
  algebraMap := scalarHom
  commutes' _ _ := mul_comm _ _
  smul_def' c a := by
    ext i
    rw [smul_coeff, smul_eq_mul, mul_coeff_eq_sum_pair]
    rw [Finset.sum_eq_single (⟨0, i.pos⟩ : Fin k)]
    · simp only [scalarHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ite_true, zero_add]
      rw [Finset.sum_eq_single i]
      · simp
      · intro v _ hv; simp [Fin.val_inj.ne.mpr hv]
      · intro h; exact (h (Finset.mem_univ i)).elim
    · intro u _ hu
      have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
      exact Finset.sum_eq_zero fun v _ => by simp [scalarHom, hu0]
    · intro h; exact (h (Finset.mem_univ _)).elim

instance [Field K] : FiniteDimensional K (TruncPoly K k) := by
  let e : TruncPoly K k ≃ₗ[K] (Fin k → K) :=
    { toFun := TruncPoly.coeff
      invFun := TruncPoly.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

/-- Frobenius functional `topCoeff : R_k →ₗ[K] K` extracting the `ε^{k-1}` coefficient. -/
def topCoeff [Field K] (hk : 0 < k) : TruncPoly K k →ₗ[K] K where
  toFun a := a.coeff ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Frobenius nondegeneracy of `topCoeff`: if `topCoeff (x * y) = 0` for all `y ∈ R_k`, then `x = 0`. -/
lemma topCoeff_mul_nondeg [Field K] (hk : 0 < k) {x : TruncPoly K k}
    (hx : ∀ y : TruncPoly K k, topCoeff hk (x * y) = 0) : x = 0 := by
  ext j
  let y : TruncPoly K k := ⟨fun v => if v.val = k - 1 - j.val then 1 else 0⟩
  have hy := hx y
  simp only [topCoeff, LinearMap.coe_mk, AddHom.coe_mk, mul_coeff_eq_sum_pair, y] at hy
  have hval : (∑ u : Fin k, ∑ v : Fin k,
      if u.val + v.val = k - 1 then x.coeff u * (if v.val = k - 1 - j.val then (1 : K) else 0) else 0) =
      x.coeff j := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (⟨k - 1 - j.val, by omega⟩ : Fin k)]
      · have hsum : j.val + (k - 1 - j.val) = k - 1 := by omega
        simp [hsum]
      · intro v _ hv
        have hne : v.val ≠ k - 1 - j.val := fun h => hv (Fin.ext h)
        simp [hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with h1 h2
      · exfalso; exact hu (Fin.ext (by omega))
      · simp
      · rfl
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hval] at hy
  exact hy

/-- Unit criterion in `R_k = K[ε]/(ε^k)`: `IsUnit x ↔ x.coeff 0 ≠ 0`. -/
lemma isUnit_iff_coeff_zero_ne_zero [Field K] (hk : 0 < k) (x : TruncPoly K k) :
    IsUnit x ↔ x.coeff ⟨0, hk⟩ ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ h0
    have h1 := congrArg (fun a : TruncPoly K k => a.coeff ⟨0, hk⟩) u.mul_inv
    simp only [one_coeff, ite_true, mul_coeff] at h1
    rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)] at h1
    · simp [h0] at h1
    · intro j _ hj
      have : ¬ (j.val ≤ 0) := fun h => hj (Fin.ext (Nat.eq_zero_of_le_zero h))
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro hx0
    -- Construct `y` with `x * y = 1` recursively by strong induction on degree `m < k`.
    have hex : ∀ m : ℕ, (hm : m ≤ k) →
        ∃ y : Fin m → K, ∀ i : Fin m,
          (∑ j : Fin m, if h : j.val ≤ i.val then
            x.coeff ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ * y ⟨i.val - j.val, by omega⟩ else 0) =
          if i.val = 0 then 1 else 0 := by
      intro m
      induction m with
      | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0⟩
      | succ m ih =>
        intro hm
        obtain ⟨y₀, hy₀⟩ := ih (Nat.le_of_succ_le hm)
        let ym : K :=
          if m = 0 then (x.coeff ⟨0, hk⟩)⁻¹
          else -(x.coeff ⟨0, hk⟩)⁻¹ *
            ∑ j : Fin m, x.coeff ⟨j.val + 1, by omega⟩ * y₀ ⟨m - 1 - j.val, by omega⟩
        let y : Fin (m + 1) → K := Fin.snoc (α := fun _ => K) y₀ ym
        refine ⟨y, fun i => ?_⟩
        by_cases hi : i.val < m
        · have hy_eq : ∀ t : Fin m, y ⟨t.val, by omega⟩ = y₀ t := fun t => by
            dsimp only [y]; exact Fin.snoc_castSucc (α := fun _ => K) ym y₀ t
          rw [Fin.sum_univ_castSucc]
          have hlast : ¬ (m ≤ i.val) := by omega
          simp only [Fin.val_last, hlast, dite_false, add_zero]
          have hconv := hy₀ ⟨i.val, hi⟩
          convert hconv using 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Fin.val_castSucc]
          split_ifs with hj
          · congr 1; exact hy_eq ⟨i.val - j.val, by omega⟩
          · rfl
        · have him : i.val = m := by omega
          cases m with
          | zero =>
            rw [Fin.sum_univ_one]
            have hy0 : y 0 = ym := Fin.snoc_last (α := fun _ => K) ym y₀
            have hterm : (if h : (0 : Fin 1).val ≤ i.val then
                x.coeff ⟨(0 : Fin 1).val, Nat.lt_of_lt_of_le (0 : Fin 1).isLt hm⟩ *
                  y ⟨i.val - (0 : Fin 1).val, by omega⟩ else 0) =
                x.coeff ⟨0, hk⟩ * ym := by
              have h0 : (0 : Fin 1).val ≤ i.val := Nat.zero_le _
              rw [dite_eq_left_of_eq_true (eq_true h0)]
              have hi0 : (⟨i.val - (0 : Fin 1).val, by omega⟩ : Fin 1) = 0 := Fin.ext (by simp)
              rw [hi0, hy0]; rfl
            rw [hterm]
            simp only [him, ite_true, ym]
            exact mul_inv_cancel₀ hx0
          | succ m' =>
            have him0 : i.val ≠ 0 := by omega
            simp only [him0, ite_false]
            rw [Fin.sum_univ_succ]
            have htop : y ⟨i.val, by omega⟩ = ym := by
              have hEq : (⟨i.val, by omega⟩ : Fin (m' + 2)) = Fin.last (m' + 1) := Fin.ext him
              rw [hEq]; exact Fin.snoc_last (α := fun _ => K) ym y₀
            have hterm0 : (if h : (0 : Fin (m' + 2)).val ≤ i.val then
                x.coeff ⟨(0 : Fin (m' + 2)).val, Nat.lt_of_lt_of_le (0 : Fin (m' + 2)).isLt hm⟩ *
                  y ⟨i.val - (0 : Fin (m' + 2)).val, by omega⟩ else 0) =
                x.coeff ⟨0, hk⟩ * ym := by
              simp [htop]
            rw [hterm0]
            have hrest : ∑ j : Fin (m' + 1),
                (if h : j.succ.val ≤ i.val then
                  x.coeff ⟨j.succ.val, by omega⟩ * y ⟨i.val - j.succ.val, by omega⟩ else 0) =
                ∑ j : Fin (m' + 1), x.coeff ⟨j.val + 1, by omega⟩ * y₀ ⟨m' - j.val, by omega⟩ := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hjle : j.succ.val ≤ i.val := by simp [him]; omega
              rw [dite_eq_left_of_eq_true (eq_true hjle)]
              simp only [Fin.val_succ]
              congr 1
              have hsub : i.val - (j.val + 1) = m' - j.val := by omega
              have hEq : (⟨i.val - (j.val + 1), by omega⟩ : Fin (m' + 2)) =
                  (⟨m' - j.val, by omega⟩ : Fin (m' + 1)).castSucc := Fin.ext hsub
              rw [hEq]; exact Fin.snoc_castSucc (α := fun _ => K) ym y₀ _
            rw [hrest]
            have hym : ym = -(x.coeff ⟨0, hk⟩)⁻¹ *
                ∑ j : Fin (m' + 1), x.coeff ⟨j.val + 1, by omega⟩ * y₀ ⟨m' - j.val, by omega⟩ := by
              simp [ym]
            rw [hym, ← mul_assoc, mul_neg, mul_inv_cancel₀ hx0, neg_one_mul, neg_add_cancel]
    obtain ⟨y, hy⟩ := hex k le_rfl
    have hmul : x * ⟨y⟩ = 1 := by
      ext i
      rw [mul_coeff, one_coeff]
      exact hy i
    exact ⟨⟨x, ⟨y⟩, hmul, by rw [mul_comm, hmul]⟩, rfl⟩

end TruncPoly

end TruncPolyRing

/-! ### Part 2: Nested Compatible Families and Exact Zero Leakage over `R_k` -/

section NestedFrobenius

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] {k r : ℕ}

/-- A nested compatible family `B_0 ⊆ B_1 ⊆ ... ⊆ B_{k-1}` with `A ∩ B_tᵀ = Δ` for all `t`. -/
structure NestedCompatFamily (A : V → V → Prop) (B : Fin k → V → V → Prop) : Prop
    extends CompatFamily A B where
  mono : ∀ t₁ t₂ : Fin k, t₁ ≤ t₂ → ∀ i j : V, B t₁ i j → B t₂ i j

/-- Matrix spaces over `R_k = TruncPoly K k` indexed by `V × Fin r`. -/
abbrev RIdx (V : Type*) (r : ℕ) := V × Fin r

/-- `A_R`: matrices over `R_k` supported on `A` (all `ε`-degrees allowed). -/
def matSubA_R (K : Type*) [Field K] (A : V → V → Prop) (k r : ℕ) :
    Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) where
  carrier := {M | ∀ α β, ¬ A α.1 β.1 → M α β = 0}
  add_mem' ha hb α β h := by simp [ha α β h, hb α β h]
  zero_mem' _ _ _ := rfl
  smul_mem' c M hM α β h := by simp [hM α β h]

/-- `X_R`: off-diagonal matrices over `R_k` supported on `OffDiag A`. -/
def matSubX_R (K : Type*) [Field K] (A : V → V → Prop) (k r : ℕ) :
    Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) where
  carrier := {M | ∀ α β, ¬ OffDiag A α.1 β.1 → M α β = 0}
  add_mem' ha hb α β h := by simp [ha α β h, hb α β h]
  zero_mem' _ _ _ := rfl
  smul_mem' c M hM α β h := by simp [hM α β h]

/-- `B_R`: matrices `M = ∑_t M_t ε^t` over `R_k` with `M_t` supported on `B t`. -/
def matSubB_R (K : Type*) [Field K] (B : Fin k → V → V → Prop) (r : ℕ) :
    Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) where
  carrier := {M | ∀ α β (t : Fin k), ¬ B t α.1 β.1 → (M α β).coeff t = 0}
  add_mem' ha hb α β t h := by simp [ha α β t h, hb α β t h]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c M hM α β t h := by simp [hM α β t h]

/-- `Y_R`: off-diagonal matrices `M = ∑_t M_t ε^t` over `R_k` with `M_t` supported on `OffDiag (B t)`. -/
def matSubY_R (K : Type*) [Field K] (B : Fin k → V → V → Prop) (r : ℕ) :
    Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) where
  carrier := {M | ∀ α β (t : Fin k), ¬ OffDiag (B t) α.1 β.1 → (M α β).coeff t = 0}
  add_mem' ha hb α β t h := by simp [ha α β t h, hb α β t h]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c M hM α β t h := by simp [hM α β t h]

/-- `Z_R`: off-diagonal target matrices `M = ∑_t M_t ε^t` over `R_k` with `M_t` supported on `OffDiag (CRel A (B t))`. -/
def matSubZ_R (K : Type*) [Field K] (A : V → V → Prop) (B : Fin k → V → V → Prop) (r : ℕ) :
    Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) where
  carrier := {M | ∀ α β (t : Fin k), ¬ OffDiag (CRel A (B t)) α.1 β.1 → (M α β).coeff t = 0}
  add_mem' ha hb α β t h := by simp [ha α β t h, hb α β t h]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c M hM α β t h := by simp [hM α β t h]

omit [Fintype V] [DecidableEq V] in
/-- `Z_R` is closed under multiplication by ANY scalar `s ∈ TruncPoly K k` (an `R_k`-submodule!). -/
lemma nested_Z_R_smul {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hN : NestedCompatFamily A B) (s : TruncPoly K k)
    {Z : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)} (hZ : Z ∈ matSubZ_R K A B r) :
    s • Z ∈ matSubZ_R K A B r := by
  intro α β t hnot
  change (s * Z α β).coeff t = 0
  rw [TruncPoly.mul_coeff_eq_sum_pair]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · have hvle : v ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
    have hnotv : ¬ OffDiag (CRel A (B v)) α.1 β.1 := fun ⟨hC, hne⟩ => by
      apply hnot; refine ⟨?_, hne⟩
      rcases hC with ⟨γ, h1, h2⟩ | ⟨γ, h1, h2⟩
      · exact Or.inl ⟨γ, h1, hN.mono v t hvle γ β.1 h2⟩
      · exact Or.inr ⟨γ, hN.mono v t hvle α.1 γ h1, h2⟩
    rw [hZ α β v hnotv, mul_zero]
  · rfl

omit [DecidableEq V] in
/-- **Exact Zero Leakage (4 off-diagonal product inclusions over `R_k`):** for a nested compatible
family `B_0 ⊆ ... ⊆ B_{k-1}`, `X_R * B_R`, `Y_R * A_R`, `A_R * Y_R`, and `B_R * X_R` all land
EXACTLY inside `Z_R`! -/
lemma nested_X_mul_B {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hN : NestedCompatFamily A B) {M N : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hM : M ∈ matSubX_R K A k r) (hN' : N ∈ matSubB_R K B r) :
    M * N ∈ matSubZ_R K A B r := by
  intro α β t hnot
  rw [Matrix.mul_apply, TruncPoly.sum_coeff]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [TruncPoly.mul_coeff_eq_sum_pair]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · by_cases hA : OffDiag A α.1 γ.1
    · have hvle : v ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
      have hnotB : ¬ B v γ.1 β.1 := fun hB =>
        hnot ((hN.toCompatFamily.compatible t).offDiag_cRel_iff.mpr
          (Or.inl ⟨γ.1, hA, hN.mono v t hvle γ.1 β.1 hB⟩))
      rw [hN' γ β v hnotB, mul_zero]
    · rw [hM α γ hA, TruncPoly.zero_coeff, zero_mul]
  · rfl

omit [DecidableEq V] in
lemma nested_Y_mul_A {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hN : NestedCompatFamily A B) {M N : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hM : M ∈ matSubY_R K B r) (hN' : N ∈ matSubA_R K A k r) :
    M * N ∈ matSubZ_R K A B r := by
  intro α β t hnot
  rw [Matrix.mul_apply, TruncPoly.sum_coeff]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [TruncPoly.mul_coeff_eq_sum_pair]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · by_cases hA : A γ.1 β.1
    · have hule : u ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
      have hnotB : ¬ OffDiag (B u) α.1 γ.1 := fun ⟨hB, hne⟩ =>
        hnot ((hN.toCompatFamily.compatible t).offDiag_cRel_iff.mpr
          (Or.inr ⟨γ.1, ⟨hN.mono u t hule α.1 γ.1 hB, hne⟩, hA⟩))
      rw [hM α γ u hnotB, zero_mul]
    · rw [hN' γ β hA, TruncPoly.zero_coeff, mul_zero]
  · rfl

omit [DecidableEq V] in
lemma nested_A_mul_Y {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hN : NestedCompatFamily A B) {M N : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hM : M ∈ matSubA_R K A k r) (hN' : N ∈ matSubY_R K B r) :
    M * N ∈ matSubZ_R K A B r := by
  intro α β t hnot
  rw [Matrix.mul_apply, TruncPoly.sum_coeff]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [TruncPoly.mul_coeff_eq_sum_pair]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · by_cases hA : A α.1 γ.1
    · have hvle : v ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
      have hnotB : ¬ OffDiag (B v) γ.1 β.1 := fun ⟨hB, hne⟩ => by
        apply hnot
        have hBt : B t γ.1 β.1 := hN.mono v t hvle γ.1 β.1 hB
        refine ⟨Or.inl ⟨γ.1, hA, hBt⟩, fun heq => ?_⟩
        rw [← heq] at hne hBt
        exact hne (hN.toCompatFamily.antisymm t α.1 γ.1 hA hBt).symm
      rw [hN' γ β v hnotB, mul_zero]
    · rw [hM α γ hA, TruncPoly.zero_coeff, zero_mul]
  · rfl

omit [DecidableEq V] in
lemma nested_B_mul_X {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hN : NestedCompatFamily A B) {M N : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hM : M ∈ matSubB_R K B r) (hN' : N ∈ matSubX_R K A k r) :
    M * N ∈ matSubZ_R K A B r := by
  intro α β t hnot
  rw [Matrix.mul_apply, TruncPoly.sum_coeff]
  refine Finset.sum_eq_zero fun γ _ => ?_
  rw [TruncPoly.mul_coeff_eq_sum_pair]
  refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
  split_ifs with huv
  · by_cases hA : OffDiag A γ.1 β.1
    · have hule : u ≤ t := Fin.le_iff_val_le_val.mpr (by omega)
      have hnotB : ¬ B u α.1 γ.1 := fun hB => by
        apply hnot
        have hBt : B t α.1 γ.1 := hN.mono u t hule α.1 γ.1 hB
        refine ⟨Or.inr ⟨γ.1, hBt, hA.1⟩, fun heq => ?_⟩
        rw [← heq] at hA
        exact hA.2 (hN.toCompatFamily.antisymm t γ.1 α.1 hA.1 hBt)
      rw [hM α γ u hnotB, zero_mul]
    · rw [hN' γ β hA, TruncPoly.zero_coeff, mul_zero]
  · rfl

/-! ### Part 3: Frobenius Symplectic Form on Matrix Pairs over `R_k` and Theorem B -/

section FrobeniusSymplectic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nondegenerate Frobenius trace pairing `(R, Z) ↦ topCoeff (tr (R * Z))` over `K`. -/
def frobeniusTraceBil (K ι : Type*) [Field K] [Fintype ι] (hk : 0 < k) :
    Matrix ι ι (TruncPoly K k) →ₗ[K] Matrix ι ι (TruncPoly K k) →ₗ[K] K where
  toFun R :=
    { toFun := fun Z => TruncPoly.topCoeff hk (R * Z).trace
      map_add' := fun Z₁ Z₂ => by rw [mul_add, Matrix.trace_add, map_add]
      map_smul' := fun c Z => by
        change TruncPoly.topCoeff hk (R * (c • Z)).trace = c • TruncPoly.topCoeff hk (R * Z).trace
        rw [mul_smul_comm, Matrix.trace_smul, map_smul] }
  map_add' R₁ R₂ := LinearMap.ext fun Z => by
    change TruncPoly.topCoeff hk ((R₁ + R₂) * Z).trace =
      TruncPoly.topCoeff hk (R₁ * Z).trace + TruncPoly.topCoeff hk (R₂ * Z).trace
    rw [add_mul, Matrix.trace_add, map_add]
  map_smul' c R := LinearMap.ext fun Z => by
    change TruncPoly.topCoeff hk ((c • R) * Z).trace = c • TruncPoly.topCoeff hk (R * Z).trace
    rw [smul_mul_assoc, Matrix.trace_smul, map_smul]

omit [DecidableEq ι] in
lemma frobeniusTraceBil_nondeg (hk : 0 < k) :
    Function.Injective (frobeniusTraceBil (k := k) K ι hk) := by
  classical
  intro R₁ R₂ h
  apply Matrix.ext
  intro a b
  apply sub_eq_zero.mp
  apply TruncPoly.topCoeff_mul_nondeg hk
  intro y
  have hsingle := LinearMap.congr_fun h (Matrix.single b a y)
  simp only [frobeniusTraceBil, LinearMap.coe_mk, AddHom.coe_mk] at hsingle
  have htr : ∀ M : Matrix ι ι (TruncPoly K k), (M * Matrix.single b a y).trace = M a b * y := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [Ne.symm hjb]
      · intro h'; exact (h' (Finset.mem_univ b)).elim
    · intro i _ hia
      exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia]
    · intro h'; exact (h' (Finset.mem_univ a)).elim
  rw [htr R₁, htr R₂] at hsingle
  rw [sub_mul, map_sub, hsingle, sub_self]

/-- Frobenius trace orthogonal complement `{R | ∀ Z ∈ Zsub, topCoeff (tr (R * Z)) = 0}`. -/
def frobTraceOrth (K : Type*) [Field K] (hk : 0 < k)
    (Zsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    Submodule K (Matrix ι ι (TruncPoly K k)) where
  carrier := {R | ∀ Z ∈ Zsub, TruncPoly.topCoeff hk (R * Z).trace = 0}
  add_mem' ha hb Z hZ := by rw [add_mul, Matrix.trace_add, map_add, ha Z hZ, hb Z hZ, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' c R hR Z hZ := by
    change TruncPoly.topCoeff hk ((c • R) * Z).trace = 0
    rw [smul_mul_assoc, Matrix.trace_smul, map_smul, hR Z hZ, smul_zero]

lemma finrank_frobTraceOrth_add (hk : 0 < k)
    (Zsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    Module.finrank K (frobTraceOrth K hk Zsub) + Module.finrank K Zsub =
    Module.finrank K (Matrix ι ι (TruncPoly K k)) := by
  let ψ : Matrix ι ι (TruncPoly K k) →ₗ[K] Module.Dual K Zsub :=
    { toFun := fun R => (frobeniusTraceBil K ι hk R).comp Zsub.subtype
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  have hker : LinearMap.ker ψ = frobTraceOrth K hk Zsub := by
    ext R
    simp only [LinearMap.mem_ker, LinearMap.ext_iff, ψ, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply, frobeniusTraceBil]
    constructor
    · intro h Z hZ; exact h ⟨Z, hZ⟩
    · intro h ⟨Z, hZ⟩; exact h Z hZ
  have hsurj : Function.Surjective ψ := by
    have hsurj_bil : Function.Surjective (frobeniusTraceBil K ι hk) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := K) (V := Matrix ι ι (TruncPoly K k))).symm).mp
          (frobeniusTraceBil_nondeg hk)
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl Zsub
    let proj := Submodule.projectionOnto Zsub C hC
    intro f
    obtain ⟨R, hR⟩ := hsurj_bil (f.comp proj)
    refine ⟨R, ?_⟩
    ext ⟨Z, hZ⟩
    change (frobeniusTraceBil K ι hk R) Z = f ⟨Z, hZ⟩
    rw [hR]
    exact congrArg f (Submodule.projectionOnto_apply_left hC ⟨Z, hZ⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker ψ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker] at hrn
  omega

/-- Frobenius symplectic form `ω_R((X₁, Y₁), (X₂, Y₂)) = topCoeff (tr (X₁ Y₂ - Y₁ X₂))` over `K`,
directly instantiating `SymplecticForm K`! -/
def frobeniusSympForm (K ι : Type*) [Field K] [Fintype ι] [DecidableEq ι] (hk : 0 < k) :
    SymplecticForm K (Matrix ι ι (TruncPoly K k) × Matrix ι ι (TruncPoly K k)) where
  toBil :=
    { toFun := fun p =>
        { toFun := fun q => TruncPoly.topCoeff hk (p.1 * q.2 - p.2 * q.1).trace
          map_add' := fun q₁ q₂ => by
            have h : p.1 * (q₁.2 + q₂.2) - p.2 * (q₁.1 + q₂.1) =
                (p.1 * q₁.2 - p.2 * q₁.1) + (p.1 * q₂.2 - p.2 * q₂.1) := by noncomm_ring
            change TruncPoly.topCoeff hk (p.1 * (q₁.2 + q₂.2) - p.2 * (q₁.1 + q₂.1)).trace = _
            rw [h, Matrix.trace_add, map_add]
          map_smul' := fun c q => by
            dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd]
            rw [Matrix.mul_smul, Matrix.mul_smul, ← smul_sub, Matrix.trace_smul, map_smul] }
      map_add' := fun p₁ p₂ => LinearMap.ext fun q => by
        have h : (p₁.1 + p₂.1) * q.2 - (p₁.2 + p₂.2) * q.1 =
            (p₁.1 * q.2 - p₁.2 * q.1) + (p₂.1 * q.2 - p₂.2 * q.1) := by noncomm_ring
        change TruncPoly.topCoeff hk ((p₁.1 + p₂.1) * q.2 - (p₁.2 + p₂.2) * q.1).trace = _
        rw [h, Matrix.trace_add, map_add]; rfl
      map_smul' := fun c p => LinearMap.ext fun q => by
        dsimp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply]
        rw [Matrix.smul_mul, Matrix.smul_mul, ← smul_sub, Matrix.trace_smul, map_smul] }
  alt := fun p => by
    change TruncPoly.topCoeff hk (p.1 * p.2 - p.2 * p.1).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm p.1 p.2, sub_self, map_zero]
  nondeg := by
    intro p₁ p₂ h
    have h1 : frobeniusTraceBil K ι hk p₁.1 = frobeniusTraceBil K ι hk p₂.1 := by
      ext Z
      have := LinearMap.congr_fun h (0, Z)
      simpa [frobeniusTraceBil] using this
    have h2 : frobeniusTraceBil K ι hk p₁.2 = frobeniusTraceBil K ι hk p₂.2 := by
      ext Z
      have := LinearMap.congr_fun h (Z, 0)
      simpa [frobeniusTraceBil, Matrix.trace_neg, map_neg] using this
    exact Prod.ext (frobeniusTraceBil_nondeg hk h1) (frobeniusTraceBil_nondeg hk h2)

/-- Frobenius `Ω^R_{P, Q}(R₁, R₂) = topCoeff (tr (R₁ P R₂ Q - R₁ Q R₂ P))` on a `K`-subspace `Rsub`. -/
def frobeniusOmegaForm (hk : 0 < k) (P Q : Matrix ι ι (TruncPoly K k))
    (Rsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    Rsub →ₗ[K] Module.Dual K Rsub where
  toFun R₁ :=
    { toFun := fun R₂ => TruncPoly.topCoeff hk (R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P).trace
      map_add' := fun R₂ R₃ => by
        have h : R₁.1 * P * (R₂.1 + R₃.1) * Q - R₁.1 * Q * (R₂.1 + R₃.1) * P =
            (R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P) +
            (R₁.1 * P * R₃.1 * Q - R₁.1 * Q * R₃.1 * P) := by noncomm_ring
        change TruncPoly.topCoeff hk (R₁.1 * P * (R₂.1 + R₃.1) * Q - R₁.1 * Q * (R₂.1 + R₃.1) * P).trace = _
        rw [h, Matrix.trace_add, map_add]
      map_smul' := fun c R₂ => by
        change TruncPoly.topCoeff hk (R₁.1 * P * (c • R₂.1) * Q - R₁.1 * Q * (c • R₂.1) * P).trace =
          c • TruncPoly.topCoeff hk (R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P).trace
        rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, ← smul_sub,
          Matrix.trace_smul, map_smul] }
  map_add' R₁ R₂ := LinearMap.ext fun R₃ => by
    have h : (R₁.1 + R₂.1) * P * R₃.1 * Q - (R₁.1 + R₂.1) * Q * R₃.1 * P =
        (R₁.1 * P * R₃.1 * Q - R₁.1 * Q * R₃.1 * P) +
        (R₂.1 * P * R₃.1 * Q - R₂.1 * Q * R₃.1 * P) := by noncomm_ring
    change TruncPoly.topCoeff hk ((R₁.1 + R₂.1) * P * R₃.1 * Q - (R₁.1 + R₂.1) * Q * R₃.1 * P).trace = _
    rw [h, Matrix.trace_add, map_add]; rfl
  map_smul' c R₁ := LinearMap.ext fun R₂ => by
    change TruncPoly.topCoeff hk ((c • R₁.1) * P * R₂.1 * Q - (c • R₁.1) * Q * R₂.1 * P).trace =
      c • TruncPoly.topCoeff hk (R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P).trace
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, ← smul_sub, Matrix.trace_smul, map_smul]

def leftMulPairR (P Q : Matrix ι ι (TruncPoly K k))
    (Rsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    Rsub →ₗ[K] Matrix ι ι (TruncPoly K k) × Matrix ι ι (TruncPoly K k) where
  toFun R := (R.1 * P, R.1 * Q)
  map_add' _ _ := Prod.ext (add_mul _ _ _) (add_mul _ _ _)
  map_smul' _ _ := Prod.ext (Matrix.smul_mul _ _ _) (Matrix.smul_mul _ _ _)

def rightMulPairR (P Q : Matrix ι ι (TruncPoly K k))
    (Rsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    Rsub →ₗ[K] Matrix ι ι (TruncPoly K k) × Matrix ι ι (TruncPoly K k) where
  toFun R := (P * R.1, Q * R.1)
  map_add' _ _ := Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' _ _ := Prod.ext (Matrix.mul_smul _ _ _) (Matrix.mul_smul _ _ _)

lemma sympRank_leftMulPairR (hk : 0 < k) (P Q : Matrix ι ι (TruncPoly K k))
    (Rsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    (frobeniusSympForm K ι hk).sympRank (LinearMap.range (leftMulPairR P Q Rsub)) =
    Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) := by
  rw [← (frobeniusSympForm K ι hk).finrank_range_pullbackDual (leftMulPairR P Q Rsub)]
  have hpull : (frobeniusSympForm K ι hk).pullbackDual (leftMulPairR P Q Rsub) =
      frobeniusOmegaForm hk P Q Rsub := by
    refine LinearMap.ext fun R₁ => LinearMap.ext fun R₂ => ?_
    simp [SymplecticForm.pullbackDual, frobeniusSympForm, leftMulPairR, frobeniusOmegaForm,
      Matrix.mul_assoc]
  rw [hpull]

lemma sympRank_rightMulPairR (hk : 0 < k) (P Q : Matrix ι ι (TruncPoly K k))
    (Rsub : Submodule K (Matrix ι ι (TruncPoly K k))) :
    (frobeniusSympForm K ι hk).sympRank (LinearMap.range (rightMulPairR P Q Rsub)) =
    Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) := by
  rw [← (frobeniusSympForm K ι hk).finrank_range_pullbackDual (rightMulPairR P Q Rsub)]
  have hneg : (frobeniusSympForm K ι hk).pullbackDual (rightMulPairR P Q Rsub) =
      -(frobeniusOmegaForm hk P Q Rsub) := by
    refine LinearMap.ext fun R₁ => LinearMap.ext fun R₂ => ?_
    simp only [SymplecticForm.pullbackDual, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.comp_apply, frobeniusSympForm, rightMulPairR, LinearMap.neg_apply,
      frobeniusOmegaForm, Matrix.trace_sub, map_sub, neg_sub]
    have h1 : (P * R₁.1 * (Q * R₂.1)).trace = (R₁.1 * Q * R₂.1 * P).trace := by
      calc (P * R₁.1 * (Q * R₂.1)).trace
          = (P * (R₁.1 * Q * R₂.1)).trace := by simp [Matrix.mul_assoc]
        _ = (R₁.1 * Q * R₂.1 * P).trace := Matrix.trace_mul_comm P _
    have h2 : (Q * R₁.1 * (P * R₂.1)).trace = (R₁.1 * P * R₂.1 * Q).trace := by
      calc (Q * R₁.1 * (P * R₂.1)).trace
          = (Q * (R₁.1 * P * R₂.1)).trace := by simp [Matrix.mul_assoc]
        _ = (R₁.1 * P * R₂.1 * Q).trace := Matrix.trace_mul_comm Q _
    rw [h1, h2]
  rw [hneg, LinearMap.range_neg]

end FrobeniusSymplectic

/-- **THEOREM B (Frobenius-Ring CFZ Lemma 5.3 over `R_k = K[ε]/(ε^k)`):**
For ANY nested compatible family `B_0 ⊆ ... ⊆ B_{k-1}` (`A ∩ B_{k-1}ᵀ = Δ`), ANY block size `r`,
and ANY `(E, F) ∈ A_R × B_R` satisfying `(E2)` (`dim_K ker Φ_R = dim_K (X_R × Y_R) - dim_K Z_R`)
and `(E4)` (`rk_K Ω^R_{P, Q} ≤ rk_K Ω^R_{E, F}` on `Z_R⊥`), and any solution `(P, Q) ∈ A_R × B_R`
with `P * F = Q * E` and `IsUnit P.det`:
every `(X, Y) ∈ X_R × Y_R` with `X * F - Y * E = 0` satisfies `X * P⁻¹ ∈ Z_R⊥` (and in fact
`∃ R ∈ Z_R⊥, X = R * P ∧ Y = R * Q`). -/
theorem frobenius_lemma53 {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hN : NestedCompatFamily A B)
    {E F P Q : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hE : E ∈ matSubA_R K A k r) (hF : F ∈ matSubB_R K B r)
    (hP : P ∈ matSubA_R K A k r) (hQ : Q ∈ matSubB_R K B r)
    (hPQ : P * F = Q * E) (hP_inv : IsUnit P.det)
    (hPhi_dim :
      let Xsub : Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) ×
                              Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) :=
        (matSubX_R K A k r).prod (matSubY_R K B r)
      let kerPhi : Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) ×
                                Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p).1 * F - (c • p).2 * E = 0
            rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
              hp.2, smul_zero]⟩ }
      Module.finrank K kerPhi + Module.finrank K (matSubZ_R K A B r) = Module.finrank K Xsub)
    (hRank_le :
      let Rsub := frobTraceOrth K hk (matSubZ_R K A B r)
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) ≤
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk E F Rsub)))
    {X Y : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hX : X ∈ matSubX_R K A k r) (hY : Y ∈ matSubY_R K B r)
    (hker : X * F - Y * E = 0) :
    X * P⁻¹ ∈ frobTraceOrth K hk (matSubZ_R K A B r) ∧
    ∃ R ∈ frobTraceOrth K hk (matSubZ_R K A B r), X = R * P ∧ Y = R * Q := by
  let Zsub := matSubZ_R K A B r
  let Rsub := frobTraceOrth K hk Zsub
  let Xsub := (matSubX_R K A k r).prod (matSubY_R K B r)
  let Ysub := LinearMap.range (leftMulPairR P Q Rsub)
  let W := Xsub ⊔ Ysub
  let W' := LinearMap.range (rightMulPairR E F Rsub)
  let ω := frobeniusSympForm K (RIdx V r) hk
  have htrace_Z : ∀ M ∈ Zsub, M.trace = 0 := fun M hM => by
    ext t
    change (∑ α : RIdx V r, M α α).coeff t = 0
    rw [TruncPoly.sum_coeff]
    exact Finset.sum_eq_zero fun α _ => hM α α t (fun h => h.2 rfl)
  -- Four symplectic orthogonality identities from exact zero leakage!
  have hXX : Xsub ≤ ω.orth Xsub := by
    intro p₁ hp₁ p₂ hp₂
    change TruncPoly.topCoeff hk (p₁.1 * p₂.2 - p₁.2 * p₂.1).trace = 0
    have h1 : p₁.1 * p₂.2 ∈ Zsub := nested_X_mul_B hN hp₁.1 (fun α β t h => hp₂.2 α β t (fun h' => h h'.1))
    have h2 : p₁.2 * p₂.1 ∈ Zsub := nested_Y_mul_A hN hp₁.2 (fun α β h => hp₂.1 α β (fun h' => h h'.1))
    rw [Matrix.trace_sub, htrace_Z _ h1, htrace_Z _ h2, sub_self, map_zero]
  have hYX : Ysub ≤ ω.orth Xsub := by
    rintro _ ⟨⟨R, hR⟩, rfl⟩ ⟨X', Y'⟩ ⟨hX', hY'⟩
    change TruncPoly.topCoeff hk (R * P * Y' - R * Q * X').trace = 0
    have hsub : R * P * Y' - R * Q * X' = R * (P * Y' - Q * X') := by noncomm_ring
    rw [hsub]
    exact hR _ (Submodule.sub_mem _ (nested_A_mul_Y hN hP hY') (nested_B_mul_X hN hQ hX'))
  have hXW : Xsub ≤ ω.orth W := by
    intro p hp w hw
    rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
    rw [map_add, hXX hp x hx, ω.skew p y, hYX hy p hp, neg_zero, add_zero]
  have hW'W : W' ≤ ω.orth W := by
    rintro _ ⟨⟨R', hR'⟩, rfl⟩ w hw
    rcases Submodule.mem_sup.mp hw with ⟨⟨X', Y'⟩, ⟨hX', hY'⟩, y, hy, rfl⟩
    rw [map_add]
    have h1 : ω.toBil (E * R', F * R') (X', Y') = 0 := by
      rw [ω.skew]
      change -(TruncPoly.topCoeff hk (X' * (F * R') - Y' * (E * R')).trace) = 0
      have heq : X' * (F * R') - Y' * (E * R') = (X' * F - Y' * E) * R' := by noncomm_ring
      rw [heq, Matrix.trace_mul_comm,
        hR' _ (Submodule.sub_mem _ (nested_X_mul_B hN hX' hF) (nested_Y_mul_A hN hY' hE)), neg_zero]
    have h2 : ω.toBil (E * R', F * R') y = 0 := by
      rcases hy with ⟨⟨R, hR⟩, rfl⟩
      rw [ω.skew]
      change -(TruncPoly.topCoeff hk (R * P * (F * R') - R * Q * (E * R')).trace) = 0
      have heq : R * P * (F * R') - R * Q * (E * R') = R * (P * F - Q * E) * R' := by noncomm_ring
      rw [heq, sub_eq_zero.mpr hPQ, mul_zero, zero_mul, Matrix.trace_zero, map_zero, neg_zero]
    change ω.toBil (E * R', F * R') (X', Y') + ω.toBil (E * R', F * R') y = 0
    rw [h1, h2, add_zero]
  have hrkW : ω.sympRank W = Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) := by
    have hcomm : W = Ysub ⊔ Xsub := sup_comm Xsub Ysub
    rw [hcomm, ω.sympRank_sup_of_le_orth (by rwa [← hcomm])]
    exact sympRank_leftMulPairR hk P Q Rsub
  have hrkW_le : ω.sympRank W ≤ ω.sympRank (ω.orth W) := by
    calc ω.sympRank W
        = Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) := hrkW
      _ ≤ Module.finrank K (LinearMap.range (frobeniusOmegaForm hk E F Rsub)) := hRank_le
      _ = ω.sympRank W' := (sympRank_rightMulPairR hk E F Rsub).symm
      _ ≤ ω.sympRank (ω.orth W) := ω.sympRank_mono hW'W
  have h2W := ω.two_mul_finrank_le_of_sympRank_le_orth W hrkW_le
  have hdimM : Module.finrank K
      (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) × Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) =
      2 * Module.finrank K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) := by
    rw [Module.finrank_prod]; omega
  have hW_le : Module.finrank K W ≤ Module.finrank K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) := by
    omega
  have hleft_inj : Function.Injective (leftMulPairR P Q Rsub) := by
    intro R₁ R₂ h
    have h1 : R₁.1 * P = R₂.1 * P := congrArg Prod.fst h
    have h2 := congrArg (· * P⁻¹) h1
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_inv, Matrix.mul_one] at h2
    exact Subtype.ext h2
  have hdimY : Module.finrank K Ysub = Module.finrank K Rsub :=
    (LinearEquiv.ofInjective (leftMulPairR P Q Rsub) hleft_inj).finrank_eq.symm
  have hdimR := finrank_frobTraceOrth_add hk Zsub
  let kerPhi : Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) ×
                            Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) :=
    { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
      add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
        change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
        rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
      smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
        change (c • p).1 * F - (c • p).2 * E = 0
        rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
          hp.2, smul_zero]⟩ }
  have hinf_le : Xsub ⊓ Ysub ≤ kerPhi := by
    rintro p ⟨hpX, ⟨⟨R, hR⟩, rfl⟩⟩
    refine ⟨hpX, ?_⟩
    change R * P * F - R * Q * E = 0
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hPQ, sub_self]
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq Xsub Ysub
  have hinf_ge : Module.finrank K kerPhi ≤ Module.finrank K (↥(Xsub ⊓ Ysub)) := by
    have hdimR' : Module.finrank K Rsub + Module.finrank K Zsub =
        Module.finrank K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) := hdimR
    have hPhi_dim' : Module.finrank K kerPhi + Module.finrank K Zsub = Module.finrank K Xsub := hPhi_dim
    change Module.finrank K W + Module.finrank K (↥(Xsub ⊓ Ysub)) =
      Module.finrank K Xsub + Module.finrank K Ysub at hmod
    omega
  have hinf_eq : Xsub ⊓ Ysub = kerPhi :=
    Submodule.eq_of_le_of_finrank_eq hinf_le (le_antisymm (Submodule.finrank_mono hinf_le) hinf_ge)
  have hXY_in : (X, Y) ∈ Xsub ⊓ Ysub := by rw [hinf_eq]; exact ⟨⟨hX, hY⟩, hker⟩
  rcases hXY_in.2 with ⟨⟨R, hR⟩, hEq⟩
  have hXP : R * P = X := congrArg Prod.fst hEq
  have hYQ : R * Q = Y := congrArg Prod.snd hEq
  have hR_eq : X * P⁻¹ = R := by
    rw [← hXP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hP_inv, Matrix.mul_one]
  exact ⟨hR_eq ▸ hR, R, hR, hXP.symm, hYQ.symm⟩

/-- **Exact `R_k`-Trace Vanishing & One-Row Nilpotency:** Because `Z_R` is an `R_k`-submodule and
`topCoeff` is Frobenius-nondegenerate, any `R ∈ frobTraceOrth Z_R` has `(R * Z).trace = 0` in ALL
degrees of `R_k`! Consequently, for any one-row `X ∈ X_R` with `R = X * P⁻¹ ∈ Z_R⊥` and
`P_{ii} = 1`, we get `R.trace = 0`, `R α α = 0`, `R * R = 0`, and `IsUnit (P + lam • X).det` for
EVERY `lam ∈ R_k`! -/
theorem frobenius_one_row_nilpotent {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hN : NestedCompatFamily A B)
    {P X : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hP : P ∈ matSubA_R K A k r) (hP_inv : IsUnit P.det)
    (hP_diag : ∀ i u v, P (i, u) (i, v) = if u = v then 1 else 0)
    (hX : X ∈ matSubX_R K A k r)
    (α : RIdx V r) (hX_row : ∀ β γ, β ≠ α → X β γ = 0)
    (hR_orth : X * P⁻¹ ∈ frobTraceOrth K hk (matSubZ_R K A B r)) :
    (X * P⁻¹).trace = 0 ∧ (X * P⁻¹) α α = 0 ∧ (X * P⁻¹) * (X * P⁻¹) = 0 ∧
    ∀ lam : TruncPoly K k, IsUnit (P + lam • X).det := by
  let R := X * P⁻¹
  have hPsub1_Z : P - 1 ∈ matSubZ_R K A B r := by
    intro β γ t hnot
    by_cases hEq : β.1 = γ.1
    · rcases β with ⟨i, u⟩; rcases γ with ⟨j, v⟩
      dsimp only at hEq; subst hEq
      have hd := hP_diag i u v
      simp only [Matrix.sub_apply, Matrix.one_apply, hd]
      by_cases huv : u = v
      · subst huv; simp
      · have hne : (i, u) ≠ (i, v) := fun h => huv (Prod.mk.inj h).2
        simp [huv, hne]
    · have hnotA : ¬ A β.1 γ.1 := fun hA =>
        hnot ⟨(hN.toCompatFamily.compatible t).left_sub_cRel hA, hEq⟩
      have hP0 : P β γ = 0 := hP β γ hnotA
      have h10 : (1 : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) β γ = 0 :=
        Matrix.one_apply_ne (fun h => hEq (congrArg Prod.fst h))
      simp [hP0, h10]
  -- By Frobenius nondegeneracy and `R_k`-invariance of `Z_R`, `(R * (P - 1)).trace = 0` in `R_k`!
  have hRP1_tr : (R * (P - 1)).trace = 0 := by
    apply TruncPoly.topCoeff_mul_nondeg hk
    intro s
    have hsmul : s • (P - 1) ∈ matSubZ_R K A B r := nested_Z_R_smul hN s hPsub1_Z
    have h1 := hR_orth (s • (P - 1)) hsmul
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_comm] at h1
    exact h1
  have hX_tr : X.trace = 0 := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.sum_eq_zero fun β _ => hX β β (fun h => h.2 rfl)
  have hR_tr : R.trace = 0 := by
    have h1 : R = X - R * (P - 1) := by
      dsimp only [R]
      rw [mul_sub, mul_one, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_inv, Matrix.mul_one]
      abel
    rw [h1, Matrix.trace_sub, hX_tr, hRP1_tr, sub_self]
  have hR_row : ∀ β γ, β ≠ α → R β γ = 0 := fun β γ hβα => by
    dsimp only [R]; rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun δ _ => by rw [hX_row β δ hβα, zero_mul]
  have hR_aa : R α α = 0 := by
    simp only [Matrix.trace, Matrix.diag] at hR_tr
    rw [Finset.sum_eq_single α] at hR_tr
    · exact hR_tr
    · intro β _ hβα; exact hR_row β β hβα
    · intro h; exact (h (Finset.mem_univ α)).elim
  have hR_sq : R * R = 0 := by
    apply Matrix.ext
    intro β γ
    rw [Matrix.mul_apply]
    by_cases hβα : β = α
    · subst hβα
      refine Finset.sum_eq_zero fun δ _ => ?_
      by_cases hδα : δ = β
      · subst hδα; rw [hR_aa, zero_mul]
      · rw [hR_row δ γ hδα, mul_zero]
    · exact Finset.sum_eq_zero fun δ _ => by rw [hR_row β δ hβα, zero_mul]
  refine ⟨hR_tr, hR_aa, hR_sq, fun lam => ?_⟩
  have hunit : (1 + lam • R) * (1 - lam • R) = 1 := by
    have h1 : (1 + lam • R) * (1 - lam • R) = 1 - (lam * lam) • (R * R) := by
      rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul,
        one_mul, Matrix.mul_smul, smul_smul]
      abel
    rw [h1, hR_sq, smul_zero, sub_zero]
  have hfac_inv : IsUnit (1 + lam • R).det := by
    have hdet := congrArg Matrix.det hunit
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact ⟨⟨(1 + lam • R).det, (1 - lam • R).det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
  have hP_fac : P + lam • X = (1 + lam • R) * P := by
    rw [add_mul, one_mul, smul_mul_assoc]
    dsimp only [R]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_inv, Matrix.mul_one]
  rw [hP_fac, Matrix.det_mul]
  exact hfac_inv.mul hP_inv

/-- **Section 5.4 Contradiction over `R_k`:** Over an infinite field `K`, if `(E, F) ∈ A_R × B_R`
satisfies the Theorem B hypotheses (`frobenius_lemma53`), has a normalised solution `(P₀, Q₀)`
(`P₀_{ii} = 1`), and every row `α` admits a one-row kernel solution `(X^α, Y^α)` with nonzero
degree-0 component, then `False` (ruling out any such minimal counterexample over `R_k`)! -/
theorem frobenius_contradiction [Infinite K] [Nonempty V] (hk : 0 < k) (hr : 0 < r)
    {A : V → V → Prop} {B : Fin k → V → V → Prop} (hN : NestedCompatFamily A B)
    {E F P₀ Q₀ : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hE : E ∈ matSubA_R K A k r) (hF : F ∈ matSubB_R K B r)
    (hP₀ : P₀ ∈ matSubA_R K A k r) (hQ₀ : Q₀ ∈ matSubB_R K B r)
    (hPQ₀ : P₀ * F = Q₀ * E) (hP₀_inv : IsUnit P₀.det)
    (hP₀_diag : ∀ i u v, P₀ (i, u) (i, v) = if u = v then 1 else 0)
    (hPhi_dim :
      let Xsub := (matSubX_R K A k r).prod (matSubY_R K B r)
      let kerPhi : Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) ×
                                Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p).1 * F - (c • p).2 * E = 0
            rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
              hp.2, smul_zero]⟩ }
      Module.finrank K kerPhi + Module.finrank K (matSubZ_R K A B r) = Module.finrank K Xsub)
    (hE4 : ∀ P Q : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k),
      P ∈ matSubA_R K A k r → Q ∈ matSubB_R K B r →
      let Rsub := frobTraceOrth K hk (matSubZ_R K A B r)
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) ≤
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk E F Rsub)))
    (Xr Yr : RIdx V r → Matrix (RIdx V r) (RIdx V r) (TruncPoly K k))
    (hXr_supp : ∀ α, Xr α ∈ matSubX_R K A k r)
    (hYr_supp : ∀ α, Yr α ∈ matSubY_R K B r)
    (hXYr_ker : ∀ α, Xr α * F - Yr α * E = 0)
    (hXr_row : ∀ α β γ, β ≠ α → Xr α β γ = 0)
    (hXr_deg0 : ∀ α, ∃ γ : RIdx V r, (Xr α α γ).coeff ⟨0, hk⟩ ≠ 0) :
    False := by
  classical
  -- Choose `z₀ : RIdx V r → K` so that `(Xr α *ᵥ (scalarHom ∘ z₀)) α` has nonzero degree-0 coeff!
  let linPoly (α : RIdx V r) : MvPolynomial (RIdx V r) K :=
    ∑ γ : RIdx V r, MvPolynomial.C ((Xr α α γ).coeff ⟨0, hk⟩) * MvPolynomial.X γ
  have hlin_ne : ∀ α : RIdx V r, linPoly α ≠ 0 := fun α h0 => by
    obtain ⟨γ₀, hγ₀⟩ := hXr_deg0 α
    have hev := congrArg (MvPolynomial.eval (Pi.single γ₀ (1 : K))) h0
    simp only [linPoly, map_zero, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at hev
    exact hγ₀ hev
  obtain ⟨z₀, hz₀⟩ := mvPolynomial_exists_eval_ne_zero
    (∏ α : RIdx V r, linPoly α) (prod_ne_zero_of_ne_zero fun α _ => hlin_ne α)
  let z : RIdx V r → TruncPoly K k := fun γ => TruncPoly.scalarHom (z₀ γ)
  have hz_unit : ∀ α : RIdx V r, IsUnit ((Xr α *ᵥ z) α) := by
    intro α
    rw [TruncPoly.isUnit_iff_coeff_zero_ne_zero hk]
    rw [map_prod] at hz₀
    have hα := (Finset.prod_ne_zero_iff.mp hz₀) α (Finset.mem_univ α)
    have hcoeff0 : ((Xr α *ᵥ z) α).coeff ⟨0, hk⟩ = ∑ γ : RIdx V r, (Xr α α γ).coeff ⟨0, hk⟩ * z₀ γ := by
      simp only [Matrix.mulVec, dotProduct, z]
      rw [TruncPoly.sum_coeff]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [TruncPoly.mul_coeff_eq_sum_pair]
      rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
      · rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k)]
        · simp [TruncPoly.scalarHom]
        · intro v _ hv
          have hv0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
          simp [hv0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro u _ hu
        have hu0 : u.val ≠ 0 := fun h => hu (Fin.ext h)
        exact Finset.sum_eq_zero fun v _ => by simp [hu0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hcoeff0]
    simpa [linPoly] using hα
  -- Inductively zero out every coordinate of `P_t *ᵥ z` using `frobenius_lemma53` + `frobenius_one_row_nilpotent`!
  let m := Fintype.card (RIdx V r)
  let e : RIdx V r ≃ Fin m := Fintype.equivFin (RIdx V r)
  have hzero_ind : ∀ t : ℕ, t ≤ m →
      ∃ P Q : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k),
        P ∈ matSubA_R K A k r ∧ Q ∈ matSubB_R K B r ∧
        P * F = Q * E ∧ IsUnit P.det ∧
        (∀ i u v, P (i, u) (i, v) = if u = v then 1 else 0) ∧
        ∀ j : Fin m, j.val < t → (P *ᵥ z) (e.symm j) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      exact ⟨P₀, Q₀, hP₀, hQ₀, hPQ₀, hP₀_inv, hP₀_diag, fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    | succ t ih =>
      intro ht
      obtain ⟨P, Q, hP, hQ, hPQ, hP_inv, hP_diag, hzeros⟩ := ih (Nat.le_of_succ_le ht)
      let jt : Fin m := ⟨t, ht⟩
      let αt : RIdx V r := e.symm jt
      have hR_orth := (frobenius_lemma53 hk hN hE hF hP hQ hPQ hP_inv hPhi_dim (hE4 P Q hP hQ)
        (hXr_supp αt) (hYr_supp αt) (hXYr_ker αt)).1
      have hnilp := frobenius_one_row_nilpotent hk hN hP hP_inv hP_diag (hXr_supp αt) αt
        (hXr_row αt) hR_orth
      obtain ⟨u, hu⟩ := hz_unit αt
      let lam : TruncPoly K k := -((P *ᵥ z) αt) * ↑u⁻¹
      refine ⟨P + lam • Xr αt, Q + lam • Yr αt,
        Submodule.add_mem _ hP (fun β γ h => by
          change lam * Xr αt β γ = 0; rw [hXr_supp αt β γ (fun h' => h h'.1), mul_zero]),
        Submodule.add_mem _ hQ (fun β γ s h => by
          have h1 : lam • Yr αt ∈ matSubY_R K B r := by
            intro β' γ' s' hnot'
            change (lam * Yr αt β' γ').coeff s' = 0
            rw [TruncPoly.mul_coeff_eq_sum_pair]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            split_ifs with hab
            · have hble : b ≤ s' := Fin.le_iff_val_le_val.mpr (by omega)
              have hnotb : ¬ OffDiag (B b) β'.1 γ'.1 := fun ⟨hb, hne⟩ =>
                hnot' ⟨hN.mono b s' hble β'.1 γ'.1 hb, hne⟩
              rw [hYr_supp αt β' γ' b hnotb, mul_zero]
            · rfl
          exact h1 β γ s (fun h' => h h'.1)),
        ?_, hnilp.2.2.2 lam, ?_, ?_⟩
      · have h1 : (P + lam • Xr αt) * F - (Q + lam • Yr αt) * E =
            (P * F - Q * E) + lam • (Xr αt * F - Yr αt * E) := by
          rw [add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub]; abel
        rw [sub_eq_zero.mpr hPQ, hXYr_ker αt, smul_zero, add_zero] at h1
        exact sub_eq_zero.mp h1
      · intro i u' v'
        simp only [Matrix.add_apply, Matrix.smul_apply]
        rw [hXr_supp αt (i, u') (i, v') (fun h => h.2 rfl), smul_zero, add_zero]
        exact hP_diag i u' v'
      · intro j hj
        by_cases hjeq : j = jt
        · subst hjeq
          have hcalc : ((P + lam • Xr αt) *ᵥ z) αt = (P *ᵥ z) αt + lam * (Xr αt *ᵥ z) αt := by
            simp [Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [hcalc]
          dsimp only [lam]
          rw [mul_assoc, ← hu, Units.inv_mul, mul_one, add_neg_cancel]
        · have hlt : j.val < t := by
            have : j.val ≠ t := fun h => hjeq (Fin.ext h)
            omega
          have hne_α : e.symm j ≠ αt := fun h => hjeq (e.symm.injective h)
          have hX0 : (Xr αt *ᵥ z) (e.symm j) = 0 := by
            simp only [Matrix.mulVec, dotProduct]
            exact Finset.sum_eq_zero fun γ _ => by rw [hXr_row αt (e.symm j) γ hne_α, zero_mul]
          have hcalc : ((P + lam • Xr αt) *ᵥ z) (e.symm j) =
              (P *ᵥ z) (e.symm j) + lam * (Xr αt *ᵥ z) (e.symm j) := by
            simp [Matrix.add_mulVec, Matrix.smul_mulVec]
          rw [hcalc, hzeros j hlt, hX0, mul_zero, add_zero]
  obtain ⟨Pm, _, _, _, _, hPm_inv, _, hPm_zero⟩ := hzero_ind m le_rfl
  have hPmz : Pm *ᵥ z = 0 := by
    funext α
    have := hPm_zero (e α) (e α).isLt
    rwa [e.symm_apply_apply] at this
  have hz_zero : z = 0 := by
    have h1 := congrArg (Pm⁻¹ *ᵥ ·) hPmz
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hPm_inv, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact h1
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let α₀ : RIdx V r := (v₀, ⟨0, hr⟩)
  have hunit0 := hz_unit α₀
  rw [hz_zero, Matrix.mulVec_zero] at hunit0
  have h0ne := (TruncPoly.isUnit_iff_coeff_zero_ne_zero hk 0).mp hunit0
  exact h0ne rfl

/-! ### Part 4: Concrete Satisfiable Instance of Theorem B (`k = 2` over `ℚ`) -/

/-- Non-trivial positive-kernel witness for Theorem B (`V = Fin 2`, `k = 2`, `r = 1` over
`TruncPoly ℚ 2`): with strictly nested `A(i, j) ↔ i ≤ j`, `B_0(i, j) ↔ i = j`, `B_1(i, j) ↔ i ≤ j`,
`N = Matrix.single (0, 0) (1, 0) ε`, `E = 1`, `F = 1 + N`, `P = 1 + N`, `Q = 1 + N + N`, and
nonzero kernel element `(X, Y) = (N, N) ∈ ker Φ_R` (`X ≠ 0`), EVERY hypothesis of
`frobenius_lemma53` (including `hPhi_dim` and `hRank_le`) holds and directly invoking
`frobenius_lemma53` yields `X * P⁻¹ ∈ frobTraceOrth ℚ _ (matSubZ_R ℚ A B 1)` together with
`R ∈ frobTraceOrth ℚ _ (matSubZ_R ℚ A B 1)` satisfying `X = R * P ∧ Y = R * Q`. -/
theorem frobenius_concrete_instance :
    let A : Fin 2 → Fin 2 → Prop := fun i j => i ≤ j
    let B : Fin 2 → Fin 2 → Fin 2 → Prop := fun t i j => if t = 0 then i = j else i ≤ j
    NestedCompatFamily A B ∧
    ∃ (E F P Q X Y : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)),
      E ∈ matSubA_R ℚ A 2 1 ∧ F ∈ matSubB_R ℚ B 1 ∧
      P ∈ matSubA_R ℚ A 2 1 ∧ Q ∈ matSubB_R ℚ B 1 ∧
      P * F = Q * E ∧ IsUnit P.det ∧
      (let Xsub : Submodule ℚ (Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) ×
                               Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) :=
         (matSubX_R ℚ A 2 1).prod (matSubY_R ℚ B 1)
       let kerPhi : Submodule ℚ (Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) ×
                                 Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) :=
         { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
           add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
             change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
             rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
           zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
           smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
             change (c • p).1 * F - (c • p).2 * E = 0
             rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
               hp.2, smul_zero]⟩ }
       Module.finrank ℚ kerPhi + Module.finrank ℚ (matSubZ_R ℚ A B 1) = Module.finrank ℚ Xsub) ∧
      (let Rsub := frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1)
       Module.finrank ℚ (LinearMap.range (frobeniusOmegaForm (by omega : 0 < 2) P Q Rsub)) ≤
       Module.finrank ℚ (LinearMap.range (frobeniusOmegaForm (by omega : 0 < 2) E F Rsub))) ∧
      X ∈ matSubX_R ℚ A 2 1 ∧ Y ∈ matSubY_R ℚ B 1 ∧
      X * F - Y * E = 0 ∧ X ≠ 0 ∧
      X * P⁻¹ ∈ frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1) ∧
      ∃ R ∈ frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1), X = R * P ∧ Y = R * Q := by
  intro A B
  have hN : NestedCompatFamily A B :=
    ⟨⟨fun _ => le_rfl,
      fun t i => by dsimp only [B]; split_ifs <;> simp,
      fun t i j hA hB => by
        dsimp only [B] at hB
        split_ifs at hB
        · exact hB.symm
        · exact le_antisymm hA hB⟩,
     fun t₁ t₂ hle i j hB => by
       by_cases h1 : t₁ = 0 <;> by_cases h2 : t₂ = 0
       · simp only [B, h1, h2, ite_true] at hB ⊢; exact hB
       · simp only [B, h1, h2, ite_true, ite_false] at hB ⊢; exact le_of_eq hB
       · subst h2; exact (h1 (Fin.le_zero_iff.mp hle)).elim
       · simp only [B, h1, h2, ite_false] at hB ⊢; exact hB⟩
  let eps : TruncPoly ℚ 2 := ⟨fun t => if t.val = 1 then 1 else 0⟩
  let N : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) :=
    Matrix.single (0, 0) (1, 0) eps
  let E : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) := 1
  let F : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) := 1 + N
  let P : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) := 1 + N
  let Q : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) := 1 + N + N
  let X : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) := N
  let Y : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) := N
  have hN_sq : N * N = 0 := by
    apply Matrix.ext
    intro α β
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases hγ : (1, 0) = γ
    · subst hγ; simp [N, Matrix.single]
    · simp [N, Matrix.single, hγ]
  have hE : E ∈ matSubA_R ℚ A 2 1 := by
    intro α β hnot
    by_cases hEq : α = β
    · subst hEq; exact (hnot le_rfl).elim
    · exact Matrix.one_apply_ne hEq
  have h1_B : (1 : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) ∈ matSubB_R ℚ B 1 := by
    intro α β t hnot
    by_cases hEq : α = β
    · subst hEq; exact (hnot (hN.toCompatFamily.reflB t α.1)).elim
    · rw [Matrix.one_apply_ne hEq, TruncPoly.zero_coeff]
  have hN_X : N ∈ matSubX_R ℚ A 2 1 := by
    intro α β hnot
    by_cases h : (0, 0) = α ∧ (1, 0) = β
    · rcases h with ⟨rfl, rfl⟩
      exact (hnot ⟨by decide, by decide⟩).elim
    · simp [N, Matrix.single, h]
  have hN_Y : N ∈ matSubY_R ℚ B 1 := by
    intro α β t hnot
    by_cases h : (0, 0) = α ∧ (1, 0) = β
    · rcases h with ⟨rfl, rfl⟩
      by_cases ht : t = 0
      · subst ht; simp [N, Matrix.single, eps]
      · exact (hnot ⟨by simp [B, ht], by decide⟩).elim
    · simp [N, Matrix.single, h]
  have hN_A : N ∈ matSubA_R ℚ A 2 1 := fun α β h => hN_X α β (fun h' => h h'.1)
  have hN_B : N ∈ matSubB_R ℚ B 1 := fun α β t h => hN_Y α β t (fun h' => h h'.1)
  have hF : F ∈ matSubB_R ℚ B 1 := Submodule.add_mem _ h1_B hN_B
  have hP : P ∈ matSubA_R ℚ A 2 1 := Submodule.add_mem _ hE hN_A
  have hQ : Q ∈ matSubB_R ℚ B 1 := Submodule.add_mem _ (Submodule.add_mem _ h1_B hN_B) hN_B
  have hPQ : P * F = Q * E := by
    simp only [P, F, Q, E, add_mul, mul_add, one_mul, mul_one, hN_sq, add_zero, add_assoc]
  have hP_inv : IsUnit P.det := by
    have hmul : P * (1 - N) = 1 := by
      simp only [P, add_mul, mul_sub, one_mul, mul_one, hN_sq]
      abel
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact ⟨⟨P.det, (1 - N).det, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
  have hker : X * F - Y * E = 0 := by
    simp only [X, Y, F, E, mul_add, mul_one, hN_sq, add_zero, sub_self]
  have hX_ne : X ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) =>
      (M (0, 0) (1, 0)).coeff 1) h0
    simp [X, N, Matrix.single, eps] at h1
  have hB_le : ∀ (t : Fin 2) (i j : Fin 2), B t i j → i ≤ j := by
    intro t i j hB
    dsimp only [B] at hB
    split_ifs at hB
    · exact le_of_eq hB
    · exact hB
  have hC_le : ∀ (t : Fin 2) (i j : Fin 2), CRel A (B t) i j → i ≤ j := by
    rintro t i j (⟨γ, h1, h2⟩ | ⟨γ, h1, h2⟩)
    · exact le_trans h1 (hB_le t γ j h2)
    · exact le_trans (hB_le t i γ h1) h2
  have hPhi_dim :
      let Xsub : Submodule ℚ (Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) ×
                              Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) :=
        (matSubX_R ℚ A 2 1).prod (matSubY_R ℚ B 1)
      let kerPhi : Submodule ℚ (Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) ×
                                Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p).1 * F - (c • p).2 * E = 0
            rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
              hp.2, smul_zero]⟩ }
      Module.finrank ℚ kerPhi + Module.finrank ℚ (matSubZ_R ℚ A B 1) = Module.finrank ℚ Xsub := by
    dsimp only
    let Xsub := (matSubX_R ℚ A 2 1).prod (matSubY_R ℚ B 1)
    let φ : Xsub →ₗ[ℚ] matSubZ_R ℚ A B 1 :=
      { toFun := fun p => ⟨p.1.1 * F - p.1.2 * E,
          Submodule.sub_mem _ (nested_X_mul_B hN p.2.1 hF) (nested_Y_mul_A hN p.2.2 hE)⟩
        map_add' := fun p₁ p₂ => Subtype.ext (by
          change (p₁.1.1 + p₂.1.1) * F - (p₁.1.2 + p₂.1.2) * E =
            (p₁.1.1 * F - p₁.1.2 * E) + (p₂.1.1 * F - p₂.1.2 * E)
          rw [add_mul, add_mul, add_sub_add_comm])
        map_smul' := fun c p => Subtype.ext (by
          change (c • p.1.1) * F - (c • p.1.2) * E = c • (p.1.1 * F - p.1.2 * E)
          rw [Matrix.smul_mul, Matrix.smul_mul, ← smul_sub]) }
    have hφ_surj : Function.Surjective φ := by
      intro ⟨Z, hZ⟩
      have hZ_X : Z ∈ matSubX_R ℚ A 2 1 := fun α β hnot => by
        ext t
        exact hZ α β t (fun h => hnot ⟨hC_le t α.1 β.1 h.1, h.2⟩)
      have hZN : Z * N = 0 := by
        apply Matrix.ext
        intro α β
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun γ _ => ?_
        by_cases hγ : (0, 0) = γ
        · subst hγ
          have hnot : ¬ OffDiag A α.1 (0 : Fin 2) := fun ⟨hle, hne⟩ =>
            hne (Fin.le_zero_iff.mp hle)
          rw [hZ_X α (0, 0) hnot, zero_mul]
        · simp [N, Matrix.single, hγ]
      refine ⟨⟨(Z, 0), hZ_X, Submodule.zero_mem _⟩, Subtype.ext ?_⟩
      change Z * F - 0 * E = Z
      dsimp only [F, E]
      rw [mul_add, mul_one, hZN, add_zero, zero_mul, sub_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top] at hrn
    let eK : LinearMap.ker φ ≃ₗ[ℚ]
        ({ carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
           add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
             change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
             rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
           zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
           smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
             change (c • p).1 * F - (c • p).2 * E = 0
             rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
               hp.2, smul_zero]⟩ } : Submodule ℚ _) :=
      { toFun := fun x => ⟨x.1.1, x.1.2, congrArg Subtype.val x.2⟩
        invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext y.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [← eK.finrank_eq, add_comm]
    exact hrn
  have hRank_le :
      let Rsub := frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1)
      Module.finrank ℚ (LinearMap.range (frobeniusOmegaForm (by omega : 0 < 2) P Q Rsub)) ≤
      Module.finrank ℚ (LinearMap.range (frobeniusOmegaForm (by omega : 0 < 2) E F Rsub)) := by
    dsimp only
    let Rsub := frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1)
    have hOm : frobeniusOmegaForm (by omega : 0 < 2) P Q Rsub =
        frobeniusOmegaForm (by omega : 0 < 2) E F Rsub := by
      refine LinearMap.ext fun R₁ => LinearMap.ext fun R₂ => ?_
      change TruncPoly.topCoeff (by omega : 0 < 2) (R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P).trace =
        TruncPoly.topCoeff (by omega : 0 < 2) (R₁.1 * E * R₂.1 * F - R₁.1 * F * R₂.1 * E).trace
      have hmat : R₁.1 * P * R₂.1 * Q - R₁.1 * Q * R₂.1 * P =
          R₁.1 * E * R₂.1 * F - R₁.1 * F * R₂.1 * E := by
        dsimp only [P, Q, E, F]; noncomm_ring
      rw [hmat]
    rw [hOm]
  have hThmB := frobenius_lemma53 (r := 1) (by omega : 0 < 2) hN hE hF hP hQ hPQ hP_inv
    hPhi_dim hRank_le hN_X hN_Y hker
  exact ⟨hN, E, F, P, Q, X, Y, hE, hF, hP, hQ, hPQ, hP_inv, hPhi_dim, hRank_le,
    hN_X, hN_Y, hker, hX_ne, hThmB.1, hThmB.2⟩

end NestedFrobenius

end LeanCH.CFZ

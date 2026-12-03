import checkpoints.compromise_eleven_20261201.el_FlagLocal
import checkpoints.compromise_eleven_20261201.el_Top
import checkpoints.compromise_generic_20261201.cg_FlagExtension

namespace CH.CompromiseEleven.Flags
open Finset CH.CompromiseSeven

variable {V : Type*} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]

def mode (u v : V) : Nat := if adj u v then 1 else if adj v u then 2 else 0

/-- Sum the score over a monochromatic set using only its incoming and outgoing arc counts. -/
theorem block_effect (di : ∀ x y, adj x y → ¬ adj y x) (w : Weights) (a c : Nat)
    (u : V) (S : Finset V) :
    (∑ v ∈ S, effect w a c (mode adj u v)) =
      (S.card : ℤ)*colourRate w c + ((outN adj u ∩ S).card : ℤ)*headRate w a c +
        ((inN adj u ∩ S).card : ℤ)*parentRate w a c := by
  classical
  have point (v : V) : effect w a c (mode adj u v) =
      colourRate w c + (if v ∈ outN adj u then headRate w a c else 0) +
        (if v ∈ inN adj u then parentRate w a c else 0) := by
    by_cases h : adj u v
    · simp [effect, mode, h, di u v h]
    · by_cases p : adj v u <;> simp [effect,mode,h,p]
  simp_rw [point, sum_add_distrib, ← sum_filter]
  have out : S.filter (fun v => v ∈ outN adj u) = outN adj u ∩ S := by ext; simp [and_comm]
  have inc : S.filter (fun v => v ∈ inN adj u) = inN adj u ∩ S := by ext; simp [and_comm]
  simp only [out,inc,sum_const,nsmul_eq_mul]

/-- Four classes of neighbours in a sample population. The class and incidence bounds
are exactly the affine tests used by the integer certificates. -/
theorem combined_bound (w : Weights) (rho a : ℕ) (ha : a ≤ 3)
    (h₀ h₁ h₂ h₃ p₀ p₁ p₂ p₃ : ℤ)
    (out : h₀+h₁+h₂+h₃ = if a = 3 then 10 else 11)
    (inc : p₀+p₁+p₂+p₃ ≤ if a = 0 then 12 else 13)
    (ret : a = 1 → 3*(p₀+p₁+p₂)+2*h₀ ≤ 23)
    (growth : a = 0 → 3*p₀-2*(h₁+h₂) ≤ 1)
    (pos : a = 1 → 1 ≤ h₀) :
    constant rho a w + (11*colourRate w 0 + h₀*headRate w a 0 + p₀*parentRate w a 0) +
      ((rho : ℤ)*colourRate w 1 + h₁*headRate w a 1 + p₁*parentRate w a 1) +
      ((9-(rho : ℤ))*colourRate w 2 + h₂*headRate w a 2 + p₂*parentRate w a 2) +
      (12*colourRate w 3 + h₃*headRate w a 3 + p₃*parentRate w a 3) ≤ 0 := by
  have i : 0 ≤ (w.inCap : ℤ) := by positivity
  have r : 0 ≤ (w.returnCost : ℤ) := by positivity
  have g : 0 ≤ (w.rowGrowth : ℤ) := by positivity
  have z : 0 ≤ (w.positiveReturn : ℤ) := by positivity
  interval_cases a <;> norm_num [constant, colourRate, headRate, parentRate] at out inc ret growth pos ⊢
  · nlinarith only [congrArg (fun x : ℤ => x*w.outEq) out, mul_nonneg (sub_nonneg.mpr inc) i,
      mul_nonneg (sub_nonneg.mpr growth) g]
  · nlinarith only [congrArg (fun x : ℤ => x*w.outEq) out, mul_nonneg (sub_nonneg.mpr inc) i,
      mul_nonneg (sub_nonneg.mpr ret) r, mul_nonneg (sub_nonneg.mpr pos) z]
  all_goals nlinarith only [congrArg (fun x : ℤ => x*w.outEq) out, mul_nonneg (sub_nonneg.mpr inc) i]

end CH.CompromiseEleven.Flags

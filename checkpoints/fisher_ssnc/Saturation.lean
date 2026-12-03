import checkpoints.fisher_ssnc.Fisher
import checkpoints.fisher_ssnc.SullivanBridge

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual
open LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.BRsub
open Classical
noncomputable section

/-- In the repository's saturated 3-free host both directions of every missing
pair are exact second neighbors. -/
theorem second_iff_missing_of_sat {D : CH.Digraph} {V : Finset ℕ}
    (hf : QFree D V 3) (sat : Sat 3 D V) (u z : V) :
    Second (fun x y : V => D x y = true) u z ↔ Missing (fun x y : V => D x y = true) u z := by
  constructor
  · rintro ⟨hne, hn, y, a, b⟩
    exact ⟨hne, hn, fun e => hf u 3 (by decide) (by decide)
      (.step y.2 a (.step z.2 b (.step u.2 e (.refl _))))⟩
  · rintro ⟨hne, hn, rev⟩
    have hb := sat u u.2 z z.2 rev
    have h1 : z.val ∉ ball D V u 1 := by
      intro h
      exact ((mem_ball_one u.2).mp h).elim (fun e => hne (Subtype.ext e.symm))
        (fun a => hn (mem_outN.mp a).2)
    have h := (mem_second_shell u.2).mp (mem_sdiff.mpr ⟨hb,h1⟩)
    obtain ⟨y, hy, a, b⟩ := h.2.2.2
    exact ⟨hne, hn, ⟨y,hy⟩, a, b⟩

variable {I : Type*} [Fintype I]

theorem missing_weight {A : I → I → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (p : I → ℝ) (z : I) :
    weight p (fun u => Missing A u z) + weight p (A z) + weight p (fun u => A u z) +
      p z = ∑ u, p u := by
  have partition (u : I) : p u * bit (Missing A u z) + p u * bit (A z u) +
      p u * bit (A u z) + (if u = z then p u else 0) = p u := by
    by_cases he : u = z
    · subst u
      have hn : ¬ A z z := fun e => ori _ _ e e
      simp [Missing, bit, hn]
    · by_cases e : A z u
      · simp [Missing, bit, e, ori _ _ e, he]
      · by_cases f : A u z <;> simp [Missing, bit, e, f, he]
  simpa [weight, sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun u _ => partition u)

/-- With symmetric second neighborhoods the two column LPs use only one-hop costs. -/
theorem saturated_columns {A : I → I → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (sat : ∀ u v, Second A u v ↔ Missing A u v) {p : I → ℝ} (hp : p ∈ simplex) (z : I) :
    col (payoffEntry A 0) p z = 1 - (p z + weight p (A z) + 2 * weight p (fun u => A u z)) ∧
    col (payoffEntry A 1) p z = 1 - (p z + 3 * weight p (fun u => A u z)) := by
  have h := missing_weight ori p z
  rw [hp.2] at h
  have he : weight p (fun u => Second A u z) = weight p (fun u => Missing A u z) := by
    simp only [weight, sat]
  constructor <;> rw [col_entry, he] <;> linarith only [h]

/-- The two one-hop costs have the same energy at every vector. -/
theorem same_saturated_energy (A : I → I → Prop) (p : I → ℝ) :
    (∑ z, p z * (p z + weight p (A z) + 2 * weight p (fun u => A u z))) =
      ∑ z, p z * (p z + 3 * weight p (fun u => A u z)) := by
  have h := self_skew A p univ
  change (∑ z, p z * (∑ v, p v * (bit (A z v) - bit (A v z)))) = 0 at h
  simp only [mul_sub, sum_sub_distrib] at h
  have h' : (∑ z, p z * weight p (A z)) = ∑ z, p z * weight p (fun u => A u z) := sub_eq_zero.mp h
  simp only [mul_add, sum_add_distrib, mul_left_comm (p _) (2:ℝ),
    mul_left_comm (p _) (3:ℝ), ← mul_sum]
  linarith only [h']

/-- At a maximizing symmetric Nash point the largest load is attained throughout
the support. Its feasibility is equivalent to one supported vertex whose incoming
mass is at most its missing mass. -/
theorem payoff_nash_feasible_iff {A : I → I → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ}
    (upper : ∀ z, p z + weight p (A z) + 2 * weight p (fun u => A u z) ≤ v)
    (tight : ∀ z, 0 < p z → p z + weight p (A z) + 2 * weight p (fun u => A u z) = v) :
    (∀ z, p z + weight p (A z) + 2 * weight p (fun u => A u z) ≤ 1) ↔
    ∃ z, 0 < p z ∧ weight p (fun u => A u z) ≤ weight p (fun u => Missing A u z) := by
  have part (z : I) := missing_weight ori p z
  constructor
  · intro feasible
    have pos : ∃ z, 0 < p z := by
      by_contra! h
      have hzero (z : I) : p z = 0 := le_antisymm (h z) (hp.1 z)
      have sumzero := hp.2
      simp [hzero] at sumzero
    obtain ⟨z,hz⟩ := pos
    refine ⟨z,hz,?_⟩
    linarith only [part z, hp.2, feasible z]
  · rintro ⟨z,hz,hm⟩ i
    linarith only [part z, hp.2, tight z hz, upper i, hm]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.second_iff_missing_of_sat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.second_iff_missing_of_sat

/-- info: 'LeanCH.Fisher.missing_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.missing_weight

/-- info: 'LeanCH.Fisher.saturated_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.saturated_columns

/-- info: 'LeanCH.Fisher.same_saturated_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.same_saturated_energy

/-- info: 'LeanCH.Fisher.payoff_nash_feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.payoff_nash_feasible_iff

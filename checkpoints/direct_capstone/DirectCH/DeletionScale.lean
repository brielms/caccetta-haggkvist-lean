import checkpoints.direct_capstone.DirectCH.StrictOrder
import checkpoints.direct_capstone.DirectCH.SeymourReach

/-! # A multiplicative price for carrying losses through vertex deletions -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Peel
open Filter Topology

variable {V : Type} [Fintype V] {D : V → V → Prop} [DecidableRel D]

def fee (D : V → V → Prop) [DecidableRel D] (t : ℝ) (i : V) :=
  1 / (1 + 3 * t) ^ (outN D i).card

def energy (D : V → V → Prop) [DecidableRel D] (t : ℝ) :=
  (1 + t) ^ Fintype.card V * ∑ i, fee D t i

private lemma upper (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ n ≤ 1 + n * t * (1 + t) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have mono : (1 + t) ^ k ≤ (1 + t) ^ (k + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left mono ht, pow_succ (1 + t) k,
      mul_le_mul_of_nonneg_left mono (show 0 ≤ (k:ℝ) * t by positivity)]

private lemma choose_rate (n r : ℕ) (small : n < 3 * r) {ε : ℝ} (ep : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < ε ∧ (1 + t) ^ n < (1 + 3 * t) ^ r := by
  have st : (n:ℝ) < 3 * r := by exact_mod_cast small
  have c : Continuous (fun t : ℝ => (n : ℝ) * (1 + t) ^ n) := by fun_prop
  have lim : Tendsto (fun t : ℝ => (n : ℝ) * (1 + t) ^ n) (𝓝[>] 0) (𝓝 (n : ℝ)) := by
    simpa [ContinuousWithinAt] using (c.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi (0 : ℝ))
  obtain ⟨t,h1,h2,h3⟩ := ((eventually_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ep)).and
      (lim.eventually (gt_mem_nhds st)))).exists
  change 0 < t at h1
  refine ⟨t,h1,h2,lt_of_le_of_lt (upper n h1.le) ?_⟩
  have h := one_add_mul_le_pow (show (-2:ℝ) ≤ 3 * t by linarith) r
  linarith [mul_lt_mul_of_pos_right h3 h1]

/-- Take independent copies. Every row and the order are multiplied
by the same integer, while the energy decays exponentially. -/
theorem start (bad : ¬ CaccettaHaggkvistFixedQ 3) {ε : ℝ} (ep : 0 < ε) :
    ∃ (t : ℝ) (_ : 0 < t) (_ : t < ε) (X : Type) (_ : Fintype X) (_ : Nonempty X)
      (E : X → X → Prop) (_ : DecidableRel E), IsQFree E 3 ∧ energy E t < 1 := by
  obtain ⟨U,_,_,_,G,_,r,g⟩ := Masked.obtain_seed bad
  let n := Fintype.card U
  obtain ⟨t,tp,te,lt⟩ := choose_rate n r g.strict ep
  let u := (1 + t) ^ n / (1 + 3 * t) ^ r
  have up : 0 < u := by unfold u; positivity
  have ul : u < 1 := (div_lt_one (by positivity)).mpr lt
  have lim : Tendsto (fun k : ℕ => (n:ℝ) * (k * u ^ k)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one up.le ul).const_mul (n:ℝ)
  obtain ⟨k,hk,low⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))).exists
  let _ : NeZero k := ⟨hk.ne'⟩
  let E (x y : U × Fin k) := G x.1 y.1
  let _ : DecidableRel E := fun x y => inferInstanceAs (Decidable (G x.1 y.1))
  refine ⟨t,tp,te,U × Fin k,inferInstance,inferInstance,E,inferInstance,?_,?_⟩
  · apply isQFree_of_walk_projection (by decide) g.free Prod.fst (fun _ => 0)
    exact fun _ y h => ⟨1,⟨y.1,h,rfl⟩,by decide,by simp⟩
  have d (i : U × Fin k) : (outN E i).card = r * k := by
    have eq : outN E i = outN G i.1 ×ˢ (univ : Finset (Fin k)) := by
      ext j
      simp [mem_outN,E]
    rw [eq,card_product,g.regular,card_univ,Fintype.card_fin]
  apply lt_of_eq_of_lt _ low
  dsimp only [energy,fee,u,n]
  simp only [d,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
    pow_mul,div_pow]
  ring

end Peel

end
end LeanCH.DirectCapstone.SquareLift

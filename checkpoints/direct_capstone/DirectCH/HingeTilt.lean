import checkpoints.direct_capstone.DirectCH.HingeOrientation
import checkpoints.direct_capstone.DirectCH.HingePrime

/-! # Signed prices with a uniform allowance for opposite mass -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.HingePair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w x y : V → ℝ} {t c : ℝ}


/-- For a positive allowance k the p,q entries can have a negative
total. The price of a lower coordinate must fall by twice as much
as the price of an upper coordinate may rise. -/
structure Tilt (D : V → V → Prop) [DecidableRel D] (S T : V → Prop)
    (p q : V → ℝ) (k : ℝ) : Prop where
  nonneg : 0 ≤ k
  mass : 0 < 2 * (∑ i, (p i + q i)) + k
  lp : ∀ i, ¬ S i → 0 ≤ p i
  uq : ∀ i, ¬ T i → 0 ≤ q i
  low : ∀ i, S i → lower D p q i ≤ -2*k
  high : ∀ i, T i → upper D p q i ≤ k

def TiltCover (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ S T : V → Prop, (∀ i, S i ∨ T i) → ∃ p q k, Tilt D S T p q k

theorem SignedCover.tilt (cert : SignedCover D) : TiltCover D := by
  intro S T cover
  obtain ⟨p,q,d⟩ := cert S T cover
  exact ⟨p,q,0,le_rfl,by linarith only [d.mass],d.lp,d.uq,
    fun i h => by simpa using d.low i h,d.high⟩

theorem Tilt.conflict (a : Obstruction D x y c) (live : ∀ i, 0 < x i + y i)
    (large : c < 2 * (3 * ∑ i, x i - 1)) {p q : V → ℝ} {k : ℝ}
    (d : Tilt D (fun i => 0 < x i) (fun i => 0 < y i) p q k) : False := by
  have pay := a.cost live d.lp d.uq
  have cap := sum_le_sum (s := univ) (f := fun i => x i * lower D p q i + y i * upper D p q i)
    (g := fun i => x i * (-2*k) + y i * k) (fun i _ => by
      apply add_le_add
      · rcases (a.nx i).eq_or_lt with z|pos
        · rw [← z,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (d.low i pos) pos.le
      rcases (a.ny i).eq_or_lt with z|pos
      · rw [← z,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (d.high i pos) pos.le)
  have mass := a.mass
  rw [sum_add_distrib] at mass
  have le := pay.trans cap
  conv_rhs at le => rw [sum_add_distrib,← sum_mul,← sum_mul]
  linarith only [le,mul_pos d.mass a.pos,mul_le_mul_of_nonneg_right large.le d.nonneg,
    congrArg (fun z : ℝ => k*z) mass]

theorem TiltCover.exclude (d : TiltCover D) (hf : IsQFree D 2) (child : Children D) :
    ¬Heavy D := by
  rintro ⟨x,y,c,a,large⟩
  have live := a.live hf child.deletions
  obtain ⟨_,_,_,cert⟩ := d (fun i => 0 < x i) (fun i => 0 < y i)
    (fun i => lt_or_lt_of_add_lt_add (by simpa using live i : 0 + 0 < x i + y i))
  exact cert.conflict a live large

theorem Children.reverse (child : Children D) (hf : IsQFree D 2) : Children (revAdj D) := by
  intro S inst small
  exact (reversal (isQFree_subtype hf S)).mpr (child S small)

/-- An ordinary certificate in either direction suffices. The more
flexible bounds need certificates in both directions. -/
def Strategy (D : V → V → Prop) [DecidableRel D] : Prop :=
  SignedCover D ∨ SignedCover (revAdj D) ∨ (TiltCover D ∧ TiltCover (revAdj D))

theorem Strategy.close (d : Strategy D) (hf : IsQFree D 2) (child : Children D) :
    QuadHinge 3 D := by
  rcases d with f|b|⟨f,b⟩
  · exact of_deletions f hf child.deletions
  · exact (reversal hf).mp (of_deletions b (isQFree_revAdj hf) (child.reverse hf).deletions)
  by_contra bad
  exact ((heavy_iff hf).mp bad).elim (f.exclude hf child)
    (b.exclude (isQFree_revAdj hf) (child.reverse hf))

end
end LeanCH.DirectCapstone.HingePair

namespace LeanCH.DirectCapstone
open HingePair TiedNeighborhoods

theorem literal_CH3_of_prime_hinge_strategy
    (supply : ∀ (V : Type) [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
      ∀ D : V → V → Prop, ∀ [DecidableRel D], IsQFree D 3 →
      StronglyConnected D → ShortReturnComplete D 3 → Prime D →
      HingePair.Children D → HingePair.Strategy D) :
    CaccettaHaggkvistFixedQ 3 := by
  apply literal_CH_fixedQ_of_quadHinge le_rfl
  intro n _ D _ hf
  refine of_strong_steps n ?_ (Fin n) (by simp) D hf
  intro V _ _ card _ G _ free strong sat child
  have hf2 : IsQFree G 2 := fun k hk lk => free k hk (by omega)
  by_contra bad
  exact bad ((supply V card G free strong sat (child.prime hf2 bad) child).close hf2 child)

end LeanCH.DirectCapstone

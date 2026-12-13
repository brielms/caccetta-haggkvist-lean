import checkpoints.direct_capstone.DirectCH.NonedgePayment

/-! # Exact uniform game equivalence by nonedge payments in either orientation -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DeletionFrame
open Finset UnitLoads
noncomputable section

open scoped Matrix

open Skew

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {t : ℝ} {n : ℕ}

/-- This hypothesis uses linear feasibility at each rate and parameter.
The orientation may vary with both. -/
def PaidInterval (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
    Pays (game D t) ρ ∨ Pays (game D t)ᵀ ρ

theorem PaidInterval.bounded [Nonempty V] (P : PaidInterval D) : Bounded D := by
  refine ⟨2, by norm_num, ?_⟩
  intro s hs u v pu pv a b
  have pos : 0 < ∑ i, v i := sum_pos (fun i _ => pv i) univ_nonempty
  have rate := inv_mul_cancel₀ pos.ne'
  have bound : -1 * (∑ i, u i) ≤ u ⬝ᵥ (game D s *ᵥ v) := by
    rcases P s hs _ (inv_pos.mpr pos) with L | L
    · exact L.lower rate (fun i => (pv i).le) b (by simp [a])
    have h := L.lower (x := v) (y := u)
      (by rwa [← Skew.mass a b]) (fun i => (pu i).le)
      (by rw [Matrix.vecMul_transpose, a]) (by simp [Matrix.mulVec_transpose, b])
    rwa [Matrix.dotProduct_transpose_mulVec, Skew.mass a b] at h
  rw [opposite a b] at bound
  linarith only [bound]

/-- The test is needed only at completed graphs with all smaller
orders safe and a singularity in the original interpolation. -/
def PaymentThrough (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U],
    2 ≤ Fintype.card U → Fintype.card U ≤ n →
      ∀ (G : U → U → Prop) [DecidableRel G], First G → ShortReturnComplete G 3 →
        Crossing G → PaidInterval G

theorem Safe.payment (safe : Safe n) : PaymentThrough n := by
  intro U _ _ _ many size G _ F _ _ s hs ρ hr
  exact Or.inl (safe.pays size many F.free ⟨hs.1, hs.2.le⟩ hr)

theorem live_many [Nonempty V] (free : IsQFree D 3) (seed : Live D t) :
    2 ≤ Fintype.card V := by
  classical
  by_contra! bad
  obtain ⟨_, w, _, high⟩ := seed
  obtain ⟨i⟩ := ‹Nonempty V›
  have sub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have loop : ¬D i i := fun h => free 1 (by omega) (by omega) i ⟨i, h, rfl⟩
  have z := high i
  rw [Skew.load, outN, inN, sum_filter, sum_filter, Fintype.sum_subsingleton _ i,
    Fintype.sum_subsingleton _ i, Fintype.sum_subsingleton _ i] at z
  simp [loop] at z

theorem PaymentThrough.safe (test : PaymentThrough n) : Safe n := by
  classical
  intro m le f
  have ex : ∃ k, Failure k := ⟨m, f⟩
  obtain ⟨U, _, _, _, size, B, _, hf, s, hs, u, pu, strict⟩ := Nat.find_spec ex
  obtain ⟨G, sub, fg, sat⟩ := exists_shortReturnComplete B hf
  have F : First G := ⟨fg, fun k lt => Nat.find_min ex (lt.trans_eq size)⟩
  have seed : Live G s := by
    refine ⟨hs, u, pu, fun i => (strict i).trans_le ?_⟩
    have fwd : outN B i ⊆ outN G i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
    have bwd : inN B i ⊆ inN G i := fun j hj => mem_inN.mpr (sub j i (mem_inN.mp hj))
    rw [Skew.load, Skew.load]
    exact sub_le_sub (add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg fwd fun j _ _ => (pu j).le) (by linarith [hs.2])) _)
      (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg bwd fun j _ _ => (pu j).le)
        hs.1)) le_rfl
  exact F.not_bounded seed (test U (live_many fg seed)
    (size.trans_le ((Nat.find_min' ex f).trans le)) G F sat (F.crossing seed)).bounded

theorem payment_iff (n : ℕ) : PaymentThrough n ↔ Safe n :=
  ⟨PaymentThrough.safe, Safe.payment⟩

theorem PaymentThrough.excludes (test : PaymentThrough n) : ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, F, sat, t, seed⟩ := Skew.first bad
  exact F.not_bounded seed (test U (live_many F.free seed)
    le G F sat (F.crossing seed)).bounded

end
end LeanCH.DirectCapstone.DeletionFrame

namespace LeanCH.DirectCapstone
open DeletionFrame

theorem literal_CH3_of_nonedge_payments {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : PaymentThrough n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  apply literal_CH3_of_path_payment hn hr hloop hmin hnr
  intro m hm le D _ F _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have below : PaymentThrough m := fun U _ _ _ many small => test U many (small.trans le)
  obtain ⟨w, pos, strict⟩ := F.strict
  exact (below.excludes (by simpa using UnitLoads.shiftFailure F.free w pos strict)).elim

end LeanCH.DirectCapstone

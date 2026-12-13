import checkpoints.direct_capstone.DirectCH.RowWitness

/-! # A singular parameter strictly below the Seymour endpoint -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RowChoice
open Finset UnitLoads Skew
open scoped Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {S : Finset V} {x : V → ℝ}

/-- Either the upper witness is strictly interior, or there must be
two distinct singular parameters separated by an invertible matrix.
In the second case the signed test is reversed at the lower witness. -/
def Obstruction (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∃ (s : ℝ) (u v : V → ℝ), Witness D s u v ∧
    ((0 < s ∧ IsUnit (game D 0) ∧
        (∑ i, u i * outLoad D v i) ≤ ∑ i, v i * outLoad D u i) ∨
     ((∑ i, v i * outLoad D u i) ≤ (∑ i, u i * outLoad D v i) ∧
       ∃ r t : ℝ, s < r ∧ r < t ∧ t ≤ 1 ∧ IsUnit (game D r) ∧ ¬IsUnit (game D t)))

theorem force [Nonempty V] {r : ℝ} (F : Skew.First D) (L : Live D r) : Obstruction D := by
  by_cases zero : Live D 0
  · obtain ⟨s, u, v, pos, pair, a, b, _⟩ := F.singular zero
    have hi : s < 1 := pair.interval.2.lt_of_ne fun e =>
      no_endpoint F zero pair.un pair.um (e ▸ a)
    exact ⟨s, u, v, witness F zero pos.le hi pair.un pair.vn pair.um pair.vm a b,
      .inl ⟨pos, F.unit zero, null_sign hi.le a b pair.diff⟩⟩
  obtain ⟨s, u, v, lo, lt, un, vn, um, vm, a, b, sign⟩ := lower F L zero
  obtain ⟨t, x, _, rt, pair, k, _⟩ := F.singular L
  rw [signed_arcs] at sign
  refine ⟨s, u, v, witness F L lo (lt.trans (stop F.free L)) un vn um vm a b,
    .inr ⟨sub_nonpos.mp sign, r, t, lt, rt, pair.interval.2, F.unit L, ?_⟩⟩
  intro invertible
  have eq := Matrix.mulVec_injective_iff_isUnit.mpr invertible
    (k.trans (Matrix.mulVec_zero _).symm)
  have m := pair.um
  simp [eq] at m

/-- A core also defeats the same-vertex test. -/
theorem Core.no_same [Nonempty V] (C : Core D S) : ¬Same (game D 0) (game D 1) :=
  fun h => C.no_joint h.common

theorem Core.no_null_child (C : Core D S) (T : Finset V) (ne : T.Nonempty)
    (off : T ≠ univ) {s : ℝ} (lo : 0 < s) (hi : s < 1)
    {z : T → ℝ} (pz : ∀ i, 0 < z i)
    (ker : game (fun i j : T => D i j) s *ᵥ z = 0) (r : ℝ) :
    ¬IsUnit (game (fun i j : T => D i j) r) := by
  let G (i j : T) := D i j
  let _ : DecidableRel G := fun i j => inferInstanceAs (Decidable (D i j))
  have left : z ᵥ* game (revAdj G) s = 0 := by
    rw [Skew.reverse, Matrix.vecMul_transpose]
    exact ker
  have price : Joint (revAdj G) := (C.child T ne off).2
  obtain ⟨p, _, tot, all⟩ := price.rigid lo hi pz left
  have k := all r
  rw [Skew.reverse, Matrix.mulVec_transpose] at k
  intro unit
  have inv : IsUnit (game G r) := unit
  have eq := Matrix.vecMul_injective_iff_isUnit.mpr inv (k.trans (Matrix.zero_vecMul _).symm)
  simp [eq] at tot

/-- It suffices to solve the joint LP in one orientation only on
graphs surviving both singularity tests. -/
def Through (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G], IsQFree G 3 → ShortReturnComplete G 3 →
      Skew.Crossing G → Obstruction G → Joint G ∨ Joint (revAdj G) ∨ Skew.Bounded G

theorem Through.excludes {n : ℕ} (test : Through n) : ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, F, sat, t, L⟩ := Skew.first bad
  apply F.not_bounded L
  rcases test U le G F.free sat (F.crossing L) (force F L) with J | J | h
  · exact J.bounded
  · exact reverse_bounded J
  exact h

/-- An alternative construction problem. A common price is needed
only after minimizing the number of shifted rows. -/
def SwitchThrough (n : ℕ) : Prop :=
  ∀ (U : Type) [Fintype U] [DecidableEq U] [Nonempty U], Fintype.card U ≤ n →
    ∀ (G : U → U → Prop) [DecidableRel G] (T : Finset U), Core G T → Joint G

theorem SwitchThrough.excludes {n : ℕ} (test : SwitchThrough n) : ¬ShiftFailure 3 n := by
  intro bad
  obtain ⟨U, _, _, _, le, G, _, T, C⟩ := minimal (from_shift bad)
  exact C.no_joint (test U le G T C)

end
end LeanCH.DirectCapstone.RowChoice

namespace LeanCH.DirectCapstone
open Finset

private theorem row_choice_root {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : ¬UnitLoads.ShiftFailure 3 n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr hloop hmin le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  by_contra bad
  have free : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree hloop bad k hk (b.trans hq)
  refine test ⟨hn, chAdj G n, inferInstance, free, fun _ => 1, fun _ => one_pos, ?_⟩
  intro i
  have lt : n < 1 + 3 * (outN (chAdj G n) i).card := by
    have h := ch_minOutdeg_to_finset_card hmin i
    omega
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast lt

theorem literal_CH3_of_row_choice {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowChoice.Through n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  row_choice_root hn hr hloop hmin hnr test.excludes

theorem literal_CH3_of_row_switch {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hloop : CH.Loopless G n)
    (hmin : CH.MinOutdegreeAtLeast G n r) (hnr : n ≤ 3 * r)
    (test : RowChoice.SwitchThrough n) : CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) :=
  row_choice_root hn hr hloop hmin hnr test.excludes

end LeanCH.DirectCapstone

import checkpoints.direct_capstone.DirectCH.ContactExtremal
import checkpoints.direct_capstone.DirectCH.ContactReweight

/-! # The extremal order 3r + 1

At this order, when the minimum outdegree is at least r, a positive
weak law exists precisely for regular graphs. In this case it is
constant, and the graph is a recursive substitution of equal-sized
classes into tight interval circulants.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Contact
open Finset TiedNeighborhoods LeanCH.DirectCapstone.TiedNeighborhoods.Interval
open UnitLoads.Pressure SeymourCuts
noncomputable section
universe u v

variable {V : Type u} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w p : V → ℝ} {S : Finset V}
    {U : Type v} [Fintype U] [DecidableEq U] {G : U → U → Prop} [DecidableRel G] {g : V → U}

theorem Tree.of_base (T : Tree D p univ) (hf : IsQFree D 3) (pos : ∀ i, 0 < w i)
    (base : Base D w) : Tree D w univ := by
  refine T.reweight hf (fun i _ => pos i) fun i _ => ?_
  rw [show missing D univ i = holes D i by ext; simp [holes, and_comm]]
  exact base i

/-- The witness of the weak law and the shifted equalizer coincide
up to multiplication by a positive constant. -/
theorem rigidity [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < p i)
    (base : Base D p) (wp : ∀ i, 0 < w i)
    (fit : ∀ i, (∑ j, w j) ≤ w i + 3 * outgoing D w i) :
    Tree D p univ ∧ Tree D w univ ∧ ∀ i, w i / (∑ j, w j) = p i / (∑ j, p j) := by
  have T := tree_of_fit hf pos base wp fit
  have U := T.of_base hf pos base
  exact ⟨U, T, proportional T U hf wp pos⟩

theorem tree_iff_both [Nonempty V] (hf : IsQFree D 3) (pos : ∀ i, 0 < w i) :
    Tree D w univ ↔ ∀ i, (∑ j, w j) ≤ w i + 3 * outgoing D w i ∧
      (∑ j, w j) ≤ w i + 3 * incoming D w i := by
  constructor
  · intro T i
    exact ⟨(T.loads hf i).symm.le, (T.reverse.loads (isQFree_revAdj hf) i).symm.le⟩
  intro h
  refine tree_of_fit hf pos ?_ pos fun i => (h i).1
  intro i
  obtain ⟨o, a⟩ := h i
  unfold outgoing at o
  unfold incoming at a
  linarith only [mass hf w i, o, a]

variable {r : ℕ}

omit [DecidableEq V] in
private lemma uniform_fit (bound : Fintype.card V ≤ 3 * r + 1)
    (low : ∀ i, r ≤ (outN D i).card) (i : V) :
    (∑ _ : V, (1 : ℝ)) ≤ 1 + 3 * outgoing D (fun _ => 1) i := by
  simp only [sum_const, card_univ, outgoing, nsmul_eq_mul, mul_one]
  exact_mod_cast (show Fintype.card V ≤ 1 + 3 * (outN D i).card by
    have := low i
    omega)

/-- In the critical degree range the only positive weak prices are
constant, and the complete interval tree is forced. -/
theorem extremal [Nonempty V] (hf : IsQFree D 3) (bound : Fintype.card V ≤ 3 * r + 1)
    (low : ∀ i, r ≤ (outN D i).card) (pos : ∀ i, 0 < w i) (base : Base D w) :
    Fintype.card V = 3 * r + 1 ∧ Tree D (fun _ => 1) univ ∧
    (∀ i, (outN D i).card = r ∧ (inN D i).card = r) ∧ (∀ i j, w i = w j) := by
  obtain ⟨_, T, same⟩ := rigidity hf pos base (fun _ => one_pos) (uniform_fit bound low)
  have both (i) : (1 : ℝ) + 3 * (outN D i).card = Fintype.card V ∧
      (1 : ℝ) + 3 * (inN D i).card = Fintype.card V := by
    have a := T.loads hf i
    have b : 1 + 3 * incoming D (fun _ => 1) i = ∑ _ : V, (1 : ℝ) :=
      T.reverse.loads (isQFree_revAdj hf) i
    simp only [outgoing, incoming, sum_const, nsmul_eq_mul, mul_one, card_univ] at a b
    exact ⟨a,b⟩
  have eq (i) : 1 + 3 * (outN D i).card = Fintype.card V ∧
      1 + 3 * (inN D i).card = Fintype.card V := by exact_mod_cast both i
  have ord : Fintype.card V = 3 * r + 1 := by
    obtain ⟨i⟩ := ‹Nonempty V›
    have := low i
    have e := eq i
    omega
  refine ⟨ord, T, fun i => ?_, fun i j => ?_⟩
  · have := eq i
    omega
  exact (div_left_inj' (sum_pos (s := univ) (fun k _ => pos k) univ_nonempty).ne').mp
    ((same i).symm.trans (same j))

/-- Complete classification with only the two degree lower bounds
as input. -/
theorem regular_iff_tree [Nonempty V] (hf : IsQFree D 3)
    (order : Fintype.card V = 3 * r + 1) :
    (∀ i, r ≤ (outN D i).card ∧ r ≤ (inN D i).card) ↔ Tree D (fun _ => 1) univ := by
  rw [tree_iff_both hf (fun _ => one_pos)]
  refine forall_congr' fun i => ?_
  simp only [sum_const, card_univ, order, outgoing, incoming, nsmul_eq_mul, mul_one]
  exact_mod_cast (show (r ≤ (outN D i).card ∧ r ≤ (inN D i).card) ↔
    (3 * r + 1 ≤ 1 + 3 * (outN D i).card ∧ 3 * r + 1 ≤ 1 + 3 * (inN D i).card) by omega)

end
end LeanCH.DirectCapstone.Contact

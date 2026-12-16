import checkpoints.direct_capstone.DirectCH.LoadDescent

/-! # Local acyclicity and the quadratic arc bound at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.LoadCollision
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {S : Finset V}

/-- An outgoing neighborhood is acyclic if every nonempty part has a sink. -/
def OutAcyclic (D : V → V → Prop) : Prop :=
  ∀ i, ∀ U : Finset V, U.Nonempty → (∀ j ∈ U, D i j) → ∃ j ∈ U, ∀ k ∈ U, ¬D j k

omit [Fintype V] [DecidableRel D] in
private theorem sink_layout (hf : IsQFree D 3) (f : V → V)
    (hit : ∀ i ∈ S, f i ∈ S ∧ D i (f i))
    (last : ∀ i ∈ S, ∀ k ∈ S, D i k → ¬D (f i) k) [DecidableRel D] :
    Layout D S id f (fun i => S.filter (D (f i))) (fun i => {f i}) := by
  constructor
  · constructor
    · intro i hi k hk
      obtain ⟨sk, a⟩ := mem_filter.mp hk
      refine ⟨sk, fun eq => ?_, isQFree_no_tri le_rfl hf (hit i hi).2 a⟩
      exact isQFree_asym (by decide : 2 ≤ 3) hf a (eq ▸ (hit k sk).2)
    intro i hi j hj _ eq k hk
    exact fun b => last j hj k (mem_filter.mp hk).1 b (eq.symm ▸ (mem_filter.mp hk).2)
  · intro i hi he
    change f i = i at he
    have a := (hit i hi).2
    rw [he] at a
    exact isQFree_irrefl (by decide : 1 ≤ 3) hf i a
  · intro i hi j hj he
    change j = i at he
    subst j
    exact isQFree_asym (by decide : 2 ≤ 3) hf (hit i hi).2 (mem_filter.mp hj).2
  · exact fun _ _ => singleton_nonempty _
  · exact fun i hi => singleton_subset_iff.mpr (mem_filter.mpr ⟨(hit i hi).1,rfl⟩)
  · intro i hi j hj
    rw [mem_singleton.mp hj]
    exact (hit i hi).2
  intro i _ j hj k hk a
  exact Or.inr (mem_filter.mpr ⟨hk,mem_singleton.mp hj ▸ a⟩)

omit [DecidableRel D] in
theorem OutAcyclic.built (acyc : OutAcyclic D) (hf : IsQFree D 3) (S : Finset V) :
    Built D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq|ne
    · rw [eq]
      exact Built.empty
    by_cases stop : ∃ x ∈ S, ∀ j ∈ S, ¬D x j
    · obtain ⟨x,hx,done⟩ := stop
      have small := ih (S.erase x) (erase_ssubset hx)
      have h := Built.sink (notMem_erase x S) (by rwa [insert_erase hx]) small
      rwa [insert_erase hx] at h
    push Not at stop
    have pick (i : V) : ∃ j, i ∈ S → j ∈ S ∧ D i j ∧ ∀ k ∈ S, D i k → ¬D j k := by
      by_cases hi : i ∈ S
      · obtain ⟨v,hv,a⟩ := stop i hi
        obtain ⟨j,hj,h⟩ := acyc i (S.filter (D i)) ⟨v,mem_filter.mpr ⟨hv,a⟩⟩
          (fun _ hh => (mem_filter.mp hh).2)
        exact ⟨j, fun _ => ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2,
          fun k hk b => h k (mem_filter.mpr ⟨hk,b⟩)⟩⟩
      exact ⟨i,fun hi' => (hi hi').elim⟩
    choose f get using pick
    have hit (i) (hi : i ∈ S) := And.intro (get i hi).1 (get i hi).2.1
    have l := sink_layout hf f hit (fun i hi => (get i hi).2.2)
    refine Built.join ne l (fun a => ih _ ?_) (fun i hi => ih _ ?_)
    · refine ⟨filter_subset _ _, fun sub => ?_⟩
      obtain ⟨i,hi⟩ := ne
      have ha : a ∈ S := (mem_filter.mp (sub hi)).2 ▸ (hit i hi).1
      exact l.diff a ha (mem_filter.mp (sub ha)).2
    · refine ⟨singleton_subset_iff.mpr (hit i hi).1,fun sub => ?_⟩
      exact l.diff i hi (mem_singleton.mp (sub hi)).symm

omit [DecidableEq V] in
private theorem score_one (D : V → V → Prop) [DecidableRel D] (i : V) :
    score D 1 univ i = 1 + 3 * ((outN D i).card : ℝ) := by
  simp [score, outN]

/-- The missing pairs are counted in both directions. In terms of the
number of arcs the resulting inequality has the form displayed here. -/
theorem Built.density [Nonempty V] (b : Built D univ) (hf : IsQFree D 3) {r : ℕ}
    (deg : ∀ i, r ≤ (outN D i).card) :
    (1 + 3 * r) ^ 2 + 2 * Fintype.card V + 6 * (∑ i, (outN D i).card) ≤
      3 * Fintype.card V ^ 2 := by
  have lo (i : V) (_ : i ∈ univ) : 1 + 3 * (r : ℝ) ≤ score D 1 univ i := by
    rw [score_one]
    gcongr
    exact deg i
  have sq := (b.bounds hf (w := 1) (fun _ => zero_lt_one)).2 univ_nonempty _
    (by positivity) lo
  have eq := energy hf univ (1 : V → ℝ)
  simp only [dot, score_one, Pi.one_apply, one_mul, sum_add_distrib, sum_const,
    nsmul_eq_mul, mul_one, card_univ, ← mul_sum, ← Nat.cast_sum] at eq
  have h : (1 + 3 * (r : ℝ)) ^ 2 + 2 * Fintype.card V + 6 * (↑(∑ i, (outN D i).card) : ℝ)
      ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by linarith only [sq,eq]
  exact_mod_cast h

theorem Built.count [Nonempty V] (b : Built D univ) (hf : IsQFree D 3) {r : ℕ}
    (deg : ∀ i, r ≤ (outN D i).card) : 1 + 3 * r ≤ Fintype.card V := by
  have lo (i : V) (_ : i ∈ univ) : 1 + 3 * (r : ℝ) ≤ score D 1 univ i := by
    rw [score_one]
    gcongr
    exact deg i
  have le := (b.bounds hf (w := 1) (fun _ => zero_lt_one)).1.bound
    (fun _ => zero_lt_one) univ_nonempty lo
  simp only [Pi.one_apply,sum_const,nsmul_eq_mul,mul_one,card_univ] at le
  exact_mod_cast le

end
end LeanCH.DirectCapstone.LoadCollision

namespace LeanCH.DirectCapstone
open Finset LoadCollision

/-- Both contradictions apply at arbitrary order, with no regularity
condition inside any group. -/
theorem literal_CH3_of_load_groups {G : CH.Digraph} {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (loop : CH.Loopless G n) (deg : CH.MinOutdegreeAtLeast G n r)
    (cert : IsQFree (chAdj G n) 3 → Built (chAdj G n) univ)
    (cut : n ≤ 3 * r ∨ 3 * n ^ 2 < (1 + 3 * r) ^ 2 + 2 * n +
      6 * ∑ i, (outN (chAdj G n) i).card) :
    CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
  by_cases le : n ≤ 2 * r
  · exact ch_q_le_two hn hr loop deg le
  have hq : 3 ≤ CH.ceilDiv n r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra bad
  have hf : IsQFree (chAdj G n) 3 :=
    fun k hk b => ch_noCycle_to_isQFree loop bad k hk (b.trans hq)
  have b := cert hf
  rcases cut with small|dense
  · have order := b.count hf (ch_minOutdeg_to_finset_card deg)
    rw [Fintype.card_fin] at order
    omega
  apply dense.not_ge
  simpa only [Fintype.card_fin] using b.density hf (ch_minOutdeg_to_finset_card deg)

end LeanCH.DirectCapstone

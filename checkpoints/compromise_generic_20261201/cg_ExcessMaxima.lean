import checkpoints.compromise_generic_20261201.cg_ThinPreserving
import checkpoints.compromise_generic_20261201.cg_MaximumCount

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d h : ℕ}

/-- All indegrees in a prescribed set of at most d vertices survive thinning.
Every row which already had degree d survives in its entirety. -/
theorem thin_incoming (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (S : Finset V) (width : S.card≤d) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E), Regular E d ∧ (∀ u v, E u v → A u v) ∧
      (∀ v∈S, inN E v=inN A v) ∧ ∀ u, (outN A u).card=d → outN E u=outN A u := by
  let P := fun u => S.filter (A u)
  have allowed (u : V) : P u⊆outN A u := fun _ m => (mem_outN ..).mpr (mem_filter.mp m).2
  obtain ⟨E,dec,g,sub,keep⟩ := thin_preserving di tri degree P allowed
    (fun u => (card_le_card (filter_subset _ _)).trans width)
  let _ := dec
  refine ⟨E,dec,g,sub,?_,?_⟩
  · intro v hv; ext u; simp only [mem_inN]
    exact ⟨sub _ _,fun e => (mem_outN ..).mp (keep u (mem_filter.mpr ⟨hv,e⟩))⟩
  · intro u exact_
    apply eq_of_subset_of_card_le (fun v a => (mem_outN ..).mpr (sub u v ((mem_outN ..).mp a)))
    rw [g.degree,exact_]

theorem transfer_indegree (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (pos : 0<d)
    (bound : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d → ∀ v, (inN E v).card≤h) (y : V) :
    (inN A y).card≤h := by
  obtain ⟨E,dec,g,_,inc,_⟩ := thin_incoming di tri degree {y} (by rw [card_singleton]; omega)
  let _ := dec
  rw [←inc y (mem_singleton_self _)]
  exact bound E g y

omit [DecidableEq V] in
/-- At indegree ceiling d+1 each excess outgoing arc consumes one unit of
the maximum count. The remaining units equal the total indegree deficit. -/
theorem excess_balance (degree : ∀ u, d≤(outN A u).card) (cap : ∀ u, (inN A u).card≤d+1) :
    (∑ u, (d-(inN A u).card))+(∑ u, ((outN A u).card-d))=(univ.filter (fun u => (inN A u).card=d+1)).card := by
  classical
  let M := univ.filter (fun u => (inN A u).card=d+1)
  have eq (u : V) : (inN A u).card+(d-(inN A u).card)=d+(if u∈M then 1 else 0) := by
    have := cap u; simp only [M,mem_filter,mem_univ,true_and]; split_ifs <;> omega
  have incoming := sum_congr (s₁:=univ) rfl (fun v _ => eq v)
  have all := double_count A univ univ
  simp only [inter_univ] at all
  have e (u : V) : d+((outN A u).card-d)=(outN A u).card := by have := degree u; omega
  have outsum := sum_congr (s₁:=univ) rfl (fun v _ => e v)
  have indicators : (∑ u, if u∈M then 1 else 0 : ℕ)=M.card := by simp
  simp only [sum_add_distrib,indicators] at incoming outsum
  change _=M.card
  omega

theorem exact_maxima [Nonempty V] (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (degree : ∀ u, d≤(outN A u).card) (cap : ∀ u, (inN A u).card≤d+1) (pos : 0<d)
    (room : Fintype.card V≤3*d) :
    2*(3*d+1-Fintype.card V)<(univ.filter (fun u => (inN A u).card=d+1 ∧ (outN A u).card=d)).card := by
  classical
  let M := univ.filter (fun u => (inN A u).card=d+1)
  let T := M.filter (fun u => d<(outN A u).card)
  have B := excess_balance degree cap
  have sub : T⊆M := filter_subset _ _
  have cost := sum_le_sum (s:=T) (fun u hu => show 1≤(outN A u).card-d by
    have := (mem_filter.mp hu).2; omega)
  have maxcost := sum_le_sum_of_subset_of_nonneg (s:=T) (t:=univ) (f:=fun u => (outN A u).card-d)
    (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have cut := card_sdiff_add_card_eq_card sub
  have split : M\T=univ.filter (fun u => (inN A u).card=d+1 ∧ (outN A u).card=d) := by
    ext u; have := degree u; simp only [M,T,mem_filter,mem_sdiff,mem_univ,true_and]; omega
  rw [split] at cut
  simp only [sum_const,smul_eq_mul,mul_one] at cost
  have deficit := WeightedSeymour.indegree_deficit di tri pos degree room
  change _=M.card at B
  omega

end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.exact_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.exact_maxima

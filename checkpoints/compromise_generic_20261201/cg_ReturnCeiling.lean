import checkpoints.compromise_generic_20261201.cg_MaximumReturns

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- The return relation is symmetric even though the underlying graph is directed. -/
theorem return_symm {u v : V} : v∈mark A u true ↔ u∈mark A v true := by
  simp only [mark,mem_filter,neutral,available,mem_sdiff,
    mem_erase,mem_univ,and_true,mem_inN,mem_outN]
  rw [inter_comm (outN A v) (outN A u)]
  tauto

/-- Larger return counts can be eliminated in descending order. A common
order and indegree fix the neutral population at every maximum. -/
theorem all_maxima_at_most (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u) {d h z r : ℕ} (reg : ∀ u, (outN A u).card=d)
    (small : SmallUpTo A d) (room : 5≤Fintype.card V) (cap : ∀ u, (inN A u).card≤h)
    (part : 1+d+z+h=Fintype.card V) (higher : ∀ t, r<t → t≤z → Certificate ⟨d,h,z,t,true⟩) :
    ∀ u, (inN A u).card=h → (mark A u true).card≤r := by
  intro u hu
  have sizes := partition_sizes lo di u
  have out := reg u
  have nz : (neutral A u).card=z := by omega
  let t := (mark A u true).card
  have width : t≤z := (card_le_card (filter_subset _ _)).trans_eq nz
  by_contra! many
  exact excludes_certificate lo di tri d reg small u (fun v => (cap v).trans_eq hu.symm) room true
    (s:=⟨d,h,z,t,true⟩) (by simp [rootShape,t,reg,hu,nz]) (higher t many width)

/-- Every unit of indegree shortfall pays for a possible excess over the
maximum-root return ceiling. This is a linear inequality at every vertex. -/
theorem return_penalty (lo : ∀ u, ¬A u u) (di : ∀ u v, A u v → ¬A v u) {d h z r : ℕ}
    (reg : ∀ u, (outN A u).card=d) (part : 1+d+z+h=Fintype.card V)
    (cap : ∀ u, (inN A u).card≤h) (limit : ∀ u, (inN A u).card=h → (mark A u true).card≤r)
    (u : V) : (mark A u true).card≤r+(z-r+1)*(h-(inN A u).card) := by
  by_cases eq : (inN A u).card=h
  · simpa [eq] using limit u eq
  let loss := h-(inN A u).card
  have hp : 1≤loss := by have := cap u; dsimp [loss]; omega
  have partition := partition_sizes lo di u
  have out := reg u
  have bound : (mark A u true).card≤(neutral A u).card := card_le_card (filter_subset _ _)
  have count : (neutral A u).card=z+loss := by have := cap u; dsimp [loss]; omega
  have pay : z-r≤(z-r)*loss := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (z-r) hp
  change _≤r+(z-r+1)*loss
  rw [Nat.add_mul,Nat.one_mul]; omega

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.return_penalty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.return_penalty
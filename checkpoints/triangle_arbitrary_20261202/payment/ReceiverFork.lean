import checkpoints.triangle_arbitrary_20261202.payment.MinimumReceiver

namespace CH.TrianglePayment.Receiver
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot CH.CompromiseGeneric.RowReplacement
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Lower-degree induction on the complement of a vertex and its parents
produces a neutral vertex with many outgoing arcs into that same parent
set. No extremality or bound on the maximum indegree is needed. -/
theorem many_parents_from_neutral {t : ℕ} (g : Regular A d) (dp : 0<d) (b : V)
    (order : Fintype.card V+t=3*d) (room : 2 ≤ (inN A b).card+t)
    (lower : ∀(U : Finset V) (s : ℕ),U.Nonempty → 0<s → s<d →
      (∀u∈U,s ≤ (outN A u∩U).card) → 3*s<U.card) :
    ∃z∈neutral A b,(inN A b).card+t+2 ≤ 3*(outN A z∩inN A b).card := by
  classical
  let P := inN A b
  let U := univ\insert b P
  have bp : b∉P := fun hit => g.digon _ _ ((mem_inN ..).mp hit) ((mem_inN ..).mp hit)
  have part := card_sdiff_add_card_eq_card (subset_univ (insert b P))
  change U.card+(insert b P).card=Fintype.card V at part
  rw [card_insert_of_notMem bp] at part
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(outN A b).card by rw [g.degree]; exact dp)
  have bx := (mem_outN ..).mp hx
  have inU (v : V) : v∈U ↔ v≠b ∧ ¬A v b := by simp [U,P]
  have live : U.Nonempty := ⟨x,(inU x).mpr ⟨fun e => by subst x; exact g.digon _ _ bx bx,g.digon _ _ bx⟩⟩
  have positive := card_pos.mpr live
  change 2 ≤ P.card+t at room
  obtain ⟨z,hz,light⟩ : ∃z∈U,3*(outN A z∩U).card<U.card := by
    by_contra! heavy
    have bad := lower U ((U.card+2)/3) live (by omega) (by omega) (fun u hu => by have := heavy u hu; omega)
    omega
  obtain ⟨zb,noB⟩ := (inU z).mp hz
  have lost : outN A z\U=outN A z∩P := by
    ext y
    simp only [mem_sdiff,mem_inter,mem_outN,inU,not_and,not_not,P,mem_inN]
    by_cases yb : y=b
    · subst y; simp [noB]
    · simp [yb]
  have count := card_sdiff_add_card_inter (outN A z) U
  rw [lost,g.degree] at count
  have big : P.card+t+2 ≤ 3*(outN A z∩P).card := by omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<(outN A z∩P).card by omega)
  have noOut : ¬A b z := g.triangle _ _ _ ((mem_outN ..).mp (mem_inter.mp hu).1)
    ((mem_inN ..).mp (mem_inter.mp hu).2)
  exact ⟨z,(neutral_iff ..).mpr ⟨zb,noB,noOut⟩,big⟩

/-- At a globally minimum receiver b, either a head of b reaches a large
number of b's actual parents in two steps, or a neutral vertex missed by
b points to that many parents of strictly higher indegree. Both counts
use ordinary vertices. -/
theorem ordinary_fork {t : ℕ} (g : Regular A d) (dp : 0<d) (b : V)
    (minimum : ∀(F : V → V → Prop) [DecidableRel F],Regular F d → ∀x,(inN A b).card ≤ (inN F x).card)
    (order : Fintype.card V+t=3*d) (room : 2 ≤ (inN A b).card+t)
    (lower : ∀(U : Finset V) (s : ℕ),U.Nonempty → 0<s → s<d →
      (∀u∈U,s ≤ (outN A u∩U).card) → 3*s<U.card) :
    let P := inN A b
    (∃x,A b x ∧ P.card+t+2 ≤ 3*(second A x∩P).card) ∨
    ∃z∈neutral A b,z∉second A b ∧ P.card+t+2 ≤ 3*(outN A z∩P).card ∧
      ∀u∈outN A z∩P,P.card<(inN A u).card := by
  classical
  obtain ⟨z,zn,big⟩ := many_parents_from_neutral g dp b order room lower
  by_cases reached : z∈second A b
  · obtain ⟨_,_,x,bx,xz⟩ := (mem_second ..).mp reached
    have sub : outN A z∩inN A b ⊆ second A x∩inN A b := by
      intro u hu
      obtain ⟨out,inc⟩ := mem_inter.mp hu
      have ub := (mem_inN ..).mp inc
      have ne : u≠x := by rintro rfl; exact g.digon _ _ ub bx
      exact mem_inter.mpr ⟨(mem_second ..).mpr ⟨ne,g.triangle _ _ _ ub bx,z,xz,(mem_outN ..).mp out⟩,inc⟩
    exact Or.inl ⟨x,bx,big.trans (Nat.mul_le_mul_left _ (card_le_card sub))⟩
  · refine Or.inr ⟨z,zn,reached,big,?_⟩
    intro u hu
    have zu := (mem_outN ..).mp (mem_inter.mp hu).1
    by_contra! small
    have same : (inN A u).card=(inN A b).card := small.antisymm (minimum A g u)
    exact reached (parents_reverse_full g minimum same zu zn)

end CH.TrianglePayment.Receiver

/-- info: 'CH.TrianglePayment.Receiver.ordinary_fork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Receiver.ordinary_fork

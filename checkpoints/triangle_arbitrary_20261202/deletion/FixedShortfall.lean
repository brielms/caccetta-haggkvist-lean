import checkpoints.triangle_arbitrary_20261202.deletion.NearRegular

namespace LeanCH.BR.NearRegular
open Finset BRq2 CofinalDegrees LexPower

/-- The order shortfall can be fixed *before* the search. For that one
shortfall it suffices to rule out bounded indegree spread eventually. -/
theorem of_one_shortfall {q : ℕ} (qp : 0<q) (t : ℕ)
    (eventual : ∀ C : ℕ, ∃ B : ℕ, ∀ D≥B, ∀ N, 0<N → N+t=q*D → ∀ E : CH.Digraph,
      CH.Loopless E N → CH.MinOutdegreeAtLeast E N D → (∀ a<N, (BRq3.outN E (range N) a).card=D) →
      (∀ a<N, D≤(parents E N a).card+C ∧ (parents E N a).card≤D+C) →
      CH.HasDirectedCycleAtMost E N q) (d : ℕ) : Rung q d := by
  by_cases zero : d=0
  · subst d
    intro n pos bound
    simp at bound
    omega
  have dp : 0<d := Nat.pos_of_ne_zero zero
  let m := q*t+1
  let R := d*m+t
  let M := q*R-t
  have tm : t≤q*R := by dsimp [R]; nlinarith only [qp,Nat.le_mul_of_pos_left (d*m+t) qp]
  have eq : M+t=q*R := Nat.sub_add_cancel tm
  have fit : q*d*(q*t+1)≤M := by
    have low := Nat.le_mul_of_pos_left t qp
    change q*d*m≤M
    dsimp [R] at eq
    rw [Nat.mul_add,←Nat.mul_assoc] at eq
    omega
  have live : 0<M := (Nat.mul_pos (Nat.mul_pos qp dp) (Nat.zero_lt_succ _)).trans_le fit
  apply of_top_block (D:=R) (N:=M) (s:=t) qp fit (by rfl)
  intro G loop degree
  by_contra missing
  obtain ⟨B,close⟩ := eventual (M+R)
  obtain ⟨D,N,large,lively,_,preserve,E,el,ed,ef,reg,band⟩ :=
    bounded_spread_of_bad qp live (show M≤q*R by omega) ⟨G,loop,degree,qfree_of_noShort loop missing⟩ B
  exact ShenReachTransition.no_cycle_of_free ef (close D large N lively (by omega) E el ed reg (fun a ha => by
    have := band a ha; omega))

end LeanCH.BR.NearRegular

/-- info: 'LeanCH.BR.NearRegular.of_one_shortfall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.NearRegular.of_one_shortfall

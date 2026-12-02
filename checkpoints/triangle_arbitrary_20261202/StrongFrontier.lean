import checkpoints.triangle_arbitrary_20261202.Frontier
import checkpoints.triangle_arbitrary_20261202.payment.FourSupport

namespace LeanCH.BR.TriangleFrontier
open Finset CH.CompromiseSeven CH.CompromiseGeneric.RowReplacement CH.CompromiseGeneric.MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

private theorem closed_size {a : ℕ} (di : ∀ u v, A u v → ¬A v u) {S : Finset V} (live : S.Nonempty)
    (floor : ∀ x∈S, a≤(outN A x).card) (closed : ∀ x∈S, ∀ y, A x y → y∈S) : 2*a<S.card := by
  have bound := CH.CompromiseEleven.twice_internal_arcs di S
  have low := sum_le_sum (s:=S) (f:=fun _ => a) (g:=fun x => (outN A x∩S).card) (fun x hx => by
    rw [inter_eq_left.mpr (show outN A x⊆S from fun y hy => closed x hx y ((mem_outN ..).mp hy))]
    exact floor x hx)
  simp only [sum_const,smul_eq_mul] at low
  have scaled : S.card*(2*a)≤S.card*(S.card-1) := by
    nlinarith only [bound,Nat.mul_le_mul_left 2 low]
  have fpos := card_pos.mpr live
  have := Nat.le_of_mul_le_mul_left scaled fpos
  omega

/-- A proper outgoing-closed set and its complement would each have to
accommodate an oriented graph at their respective outgoing and incoming floors. -/
theorem strong_of_degree_floors {a b : ℕ} (di : ∀ u v, A u v → ¬A v u)
    (degree : ∀ x, a≤(outN A x).card) (income : ∀ x, b≤(inN A x).card)
    (small : Fintype.card V<2*a+2*b+2) (S : Finset V) (live : S.Nonempty)
    (closed : ∀ x∈S, ∀ y, A x y → y∈S) : S=univ := by
  by_contra proper
  let T := univ\S
  have ss := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ S,proper⟩)
  have sizes := card_sdiff_add_card_eq_card (subset_univ S)
  change T.card+S.card=Fintype.card V at sizes
  rw [card_univ] at ss
  have tpos : T.Nonempty := card_pos.mp (by omega)
  have left := closed_size di live (fun x _ => degree x) closed
  have right := closed_size (A:=fun x y => A y x) (fun u v h => di v u h) tpos
    (fun x _ => income x) (fun x hx y yx => mem_sdiff.mpr ⟨mem_univ _,fun hy =>
      (mem_sdiff.mp hx).2 (closed y hy x yx)⟩)
  omega

/-- At the one-below order and in any fixed band, an extremal host at
sufficiently large degree is strongly connected. Either the tight indegree
floor fails or at least five floor vertices reach every neutral vertex. -/
theorem all_rungs_of_strong_cases
    (exclude : ∀ C : ℕ, ∃ B : ℕ, ∀ d≥B, ∀ n, 0<n → n+1=3*d →
      ∀ (A : Fin n → Fin n → Prop) [DecidableRel A], Regular A d →
      InBand A (d-C) (d+C) → alternatives A d (d-C) (d+C) →
      (∀ S : Finset (Fin n), S.Nonempty → (∀ x∈S, ∀ y, A x y → y∈S) → S=univ) →
      ((∃ u, (inN A u).card+2<d) ∨
        5≤(univ.filter fun u => (inN A u).card+2=d ∧ second A u=neutral A u).card) → False)
    (r : ℕ) : CofinalDegrees.Rung 3 r := by
  apply all_rungs_of_extremal_cases _ r
  intro C
  obtain ⟨B,finish⟩ := exclude C
  refine ⟨max B (2*C+1),?_⟩
  intro d large n pos size A inst g band cases
  let nonempty : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have irr := strong_of_degree_floors g.digon (fun x => (g.degree x).ge) (fun x => (band x).1)
    (show Fintype.card (Fin n)<2*d+2*(d-C)+2 by rw [Fintype.card_fin]; omega)
  apply finish d (by omega) n pos size A g band cases irr
  by_cases floor : ∀ x, d≤(inN A x).card+2
  · exact Or.inr (CH.TrianglePayment.five_tight_rows_one_below g (by omega) (by simpa using size) floor irr)
  · push Not at floor
    exact Or.inl floor

end LeanCH.BR.TriangleFrontier

/-- info: 'LeanCH.BR.TriangleFrontier.all_rungs_of_strong_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleFrontier.all_rungs_of_strong_cases

import checkpoints.triangle_arbitrary_20261202.cofinal.VoltageObstruction

namespace LeanCH.BR.VoltageCompression
open Finset BRq2 BRq3 GraphCover LexPower CofinalDegrees

/-- All of the labelled fibres induce precisely the specified graph. -/
def Repeated (H E : CH.Digraph) (n m : ℕ) : Prop :=
  ∀i<n,∀a < m,∀b < m,E (i*m+a) (i*m+b)=H a b

theorem product_repeated (G H : CH.Digraph) (n : ℕ) {m : ℕ} (mp : 0 < m) :
    Repeated H (product G H m) n m := by
  intro i _ a ha b hb
  have div (v : ℕ) (hv : v < m) : (i*m+v)/m=i := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ mp,Nat.div_eq_of_lt hv,zero_add]
  simp [product,div a ha,div b hb,Nat.add_mod,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

/-- To prove any ordinary rung, one may prescribe the complete induced graph
inside every fibre, provided that the prescribed graph itself is q-free. -/
theorem rung_from_repeated {q d m h : ℕ} (qp : 0<q) (mp : 0 < m)
    {H : CH.Digraph} (safe : QFree H (range m) q) (inside : CH.MinOutdegreeAtLeast H m h)
    (close : ∀E : CH.Digraph, CH.Loopless E ((q*d)*m) →
      CH.MinOutdegreeAtLeast E ((q*d)*m) (d*m+h) → Repeated H E (q*d) m →
      CH.HasDirectedCycleAtMost E ((q*d)*m) q) : Rung q d := by
  intro n np room G loop degree
  apply CH.CompromiseGeneric.OrderExtension.of_top_order np room _ G loop degree
  intro F lf df
  by_contra missing
  let E := product F H m
  have efree := product_free mp (qfree_of_noShort lf missing) safe
  have el : CH.Loopless E ((q*d)*m) := fun _ ha =>
    Bool.eq_false_iff.mpr (loopfree efree qp (mem_range.mpr ha))
  exact ShenReachTransition.no_cycle_of_free efree
    (close E el (product_degree mp lf df inside) (product_repeated F H _ mp))

theorem no_wind_of_repeated_octagon {E : CH.Digraph} {n : ℕ} (np : 0<n)
    (occurs : Repeated octagon E n 8) (M : ℕ) (two : 2≤M) :
    ¬Windable E (range (n*8)) M 3 := by
  have total : 8≤n*8 := by omega
  have eq (a b : ℕ) (ha : a<8) (hb : b<8) : E a b=octagon a b := by
    simpa only [Nat.zero_mul,Nat.zero_add] using occurs 0 np a ha b hb
  have routes : ∀a b : Fin 4, a≠b → ∃c : Fin 8, octagon a c=true ∧ octagon c b=true := by decide
  apply four_terminals (S:=range 4) (range_mono (by omega)) (card_range 4) _ M two
  intro a ha b hb ne
  have ab := mem_range.mp ha
  have bb := mem_range.mp hb
  obtain ⟨c,ac,cb⟩ := routes ⟨a,ab⟩ ⟨b,bb⟩ (fun h => ne (congrArg Fin.val h))
  exact .step (mem_range.mpr (c.isLt.trans_le total)) (by rw [eq _ _ (by omega) c.isLt]; exact ac)
    (.step (mem_range.mpr (by omega)) (by rw [eq _ _ c.isLt (by omega)]; exact cb) (.refl _))

/-- Every failure at degree d propagates to an instance at precisely
degree floor 8d+2 and order 24d where all cyclic sheet counts fail. -/
theorem rung_from_unwindable {d : ℕ} (dp : 0<d)
    (close : ∀E : CH.Digraph, CH.Loopless E (24*d) →
      CH.MinOutdegreeAtLeast E (24*d) (8*d+2) →
      (∀M,2≤M → ¬Windable E (range (24*d)) M 3) →
      CH.HasDirectedCycleAtMost E (24*d) 3) : Rung 3 d := by
  have oo : ∀ a : Fin 8, (outN octagon (range 8) a).card=2 := by decide
  apply rung_from_repeated (q:=3) (m:=8) (h:=2) (by decide) (by decide) oct_safe
    (card_to_floor (fun x hx => (oo ⟨x,hx⟩).ge))
  intro E loop degree occurs
  have nw := no_wind_of_repeated_octagon (Nat.mul_pos (by decide : 0<3) dp) occurs
  have sz : 3*d*8=24*d := by ring
  rw [sz] at loop degree nw ⊢
  rw [Nat.mul_comm d] at degree
  exact close E loop degree nw

end LeanCH.BR.VoltageCompression

/-- info: 'LeanCH.BR.VoltageCompression.rung_from_unwindable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.VoltageCompression.rung_from_unwindable

import checkpoints.laws_external_20261130.results.ext_l1_height_four
import checkpoints.laws_external_20261130.results.ext_p1_local_window

namespace LeanCH.BR.ExtL1FourRegistered
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6 ExtP1LocalWindow

/-- Runs of height four at degree at least eleven now pay only one unit
in addition to their excess, just like heights one through three. -/
def RunsPay4 (L : ℕ → Finset ℕ) (q r K : ℕ) : Prop :=
  ∀ B P, 1 ≤ B → B < P → P < K → (L B).card=r →
    (∀ i, B < i → i ≤ P → r < (L i).card) →
    (r+(∑ i ∈ Icc B P, ((L i).card-r))+max 1 (P-B-1) ≤ q ∨
      5 ≤ r ∧ P=B+3 ∧ r+(∑ i ∈ Icc B P, ((L i).card-r))+1 ≤ q) ∨
      11 ≤ r ∧ P=B+4 ∧ r+(∑ i ∈ Icc B P, ((L i).card-r))+1 ≤ q

theorem runs_four_supplies {D V L q r K u} (h : RunsPay4 L q r K) :
    RunSuppliers D V L q r K u := by
  intro k kk G B P b1 bp pk flat wide clear
  rcases h B P b1 bp (by omega) flat wide with old | ⟨r11,height,pay⟩
  · exact apply_three_price G b1 bp pk clear old
  subst P
  have one := wide (B+1) (by omega) (by omega)
  have two := wide (B+2) (by omega) (by omega)
  have three := wide (B+3) (by omega) (by omega)
  have four := wide (B+4) (by omega) (by omega)
  apply ExtL1HeightFour.window_four (ExtL1Cycle.Window.of_gp G b1 (by omega) clear) r11 b1 flat wide
  rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),
    sum_Icc_succ_top (by omega)] at pay ⊢
  simp only [Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd] at pay ⊢
  omega

theorem no_dip_of_four_prices {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (runs : RunsPay4 (bfs D V u) q r K) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  no_dip_of_suppliers free hu degree r3 root time mass tri fit slack (runs_four_supplies runs) clock

#print axioms runs_four_supplies
#print axioms no_dip_of_four_prices
end LeanCH.BR.ExtL1FourRegistered

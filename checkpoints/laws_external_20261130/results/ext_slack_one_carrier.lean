import checkpoints.laws_external_20261130.results.ext_wide_top_core

namespace LeanCH.BR.ExtSlackOneCarrier
open Finset BRq2 BRq3

section Core
variable {D : CH.Digraph} {V Y A : Finset ℕ} {q r : ℕ} {rank : ℕ → ℕ}
variable (free : QFree D V q) (yv : Y ⊆ V) (av : A ⊆ V)
variable (order : ∀ x ∈ Y, ∀ y ∈ Y, D x y = true → rank x < rank y)
variable (rows : ∀ y ∈ Y, outN D V y ⊆ Y ∪ A)
variable (deg : ∀ y ∈ Y, r ≤ (outN D V y).card)
variable (r2 : 2 ≤ r) (slack : r + 1 ≤ q) (sizeY : Y.card ≤ r + 1) (sizeA : A.card = r)
include free yv av order rows deg r2 slack sizeY sizeA

/-- A backward edge into an acyclic closed core saturates its size and
lands at its unique rank minimum. Its head sends one edge inside the core
and reaches every other vertex of the flat layer directly. -/
theorem carrier_row {b y : ℕ} (bm : b ∈ A) (ym : y ∈ Y) (edge : D b y = true) :
    Y.card=r+1 ∧ (∀ z ∈ Y, z ≠ y → rank y<rank z) ∧ (outN D V y ∩ Y).card=1 ∧
      ∀ a ∈ A, a ≠ b → D y a=true := by
  classical
  have no (v : ℕ) (_ : v ∈ Y) (n : ℕ) (nv : ClaudeLawS2.Near D V y n v)
      (hn : n+1 ≤ r) : D v b ≠ true := by
    obtain ⟨l,lt,w⟩ := nv
    intro vb
    exact free b _ (by omega) (by omega) (.step (yv ym) edge (w.snoc (av bm) vb))
  have start : ClaudeLawS2.Near D V y 0 y := ⟨0,le_rfl,.refl _⟩
  have miss := no y ym 0 start (by omega)
  have one := ClaudeLawS2.Y_in_pos rows deg sizeA ym bm miss
  have chain := ClaudeLawS2.Y_chain rows deg sizeA order bm no (r-1) y ym 0 start (by omega)
  have upper := ClaudeLawS2.above_card_lt (h := rank) ym
  have size : Y.card=r+1 := by omega
  have unique : (outN D V y ∩ Y).card=1 := by omega
  have high : ClaudeLawS2.above rank Y y=Y.erase y := by
    apply eq_of_subset_of_card_le
    · intro z zm
      obtain ⟨zY,lt⟩ := mem_filter.mp zm
      exact mem_erase.mpr ⟨fun e => (e ▸ lt).false,zY⟩
    · rw [card_erase_of_mem ym]
      omega
  refine ⟨size,?_,unique,ClaudeLawS2.Y_fan rows deg sizeA ym bm miss unique.le⟩
  intro z hz ne
  have zm : z ∈ ClaudeLawS2.above rank Y y := high.symm ▸ mem_erase.mpr ⟨ne,hz⟩
  exact (mem_filter.mp zm).2

/-- At most one ordered edge returns from the flat shell to this core. -/
theorem unique_return {b c y z : ℕ} (bm : b ∈ A) (cm : c ∈ A) (ym : y ∈ Y) (zm : z ∈ Y)
    (byEdge : D b y = true) (cz : D c z = true) : b=c ∧ y=z := by
  obtain ⟨_,bot,_,fan⟩ := carrier_row free yv av order rows deg r2 slack sizeY sizeA bm ym byEdge
  obtain ⟨_,bot',_,_⟩ := carrier_row free yv av order rows deg r2 slack sizeY sizeA cm zm cz
  have eq : y=z := by
    by_contra ne
    exact (bot z zm (Ne.symm ne)).asymm (bot' y ym ne)
  subst z
  refine ⟨?_,rfl⟩
  by_contra ne
  exact free c 2 (by decide) (by omega)
    (.step (yv ym) cz (.step (av cm) (fan c cm (Ne.symm ne)) (.refl _)))
end Core

#print axioms carrier_row
#print axioms unique_return
end LeanCH.BR.ExtSlackOneCarrier

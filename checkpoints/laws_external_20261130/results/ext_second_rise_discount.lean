import checkpoints.laws_external_20261130.results.ext_first_shell_discount
import checkpoints.laws_external_20261130.results.ext_separated_cycle

namespace LeanCH.BR.ExtSecondRiseDiscount
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtFirstShellDiscount ExtMarkedPuncture ClaudeLawS6

/-- When the rise is in layer two, four protected vertices are available
in either the second or third layer. A cyclic wide layer uses the third. -/
theorem second_rise_narrow_floor {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (one : (bfs D V u 1).card = r)
    (wide : (bfs D V u 2).card = r + 1) (mid : (bfs D V u 3).card = r)
    (top : (bfs D V u 4).card ≤ r) (dip : (bfs D V u 5).card + 1 = r) :
    r ≤ (bfs D V u 6).card+(if 13 ≤ r then 0 else 1) := by
  classical
  let L := bfs D V u
  let Y (j : ℕ) := Yc D V L j
  have sub (m : ℕ) : Y m ⊆ L m := sdiff_subset
  have shield {m g} (m2 : 2 ≤ m) (m3 : m ≤ 3) (g1 : 1 ≤ g) (ac : QFree D (Y m) g)
      (size : (Y m).card ≤ g) (four : 4 ≤ (Y m).card) (next : (L (m+1)).card ≤ r) :
      ∃ H ⊆ puncture D V u 4, H.card=4 ∧ ∀ j, 4 ≤ j → j ≤ 5 →
        ∀ v ∈ L j, ∀ x ∈ H, D v x ≠ true := by
    obtain ⟨H,hy,hc,blind⟩ := protected_in_core free hu deg (sub m) ac g1 size four
      (fun _ vm => Yc_closed vm) next
    refine ⟨H,fun x hx => mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨by omega,by omega⟩,sub m (hy hx)⟩,hc,?_⟩
    intro j j4 j5
    exact blind j (by omega) (by omega)
  have chosen : ∃ H ⊆ puncture D V u 4, H.card=4 ∧ ∀ j, 4 ≤ j → j ≤ 5 →
      ∀ v ∈ L j, ∀ x ∈ H, D v x ≠ true := by
    by_cases ac : QFree D (L 2) (r+1)
    · exact shield (m := 2) (by decide) (by decide) (by omega) (ac.mono_set (sub _))
        ((card_le_card (sub _)).trans wide.le) (ExtWideTopCore.second_wide_core_four free hu deg r11 rq one wide) mid.le
    have flat (i : ℕ) (i1 : 1 ≤ i) (ik : i<2) : (bfs D V u i).card=r := by
      rwa [show i=1 by omega]
    have tails := (ExtSeparatedCycle.cyclic_wide_separated_floor free hu deg (by omega) rq
      (by decide : 2 ≤ 2) (by omega) flat wide mid ac).1
    change 2*(Tl D V L 3).card ≤ r+1 at tails
    have part : (Y 3).card+(Tl D V L 3).card=(L 3).card := card_sdiff_add_card_eq_card Tl_sub
    change (L 3).card=r at mid
    exact shield (m := 3) (by decide) (by decide) (by omega : 1 ≤ q)
      (free.mono_set ((sub 3).trans (bfs_sub hu _))) ((card_le_card (sub _)).trans (mid.le.trans rq))
      (by omega) top
  obtain ⟨H,hU,hc,blind⟩ := chosen
  have early : (puncture D V u 4).card ≤ 4*r+1 := by
    rw [puncture_card,show Icc 1 4 = {1,2,3,4} by decide]
    simp only [sum_insert (show 1 ∉ ({2,3,4} : Finset ℕ) by decide),
      sum_insert (show 2 ∉ ({3,4} : Finset ℕ) by decide),sum_insert (show 3 ∉ ({4} : Finset ℕ) by decide),
      sum_singleton,one,wide,mid]
    omega
  apply shielded_floor (k := 4) (p := 4) (d := 7) (h := 6) free hu deg
    (by omega) (by omega) (by decide) (by decide) hU hc blind
    (by simp only [Nat.reduceAdd] at *; omega) (by simp only [Nat.reduceAdd] at *; omega)
    (by simp only [Nat.reduceAdd] at *; omega) (ExtCapstoneDegree.capstone_degree (by decide) (by omega) (by omega))
  split <;> simp only [Nat.reduceAdd,Nat.reduceSub,Nat.reduceMul] <;> omega

#print axioms second_rise_narrow_floor
end LeanCH.BR.ExtSecondRiseDiscount

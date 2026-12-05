import checkpoints.laws_external_20261130.results.ext_dense_tight_boundary
import checkpoints.laws_external_20261130.results.ext_strict_core_donors
import LeanCH.BR.BRTwoBallEquality
import checkpoints.laws_external_20261130.results.ext_d3_first_subdiagonal

namespace LeanCH.BR.ExtDenseTightBoundary
open Finset BRq2 BRq3 BR45 BRsub BRsGen WeightedSD Compose.Boundary

private theorem distinct_columns {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 1 ≤ q)
    (hf : QFree D V q) (sat : Sat q D V) {a b : ℕ} (av : a ∈ V) (bv : b ∈ V) (ne : a ≠ b)
    (same : inN D V a = inN D V b) : False := by
  have transfer (x) (xv : x ∈ V) (e : D x b=true) : D x a=true := by
    have mem : x ∈ inN D V b := mem_inN.mpr ⟨xv,e⟩
    rw [←same] at mem
    exact (mem_inN.mp mem).2
  have no : D b a ≠ true := by
    intro edge
    have mem : b ∈ inN D V a := mem_inN.mpr ⟨bv,edge⟩
    rw [same] at mem
    exact loopfree hf hq bv (mem_inN.mp mem).2
  obtain ⟨_,j,le,w⟩ := mem_ball.mp (sat a av b bv no)
  cases j with
  | zero => cases w; exact ne rfl
  | succ j =>
    obtain ⟨x,p,_,edge⟩ := w.unsnoc
    have xv : x ∈ V := by rcases p.end_mem_or with rfl | h <;> assumption
    exact hf a (j+1) (by omega) (by omega) (p.snoc av (transfer _ xv edge))

/-- Any saturated diregular first-subdiagonal host has a full second ball. -/
theorem first_dense_second {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (cut : 2 ≤ q)
    (degree : r = q + 1) (hf : QFree D V q) (sat : Sat q D V)
    (out : OutEq r D V) (inc : ∀ x ∈ V, (inN D V x).card = r) (u : ℕ) (uv : u ∈ V) :
    2*r+1 ≤ (ball D V u 2).card := by
  classical
  let A := outN D V u
  let B := ball D V u 2 \ ball D V u 1
  have av : A ⊆ V := fun _ h => (mem_outN.mp h).1
  have bv : B ⊆ V := fun _ h => ball_subset (mem_sdiff.mp h).1
  have aN : A.card=r := out u uv
  have first : ball D V u 1=insert u A := by ext x; rw [mem_ball_one uv,mem_insert]
  have one : (ball D V u 1).card=r+1 := by
    rw [first,card_insert_of_notMem (fun h => loopfree hf (by omega) uv (mem_outN.mp h).2),aN]
  have bs := card_sdiff_add_card_eq_card (ball_mono_radius (D:=D) (W:=V) (u:=u) (by decide : 1 ≤ 2))
  change B.card + (ball D V u 1).card = (ball D V u 2).card at bs
  by_contra! failure
  have small : B.card<r := by omega
  have cover {a} (aa : a ∈ A) : outN D V a ⊆ outN D A a ∪ B := by
    intro x hx
    by_cases xa : x ∈ A
    · exact mem_union_left _ (mem_outN.mpr ⟨xa,(mem_outN.mp hx).2⟩)
    have ax := (mem_outN.mp hx).2
    have full := ball_step (ball_of_adj (av aa) (mem_outN.mp aa).2) (mem_outN.mp hx).1 ax
    apply mem_union_right _ (mem_sdiff.mpr ⟨full,?_⟩)
    intro h
    rcases (mem_ball_one uv).mp h with rfl | hit
    · exact no_back_arc hf uv (ball_of_adj (av aa) (mem_outN.mp aa).2) (by omega) ax
    exact xa hit
  have cap (a) (aa : a ∈ A) : r ≤ (outN D A a).card+B.card :=
    (out a (av aa)) ▸ (card_le_card (cover aa)).trans (card_union_le _ _)
  have pos (a) (aa : a ∈ A) : 1 ≤ (outN D A a).card := by have := cap a aa; omega
  have alive : A.Nonempty := card_pos.mp (by omega)
  have donors := ExtStrictCoreDonors.strict_core_donors (by omega : 1 ≤ q) (hf.mono_set av) alive pos (by omega)
  have eq := eq_of_subset_of_card_le (filter_subset (fun a => (outN D A a).card=1) A) (by omega)
  have internal (a) (aa : a ∈ A) : (outN D A a).card=1 := by
    have h : a ∈ A.filter (fun x => (outN D A x).card=1) := eq.symm ▸ aa
    exact (mem_filter.mp h).2
  obtain ⟨p,pa⟩ := alive
  have bN : B.card=r-1 := by have := cap p pa; rw [internal p pa] at this; omega
  have all (b) (bb : b ∈ B) : inN D V b=A := by
    apply (eq_of_subset_of_card_le (s:=A) (t:=inN D V b) ?_ ?_).symm
    · intro a aa
      have fill : outN D V a=outN D A a ∪ B := by
        apply eq_of_subset_of_card_le (cover aa)
        apply (card_union_le _ _).trans
        rw [internal a aa,out a (av aa)]
        omega
      have mem : b ∈ outN D V a := fill ▸ mem_union_right _ bb
      exact mem_inN.mpr ⟨av aa,(mem_outN.mp mem).2⟩
    rw [inc b (bv bb),aN]
  obtain ⟨x,xb,y,yb,ne⟩ := one_lt_card.mp (show 1<B.card by omega)
  exact distinct_columns (by omega) hf sat (bv xb) (bv yb) ne ((all x xb).trans (all y yb).symm)

theorem exact_four_five {D : CH.Digraph} {V : Finset ℕ} (hf : QFree D V 4)
    (ord : V.card = 21) (hm : ∀ x ∈ V, 5 ≤ (outN D V x).card) :
    ∀ u ∈ V, ∀ j ≤ 4, (ball D V u j).card=1+j*5 := by
  classical
  have br := BR45.br_four_five
  have size : V.card=4*5+1 := ord
  have out := boundary_regular_out_on_set br hf (fun x hx => loopfree hf (by decide) hx) size hm
  have sat := sat_of_forced_out_regular
    (fun E ef em => boundary_regular_out_on_set br ef (fun x hx => loopfree ef (by decide) hx) size em) hf hm
  have inc := incoming (by decide : 1 ≤ 4) br hf size hm
  have lower := first_dense_second (by decide : 2 ≤ 4) (r:=5) rfl hf sat out inc
  intro u uv j lim
  obtain ⟨three,four⟩ := terminal_balls (by decide : 1 ≤ 4) br hf size hm u uv
  have eq := two_balls_boundary_cards hf (by decide : 2+2 ≤ 4) lower lower (by omega) u uv
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl | rfl | rfl | rfl | rfl
  · have e : ball D V u 0={u} := by
      ext x
      rw [mem_singleton]
      exact ⟨eq_of_mem_ball_zero,fun h => h.symm ▸ self_mem_ball uv⟩
    simp [e]
  · have e : ball D V u 1=insert u (outN D V u) := by ext x; rw [mem_ball_one uv,mem_insert]
    rw [e,card_insert_of_notMem (fun h => loopfree hf (by decide) uv (mem_outN.mp h).2),out u uv]
  · exact eq.1
  · exact three
  · rw [four,ord]

/-- info: 'LeanCH.BR.ExtDenseTightBoundary.first_dense_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_dense_second
/-- info: 'LeanCH.BR.ExtDenseTightBoundary.exact_four_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exact_four_five
/-- The low dense rows acquire (D) directly from tight order and minimum outdegree. -/
theorem tight_first_dense_dominance {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (cut : q = 3 ∨ q = 4) (hf : QFree D V q) (ord : V.card = q*(q + 1) + 1)
    (hm : ∀ x ∈ V, q + 1 ≤ (outN D V x).card) :
    ExtD3Dominance.DominatingRows D V ∧ ExtD3Dominance.DominatingRows (ExtD3Dominance.rev D) V := by
  apply ExtD3Dominance.law_D_first_subdiagonal _ hf ord (by omega)
  rcases cut with rfl | rfl
  · exact exact_three_through_seven (r:=4) (by decide) (by decide) hf ord hm
  · exact exact_four_five hf ord hm

/-- info: 'LeanCH.BR.ExtDenseTightBoundary.tight_first_dense_dominance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tight_first_dense_dominance
end LeanCH.BR.ExtDenseTightBoundary



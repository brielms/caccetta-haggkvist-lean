import checkpoints.laws_external_20261130.results.ext_tight_dip_and_window

namespace LeanCH.BR.ExtBoundaryFan
open Finset BRq2 BRq3 ExtTightDipAndWindow

/-- A head set missing a target cannot spend only e heads outside the target. -/
theorem complete_of_small_leak {A N : Finset ℕ} {r e : ℕ}
    (deg : r ≤ A.card) (width : N.card + e ≤ r) (leak : (A \ N).card ≤ e) :
    N ⊆ A := by
  have h := card_sdiff_add_card_inter A N
  have eq : A ∩ N = N := eq_of_subset_of_card_le inter_subset_right (by omega)
  calc
    N = A ∩ N := eq.symm
    _ ⊆ A := inter_subset_left

/-- If all vertices miss a target, deleting the target costs at most |N|−1 heads. -/
theorem boundary_fan_of_shortCycle {D : CH.Digraph} {U N : Finset ℕ} {q r e : ℕ}
    (ne : U.Nonempty) (free : QFree D U q) (width : N.card + e ≤ r)
    (deg : ∀ u ∈ U, r ≤ (outN D (U ∪ N) u).card)
    (sc : ShortCycle U.card (e + 1) q) :
    ∃ u ∈ U, N ⊆ outN D (U ∪ N) u := by
  classical
  by_contra fail
  refine sc D U ne le_rfl ?_ free
  intro u hu
  have sub : outN D (U ∪ N) u \ N ⊆ outN D U u := by
    intro v hv
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hv
    obtain ⟨hm, arc⟩ := mem_outN.mp ha
    exact mem_outN.mpr ⟨(mem_union.mp hm).resolve_right hn, arc⟩
  by_contra! h
  have bound := card_le_card sub
  exact fail ⟨u, hu, complete_of_small_leak (deg u hu) width (by omega)⟩

/-- A threshold on the observed widths discharges the short-cycle hypothesis. -/
theorem boundary_fan_of_size {D : CH.Digraph} {U N : Finset ℕ} {q r e : ℕ}
    (ne : U.Nonempty) (free : QFree D U q) (width : N.card + e ≤ r)
    (deg : ∀ u ∈ U, r ≤ (outN D (U ∪ N) u).card)
    (small : 2 * U.card < (q + 1) * (e + 2)) :
    ∃ u ∈ U, N ⊆ outN D (U ∪ N) u :=
  boundary_fan_of_shortCycle ne free width deg (shortCycle_of_cs (by omega) small)

/-- The fan lies in the penultimate shell: earlier shells cannot reach N in one step. -/
theorem bfs_tight_fan_of_size {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (kq : k + 1 ≤ q) (neP : (bfs D V u k).Nonempty) (hk : 1 ≤ k)
    (neN : (bfs D V u (k + 1)).Nonempty) (width : (bfs D V u (k + 1)).card + e ≤ r)
    (small : 2 * (∑ i ∈ Icc 1 k, (bfs D V u i).card) < (q + 1) * (e + 2)) :
    ∃ p ∈ bfs D V u k, bfs D V u (k+1) ⊆ outN D V p := by
  classical
  let U := (Icc 1 k).biUnion (bfs D V u)
  let N := bfs D V u (k+1)
  have incl : U ⊆ V := by
    intro v hv
    obtain ⟨i, _, h⟩ := mem_biUnion.mp hv
    exact bfs_sub hu i h
  have ne : U.Nonempty := by
    obtain ⟨p,hp⟩ := neP
    exact ⟨p, mem_biUnion.mpr ⟨k,mem_Icc.mpr ⟨hk,le_rfl⟩,hp⟩⟩
  have cap : 2*U.card < (q+1)*(e+2) := by
    simpa only [U, card_biUnion (fun a _ b _ hab => bfs_disj a b hab)] using small
  have closed : ∀ v ∈ U, outN D V v ⊆ outN D (U ∪ N) v := by
    intro v hv x hx
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    obtain ⟨ipos,ik⟩ := mem_Icc.mp hi
    obtain ⟨j,hj,jx⟩ := bfs_step free hu i ipos (by omega) v vi x hx
    have jp : 0 < j := by
      by_contra! hz
      have he : j = 0 := by omega
      subst j
      have eq := BRq3.walk_zero (bfs_depth 0 x jx)
      have w := bfs_depth i v vi
      rw [eq] at w
      exact free x (i+1) (by omega) (by omega) (w.snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
    apply mem_outN.mpr
    refine ⟨?_, (mem_outN.mp hx).2⟩
    by_cases htop : j = k+1
    · subst j
      exact mem_union_right _ jx
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨jp,by omega⟩,jx⟩)
  obtain ⟨p,hp,fan⟩ := boundary_fan_of_size (N := N) ne (free.mono_set incl) width
    (fun v hv => (deg v (incl hv)).trans (card_le_card (closed v hv))) cap
  have full : N ⊆ outN D V p := fun x hx =>
    mem_outN.mpr ⟨bfs_sub hu _ hx,(mem_outN.mp (fan hx)).2⟩
  obtain ⟨i,hi,pi⟩ := mem_biUnion.mp hp
  obtain ⟨ipos,ik⟩ := mem_Icc.mp hi
  obtain ⟨x,xN⟩ := neN
  obtain ⟨j,hj,jx⟩ := bfs_step free hu i ipos (by omega) p pi x (full xN)
  have eq : j = k+1 := by
    by_contra h
    exact disjoint_left.mp (bfs_disj j (k+1) h) jx xN
  have ie : i = k := by omega
  exact ⟨p,ie ▸ pi,full⟩

#print axioms bfs_tight_fan_of_size
#print axioms complete_of_small_leak
#print axioms boundary_fan_of_shortCycle
#print axioms boundary_fan_of_size
end LeanCH.BR.ExtBoundaryFan

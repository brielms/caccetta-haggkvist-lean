import checkpoints.above_diagonal.AboveDiagonalAll
import checkpoints.shen_extension.RigidHost
import checkpoints.shen_extension.ReachDescentCatalog

/-! In a critical-order graph, choose a row with few internal heads from each
of `q+1` disjoint sets. Their external head incidences exceed the vertex
budget. This also measures the obstruction for cyclic blocks with stray arcs. -/

namespace LeanCH.BR.BlockExits
open Finset BRq2 BRq3

/-- The diagonal theorem controls the minimum internal row on every set of at
most `q²` vertices, independently of the ambient outdegree. -/
theorem exists_sparse_row {D : CH.Digraph} {S : Finset ℕ} {q : ℕ}
    (free : QFree D S q) (live : S.Nonempty) (small : S.card ≤ q * q) :
    ∃ u ∈ S, q * (outN D S u).card < S.card := by
  obtain ⟨u, hu, least⟩ := exists_min_image S (fun x => (outN D S x).card) live
  let d := (outN D S u).card
  have bound := LeanCH.Results.above_diagonal_all (min_le_right d q) D S live
    (fun x hx => (min_le_left d q).trans (least x hx)) free
  have le : d ≤ q := by
    by_contra! large
    rw [min_eq_right large.le] at bound
    omega
  rw [min_eq_left le] at bound
  exact ⟨u, hu, bound⟩

private theorem sum_sizes_le {ι : Type*} [DecidableEq ι] {I : Finset ι}
    {V : Finset ℕ} {B : ι → Finset ℕ} (inside : ∀ i ∈ I, B i ⊆ V)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    ∑ i ∈ I, (B i).card ≤ V.card := by
  rw [← card_biUnion disj]
  exact card_le_card fun x hx => by
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp hx
    exact inside i hi hx

/-- A choice from each block witnesses at least `qr+2` external head incidences.
A lower-degree induction can supply `localRow` on larger blocks as well. -/
theorem external_rows {ι : Type*} [DecidableEq ι] {I : Finset ι} {B : ι → Finset ℕ}
    {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (count : I.card = q + 1)
    (inside : ∀ i ∈ I, B i ⊆ V) (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (critical : V.card ≤ q * r)
    (localRow : ∀ i ∈ I, ∃ u ∈ B i, q * (outN D (B i) u).card < (B i).card) :
    ∃ row : ι → ℕ, (∀ i ∈ I, row i ∈ B i) ∧
      q*r + 2 ≤ ∑ i ∈ I, (outN D (V \ B i) (row i)).card := by
  classical
  let row (i : ι) := if h : i ∈ I then (localRow i h).choose else 0
  have spec (i) (hi : i ∈ I) : row i ∈ B i ∧
      q * (outN D (B i) (row i)).card < (B i).card := by
    simpa only [row, dite_eq_left hi] using (localRow i hi).choose_spec
  let inner (i : ι) := (outN D (B i) (row i)).card
  let outer (i : ι) := (outN D (V \ B i) (row i)).card
  have size := sum_sizes_le inside disj
  have control : (∑ i ∈ I, (q * inner i + 1)) ≤ ∑ i ∈ I, (B i).card :=
    sum_le_sum fun i hi => (spec i hi).2
  rw [sum_add_distrib, ← mul_sum] at control
  simp only [sum_const, smul_eq_mul, mul_one, count] at control
  have available : (∑ i ∈ I, inner i) + 2 ≤ r := by
    by_contra! short
    have opposite : q*r ≤ q*((∑ i ∈ I, inner i)+1) := Nat.mul_le_mul_left q (by omega)
    rw [Nat.mul_add, Nat.mul_one] at opposite
    omega
  have split (i) (hi : i ∈ I) : r ≤ inner i + outer i := by
    have eq : outN D V (row i) ∩ B i = outN D (B i) (row i) := by
      ext w
      simp only [mem_inter, mem_outN]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨inside i hi h.1, h.2⟩, h.1⟩⟩
    have e := card_sdiff_add_card_inter (outN D V (row i)) (B i)
    rw [eq, ← RigidHost.outN_sdiff] at e
    have deg := degree (row i) (inside i hi (spec i hi).1)
    dsimp [inner, outer]
    omega
  have allRows : (∑ _i ∈ I, r) ≤ ∑ i ∈ I, (inner i + outer i) := sum_le_sum split
  rw [sum_add_distrib, sum_const, smul_eq_mul, count, Nat.succ_mul] at allRows
  exact ⟨row, fun i hi => (spec i hi).1, by change q*r+2 ≤ ∑ i ∈ I, outer i; omega⟩

/-- At critical order each block omits at least one vertex from each of the
other `q` blocks, so it lies in the domain of the lower-degree induction. -/
theorem critical_external_rows {ι : Type*} [DecidableEq ι] {I : Finset ι} {B : ι → Finset ℕ}
    {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (free : QFree D V q) (positive : 1 ≤ r)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (critical : V.card ≤ q * r)
    (lower : ∀ d, d < r → BypassRepair.NoHost q d)
    (count : I.card = q + 1) (live : ∀ i ∈ I, (B i).Nonempty) (inside : ∀ i ∈ I, B i ⊆ V)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j)) :
    ∃ row : ι → ℕ, (∀ i ∈ I, row i ∈ B i) ∧
      q*r+2 ≤ ∑ i ∈ I, (outN D (V \ B i) (row i)).card := by
  apply external_rows count inside disj degree critical
  intro i hi
  have small : (B i).card ≤ q*(r-1) := by
    have others : (∑ _j ∈ I.erase i, 1) ≤ ∑ j ∈ I.erase i, (B j).card :=
      sum_le_sum fun j hj => card_pos.mpr (live j (mem_erase.mp hj).2)
    have sum := sum_erase_add (s := I) (fun j => (B j).card) hi
    have size := sum_sizes_le inside disj
    simp only [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hi, count,
      Nat.add_sub_cancel] at others
    have split : q*r = q*(r-1)+q := by
      conv_lhs => rw [← Nat.sub_add_cancel positive]
      exact Nat.mul_succ q (r-1)
    rw [split] at critical
    omega
  obtain ⟨u, hu, least⟩ := exists_min_image (B i) (fun x => (outN D (B i) x).card) (live i hi)
  let d := (outN D (B i) u).card
  have bound : q * min d (r-1) < (B i).card := by
    apply lt_of_not_ge
    intro lack
    exact lower _ (lt_of_le_of_lt (min_le_right ..) (by omega : r-1 < r)) D (B i) (live i hi)
      lack (free.mono_set (inside i hi)) (fun x hx => (min_le_left ..).trans (least x hx))
  have le : d ≤ r-1 := by
    by_contra! large
    rw [min_eq_right large.le] at bound
    omega
  rw [min_eq_left le] at bound
  exact ⟨u, hu, bound⟩

/-- Distinct receiver sets can account for at most one external incidence per
ambient vertex. The excess counts individual arcs from the selected rows. -/
theorem spill_of_external {ι : Type*} [DecidableEq ι] {I : Finset ι} {B A : ι → Finset ℕ}
    {D : CH.Digraph} {V : Finset ℕ} {row : ι → ℕ} {m : ℕ}
    (external : m ≤ ∑ i ∈ I, (outN D (V \ B i) (row i)).card)
    (targets : ∀ i ∈ I, A i ⊆ V)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) :
    m ≤ V.card + ∑ i ∈ I, ((outN D (V \ B i) (row i)) \ A i).card := by
  let E (i : ι) := outN D (V \ B i) (row i)
  have bound : ∀ i ∈ I, (E i).card ≤ (A i).card + (E i \ A i).card := by
    intro i _
    have e := card_sdiff_add_card_inter (E i) (A i)
    have b := card_le_card (inter_subset_right (s₁ := E i) (s₂ := A i))
    omega
  have allRows := sum_le_sum bound
  rw [sum_add_distrib] at allRows
  exact external.trans (allRows.trans (Nat.add_le_add_right (sum_sizes_le targets disj) _))

/-- A family with one disjoint set of allowed receivers per block forces a
short cycle at critical order, even if one external arc escapes these sets.
The source blocks may have arbitrary shape, each with order at most `q²`.
The receiver sets need not coincide with the source blocks. -/
theorem no_confined_family {ι : Type*} [DecidableEq ι] {I : Finset ι} {B A : ι → Finset ℕ}
    {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (free : QFree D V q)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) (count : I.card = q + 1)
    (live : ∀ i ∈ I, (B i).Nonempty) (inside : ∀ i ∈ I, B i ⊆ V)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (small : ∀ i ∈ I, (B i).card ≤ q * q)
    (targets : ∀ i ∈ I, A i ⊆ V)
    (separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (spill : ∀ row : ι → ℕ, (∀ i ∈ I, row i ∈ B i) →
      (∑ i ∈ I, ((outN D (V \ B i) (row i)) \ A i).card) ≤ 1) : q*r < V.card := by
  by_contra! crit
  obtain ⟨row, mem, ext⟩ := external_rows count inside disj degree crit
    (fun i hi => exists_sparse_row (free.mono_set (inside i hi)) (live i hi) (small i hi))
  have forced := spill_of_external ext targets separate
  have cap := spill row mem
  omega

/-- For arbitrary orders on the entire row `r=q+1`, any putative
counterexample forces at least two exceptional arc incidences across the
chosen rows, plus the deficit between the actual and critical orders. -/
theorem first_subdiagonal_spill {ι : Type*} [DecidableEq ι] {I : Finset ι} {B A : ι → Finset ℕ}
    {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (free : QFree D V q)
    (degree : ∀ u ∈ V, q + 1 ≤ (outN D V u).card) (critical : V.card ≤ q * (q + 1))
    (count : I.card = q + 1) (live : ∀ i ∈ I, (B i).Nonempty) (inside : ∀ i ∈ I, B i ⊆ V)
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (B i) (B j))
    (targets : ∀ i ∈ I, A i ⊆ V)
    (separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j)) :
    ∃ row : ι → ℕ, (∀ i ∈ I, row i ∈ B i) ∧
      q*(q+1)+2 ≤ V.card + ∑ i ∈ I, ((outN D (V \ B i) (row i)) \ A i).card := by
  obtain ⟨row, mem, ext⟩ := critical_external_rows free (by omega) degree critical
    (fun d hd E W ne cap hf deg =>
      (LeanCH.Results.above_diagonal_all (by omega : d ≤ q) E W ne deg hf).not_ge cap)
    count live inside disj
  exact ⟨row, mem, spill_of_external ext targets separate⟩

/-- info: 'LeanCH.BR.BlockExits.no_confined_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_confined_family
/-- info: 'LeanCH.BR.BlockExits.first_subdiagonal_spill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms first_subdiagonal_spill


/-- A family of source blocks and target sets at the critical order. An arc
that misses the assigned target is only charged if it also leaves its source
block. Unused order up to `qr` increases the allowable charge. -/
structure Confined (D : CH.Digraph) (V : Finset ℕ) (q r : ℕ) where
  index : Finset ℕ
  block : ℕ → Finset ℕ
  target : ℕ → Finset ℕ
  count : index.card = q+1
  live : ∀ i ∈ index, (block i).Nonempty
  inside : ∀ i ∈ index, block i ⊆ V
  disjoint : ∀ i ∈ index, ∀ j ∈ index, i ≠ j → Disjoint (block i) (block j)
  target_inside : ∀ i ∈ index, target i ⊆ V
  target_disjoint : ∀ i ∈ index, ∀ j ∈ index, i ≠ j → Disjoint (target i) (target j)
  charge : ∀ row : ℕ → ℕ, (∀ i ∈ index, row i ∈ block i) →
    V.card + (∑ i ∈ index, ((outN D (V \ block i) (row i)) \ target i).card) ≤ q*r+1

/-- This is the all-parameter structural obstruction for the actual minimal
child used by `BypassDegreeDescent.from_root_minimal`. -/
theorem minimal_child_unconfined {p : CHRuleCatalog.Input} (bad : CHRuleCatalog.Bad p)
    (least : BypassDegreeDescent.MinimalChild p) :
    IsEmpty (Confined p.D (range p.n) (CHRuleCatalog.cutoff p) p.s) := by
  let q := CHRuleCatalog.cutoff p
  have hs := bad.degree_pos
  have hn := bad.order
  have cap : p.n ≤ q*p.s := by
    have rem := Nat.mod_lt (p.n+p.s-1) hs
    have div := Nat.mod_add_div (p.n+p.s-1) p.s
    rw [Nat.mul_comm p.s] at div
    dsimp [q, CHRuleCatalog.cutoff, CH.ceilDiv]
    omega
  have hq : 0 < q := by
    by_contra! hz
    have e : q = 0 := by omega
    rw [e, Nat.zero_mul] at cap
    omega
  refine ⟨fun C => ?_⟩
  obtain ⟨row, mem, ext⟩ := critical_external_rows (qfree_of_noShort bad.loopless bad.missing)
    hs (fun u hu => Compose.FloorSix.out_card bad.degree (mem_range.mp hu))
    (by simpa only [card_range] using cap) (ReachDescentCatalog.lower_quotas least hq)
    C.count C.live C.inside C.disjoint
  have forced := spill_of_external ext C.target_inside C.target_disjoint
  have charge := C.charge row mem
  omega

/-- To close full CH by this route it suffices to find one confined family on
each minimal child below the diagonal. -/
theorem ch_of_confined_minimal_children
    (find : ∀ p : CHRuleCatalog.Input, CHRuleCatalog.Bad p → BypassDegreeDescent.MinimalChild p →
      CHRuleCatalog.cutoff p < p.s → Nonempty (Confined p.D (range p.n) (CHRuleCatalog.cutoff p) p.s)) :
    CH.CaccettaHaggkvistConjecture := by
  apply BypassDegreeDescent.from_root_minimal
  intro _ _ p _ bad _ _ _ least
  by_cases above : p.s ≤ CHRuleCatalog.cutoff p
  · exact LeanCH.Results.ch_of_deg_le_ceilDiv p.D bad.order bad.degree_pos above bad.loopless bad.degree
  · obtain ⟨C⟩ := find p bad least (lt_of_not_ge above)
    exact False.elim ((minimal_child_unconfined bad least).false C)

/-- info: 'LeanCH.BR.BlockExits.ch_of_confined_minimal_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ch_of_confined_minimal_children

end LeanCH.BR.BlockExits

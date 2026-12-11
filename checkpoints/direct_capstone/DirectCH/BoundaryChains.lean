import checkpoints.direct_capstone.DirectCH.CycleExterior
import checkpoints.direct_capstone.DirectCH.BoundaryCertificate

/-! # Charging degree excess to chains of singleton rows at order 2q + 1

A vertex at the end of a chain of k singleton rows can contribute at
most k to the outdegree excess above two. Summing the chain lengths
counts each singleton row exactly once. At equality the exterior
spacing result also controls the indegrees at the starts of chains.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

noncomputable section
open Finset
namespace CycleExterior

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} {D : V → V → Prop}

/-- Walk backwards, using edges whose tail is in L. Counting the number
of steps until the first vertex outside f(L) gives the chain length. -/
theorem chain_lengths (hf : IsQFree D q) (L : Finset V) (hl : L.card ≤ q)
    (f : V → V) (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i) :
    ∃ d : V → ℕ, (∀ i, d i ≤ L.card) ∧
      (∀ i ∉ L.image f, d i = 0) ∧
      (∀ i ∈ L, d (f i) = d i + 1) ∧
      (∀ i, ∃ s ∉ L.image f, hasWalk (fun x y => y ∈ L ∧ D y x) (d i) i s) ∧
      ∑ i ∈ Lᶜ, d i = L.card := by
  classical
  let E := fun x y => y ∈ L ∧ D y x
  let M := L.image f
  have free : IsQFree E q := isQFree_mono (fun _ _ h => h.2) (isQFree_revAdj hf)
  let stop (i : V) (k : ℕ) := ∃ s ∉ M, hasWalk E k i s
  have path (i : V) : ∃ k ≤ L.card, stop i k := by
    by_cases hi : i ∈ M
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
      have e : E (f a) a := ⟨ha, (row a ha _).mpr rfl⟩
      obtain ⟨z, _, ⟨k, hk, hw⟩, sink⟩ := reachable_sink free (f a) L hl ⟨a, ha, e⟩
      refine ⟨k, hk, z, ?_, hw⟩
      intro hz
      obtain ⟨b, hb, h⟩ := mem_image.mp hz
      exact sink b hb ⟨hb, (row b hb z).mpr h⟩
    exact ⟨0, Nat.zero_le _, i, hi, rfl⟩
  have ex (i : V) : ∃ k, stop i k := by
    obtain ⟨k, _, hk⟩ := path i
    exact ⟨k, hk⟩
  let d := fun i => Nat.find (ex i)
  have hd (i : V) : stop i (d i) := Nat.find_spec (ex i)
  have le (i : V) {k : ℕ} (h : stop i k) : d i ≤ k := Nat.find_min' (ex i) h
  have zero (i : V) (hi : i ∉ M) : d i = 0 := Nat.eq_zero_of_le_zero (le i ⟨i, hi, rfl⟩)
  have next (i : V) (hi : i ∈ L) : d (f i) = d i + 1 := by
    apply le_antisymm
    · obtain ⟨s, hs, hw⟩ := hd i
      exact le _ ⟨s, hs, i, ⟨hi, (row i hi _).mpr rfl⟩, hw⟩
    · obtain ⟨s, hs, hw⟩ := hd (f i)
      cases hk : d (f i) with
      | zero =>
        rw [hk] at hw
        exact (hs (mem_image.mpr ⟨i, hi, hw⟩)).elim
      | succ k =>
        rw [hk] at hw
        obtain ⟨u, ⟨_, hu⟩, w⟩ := hw
        have he := col i hi u hu
        exact Nat.succ_le_succ (le i ⟨s, hs, he ▸ w⟩)
  refine ⟨d, ?_, zero, next, hd, ?_⟩
  · intro i
    obtain ⟨k, hk, h⟩ := path i
    exact (le i h).trans hk
  have inj : Set.InjOn f L := by
    intro i hi j hj h
    exact col j hj i ((row i hi _).mpr h)
  have sm : ∑ i, d i = (∑ i ∈ L, d i) + L.card := by
    calc
      _ = ∑ j ∈ M, d j := (sum_subset (subset_univ M) (fun j _ hj => zero j hj)).symm
      _ = ∑ i ∈ L, d (f i) := sum_image inj
      _ = ∑ i ∈ L, (d i + 1) := sum_congr rfl next
      _ = _ := by simp [sum_add_distrib]
  exact Nat.add_left_cancel ((L.sum_add_sum_compl d).trans sm)

/-- Bound the degree at the end of an actual chain, recording both
the excess bound and what equality says about the starting vertex. -/
theorem chain_bound [DecidableRel D] (hf : IsQFree D q) (hm : Fintype.card V = 2 * q + 1)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ x y, D x y → hasWalk D q y x) (incoming : ∀ y, ∃ x, D x y)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    (f : V → V) (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    {k : ℕ} (hk : k ≤ q) {x s : V} (hs : s ∉ L.image f)
    (hw : hasWalk (fun a b => b ∈ L ∧ D b a) k x s) :
    (outN D x).card ≤ k + 2 ∧
      ((outN D x).card = k + 2 → k + 1 < q → (inN D s).card ≤ 2) := by
  obtain ⟨a, ha⟩ := incoming s
  have hbranch : 1 < (outN D a).card := by
    by_contra! h
    have hl := (mem a).mpr h
    exact hs (mem_image.mpr ⟨a, hl, (row a hl _).mp ha⟩)
  obtain ⟨p, hp, h0, he, step⟩ := index_return ha (ret a s ha)
  have same (l : ℕ) (y : V) (hl : l ≤ q) (w : hasWalk (fun a b => b ∈ L ∧ D b a) l y s) :
      p l = y := by
    induction l generalizing y with
    | zero => exact h0.trans (show y = s from w).symm
    | succ l ih =>
      obtain ⟨u, ⟨hu, huy⟩, path⟩ := w
      have hpu := step l (by omega)
      rw [ih u (by omega) path] at hpu
      exact ((row u hu _).mp hpu).symm.trans ((row u hu _).mp huy)
  have res := boundary_spacing hf sep rev p step he hk (by rwa [hp]) hm
  rwa [same k x hk hw, h0] at res

/-- If the total excess pays for all singleton rows, every chain must
be tight. A vertex of indegree above two at the start of a chain then
forces a chain of the maximum possible length. -/
theorem extreme_chain [DecidableRel D] (hf : IsQFree D q) (hm : Fintype.card V = 2 * q + 1)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (rev : ∀ x y, x ≠ y → ∃ z, D z x ∧ ¬ D z y)
    (ret : ∀ x y, D x y → hasWalk D q y x) (incoming : ∀ y, ∃ x, D x y)
    (L : Finset V) (mem : ∀ x, x ∈ L ↔ (outN D x).card ≤ 1)
    (f : V → V) (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    (hl : L.card < q) (cost : L.card ≤ ∑ i, ((outN D i).card - 2))
    (high : ∃ s, 2 < (inN D s).card) :
    L.card = q - 1 ∧ (∑ i, ((outN D i).card - 2)) = q - 1 ∧
      ∃ i, (outN D i).card = q + 1 := by
  classical
  obtain ⟨d, bound, zero, next, chain, total⟩ := chain_lengths hf L hl.le f row col
  let E := fun i j => j ∈ L ∧ D j i
  let e := fun i => (outN D i).card - 2
  have cap (i : V) : e i ≤ d i := by
    obtain ⟨s, hs, hw⟩ := chain i
    have h := (chain_bound hf hm sep rev ret incoming L mem f row
      ((bound i).trans hl.le) hs hw).1
    unfold e
    omega
  have sum : ∑ i ∈ Lᶜ, e i = ∑ i, e i := by
    apply sum_subset (subset_univ _)
    intro i _ hi
    have := (mem i).mp (notMem_compl.mp hi)
    exact Nat.sub_eq_zero_of_le (by omega)
  have equal : ∑ i ∈ Lᶜ, e i = ∑ i ∈ Lᶜ, d i :=
    le_antisymm (sum_le_sum fun i _ => cap i) (by rw [total, sum]; exact cost)
  have tight (i : V) (hi : i ∉ L) : (outN D i).card = d i + 2 := by
    have h : e i = d i := by
      by_contra hn
      have lt := sum_lt_sum (s := Lᶜ) (f := e) (g := d) (fun j _ => cap j)
        ⟨i, mem_compl.mpr hi, lt_of_le_of_ne (cap i) hn⟩
      exact equal.not_lt lt
    have := mt (mem i).mpr hi
    unfold e at h
    omega
  obtain ⟨s, hs⟩ := high
  have ns : s ∉ L.image f := by
    intro h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    have one : (inN D (f i)).card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      (col i hi x (mem_inN.mp hx)).trans (col i hi y (mem_inN.mp hy)).symm
    omega
  let starts := univ.filter (fun i => hasWalk E (d i) i s)
  have init : s ∈ starts := mem_filter.mpr ⟨mem_univ _, by rw [zero s ns]; rfl⟩
  obtain ⟨x, hx, largest⟩ := exists_max_image starts d ⟨s, init⟩
  have hw := (mem_filter.mp hx).2
  have nx : x ∉ L := by
    intro h
    have hnew : f x ∈ starts := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [next x h]
      exact ⟨x, ⟨h, (row x h _).mpr rfl⟩, hw⟩
    have := largest _ hnew
    have := next x h
    omega
  have hxq := bound x
  have eq := tight x nx
  have lim := (chain_bound hf hm sep rev ret incoming L mem f row (hxq.trans hl.le) ns hw).2 eq
  have full : L.card = q - 1 := by omega
  refine ⟨full, ?_, x, by omega⟩
  exact sum.symm.trans (equal.trans (total.trans full))

end CycleExterior

/-- No critical obstruction occurs at the first order after 2q.
The global lower bound and the chain upper bound force equality. -/
theorem PurePSDCriticalObstruction.no_boundary {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hm : m = 2 * q + 1) : False := by
  classical
  let _ := P.decAdj
  have hq := P.hq
  have sep (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj x z ∧ ¬ P.adj y z := by
    by_contra! h
    exact P.not_outN_subset hne (fun _ hz => mem_outN.mpr (h _ (mem_outN.mp hz)))
  have rev (x y : Fin m) (hne : x ≠ y) : ∃ z, P.adj z x ∧ ¬ P.adj z y := by
    by_contra! h
    exact P.not_inN_subset hne (fun _ hz => mem_inN.mpr (h _ (mem_inN.mp hz)))
  have ret (x y : Fin m) (h : P.adj x y) : hasWalk P.adj q y x := by
    obtain ⟨u, hux, _, hyu, _⟩ := P.exists_chordless_q_add_one_cycle_of_arc h
    have w := hasWalk_append hyu (show hasWalk P.adj 1 u x from ⟨x, hux, rfl⟩)
    rwa [show q - 1 + 1 = q by omega] at w
  have incoming (y : Fin m) : ∃ x, P.adj x y := by
    obtain ⟨x, hx⟩ := P.inN_nonempty y
    exact ⟨x, mem_inN.mp hx⟩
  have out (x : Fin m) : ∃ y, P.adj x y := by
    obtain ⟨y, hy⟩ := P.outN_nonempty x
    exact ⟨y, mem_outN.mp hy⟩
  choose f edge using out
  let L := univ.filter fun i => (outN P.adj i).card ≤ 1
  have mem (i : Fin m) : i ∈ L ↔ (outN P.adj i).card ≤ 1 := by simp [L]
  have row (i : Fin m) (hi : i ∈ L) (j : Fin m) : P.adj i j ↔ f i = j := by
    constructor
    · intro h
      exact card_le_one.mp ((mem i).mp hi) _ (mem_outN.mpr (edge i)) _ (mem_outN.mpr h)
    · rintro rfl; exact edge i
  have col (i : Fin m) (hi : i ∈ L) (j : Fin m) (h : P.adj j (f i)) : j = i := by
    by_contra ne
    obtain ⟨z, hiz, hjz⟩ := sep i j (Ne.symm ne)
    exact hjz (((row i hi z).mp hiz) ▸ h)
  have hl : L.card < q := by
    by_contra! h
    obtain ⟨a, b, c, hab, hac, hne⟩ := P.branch
    have ha : a ∉ L := fun h => hne (((row a h b).mp hab).symm.trans ((row a h c).mp hac))
    exact P.toPurePSDCriticalCore.not_degreeProduct
      (CycleExterior.certificate_of_singletons (by simp; omega) L f row col a ha h)
  have high : ∃ s, 2 < (inN P.adj s).card := by
    have h : 0 < ∑ i, ((inN P.adj i).card - 2) := (P.rev.boundary_excess hm).1
    obtain ⟨s, _, hs⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    exact ⟨s, by omega⟩
  obtain ⟨hb, he, x, hx⟩ := CycleExterior.extreme_chain P.hfree (by simpa using hm)
    sep rev ret incoming L mem f row col hl (P.boundary_excess hm).2 high
  exact P.no_extreme_row hm hb he x hx

/-- The full fractional matrix inequality at every order up to and
including 2q + 1. No regularity or maximality hypothesis is needed. -/
theorem mSubFracCopos_le_twice_add_one {q m : ℕ} (hq : 3 ≤ q) (hm : 2 ≤ m)
    (bound : m ≤ 2 * q + 1) : MSubFracCopos q m := by
  by_cases le : m ≤ 2 * q
  · exact mSubFracCopos_le_twice_cutoff hq hm le
  by_contra fail
  obtain ⟨P⟩ := maximal_core_of_first_failure hq hm
    (fun k hk hkm => mSubFracCopos_le_twice_cutoff hq hk (by omega)) fail
  exact P.no_boundary (by omega)

theorem degreeProduct_le_twice_add_one {V : Type*} [Fintype V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} (hq : 3 ≤ q) (hf : IsQFree D q)
    (hm : 2 ≤ Fintype.card V) (bound : Fintype.card V ≤ 2 * q + 1) :
    DegreeProduct D q :=
  DegreeProduct.of_frac (by omega) hm (mSubFracCopos_le_twice_add_one hq hm bound) hf

end

end LeanCH.DirectCapstone

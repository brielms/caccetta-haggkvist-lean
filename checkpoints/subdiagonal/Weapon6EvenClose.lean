import checkpoints.subdiagonal.Weapon6ChordPivot

/-!
# Weapon 6C & Weapon 6D: Non-Bi-Regular Even-`q` Tight-Collar Closure
(`checkpoints/subdiagonal/Weapon6EvenClose.lean`)

Extends `Weapon6ChordPivot.lean` to close ALL general (non-bi-regular!) even-`q` tight-collar
exceptional tuples (`N.card = q + 1`, `loss ≥ 1`, `q ∈ {12, 14, 16, 18, 20}`), supporting an
arbitrary per-vertex puncture floor `Pz : ℕ → ℕ → ℕ` on `U` (so `P_boost` on `S(k - 1) ∩ fanN`
plugs in directly without any bi-regularity hypothesis):

1. **`c_q1_in_edge_zero_of_three_in` (`$C_{q+1}$-Triple-In-Chord Lemma`):**
   If `N` is a sink-free `q`-free `(q + 1)`-set (`2 ≤ q`) and `u ∈ V` receives arcs from at least
   `3` distinct vertices of `N`, then `outN D N u = ∅` (since any `y ∈ outN D N u` restricts
   `inN D N u ⊆ {f^[q] y, f^[q - 1] y}` of size `≤ 2`), forcing `outN D V u ⊆ outN D U u`
   and `q + 1 ≤ (outN D U u).card`.
2. **`c_q1_cyclic_arc_pigeonhole` & `c_q1_cyclic_arc_pigeonhole_div`:**
   Double-counting over all `q + 1` cyclic rotations of a contiguous `hW`-arc on `C_{q+1}` shows
   that for ANY `A ⊆ N` and `hW ≤ q + 1`, some rotation `S₀` satisfies
   `hW * A.card ≤ (q + 1) * (S₀ ∩ A).card`, hence `(hW * A.card + q) / (q + 1) ≤ (S₀ ∩ A).card`.
3. **Pointwise Branch A (`closed_layer_sink_peel0_pointwise`):**
   Zero-peel sink-in-`N` sum bound supporting per-vertex floors `Pz` on `U`.
4. **Weapon 6C (`closed_layer_noSink_weapon6C_sum`):**
   4-way exhaustive non-bi-regular dichotomy (`B1_all`, `B12_mix`, `B2a_two`, `B2b_one`), with
   per-branch `(hW, b, ds)` and per-vertex floors `Pz` on `U` (closes `q = 12, 14 (c_k = 0), 16, 18, 20`).
5. **Weapon 6D (`closed_layer_noSink_weapon6D_sum`):**
   7-way exhaustive refinement (`B1_all`, `B2b_one`, `B2a-i`, `B2a-ii`, `B12-i`, `B12-ii`, `B12-iii`)
   combining `c_q1_in_edge_zero_of_three_in` and `c_q1_cyclic_arc_pigeonhole_div` (closes the last
   non-bi-regular even tuple `q = 14, k = 6, c_k = 1, e = 1, N = 15`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Walk, Peeling, and `$C_{q+1}$-Chord` / Cyclic-Arc Helpers -/

private theorem walk_in_layers_w6e {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j u x, 1 ≤ j → j + m ≤ k + 2 →
      u ∈ (Icc 1 j).biUnion L → Walk D V u x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (∀ B, j + m ≤ B → Walk D ((Icc 1 B).biUnion L) u x m)
  | 0, j, u, _, _, _, hu, .refl _ => ⟨hu, fun _ _ => .refl u⟩
  | m + 1, j, u, x, hj1, hjm, hu, .step (b := v) hv huv wk => by
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (stepL i hi1 (by omega) u hui (mem_outN.mpr ⟨hv, huv⟩))
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      obtain ⟨hx_in, hwkB⟩ := walk_in_layers_w6e stepL m (j + 1) v x (by omega) (by omega) hv_in wk
      have heq_jm : j + 1 + m = j + (m + 1) := by omega
      refine ⟨heq_jm ▸ hx_in, fun B hB => ?_⟩
      have hvB : v ∈ (Icc 1 B).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hvB huv (hwkB B (by omega))

private theorem walk_into_US_w6e {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j u x}, 1 ≤ j → j + m ≤ k + 1 →
      u ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V u x m → Walk D ((Icc 1 k).biUnion L ∪ S) u x m
  | 0, _, _, _, _, _, _, _, .refl u => .refl u
  | 1, _, _, _, _, _, _, hxUS, .step _ huv (.refl _) => .step hxUS huv (.refl _)
  | m + 2, j, u, x, hj1, hjm, hu, hxUS, .step (b := v) hv huv wk => by
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (stepL i hi1 (by omega) u hui (mem_outN.mpr ⟨hv, huv⟩))
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step (mem_union_left _ hvU) huv (walk_into_US_w6e stepL (by omega) (by omega) hv_in hxUS wk)

private theorem lift_walk_w6e {D F : CH.Digraph} {US Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ u ∈ US, e u ∈ Uc) (harc : ∀ u v, F (e u) (e v) = D u v) :
    ∀ {u v m}, Walk D US u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_w6e he harc w)

private theorem proj_walk_w6e {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_w6e hp harc w)

private theorem foldl_max_le_of_all_w6e {f : ℕ → ℕ} {B : ℕ} :
    ∀ (ds : List ℕ) (acc : ℕ), acc ≤ B → (∀ d ∈ ds, f d ≤ B) →
      ds.foldl (fun a d => max a (f d)) acc ≤ B
  | [], _, hacc, _ => hacc
  | d :: rest, acc, hacc, hall =>
      foldl_max_le_of_all_w6e rest (max acc (f d))
        (max_le hacc (hall d (by simp))) (fun x hx => hall x (by simp [hx]))

private theorem cycle_iter_mul {f : ℕ → ℕ} {w0 q : ℕ} (hwrap : f^[q + 1] w0 = w0) :
    ∀ m, f^[m * (q + 1)] w0 = w0
  | 0 => by simp
  | m + 1 => by
      rw [Nat.add_mul, Nat.one_mul, Function.iterate_add_apply, hwrap, cycle_iter_mul hwrap m]

private theorem cycle_iter_mod {f : ℕ → ℕ} {w0 q : ℕ} (hwrap : f^[q + 1] w0 = w0) (m : ℕ) :
    f^[m] w0 = f^[m % (q + 1)] w0 := by
  conv_lhs => rw [← Nat.div_add_mod m (q + 1)]
  rw [Nat.add_comm, Function.iterate_add_apply, Nat.mul_comm, cycle_iter_mul hwrap (m / (q + 1))]

private theorem cycle_iter_all {N : Finset ℕ} {f : ℕ → ℕ} {w0 q : ℕ}
    (himg_eq : (Finset.range (q + 1)).image (fun i => f^[i] w0) = N)
    (hwrap : f^[q + 1] w0 = w0) {x : ℕ} (hx : x ∈ N) :
    f^[q + 1] x = x := by
  rw [← himg_eq] at hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hwrap]

private theorem mod_add_inj {M r i j : ℕ} (hi : i < M) (hj : j < M) (hr : r < M)
    (heq : (i + r) % M = (j + r) % M) : i = j := by
  have hmod : ∀ a < M, (a + r) % M = if a + r < M then a + r else a + r - M := by
    intro a ha
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod i hi, hmod j hj] at heq
  split_ifs at heq <;> omega

/-- For any `w ∈ N` sending an arc to `u ∈ V`, every return arc from `u` into `N` must land in
`{f w, f (f w)}` where `f` is the unique successor map on the directed cycle `D[N] = C_{q+1}`. -/
theorem c_q1_outN_subset_pair {D : CH.Digraph} {V N : Finset ℕ} {q : ℕ} {f : ℕ → ℕ} {w0 w u : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (nv : N ⊆ V)
    (hf_mem : ∀ m, f^[m] w0 ∈ N)
    (hf_walk : ∀ x ∈ N, ∀ m, Walk D N x (f^[m] x) m)
    (himg_eq : (Finset.range (q + 1)).image (fun i => f^[i] w0) = N)
    (hwrap : f^[q + 1] w0 = w0)
    (hw : w ∈ N) (huV : u ∈ V) (hDwu : D w u = true) :
    outN D N u ⊆ ({f w, f (f w)} : Finset ℕ) := by
  classical
  have hw_img : w ∈ (Finset.range (q + 1)).image (fun i => f^[i] w0) := by rwa [himg_eq]
  obtain ⟨r0, hr0, rfl⟩ := mem_image.mp hw_img
  have hr0_lt : r0 < q + 1 := mem_range.mp hr0
  intro y hy
  obtain ⟨hyN, hDuy⟩ := mem_outN.mp hy
  have hy_img : y ∈ (Finset.range (q + 1)).image (fun i => f^[i] w0) := by rwa [himg_eq]
  obtain ⟨t0, ht0, rfl⟩ := mem_image.mp hy_img
  have ht0_lt : t0 < q + 1 := mem_range.mp ht0
  set j := (t0 + (q + 1) - r0) % (q + 1)
  have hjlt : j < q + 1 := Nat.mod_lt _ (by omega)
  have hiter_eq : f^[j] (f^[r0] w0) = f^[t0] w0 := by
    rw [← Function.iterate_add_apply, cycle_iter_mod hwrap]
    have hmod : (j + r0) % (q + 1) = t0 := by
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show t0 + (q + 1) - r0 + r0 = t0 + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt ht0_lt]
    rw [hmod]
  have hw_wrap : f^[q + 1] (f^[r0] w0) = f^[r0] w0 := cycle_iter_all himg_eq hwrap (hf_mem r0)
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with hj0 | hj1 | hj2 | hj3
  · exfalso
    rw [hj0] at hiter_eq
    have heq : f^[r0] w0 = f^[t0] w0 := by simpa using hiter_eq
    have hwk : Walk D V (f^[r0] w0) (f^[r0] w0) 2 :=
      .step huV hDwu (.step (nv (hf_mem r0)) (heq ▸ hDuy) (.refl _))
    exact free (f^[r0] w0) 2 (by omega) hq2 hwk
  · rw [hj1] at hiter_eq
    have heq : f^[t0] w0 = f (f^[r0] w0) := by simpa using hiter_eq.symm
    rw [heq]; exact mem_insert_self _ _
  · rw [hj2] at hiter_eq
    have heq : f^[t0] w0 = f (f (f^[r0] w0)) := by simpa [Function.iterate_succ_apply'] using hiter_eq.symm
    rw [heq]; exact mem_insert_of_mem (mem_singleton_self _)
  · exfalso
    have htail := (hf_walk (f^[t0] w0) (hf_mem t0) (q + 1 - j)).mono nv
    have hend : f^[q + 1 - j] (f^[t0] w0) = f^[r0] w0 := by
      rw [← hiter_eq, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), hw_wrap]
    rw [hend] at htail
    have hwk : Walk D V (f^[r0] w0) (f^[r0] w0) (q + 1 - j + 1 + 1) :=
      .step huV hDwu (.step (nv (hf_mem t0)) hDuy htail)
    exact free (f^[r0] w0) (q + 1 - j + 1 + 1) (by omega) (by omega) hwk

/-- **The `$C_{q+1}$-Triple-In-Chord Lemma`:**
If `N` is a sink-free `q`-free `(q + 1)`-vertex set (`2 ≤ q`) and `u ∈ V` receives arcs from at
least `3` distinct vertices of `N`, then `u` sends **ZERO** arcs back into `N` (`outN D N u = ∅`). -/
theorem c_q1_in_edge_zero_of_three_in {D : CH.Digraph} {V N : Finset ℕ} {q u : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (nv : N ⊆ V) (hNcard : N.card = q + 1)
    (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card) (huV : u ∈ V)
    (h3 : 3 ≤ (inN D N u).card) :
    outN D N u = ∅ := by
  classical
  obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
  obtain ⟨f, _, hf_mem, hf_walk, _, himg_eq, hwrap⟩ :=
    c_q1_cycle_param free hq2 nv hNcard hmin1 hw0N
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hsub : inN D N u ⊆ ({f^[q] y, f^[q - 1] y} : Finset ℕ) := by
    intro w hw
    obtain ⟨hwN, hDwu⟩ := mem_inN.mp hw
    have hy_pair := c_q1_outN_subset_pair free hq2 nv hf_mem hf_walk himg_eq hwrap hwN huV hDwu hy
    have hw_wrap : f^[q + 1] w = w := cycle_iter_all himg_eq hwrap hwN
    rcases mem_insert.mp hy_pair with rfl | hy2
    · have h1 : f^[q] (f w) = w := by
        rw [← Function.iterate_succ_apply, hw_wrap]
      rw [h1]; exact mem_insert_self _ _
    · rw [mem_singleton.mp hy2]
      have h2 : f^[q - 1] (f (f w)) = w := by
        change f^[q - 1] (f^[2] w) = w
        rw [← Function.iterate_add_apply, show q - 1 + 2 = q + 1 by omega, hw_wrap]
      rw [h2]; exact mem_insert_of_mem (mem_singleton_self _)
  have hc := (card_le_card hsub).trans card_le_two
  omega

/-- Any `u ∈ U` receiving at least `1` arc from a sink-free `(q + 1)`-collar `N` keeps at least
`q - 1` out-neighbors in `U`. -/
theorem c_q1_outN_U_ge_of_in_one {D : CH.Digraph} {V U N : Finset ℕ} {q u : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (nv : N ⊆ V) (hNcard : N.card = q + 1)
    (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card)
    (huV : u ∈ V) (hclosed : outN D V u ⊆ U ∪ N) (hdeg : q + 1 ≤ (outN D V u).card)
    (h1 : 1 ≤ (inN D N u).card) :
    q - 1 ≤ (outN D U u).card := by
  classical
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (inN D N u).card)
  obtain ⟨hwN, hDwu⟩ := mem_inN.mp hw
  have hchord := c_q1_in_edge_le_two free hq2 nv hNcard hmin1 hwN huV hDwu
  have hsplit : outN D V u ⊆ outN D U u ∪ outN D N u := fun y hy => by
    rcases mem_union.mp (hclosed hy) with hyU | hyN
    · exact mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
  have hc := hdeg.trans ((card_le_card hsplit).trans (card_union_le _ _))
  omega

/-- Any `u ∈ U` receiving at least `3` arcs from a sink-free `(q + 1)`-collar `N` sends ALL its
out-neighbors into `U` (`outN D V u ⊆ outN D U u` and `q + 1 ≤ (outN D U u).card`). -/
theorem c_q1_outN_U_ge_of_in_three {D : CH.Digraph} {V U N : Finset ℕ} {q u : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (nv : N ⊆ V) (hNcard : N.card = q + 1)
    (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card)
    (huV : u ∈ V) (hclosed : outN D V u ⊆ U ∪ N) (hdeg : q + 1 ≤ (outN D V u).card)
    (h3 : 3 ≤ (inN D N u).card) :
    outN D V u ⊆ outN D U u ∧ q + 1 ≤ (outN D U u).card := by
  have h0 := c_q1_in_edge_zero_of_three_in free hq2 nv hNcard hmin1 huV h3
  have hsub : outN D V u ⊆ outN D U u := fun y hy => by
    rcases mem_union.mp (hclosed hy) with hyU | hyN
    · exact mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩
    · have hmem : y ∈ outN D N u := mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩
      rw [h0] at hmem
      exact absurd hmem (notMem_empty y)
  exact ⟨hsub, hdeg.trans (card_le_card hsub)⟩

/-- **Cyclic-Arc Averaging Lemma on `C_{q+1}`:**
For ANY subset `A ⊆ N` of a `(q + 1)`-cycle parameterized by `f^[i] w0` and ANY arc length
`hW ≤ q + 1`, there exists a cyclic shift `r0 < q + 1` whose `hW`-arc
`S₀ = {f^[i] (f^[r0] w0) : i < hW}` satisfies `hW * A.card ≤ (q + 1) * (S₀ ∩ A).card`. -/
theorem c_q1_cyclic_arc_pigeonhole {N A : Finset ℕ} {f : ℕ → ℕ} {w0 q hW : ℕ}
    (hf_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w0 = f^[j] w0 → i = j)
    (himg_eq : (Finset.range (q + 1)).image (fun i => f^[i] w0) = N)
    (hwrap : f^[q + 1] w0 = w0)
    (hAN : A ⊆ N) (hhW : hW ≤ q + 1) :
    ∃ r0 < q + 1,
      hW * A.card ≤ (q + 1) * (((Finset.range hW).image (fun i => f^[i] (f^[r0] w0))) ∩ A).card := by
  classical
  let arc : ℕ → Finset ℕ := fun r => (Finset.range hW).image (fun i => f^[i] (f^[r] w0))
  have harc_card : ∀ r ∈ Finset.range (q + 1),
      (arc r ∩ A).card = ∑ i ∈ Finset.range hW, if f^[i] (f^[r] w0) ∈ A then 1 else 0 := by
    intro r hr
    have hr_lt : r < q + 1 := mem_range.mp hr
    have hflt_eq : arc r ∩ A =
        ((Finset.range hW).filter (fun i => f^[i] (f^[r] w0) ∈ A)).image
          (fun i => f^[i] (f^[r] w0)) := by
      ext x
      simp only [arc, mem_inter, mem_image, mem_filter]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩, hxA⟩; exact ⟨i, ⟨hi, hxA⟩, rfl⟩
      · rintro ⟨i, ⟨hi, hxA⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hxA⟩
    rw [hflt_eq, card_image_of_injOn]
    · rw [card_filter]
    · intro i hi j hj heq
      have hi_lt : i < q + 1 := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hi).1) hhW
      have hj_lt : j < q + 1 := lt_of_lt_of_le (mem_range.mp (mem_filter.mp hj).1) hhW
      dsimp only at heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
      have heq' : f^[(i + r) % (q + 1)] w0 = f^[(j + r) % (q + 1)] w0 := by
        rw [← cycle_iter_mod hwrap (i + r), ← cycle_iter_mod hwrap (j + r)]
        exact heq
      have hmod := hf_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq'
      exact mod_add_inj hi_lt hj_lt hr_lt hmod
  have hcol_card : ∀ i ∈ Finset.range hW,
      (∑ r ∈ Finset.range (q + 1), if f^[i] (f^[r] w0) ∈ A then 1 else 0) = A.card := by
    intro i hi
    have hi_lt : i < q + 1 := lt_of_lt_of_le (mem_range.mp hi) hhW
    rw [← card_filter]
    refine card_bij (fun r _ => f^[i] (f^[r] w0)) ?_ ?_ ?_
    · intro r hr; exact (mem_filter.mp hr).2
    · intro r1 hr1 r2 hr2 heq
      have hr1_lt : r1 < q + 1 := mem_range.mp (mem_filter.mp hr1).1
      have hr2_lt : r2 < q + 1 := mem_range.mp (mem_filter.mp hr2).1
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
      have heq' : f^[(i + r1) % (q + 1)] w0 = f^[(i + r2) % (q + 1)] w0 := by
        rw [← cycle_iter_mod hwrap (i + r1), ← cycle_iter_mod hwrap (i + r2)]
        exact heq
      have hmod := hf_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq'
      rw [Nat.add_comm i r1, Nat.add_comm i r2] at hmod
      exact mod_add_inj hr1_lt hr2_lt hi_lt hmod
    · intro a ha
      have haN : a ∈ (Finset.range (q + 1)).image (fun t => f^[t] w0) := by
        rw [himg_eq]; exact hAN ha
      obtain ⟨t, ht, rfl⟩ := mem_image.mp haN
      have ht_lt : t < q + 1 := mem_range.mp ht
      let r := (t + (q + 1) - i) % (q + 1)
      have hr_lt : r < q + 1 := Nat.mod_lt _ (by omega)
      have hit : f^[i] (f^[r] w0) = f^[t] w0 := by
        rw [← Function.iterate_add_apply, cycle_iter_mod hwrap]
        have hmod : (i + r) % (q + 1) = t := by
          dsimp only [r]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i + (t + (q + 1) - i) = t + (q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ht_lt]
        rw [hmod]
      exact ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt, hit ▸ ha⟩, hit⟩
  have hsum_eq : ∑ r ∈ Finset.range (q + 1), (arc r ∩ A).card = hW * A.card := by
    rw [sum_congr rfl harc_card, sum_comm, sum_congr rfl hcol_card, sum_const, card_range, smul_eq_mul]
  by_contra! hlt
  have hsum_lt :
      ∑ r ∈ Finset.range (q + 1), (q + 1) * (arc r ∩ A).card <
      ∑ _r ∈ Finset.range (q + 1), hW * A.card :=
    sum_lt_sum (fun r hr => (hlt r (mem_range.mp hr)).le)
      ⟨0, mem_range.mpr (by omega), hlt 0 (by omega)⟩
  rw [← mul_sum, hsum_eq, sum_const, card_range, smul_eq_mul] at hsum_lt
  omega

/-- Ceiling-division corollary of `c_q1_cyclic_arc_pigeonhole`:
`∃ r0 < q + 1, (hW * A.card + q) / (q + 1) ≤ (arc r0 ∩ A).card`. -/
theorem c_q1_cyclic_arc_pigeonhole_div {N A : Finset ℕ} {f : ℕ → ℕ} {w0 q hW : ℕ}
    (hf_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w0 = f^[j] w0 → i = j)
    (himg_eq : (Finset.range (q + 1)).image (fun i => f^[i] w0) = N)
    (hwrap : f^[q + 1] w0 = w0)
    (hAN : A ⊆ N) (hhW : hW ≤ q + 1) :
    ∃ r0 < q + 1,
      (hW * A.card + q) / (q + 1) ≤
        (((Finset.range hW).image (fun i => f^[i] (f^[r0] w0))) ∩ A).card := by
  obtain ⟨r0, hr0, hmul⟩ := c_q1_cyclic_arc_pigeonhole hf_inj himg_eq hwrap hAN hhW
  refine ⟨r0, hr0, ?_⟩
  exact (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < q + 1)).mpr (by
    have hcomm := Nat.mul_comm (q + 1) (((Finset.range hW).image (fun i => f^[i] (f^[r0] w0))) ∩ A).card
    omega)

/-! ### 2. Pure Computable `ℕ` Definitions for Weapon 6C & Weapon 6D -/

/-- No-sink per-degree reach bound for `z ∈ L j`, combining standard `h_d` and full collar `S = N`. -/
def deltaNoSink (q k R hW loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  max (deltaNested q (q + 1) k R (q + 1) hW loss d P j)
      (dpMonoSharp q d R 0 P (k - j) - billFullCollar q loss hW d)

def deltaMaxNoSink (q k R hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaNoSink q k R hW loss d P j)) 0

/-- Symmetric no-sink pair-reach lower bound for `z ∈ L j` with floor `P`. -/
def gNoSink (q k b hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellNested (q + 1) k (q - b) (q + 1) hW loss P j) (deltaMaxNoSink q k (q - b) hW loss P ds j) +
  max (ellNested (q + 1) k b (q + 1) hW loss P j) (deltaMaxNoSink q k b hW loss P ds j)

/-- Standard no-sink reach bound for any `w ∈ S₀`, combining `m₂ ≥ 1 + max d h_d` at `h_d`
and full-collar `m₂ ≥ q + 2, m₃ ≥ 1 + P0 2 - (q - loss)` at `S = N`. -/
def sStepNoSinkStd (q loss hW d R : ℕ) (P0 : ℕ → ℕ) : ℕ :=
  let h := max hW (max 1 (q + 1 + d - (q + 1)))
  let m2 := max (dpIter q d 1 0 d false) (1 + max d h)
  let vHd := (if R = 1 then d else dpIter q d (R - 2) d m2 false) -
    billNested q (q + 1) loss (q + 1) hW d
  max vHd (sStepFullCollar q loss hW d R P0)

def sReachNoSinkStd (q loss hW R : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (sStepNoSinkStd q loss hW d R P0)) 0

def sNoSinkStd (q b loss hW : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  sReachNoSinkStd q loss hW (q - b) P0 ds + sReachNoSinkStd q loss hW b P0 ds

/-- B1 reach bound for `w ∈ S₀` sending an arc into `S(k - 1)`, combining `h_d` and `S = N`. -/
def sStepNoSinkB1 (q loss hW d R : ℕ) (P0 : ℕ → ℕ) : ℕ :=
  let h := max hW (max 1 (q + 1 + d - (q + 1)))
  let vHd := 1 + dpMonoSharp q d (R - 1) (q + 1 - h) P0 1 - billNested q (q + 1) loss (q + 1) hW d
  let vFull := 1 + dpMonoSharp q d (R - 1) 0 P0 1 - billFullCollar q loss hW d
  max vHd vFull

def sReachNoSinkB1 (q loss hW R : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (sStepNoSinkB1 q loss hW d R P0)) 0

def sNoSinkB1 (q b loss hW : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  max (sReachNoSinkStd q loss hW (q - b) P0 ds) (sReachNoSinkB1 q loss hW (q - b) P0 ds) +
  max (sReachNoSinkStd q loss hW b P0 ds) (sReachNoSinkB1 q loss hW b P0 ds)

/-- B2b reach bound for `w ∈ S₀` sending an arc to some `u ∈ U` with `outN D N u = ∅`
(so `outN D V u ⊆ U`, giving `m₂ ≥ q + 2` and `m₃ ≥ 1 + P0 2 - (q + 1 - h_d)` even at `h_d`,
and `m₃ ≥ 1 + P0 2` at `S = N`). -/
def sStepNoSinkB2b (q loss hW d R : ℕ) (P0 : ℕ → ℕ) : ℕ :=
  let h := max hW (max 1 (q + 1 + d - (q + 1)))
  let m2 := max (dpIter q d 1 0 d false) (q + 2)
  let m3Hd := max (dpIter q d 1 d m2 false) (1 + P0 2 - (q + 1 - h))
  let vHd := (if R = 1 then d else if R = 2 then m2 else dpIter q d (R - 3) m2 m3Hd false) -
    billNested q (q + 1) loss (q + 1) hW d
  let m3Full := max (dpIter q d 1 d m2 false) (1 + P0 2)
  let vFull := (if R = 1 then d else if R = 2 then m2 else dpIter q d (R - 3) m2 m3Full false) -
    billFullCollar q loss hW d
  max vHd vFull

def sReachNoSinkB2b (q loss hW R : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (sStepNoSinkB2b q loss hW d R P0)) 0

def sNoSinkB2b (q b loss hW : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  max (sReachNoSinkStd q loss hW (q - b) P0 ds) (sReachNoSinkB2b q loss hW (q - b) P0 ds) +
  max (sReachNoSinkStd q loss hW b P0 ds) (sReachNoSinkB2b q loss hW b P0 ds)

/-- Chord-boosted reach bound for `u ∈ L k` having `degU ≤ (outN D U u).card`
(`degU = q - 1` when `1 ≤ |inN_N(u)|`; `degU = q + 1` when `3 ≤ |inN_N(u)|`). -/
def deltaMaxChordW6 (q R hW loss degU : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d =>
    let vHd := dpIter q d (R - 1) 0 (max d degU) false - billNested q (q + 1) loss (q + 1) hW d
    let vFull := dpIter q d (R - 1) 0 (max d degU) false - billFullCollar q loss hW d
    max acc (max vHd vFull)) 0

def gChordW6 (q k b hW loss degU : ℕ) (P0 : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  max (ellNested (q + 1) k (q - b) (q + 1) hW loss P0 k) (deltaMaxChordW6 q (q - b) hW loss degU ds) +
  max (ellNested (q + 1) k b (q + 1) hW loss P0 k) (deltaMaxChordW6 q b hW loss degU ds)

theorem sNoSinkStd_le_sNoSinkB1 {q b loss hW : ℕ} {P0 : ℕ → ℕ} {ds : List ℕ} :
    sNoSinkStd q b loss hW P0 ds ≤ sNoSinkB1 q b loss hW P0 ds :=
  Nat.add_le_add (le_max_left _ _) (le_max_left _ _)

theorem sNoSinkStd_le_sNoSinkB2b {q b loss hW : ℕ} {P0 : ℕ → ℕ} {ds : List ℕ} :
    sNoSinkStd q b loss hW P0 ds ≤ sNoSinkB2b q b loss hW P0 ds :=
  Nat.add_le_add (le_max_left _ _) (le_max_left _ _)

/-! ### 3. Pointwise Branch A (Sink in `N`, `peel = 0`, Per-Vertex Floor `Pz`) -/

private theorem peelSink_exists_w6e {D : CH.Digraph} {V U N T : Finset ℕ} {q loss hW : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q)
    (nv : N ⊆ V) (un : Disjoint U N)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 1 ≤ (outN D V z).card)
    (hNq1 : N.card = q + 1) (hhW : hW ≤ N.card)
    (short : T.card + loss < q + 1)
    (hsink : ∃ w0 ∈ N, (outN D N w0).card = 0) :
    ∃ S₀ ⊆ N, S₀.card = hW ∧
      ∀ d : ℕ, 1 ≤ d → max hW (max 1 (N.card + d - (q + 1))) ≤ N.card →
        ∃ S ⊆ N, S₀ ⊆ S ∧ S.card = max hW (max 1 (N.card + d - (q + 1))) ∧
          (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
          (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
            (U ∪ S₀).card + billSink (q + 1) loss N.card hW d := by
  classical
  obtain ⟨w0, hw0N, hw0_zero⟩ := hsink
  let N' := N.erase w0
  have hN'card : N'.card = q := by rw [card_erase_of_mem hw0N, hNq1]; omega
  have keep_all : ∀ (S : Finset ℕ), S ⊆ N → ∀ z ∈ S,
      loss + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro S hSsub z zs
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
      · refine mem_union_left _ ?_
        rcases mem_union.mp a with b | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ b, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨Finset.mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have h1 := (degN z (hSsub zs)).trans (card_le_card splitHeads)
    have h2 := (card_union_le (outN D (U ∪ S) z ∪ outN D (N \ S) z) T).trans
      (Nat.add_le_add_right (card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)) _)
    omega
  have mk_budget : ∀ {S : Finset ℕ} {d : ℕ}, S ⊆ N → 1 ≤ d →
      N.card + d ≤ (q + 1) + S.card →
      (∀ z ∈ S, (outN D (N \ S) z).card = 0) →
      (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
      (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
        U.card + S.card + S.card * (d - (loss + 1)) := by
    intro S d hSsub hd1 hwidth hzero
    have ds : Disjoint U S := un.mono_right hSsub
    have hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
      have := keep_all S hSsub z hz; have := hzero z hz; omega
    have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
      intro v vu
      have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
        intro x hx
        obtain ⟨hv, xmiss⟩ := Finset.mem_sdiff.mp hx
        refine mem_outN.mpr ⟨?_, (mem_outN.mp hv).2⟩
        rcases mem_union.mp (closedU v vu hv) with a | a
        · exact mem_union_left _ a
        · by_cases xs : x ∈ S
          · exact mem_union_right _ xs
          · exact (xmiss (Finset.mem_sdiff.mpr ⟨a, xs⟩)).elim
      have hcap := card_le_card hsub
      have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
      have size := card_sdiff_add_card_eq_card hSsub
      have := degU v vu; omega
    refine ⟨fun v hv => ?_, ?_⟩
    · rcases mem_union.mp hv with vu | vs
      · exact hd1.trans (core v vu)
      · exact hSpos v vs
    · rw [card_union_of_disjoint ds, sum_union ds]
      have zeroU : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
        sum_eq_zero fun v vu => Nat.sub_eq_zero_of_le (core v vu)
      have hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤ S.card * (d - (loss + 1)) := by
        calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
            ≤ ∑ _z ∈ S, (d - (loss + 1)) := sum_le_sum fun z hz => by
              have := keep_all S hSsub z hz; have := hzero z hz; omega
          _ = S.card * (d - (loss + 1)) := by rw [sum_const, smul_eq_mul]
      rw [zeroU, zero_add]; omega
  by_cases hhW0 : hW = 0
  · subst hhW0
    refine ⟨∅, empty_subset N, card_empty, fun d hd1 hhd => ?_⟩
    set h_d := max 0 (max 1 (N.card + d - (q + 1)))
    obtain ⟨S', hS'sub, hS'card, hS'pt, _⟩ :=
      cheap_segment_le_sq (N := N') (by omega : 1 ≤ q)
        (free.mono_set ((erase_subset w0 N).trans nv))
        (by nlinarith only [hq2, hN'card]) (h_d - 1) (by dsimp only [h_d]; omega)
    have hw0_notS' : w0 ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
    let S := insert w0 S'
    have hSsub : S ⊆ N := insert_subset hw0N (hS'sub.trans (erase_subset w0 N))
    have hScard : S.card = h_d := by
      rw [card_insert_of_notMem hw0_notS', hS'card]; dsimp only [h_d]; omega
    have hrem : N \ S = N' \ S' := by
      ext y; simp only [S, N', Finset.mem_sdiff, mem_insert, mem_erase]; tauto
    have hzero : ∀ z ∈ S, (outN D (N \ S) z).card = 0 := by
      intro z hz
      rcases mem_insert.mp hz with hzw | hz'
      · rw [hzw]
        have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
          mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
        have := (card_le_card hsub).trans hw0_zero.le; omega
      · rw [hrem]; have h1 := hS'pt z hz'
        rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
    obtain ⟨hpos, hcost⟩ := mk_budget hSsub hd1 (by dsimp only [h_d] at hScard ⊢; omega) hzero
    refine ⟨S, hSsub, empty_subset S, hScard, hpos, ?_⟩
    rw [union_empty]; rw [hScard] at hcost; unfold billSink; dsimp only [h_d] at hcost ⊢; omega
  · obtain ⟨S₀', hS₀'sub, hS₀'card, hS₀'pt, _⟩ :=
      cheap_segment_le_sq (N := N') (by omega : 1 ≤ q)
        (free.mono_set ((erase_subset w0 N).trans nv))
        (by nlinarith only [hq2, hN'card]) (hW - 1) (by omega)
    have hw0_notS₀' : w0 ∉ S₀' := fun hm => (mem_erase.mp (hS₀'sub hm)).1 rfl
    let S₀ := insert w0 S₀'
    have hS₀sub : S₀ ⊆ N := insert_subset hw0N (hS₀'sub.trans (erase_subset w0 N))
    have hS₀card : S₀.card = hW := by rw [card_insert_of_notMem hw0_notS₀', hS₀'card]; omega
    refine ⟨S₀, hS₀sub, hS₀card, fun d hd1 hhd => ?_⟩
    set h_d := max hW (max 1 (N.card + d - (q + 1)))
    let Nrem := N' \ S₀'
    have hNrem_card : Nrem.card = N.card - hW := by
      have := card_sdiff_add_card_eq_card hS₀'sub; dsimp only [Nrem]; omega
    have hNrem_le : Nrem.card ≤ q := by omega
    obtain ⟨S'', hS''sub, hS''card, hS''pt, _⟩ :=
      cheap_segment_le_sq (N := Nrem) (by omega : 1 ≤ q)
        (free.mono_set ((sdiff_subset.trans (erase_subset w0 N)).trans nv))
        (by nlinarith only [hq2, hNrem_le]) (h_d - hW) (by dsimp only [h_d]; omega)
    have hdisj : Disjoint S₀ S'' := disjoint_left.mpr fun x hx0 hx'' => by
      have hm := Finset.mem_sdiff.mp (hS''sub hx'')
      rcases mem_insert.mp hx0 with rfl | hx'
      · exact (mem_erase.mp hm.1).1 rfl
      · exact hm.2 hx'
    let S := S₀ ∪ S''
    have hSsub : S ⊆ N := union_subset hS₀sub ((hS''sub.trans sdiff_subset).trans (erase_subset w0 N))
    have hScard : S.card = h_d := by
      rw [card_union_of_disjoint hdisj, hS₀card, hS''card]; dsimp only [h_d]; omega
    have hrem : N \ S = Nrem \ S'' := by
      ext y; simp only [S, S₀, Nrem, N', Finset.mem_sdiff, mem_union, mem_insert, mem_erase]; tauto
    have hzero : ∀ z ∈ S, (outN D (N \ S) z).card = 0 := by
      intro z hz
      rcases mem_union.mp hz with hz0 | hz''
      · rcases mem_insert.mp hz0 with hzw | hz'
        · rw [hzw]
          have hsub : outN D (N \ S) w0 ⊆ outN D N w0 := fun y hy =>
            mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
          have := (card_le_card hsub).trans hw0_zero.le; omega
        · have hsub : outN D (N \ S) z ⊆ outN D (N' \ S₀') z := fun y hy => by
            rw [hrem] at hy
            exact mem_outN.mpr ⟨(Finset.mem_sdiff.mp (mem_outN.mp hy).1).1, (mem_outN.mp hy).2⟩
          have h1 := (card_le_card hsub).trans (hS₀'pt z hz')
          rw [hN'card, Nat.div_eq_of_lt (by omega : q - 1 < q)] at h1; omega
      · rw [hrem]; have h1 := hS''pt z hz''
        rw [Nat.div_eq_of_lt (by omega : Nrem.card - 1 < q)] at h1; omega
    obtain ⟨hpos, hcost⟩ := mk_budget hSsub hd1 (by dsimp only [h_d] at hScard ⊢; omega) hzero
    refine ⟨S, hSsub, subset_union_left, hScard, hpos, ?_⟩
    have hWcard : (U ∪ S₀).card = U.card + hW := by
      rw [card_union_of_disjoint (un.mono_right hS₀sub), hS₀card]
    rw [hScard] at hcost; unfold billSink; dsimp only [h_d] at hcost ⊢
    have hle_h : hW ≤ max hW (max 1 (N.card + d - (q + 1))) := le_max_left _ _
    omega

set_option maxHeartbeats 600000 in
/-- **Pointwise Branch A (Sink in `N`, `peel = 0`, Per-Vertex Floors `Pz`):**
Same zero-peel nested symmetric `SuperRelV` bound as `closed_layer_sink_peel0_sum`, generalized to
arbitrary per-vertex monotone puncture floors `Pz z` on `U` (enabling `P_boost` on `S(k - 1) ∩ fanN`). -/
theorem closed_layer_sink_peel0_pointwise {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {Pz : ℕ → ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hPz_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Pz z s ≤ Pz z (s + 1))
    (hPz_low : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hhW : hW ≤ q + 1)
    (hsink : ∃ w0 ∈ L (k + 1), (outN D (L (k + 1)) w0).card = 0)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gSink q (q + 1) k b (q + 1) hW loss (Pz z) ds j) +
      hW * sSink q (q + 1) b (q + 1) hW loss ds ≤
    (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hNcard : N.card = q + 1 := hNq1
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  obtain ⟨S₀, hS₀sub, hS₀card, hExt⟩ :=
    peelSink_exists_w6e (U := U) (N := N) (T := T) (loss := loss) (hW := hW)
      free hq2 hNV hUN hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      hNq1 (by omega) short hsink
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = (q + 1) - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  have houtW_ell : ∀ R, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellNested (q + 1) k R (q + 1) hW loss (Pz z) j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_w6e stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]; exact (hPz_low z hzU R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : Pz z t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (hPz_low z hzU t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → Pz z (t + 1) - (q + 1 - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6e stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              have hxN : x ∈ N := show x ∈ L (k + 1) from haeq ▸ hxa
              by_cases hxS : x ∈ S₀
              · exact mem_union_right _ hxS
              · exact (hxNS (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hPz_low z hzU (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S₀)
        have hc3 := card_le_card hsub; omega
      have hv2 : t + 2 ≤ R → Pz z (t + 2) + loss + 1 - (q + 1) - (q + 1 - hW) ≤
          (W.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ ((N \ S₀) ∪ T) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6e stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · by_cases hak1 : a = k + 1
              · have hxN : x ∈ N := show x ∈ L (k + 1) from hak1 ▸ hxa
                by_cases hxS : x ∈ S₀
                · exact mem_union_right _ hxS
                · exact (hxNT (mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hPz_low z hzU (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtW_delta : ∀ R, R < q → ∀ d ∈ ds,
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        deltaSink q (q + 1) k R (q + 1) hW loss d (Pz z) j ≤ (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ w ∈ S₀,
        dpIter q d R 0 0 false - billSink (q + 1) loss (q + 1) hW d ≤
          (W.filter (fun x => RelV D V R w x)).card) := by
    intro R hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    set h_d := max hW (max 1 (N.card + d - (q + 1)))
    have hhd_le : h_d ≤ N.card := by dsimp only [h_d, N]; omega
    obtain ⟨S, sn, hS₀S, sc, hpos, hcost⟩ := hExt d (by omega) hhd_le
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    have hWsubUS : W ⊆ U ∪ S := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ W.card + billSink (q + 1) loss (q + 1) hW d := by
      rw [hNq1] at hcost; dsimp only [W] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = (q + 1) - h_d := by
      have := card_sdiff_add_card_eq_card sn
      have hsc : S.card = h_d := sc
      omega
    have hproj_W : ∀ z ∈ W, (puncture F Uc (eMap z) R).card - billSink (q + 1) loss (q + 1) hW d ≤
        (W.filter (fun x => RelV D V R z x)).card := by
      intro z hzW
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      let A := W.filter (fun x => RelV D V R z x)
      have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ W.image eMap) := by
        intro w hw
        have hwUc : w ∈ Uc := puncture_sub hez hw
        by_cases hwW : w ∈ W.image eMap
        · obtain ⟨x, hxW, rfl⟩ := mem_image.mp hwW
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hmR⟩ := mem_Icc.mp hm
          have hwkD := proj_walk_w6e hpV hFarc (bfs_depth m (eMap x) hwm)
          rw [hpe z, hpe x] at hwkD
          exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, hne, m, hmR, hwkD⟩, rfl⟩)
        · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwW⟩)
      have heW_sub : W.image eMap ⊆ Uc := fun w hw => by
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp hw; exact heMem x (hWsubUS hxW)
      have hc_part := card_sdiff_add_card_eq_card heW_sub
      rw [card_image_of_injective _ heInj] at hc_part
      have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
      rw [card_image_of_injective _ heInj] at hc_sub
      dsimp only [A] at hc_sub ⊢; omega
    constructor
    · intro j hj z hz
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hzW : z ∈ W := mem_union_left _ hzU
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
      set t := k - j
      have hpref : ∀ s ≤ min t R, Pz z s ≤ (puncture F Uc (eMap z) s).card := by
        intro s hs
        have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_w6e stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU k (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_w6e heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
          have hwU : w ∈ U := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
          have hball : eMap w ∈ ball F Uc (eMap z) s :=
            mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwF⟩
          rw [ball_eq_insert_puncture hez s, mem_insert] at hball
          exact hball.resolve_left hne
        have hc := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc
        exact (hPz_low z hzU s (by omega)).trans hc
      have hjump : t + 1 ≤ R → Pz z (t + 1) - (q + 1 - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_w6e stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_w6e stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_w6e heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := hPz_low z hzU (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3; omega
      have hdp := dpMonoSharp_sound hFfree hez hFdeg (hPz_mono z hzU) hpref hjump hd2 hdq (by omega)
      have hpr := hproj_W z hzW
      unfold deltaSink; dsimp only [h_d, t] at hdp ⊢; rw [hNq1] at hdp; omega
    · intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hdp := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq R 0 0 0 (by omega)
        (fun _ => by simp [puncture_zero]) (by simp [puncture_zero]) le_rfl
      rw [Nat.zero_add] at hdp
      exact (Nat.sub_le_sub_right hdp _).trans (hproj_W w hwW)
  set a := q - b
  have haq : a < q := by dsimp only [a]; omega
  have hpt_pair : ∀ z ∈ W,
      (W.filter (fun y => RelV D V b y z)).card + (W.filter (fun x => RelV D V a z x)).card + 1 ≤ W.card := by
    intro z hzW
    let inB := W.filter (fun y => RelV D V b y z)
    let outA := W.filter (fun x => RelV D V a z x)
    have hdisj : Disjoint inB outA := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2a, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by dsimp only [a] at hm2a; omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outA := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outA) ⊆ W :=
      insert_subset hzW (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outA] at hc; omega
  have hsum_in_out : ∑ z ∈ W, (W.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ W, (W.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) ≤ W.card * (W.card - 1) := by
    have h1 : ∑ z ∈ W, ((W.filter (fun y => RelV D V b y z)).card +
          (W.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ W, W.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
        sum_add_distrib, hsum_in_out] at h1
    rw [sum_add_distrib]
    have hmul : W.card * W.card = W.card * (W.card - 1) + W.card := by
      rcases Nat.eq_zero_or_pos W.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show W.card = (W.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hU_lower : ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gSink q (q + 1) k b (q + 1) hW loss (Pz z) ds j ≤
      ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => sum_le_sum fun z hz => ?_
    unfold gSink deltaMaxSink
    have ha_ell := houtW_ell a j hj z hz
    have ha_del := foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _)
      fun d hd => (houtW_delta a haq d hd).1 j hj z hz
    have hb_ell := houtW_ell b j hj z hz
    have hb_del := foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _)
      fun d hd => (houtW_delta b hbq d hd).1 j hj z hz
    dsimp only [a] at ha_ell ha_del
    exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  have hS₀_lower : hW * sSink q (q + 1) b (q + 1) hW loss ds ≤
      ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card) := by
    calc hW * sSink q (q + 1) b (q + 1) hW loss ds
        = ∑ _w ∈ S₀, sSink q (q + 1) b (q + 1) hW loss ds := by rw [sum_const, smul_eq_mul, hS₀card]
      _ ≤ ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
            (W.filter (fun x => RelV D V b w x)).card) :=
          sum_le_sum fun w hw => by
            unfold sSink sReachSink
            have ha_s := foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _)
              fun d hd => (houtW_delta a haq d hd).2 w hw
            have hb_s := foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _)
              fun d hd => (houtW_delta b hbq d hd).2 w hw
            dsimp only [a] at ha_s
            exact Nat.add_le_add ha_s hb_s
  have hsum_split : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) =
      (∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card)) +
      (∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card)) :=
    sum_union hdisj_US₀
  rw [← hWcard]; omega

/-! ### 4. Shared Pointwise No-Sink Cycle-Arc Core Engine -/

private theorem peelCycleArc_budget_w6e {D : CH.Digraph} {V U N T : Finset ℕ} {q loss hW d h : ℕ}
    {f : ℕ → ℕ} {w0 : ℕ}
    (un : Disjoint U N)
    (closedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N)
    (closedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T)
    (degU : ∀ v ∈ U, q + 1 ≤ (outN D V v).card)
    (degN : ∀ z ∈ N, q + 1 ≤ (outN D V z).card)
    (hNq1 : N.card = q + 1)
    (hf_step : ∀ x ∈ N, f x ∈ N ∧ D x (f x) ∧ ∀ y ∈ N, D x y → y = f x)
    (hf_mem : ∀ m, f^[m] w0 ∈ N)
    (hf_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w0 = f^[j] w0 → i = j)
    (short : T.card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hd1 : 1 ≤ d) (hh1 : 1 ≤ h) (hhW_le : hW ≤ h) (hh_le : h ≤ q + 1)
    (hwidth : q + 1 + d ≤ q + 1 + h) :
    let S₀ := (Finset.range hW).image (fun i => f^[i] w0)
    let S := (Finset.range h).image (fun i => f^[i] w0)
    S₀ ⊆ N ∧ S₀.card = hW ∧ S ⊆ N ∧ S₀ ⊆ S ∧ S.card = h ∧
    (∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card) ∧
    (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
      (U ∪ S₀).card + ((h - hW) + h * (d - (loss + 1)) + (if h = q + 1 then 0 else 1)) := by
  classical
  let S₀ := (Finset.range hW).image (fun i => f^[i] w0)
  let S := (Finset.range h).image (fun i => f^[i] w0)
  have hS₀sub : S₀ ⊆ N := fun y hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hf_mem i
  have hSsub : S ⊆ N := fun y hy => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hf_mem i
  have hS₀S : S₀ ⊆ S := image_subset_image (range_mono hhW_le)
  have hS₀card : S₀.card = hW := by
    rw [card_image_of_injOn]
    · exact card_range hW
    · intro i hi j hj heq; exact hf_inj i j (by have := mem_range.mp hi; omega)
        (by have := mem_range.mp hj; omega) heq
  have hScard : S.card = h := by
    rw [card_image_of_injOn]
    · exact card_range h
    · intro i hi j hj heq; exact hf_inj i j (by have := mem_range.mp hi; omega)
        (by have := mem_range.mp hj; omega) heq
  have keep_all : ∀ z ∈ S, loss + 1 ≤ (outN D (U ∪ S) z).card + (outN D (N \ S) z).card := by
    intro z zs
    have splitHeads : outN D V z ⊆ (outN D (U ∪ S) z ∪ outN D (N \ S) z) ∪ T := by
      intro x hx
      rcases mem_union.mp (closedN z (hSsub zs) hx) with a | xt
      · refine mem_union_left _ ?_
        rcases mem_union.mp a with b | xn
        · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ b, (mem_outN.mp hx).2⟩)
        · by_cases xs : x ∈ S
          · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ xs, (mem_outN.mp hx).2⟩)
          · exact mem_union_right _ (mem_outN.mpr ⟨Finset.mem_sdiff.mpr ⟨xn, xs⟩, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ xt
    have h1 := (degN z (hSsub zs)).trans (card_le_card splitHeads)
    have h2 := (card_union_le (outN D (U ∪ S) z ∪ outN D (N \ S) z) T).trans
      (Nat.add_le_add_right (card_union_le (outN D (U ∪ S) z) (outN D (N \ S) z)) _)
    omega
  have hpt_le1 : ∀ z ∈ S, (outN D (N \ S) z).card ≤ 1 := by
    intro z zs
    have hsub : outN D (N \ S) z ⊆ {f z} := fun y hy => by
      obtain ⟨hyNS, hDzy⟩ := mem_outN.mp hy
      exact mem_singleton.mpr ((hf_step z (hSsub zs)).2.2 y (Finset.mem_sdiff.mp hyNS).1 hDzy)
    exact (card_le_card hsub).trans (by simp)
  have hzero_init : ∀ i, i + 1 < h → (outN D (N \ S) (f^[i] w0)).card = 0 := by
    intro i hi
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨hyNS, hDy⟩ := mem_outN.mp hy
    have hy_eq : y = f (f^[i] w0) := (hf_step _ (hf_mem i)).2.2 y (Finset.mem_sdiff.mp hyNS).1 hDy
    have hmemS : y ∈ S := by
      rw [hy_eq, ← Function.iterate_succ_apply' f i w0]
      exact mem_image.mpr ⟨i + 1, mem_range.mpr hi, rfl⟩
    exact (Finset.mem_sdiff.mp hyNS).2 hmemS
  have hsum_peel : ∑ z ∈ S, (outN D (N \ S) z).card ≤ if h = q + 1 then 0 else 1 := by
    split_ifs with hfull
    · have hSeqN : S = N := eq_of_subset_of_card_le hSsub (by omega)
      rw [hSeqN, sdiff_self]; simp [outN]
    · have hsplit : S = insert (f^[h - 1] w0) ((Finset.range (h - 1)).image (fun i => f^[i] w0)) := by
        ext y; simp only [S, mem_image, mem_range, mem_insert]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases hlast : i = h - 1
          · exact Or.inl (by rw [hlast])
          · exact Or.inr ⟨i, by omega, rfl⟩
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨h - 1, by omega, rfl⟩
          · exact ⟨i, by omega, rfl⟩
      have hnotin : f^[h - 1] w0 ∉ (Finset.range (h - 1)).image (fun i => f^[i] w0) := by
        intro hm
        obtain ⟨i, hi, heq⟩ := mem_image.mp hm
        have := hf_inj i (h - 1) (by have := mem_range.mp hi; omega) (by omega) heq
        have := mem_range.mp hi; omega
      have hsum_eq : ∑ z ∈ S, (outN D (N \ S) z).card =
          ∑ z ∈ insert (f^[h - 1] w0) ((Finset.range (h - 1)).image (fun i => f^[i] w0)),
            (outN D (N \ S) z).card := by congr 1
      rw [hsum_eq, sum_insert hnotin]
      have hrest : ∑ z ∈ (Finset.range (h - 1)).image (fun i => f^[i] w0),
          (outN D (N \ S) z).card = 0 := sum_eq_zero fun z hz => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
        exact hzero_init i (by have := mem_range.mp hi; omega)
      rw [hrest, add_zero]
      exact hpt_le1 _ (mem_image.mpr ⟨h - 1, mem_range.mpr (by omega), rfl⟩)
  have hSpos : ∀ z ∈ S, 1 ≤ (outN D (U ∪ S) z).card := fun z hz => by
    have := keep_all z hz; have := hpt_le1 z hz; omega
  have core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have hsub : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨hv, xmiss⟩ := Finset.mem_sdiff.mp hx
      refine mem_outN.mpr ⟨?_, (mem_outN.mp hv).2⟩
      rcases mem_union.mp (closedU v vu hv) with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (Finset.mem_sdiff.mpr ⟨a, xs⟩)).elim
    have hcap := card_le_card hsub
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card hSsub
    have := degU v vu; omega
  have ds : Disjoint U S := un.mono_right hSsub
  have ds0 : Disjoint U S₀ := un.mono_right hS₀sub
  dsimp only
  refine ⟨hS₀sub, hS₀card, hSsub, hS₀S, hScard, fun v hv => ?_, ?_⟩
  · rcases mem_union.mp hv with vu | vs
    · exact hd1.trans (core v vu)
    · exact hSpos v vs
  · change (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
      (U ∪ S₀).card + ((h - hW) + h * (d - (loss + 1)) + (if h = q + 1 then 0 else 1))
    rw [card_union_of_disjoint ds, card_union_of_disjoint ds0, sum_union ds, hS₀card, hScard]
    have zeroU : ∑ v ∈ U, (d - (outN D (U ∪ S) v).card) = 0 :=
      sum_eq_zero fun v vu => Nat.sub_eq_zero_of_le (core v vu)
    have hSsum : ∑ z ∈ S, (d - (outN D (U ∪ S) z).card) ≤
        h * (d - (loss + 1)) + (if h = q + 1 then 0 else 1) := by
      calc ∑ z ∈ S, (d - (outN D (U ∪ S) z).card)
          ≤ ∑ z ∈ S, ((d - (loss + 1)) + (outN D (N \ S) z).card) := sum_le_sum fun z hz => by
            have := keep_all z hz; omega
        _ = S.card * (d - (loss + 1)) + ∑ z ∈ S, (outN D (N \ S) z).card := by
            rw [sum_add_distrib, sum_const, smul_eq_mul]
        _ ≤ h * (d - (loss + 1)) + (if h = q + 1 then 0 else 1) := by rw [hScard]; omega
    rw [zeroU, zero_add]; omega

set_option maxHeartbeats 1200000 in
/-- Shared pointwise double-counting core on `W = U ∪ S₀` for ANY starting vertex `w_start ∈ N`
of the directed cycle `D[N] = C_{q+1}` (`S₀ = {f^[i] w_start : i < hW}`). -/
private theorem noSink_arc_double_count_core {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {P0 : ℕ → ℕ} {Pz : ℕ → ℕ → ℕ} {ds : List ℕ} {f : ℕ → ℕ} {w_start : ℕ}
    (free : QFree D V q) (hq3 : 3 ≤ q) (hk2 : 2 ≤ k) (hb2 : 2 ≤ b) (hbq2 : b + 2 ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hP0_mono : ∀ s, P0 s ≤ P0 (s + 1))
    (hP0_low : ∀ u ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → P0 s ≤ (puncture D V u s).card)
    (hP0_low2 : ∀ u ∈ (Icc 1 k).biUnion L, P0 2 ≤ (puncture D V u 2).card)
    (hPz_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Pz z s ≤ Pz z (s + 1))
    (hPz_low : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hhW1 : 1 ≤ hW) (hhW : hW ≤ q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card)
    (hf_step : ∀ x ∈ L (k + 1), f x ∈ L (k + 1) ∧ D x (f x) ∧ ∀ y ∈ L (k + 1), D x y → y = f x)
    (hf_mem : ∀ m, f^[m] w_start ∈ L (k + 1))
    (hf_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w_start = f^[j] w_start → i = j)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    let S₀ := (Finset.range hW).image (fun i => f^[i] w_start)
    ∃ reachW : ℕ → ℕ,
      S₀ ⊆ L (k + 1) ∧ S₀.card = hW ∧ w_start ∈ S₀ ∧
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j, gNoSink q k b hW loss (Pz z) ds j ≤ reachW z) ∧
      (∀ u ∈ L k, 1 ≤ (inN D (L (k + 1)) u).card →
        gChordW6 q k b hW loss (q - 1) P0 ds ≤ reachW u) ∧
      (∀ u ∈ L k, 3 ≤ (inN D (L (k + 1)) u).card →
        gChordW6 q k b hW loss (q + 1) P0 ds ≤ reachW u) ∧
      (∀ w ∈ S₀, sNoSinkStd q b loss hW P0 ds ≤ reachW w) ∧
      (∀ w ∈ S₀, (∃ j0 ∈ Icc 1 (k - 1), ∃ u ∈ L j0, D w u = true) →
        sNoSinkB1 q b loss hW P0 ds ≤ reachW w) ∧
      (∀ w ∈ S₀, (∃ u ∈ U, D w u = true ∧ outN D (L (k + 1)) u = ∅) →
        sNoSinkB2b q b loss hW P0 ds ≤ reachW w) ∧
      (∑ j ∈ Icc 1 k, ∑ z ∈ L j, reachW z) + (∑ w ∈ S₀, reachW w) ≤
        (U.card + hW) * (U.card + hW - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hNcard : N.card = q + 1 := hNq1
  have hTshort : T.card + loss < q + 1 := short
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv y hy => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show y ∈ L (k + 1) from haeq ▸ hya)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set hNV) hNq1 hmin1
  have htoU : ∀ w ∈ N, ∃ u ∈ U, D w u = true := by
    intro w hw
    have hsplit : outN D V w ⊆ outN D U w ∪ outN D N w ∪ T := by
      intro y hy
      rcases mem_union.mp (hclosedN w hw hy) with hun | hyT
      · rcases mem_union.mp hun with hyU | hyN
        · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩))
      · exact mem_union_right _ hyT
    have hc := (deg w (hNV hw)).trans ((card_le_card hsplit).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [hdeg1 w hw] at hc
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (outN D U w).card)
    exact ⟨u, (mem_outN.mp hu).1, (mem_outN.mp hu).2⟩
  let S₀ := (Finset.range hW).image (fun i => f^[i] w_start)
  have hS₀sub : S₀ ⊆ N := fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hf_mem i
  have hS₀card : S₀.card = hW := by
    rw [card_image_of_injOn]
    · exact card_range hW
    · intro i hi j hj heq; exact hf_inj i j (by have := mem_range.mp hi; omega)
        (by have := mem_range.mp hj; omega) heq
  have hw_start_S₀ : w_start ∈ S₀ := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = (q + 1) - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  -- 1. Universal `ellNested` bound in `W` for ANY valid floor `P` at `z ∈ L j`:
  have houtW_ell : ∀ R, ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ P : ℕ → ℕ,
      (∀ s, s ≤ k + 1 → P s ≤ (puncture D V z s).card) →
      ellNested (q + 1) k R (q + 1) hW loss P j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R j hj z hz P hPlow
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_w6e stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]; exact (hPlow R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (hPlow t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - (q + 1 - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6e stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              have hxN : x ∈ N := show x ∈ L (k + 1) from haeq ▸ hxa
              by_cases hxS : x ∈ S₀
              · exact mem_union_right _ hxS
              · exact (hxNS (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hPlow (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S₀)
        have hc3 := card_le_card hsub; omega
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - (q + 1) - (q + 1 - hW) ≤
          (W.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ ((N \ S₀) ∪ T) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6e stepL m j z x hj1 (by omega) hz_in hw).1
          have hxW : x ∈ W := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
            · by_cases hak1 : a = k + 1
              · have hxN : x ∈ N := show x ∈ L (k + 1) from hak1 ▸ hxa
                by_cases hxS : x ∈ S₀
                · exact mem_union_right _ hxS
                · exact (hxNT (mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxN, hxS⟩))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxW, hne, m, by omega, hw⟩
        have hc1 := hPlow (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  -- 2. Unified cycle-arc completion helper parameterized by ANY `h ∈ [max hW d, q + 1]`:
  have hcomp_arc : ∀ R, 2 ≤ R → R < q → ∀ d ∈ ds, ∀ h : ℕ,
      hW ≤ h → h ≤ q + 1 → d ≤ h →
      let bl := (h - hW) + h * (d - (loss + 1)) + (if h = q + 1 then 0 else 1)
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        dpMonoSharp q d R (q + 1 - h) (Pz z) (k - j) - bl ≤
          (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ u ∈ L k, ∀ degU : ℕ, degU ≤ (outN D U u).card →
        dpIter q d (R - 1) 0 (max d degU) false - bl ≤
          (W.filter (fun x => RelV D V R u x)).card) ∧
      (∀ w ∈ S₀,
        let m2 := max (dpIter q d 1 0 d false) (1 + max d h)
        dpIter q d (R - 2) d m2 false - bl ≤
          (W.filter (fun x => RelV D V R w x)).card) ∧
      (h = q + 1 → ∀ w ∈ S₀,
        sStepFullCollar q loss hW d R P0 ≤ (W.filter (fun x => RelV D V R w x)).card) ∧
      (∀ w ∈ S₀, (∃ j0 ∈ Icc 1 (k - 1), ∃ u ∈ L j0, D w u = true) →
        1 + dpMonoSharp q d (R - 1) (q + 1 - h) P0 1 - bl ≤
          (W.filter (fun x => RelV D V R w x)).card) ∧
      (∀ w ∈ S₀, (∃ u ∈ U, D w u = true ∧ outN D N u = ∅) →
        let m2 := max (dpIter q d 1 0 d false) (q + 2)
        let m3 := max (dpIter q d 1 d m2 false) (1 + P0 2 - (q + 1 - h))
        (if R = 2 then m2 else dpIter q d (R - 3) m2 m3 false) - bl ≤
          (W.filter (fun x => RelV D V R w x)).card) := by
    intro R hR2 hRq d hd h hhW_le hh_le hdh
    obtain ⟨hd2, hdq⟩ := hds d hd
    obtain ⟨_, _, hSsub, hS₀S, hScard, hpos, hcost⟩ :=
      peelCycleArc_budget_w6e (U := U) (N := N) (T := T) (loss := loss) (hW := hW) (d := d) (h := h)
        hUN hclosedU hclosedN (fun v hv => deg v (hUV hv)) (fun x hx => deg x (hNV hx))
        hNq1 hf_step hf_mem hf_inj short hloss1 (by omega) (by omega) hhW_le hh_le (by omega)
    let S := (Finset.range h).image (fun i => f^[i] w_start)
    have hScard' : S.card = h := hScard
    have hUSV : U ∪ S ⊆ V := union_subset hUV (hSsub.trans hNV)
    have hWsubUS : W ⊆ U ∪ S := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    set bl := (h - hW) + h * (d - (loss + 1)) + (if h = q + 1 then 0 else 1)
    have hUc_le : Uc.card ≤ W.card + bl := by
      have hcost' : (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤ W.card + bl := hcost
      omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = (q + 1) - h := by
      have hsub' : S ⊆ N := hSsub
      have := card_sdiff_add_card_eq_card hsub'; omega
    have hproj_W : ∀ z ∈ W, (puncture F Uc (eMap z) R).card - bl ≤
        (W.filter (fun x => RelV D V R z x)).card := by
      intro z hzW
      have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
      let A := W.filter (fun x => RelV D V R z x)
      have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ W.image eMap) := by
        intro w hw
        have hwUc : w ∈ Uc := puncture_sub hez hw
        by_cases hwW : w ∈ W.image eMap
        · obtain ⟨x, hxW, rfl⟩ := mem_image.mp hwW
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hmR⟩ := mem_Icc.mp hm
          have hwkD := proj_walk_w6e hpV hFarc (bfs_depth m (eMap x) hwm)
          rw [hpe z, hpe x] at hwkD
          exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, hne, m, hmR, hwkD⟩, rfl⟩)
        · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwW⟩)
      have heW_sub : W.image eMap ⊆ Uc := fun w hw => by
        obtain ⟨x, hxW, rfl⟩ := mem_image.mp hw; exact heMem x (hWsubUS hxW)
      have hc_part := card_sdiff_add_card_eq_card heW_sub
      rw [card_image_of_injective _ heInj] at hc_part
      have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
      rw [card_image_of_injective _ heInj] at hc_sub
      dsimp only [A] at hc_sub ⊢; omega
    -- Helper: `dpMonoSharp` inside `F` for ANY `z ∈ L j` with ANY valid floor `P`:
    have hdp_F : ∀ R', R' < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j, ∀ P : ℕ → ℕ,
        (∀ s, P s ≤ P (s + 1)) → (∀ s, s ≤ k + 1 → P s ≤ (puncture D V z s).card) →
        dpMonoSharp q d R' (q + 1 - h) P (k - j) ≤ (puncture F Uc (eMap z) R').card := by
      intro R' hR'q j hj z hz P hPmono hPlow
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
      have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
      set t := k - j
      have hpref : ∀ s ≤ min t R', P s ≤ (puncture F Uc (eMap z) s).card := by
        intro s hs
        have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_w6e stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU k (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_w6e heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h0 => root_not_mem_puncture ((heInj h0) ▸ hw)
          have hwU : w ∈ U := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩
          have hball : eMap w ∈ ball F Uc (eMap z) s :=
            mem_ball.mpr ⟨heMem w (mem_union_left _ hwU), m, hms, hwF⟩
          rw [ball_eq_insert_puncture hez s, mem_insert] at hball
          exact hball.resolve_left hne
        have hc := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc
        exact (hPlow s (by omega)).trans hc
      have hjump : t + 1 ≤ R' → P (t + 1) - (q + 1 - h) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_w6e stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_w6e stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_w6e heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h0 => root_not_mem_puncture ((heInj h0) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := hPlow (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3; omega
      exact dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (1) `z ∈ L j`: `dpMonoSharp`
      intro j hj z hz
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hdp := hdp_F R hRq j hj z hz (Pz z) (hPz_mono z hzU) (hPz_low z hzU)
      exact (Nat.sub_le_sub_right hdp bl).trans (hproj_W z (mem_union_left _ hzU))
    · -- (2) `u ∈ L k` with `degU ≤ (outN D U u).card`: chord boost
      intro u huLk degU hdegU
      have huU : u ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, huLk⟩
      have heu : eMap u ∈ Uc := heMem u (mem_union_left _ huU)
      have hsub1 : (outN D U u).image eMap ⊆ puncture F Uc (eMap u) 1 := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨hyU, hDuy⟩ := mem_outN.mp hy
        have hey : eMap y ∈ Uc := heMem y (mem_union_left _ hyU)
        have hFuy : F (eMap u) (eMap y) = true := by rw [hFarc_e]; exact hDuy
        have hne : eMap y ≠ eMap u := fun h0 => hFfree (eMap u) 1 (by omega) (by omega)
          (.step heu (h0 ▸ hFuy) (.refl _))
        have hb : eMap y ∈ ball F Uc (eMap u) 1 := mem_ball.mpr ⟨hey, 1, le_rfl, .step hey hFuy (.refl _)⟩
        rw [ball_eq_insert_puncture heu 1, mem_insert] at hb
        exact hb.resolve_left hne
      have h1_degU : degU ≤ (puncture F Uc (eMap u) 1).card := by
        have hc := card_le_card hsub1; rw [card_image_of_injective _ heInj] at hc; omega
      have h1_d : d ≤ (puncture F Uc (eMap u) 1).card := by
        rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hFfree (by omega) heu]
        exact hFdeg (eMap u) heu
      have hiter := dpIter_sound_le_q hFfree heu hFdeg hd2 hdq (R - 1) 1 0 (max d degU) (by omega)
        (fun _ => by simp [puncture_zero]) (max_le h1_d h1_degU) (Nat.zero_le _)
      rw [show 1 + (R - 1) = R by omega] at hiter
      exact (Nat.sub_le_sub_right hiter bl).trans (hproj_W u (mem_union_left _ huU))
    · -- (3) `w ∈ S₀`: `m₂ ≥ max (dpIter 1) (1 + max d h)`
      intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      obtain ⟨u, huU, hDwu⟩ := htoU w (hS₀sub hwS₀)
      have heu : eMap u ∈ Uc := heMem u (mem_union_left _ huU)
      have hFwu : F (eMap w) (eMap u) = true := by rw [hFarc_e]; exact hDwu
      have h1 : d ≤ (puncture F Uc (eMap w) 1).card := by
        rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hFfree (by omega) hew]
        exact hFdeg (eMap w) hew
      have hdeg_eu_h : h ≤ (outN F Uc (eMap u)).card := by
        have hsubD : outN D V u \ (N \ S) ⊆ outN D (U ∪ S) u := by
          intro y hy
          obtain ⟨hyV, hyNS⟩ := Finset.mem_sdiff.mp hy
          refine mem_outN.mpr ⟨?_, (mem_outN.mp hyV).2⟩
          rcases mem_union.mp (hclosedU u huU hyV) with hyU | hyN
          · exact mem_union_left _ hyU
          · by_cases hyS : y ∈ S
            · exact mem_union_right _ hyS
            · exact (hyNS (Finset.mem_sdiff.mpr ⟨hyN, hyS⟩)).elim
        have hsubF : (outN D (U ∪ S) u).image eMap ⊆ outN F Uc (eMap u) := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
          exact mem_outN.mpr ⟨heMem y (mem_outN.mp hy).1, by rw [hFarc_e]; exact (mem_outN.mp hy).2⟩
        have hc1 := card_le_card hsubF
        rw [card_image_of_injective _ heInj] at hc1
        have hc2 := card_le_card hsubD
        have hc3 := card_le_card_sdiff_add_card (s := outN D V u) (t := N \ S)
        have hdu := deg u (hUV huU)
        omega
      have hsub2 : insert (eMap u) (outN F Uc (eMap u)) ⊆ puncture F Uc (eMap w) 2 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxo
        · have hne : eMap u ≠ eMap w := fun h0 => hFfree (eMap w) 1 (by omega) (by omega)
            (.step hew (h0 ▸ hFwu) (.refl _))
          have hb : eMap u ∈ ball F Uc (eMap w) 2 :=
            mem_ball.mpr ⟨heu, 1, by omega, .step heu hFwu (.refl _)⟩
          rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
          exact hb.resolve_left hne
        · obtain ⟨hxUc, hFux⟩ := mem_outN.mp hxo
          have hne : x ≠ eMap w := fun h0 => hFfree (eMap w) 2 (by omega) (by omega)
            (.step heu hFwu (.step hew (h0 ▸ hFux) (.refl _)))
          have hb : x ∈ ball F Uc (eMap w) 2 :=
            mem_ball.mpr ⟨hxUc, 2, le_rfl, .step heu hFwu (.step hxUc hFux (.refl _))⟩
          rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
          exact hb.resolve_left hne
      have heu_not : eMap u ∉ outN F Uc (eMap u) := fun hm =>
        hFfree (eMap u) 1 (by omega) (by omega) (.step heu (mem_outN.mp hm).2 (.refl _))
      have h2_1dh : 1 + max d h ≤ (puncture F Uc (eMap w) 2).card := by
        have hc := card_le_card hsub2
        rw [card_insert_of_notMem heu_not] at hc
        have hd_eu := hFdeg (eMap u) heu
        omega
      have h2_dp : dpIter q d 1 0 d false ≤ (puncture F Uc (eMap w) 2).card :=
        dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 1 0 d (by omega)
          (fun _ => by simp [puncture_zero]) h1 (Nat.zero_le d)
      set m2 := max (dpIter q d 1 0 d false) (1 + max d h)
      have hm2_le : m2 ≤ (puncture F Uc (eMap w) 2).card := max_le h2_dp h2_1dh
      have hiter := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq (R - 2) 2 d m2 (by omega)
        (fun _ => h1) hm2_le (by dsimp only [m2]; omega)
      rw [show 2 + (R - 2) = R by omega] at hiter
      exact (Nat.sub_le_sub_right hiter bl).trans (hproj_W w hwW)
    · -- (4) Full collar `h = q + 1`: `sStepFullCollar` for every `w ∈ S₀`
      intro hfull w hwS₀
      have hSeqN : S = N := eq_of_subset_of_card_le hSsub (by omega)
      have hbl_eq : bl = billFullCollar q loss hW d := by
        dsimp only [bl]; unfold billFullCollar; rw [hfull, ite_eq_left rfl, add_zero]
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      obtain ⟨u, huU, hDwu⟩ := htoU w (hS₀sub hwS₀)
      have heu : eMap u ∈ Uc := heMem u (mem_union_left _ huU)
      have hFwu : F (eMap w) (eMap u) = true := by rw [hFarc_e]; exact hDwu
      have h1 : d ≤ (puncture F Uc (eMap w) 1).card := by
        rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hFfree (by omega) hew]
        exact hFdeg (eMap w) hew
      have h2_q2 : q + 2 ≤ (puncture F Uc (eMap w) 2).card := by
        have hsub : insert (eMap u) ((outN D V u).image eMap) ⊆ puncture F Uc (eMap w) 2 := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hximg
          · have hne : eMap u ≠ eMap w := fun h0 => hFfree (eMap w) 1 (by omega) (by omega)
              (.step hew (h0 ▸ hFwu) (.refl _))
            have hb : eMap u ∈ ball F Uc (eMap w) 2 :=
              mem_ball.mpr ⟨heu, 1, by omega, .step heu hFwu (.refl _)⟩
            rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
            exact hb.resolve_left hne
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp hximg
            have hyUS : y ∈ U ∪ S := by rw [hSeqN]; exact hclosedU u huU hy
            have hey : eMap y ∈ Uc := heMem y hyUS
            have hFuy : F (eMap u) (eMap y) = true := by rw [hFarc_e]; exact (mem_outN.mp hy).2
            have hne : eMap y ≠ eMap w := fun h0 => hFfree (eMap w) 2 (by omega) (by omega)
              (.step heu hFwu (.step hew (h0 ▸ hFuy) (.refl _)))
            have hb : eMap y ∈ ball F Uc (eMap w) 2 :=
              mem_ball.mpr ⟨hey, 2, le_rfl, .step heu hFwu (.step hey hFuy (.refl _))⟩
            rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
            exact hb.resolve_left hne
        have hu_not : eMap u ∉ (outN D V u).image eMap := by
          intro hm; obtain ⟨y, hy, heq⟩ := mem_image.mp hm
          have hyeq : y = u := heInj heq; rw [hyeq] at hy
          exact free u 1 (by omega) (by omega) (.step (hUV huU) (mem_outN.mp hy).2 (.refl u))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hu_not, card_image_of_injective _ heInj] at hc
        have hdu := deg u (hUV huU); omega
      have h3_p2 : 1 + P0 2 - (q - loss) ≤ (puncture F Uc (eMap w) 3).card := by
        have hsub : insert (eMap u) ((puncture D V u 2 \ T).image eMap) ⊆ puncture F Uc (eMap w) 3 := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hximg
          · have hne : eMap u ≠ eMap w := fun h0 => hFfree (eMap w) 1 (by omega) (by omega)
              (.step hew (h0 ▸ hFwu) (.refl _))
            have hb : eMap u ∈ ball F Uc (eMap w) 3 :=
              mem_ball.mpr ⟨heu, 1, by omega, .step heu hFwu (.refl _)⟩
            rw [ball_eq_insert_puncture hew 3, mem_insert] at hb
            exact hb.resolve_left hne
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp hximg
            obtain ⟨hyp, hyT⟩ := Finset.mem_sdiff.mp hy
            obtain ⟨m, hm, hym⟩ := mem_biUnion.mp hyp
            obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
            have hwk := bfs_depth m y hym
            have hwkUS : Walk D (U ∪ S) u y m := by
              rw [hSeqN]
              cases hwk with
              | refl => omega
              | step hv1 h1' wk1 =>
                have hv1UN : _ ∈ U ∪ N := hclosedU u huU (mem_outN.mpr ⟨hv1, h1'⟩)
                cases wk1 with
                | refl => exact .step hv1UN h1' (.refl _)
                | step hv2 h2' wk2 =>
                  cases wk2 with
                  | refl =>
                    have hv2UN : y ∈ U ∪ N := by
                      rcases mem_union.mp hv1UN with h1U | h1N
                      · exact hclosedU _ h1U (mem_outN.mpr ⟨hv2, h2'⟩)
                      · rcases mem_union.mp (hclosedN _ h1N (mem_outN.mpr ⟨hv2, h2'⟩)) with hUN' | hT'
                        · exact hUN'
                        · exact (hyT hT').elim
                    exact .step hv1UN h1' (.step hv2UN h2' (.refl _))
                  | step _ _ _ => omega
            have hyUS : y ∈ U ∪ S := by
              cases hwkUS with
              | refl => exact mem_union_left _ huU
              | step hv1 _ wk1 =>
                cases wk1 with
                | refl => exact hv1
                | step hv2 _ wk2 =>
                  cases wk2 with | refl => exact hv2 | step _ _ _ => omega
            have hwF := lift_walk_w6e heMem hFarc_e hwkUS
            have hne : eMap y ≠ eMap w := fun h0 => by
              have hcyc : Walk F Uc (eMap w) (eMap w) (m + 1) := by
                simpa [Nat.add_comm] using Walk.step heu hFwu (h0 ▸ hwF)
              exact hFfree (eMap w) (m + 1) (by omega) (by omega) hcyc
            have hb : eMap y ∈ ball F Uc (eMap w) 3 :=
              mem_ball.mpr ⟨heMem y hyUS, m + 1, by omega, by simpa [Nat.add_comm] using Walk.step heu hFwu hwF⟩
            rw [ball_eq_insert_puncture hew 3, mem_insert] at hb
            exact hb.resolve_left hne
        have hu_not : eMap u ∉ (puncture D V u 2 \ T).image eMap := by
          intro hm; obtain ⟨y, hy, heq⟩ := mem_image.mp hm
          have hyeq : y = u := heInj heq; rw [hyeq] at hy
          exact root_not_mem_puncture (Finset.mem_sdiff.mp hy).1
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hu_not, card_image_of_injective _ heInj] at hc
        have hc1 := hP0_low2 u huU
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V u 2) (t := T)
        dsimp only [T] at hc hc2; omega
      set m2 := max (dpIter q d 1 0 d false) (q + 2)
      set m3 := max (dpIter q d 1 d m2 false) (1 + P0 2 - (q - loss))
      have hm2_le : m2 ≤ (puncture F Uc (eMap w) 2).card :=
        max_le (dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 1 0 d (by omega)
          (fun _ => by simp [puncture_zero]) h1 (Nat.zero_le d)) h2_q2
      have hm2_le_m3 : m2 ≤ m3 := by
        have hle_it : m2 ≤ dpIter q d 1 d m2 false := by
          unfold dpIter; split_ifs <;> [exact le_rfl; exact Nat.le_add_right _ _]
        exact hle_it.trans (le_max_left _ _)
      have hR_bound : (if R = 1 then d else if R = 2 then m2 else dpIter q d (R - 3) m2 m3 false) ≤
          (puncture F Uc (eMap w) R).card := by
        split_ifs with hR1eq hR2eq
        · omega
        · subst hR2eq; exact hm2_le
        · have hm3_le : m3 ≤ (puncture F Uc (eMap w) 3).card :=
            max_le (dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 2 d m2 (by omega)
              (fun _ => h1) hm2_le (by dsimp only [m2]; omega)) h3_p2
          have hiter := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq (R - 3) 3 m2 m3 (by omega)
            (fun _ => hm2_le) hm3_le hm2_le_m3
          rwa [show 3 + (R - 3) = R by omega] at hiter
      unfold sStepFullCollar; rw [← hbl_eq]
      exact (Nat.sub_le_sub_right hR_bound bl).trans (hproj_W w hwW)
    · -- (5) `w ∈ S₀` hitting `u0 ∈ S(k - 1)`: `B1` boost
      rintro w hwS₀ ⟨j0, hj0, u0, hu0j0, hDwu0⟩
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hj0k : j0 ∈ Icc 1 k := mem_Icc.mpr ⟨(mem_Icc.mp hj0).1, by have := (mem_Icc.mp hj0).2; omega⟩
      have hu0U : u0 ∈ U := mem_biUnion.mpr ⟨j0, hj0k, hu0j0⟩
      have heu0 : eMap u0 ∈ Uc := heMem u0 (mem_union_left _ hu0U)
      have hFwu0 : F (eMap w) (eMap u0) = true := by rw [hFarc_e]; exact hDwu0
      have hsub : insert (eMap u0) (puncture F Uc (eMap u0) (R - 1)) ⊆ puncture F Uc (eMap w) R := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxp
        · have hne : eMap u0 ≠ eMap w := fun h0 => hFfree (eMap w) 1 (by omega) (by omega)
            (.step hew (h0 ▸ hFwu0) (.refl _))
          have hb : eMap u0 ∈ ball F Uc (eMap w) R :=
            mem_ball.mpr ⟨heu0, 1, by omega, .step heu0 hFwu0 (.refl _)⟩
          rw [ball_eq_insert_puncture hew R, mem_insert] at hb
          exact hb.resolve_left hne
        · obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmR⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m x hxm
          have hxUc : x ∈ Uc := puncture_sub heu0 hxp
          have hne : x ≠ eMap w := fun h0 => by
            have hcyc : Walk F Uc (eMap w) (eMap w) (m + 1) := by
              simpa [Nat.add_comm] using Walk.step heu0 hFwu0 (h0 ▸ hwk)
            exact hFfree (eMap w) (m + 1) (by omega) (by omega) hcyc
          have hb : x ∈ ball F Uc (eMap w) R :=
            mem_ball.mpr ⟨hxUc, m + 1, by omega, by simpa [Nat.add_comm] using Walk.step heu0 hFwu0 hwk⟩
          rw [ball_eq_insert_puncture hew R, mem_insert] at hb
          exact hb.resolve_left hne
      have hc := card_le_card hsub
      rw [card_insert_of_notMem root_not_mem_puncture] at hc
      have hdp_u0 := hdp_F (R - 1) (by omega) j0 hj0k u0 hu0j0 P0 hP0_mono
        (fun s hs => hP0_low u0 hu0U s hs)
      have ht1 : 1 ≤ k - j0 := by have := (mem_Icc.mp hj0).2; omega
      have h1_dp := (dpMonoSharp_mono_t q d (R - 1) (q + 1 - h) P0 ht1).trans hdp_u0
      have hpr := hproj_W w hwW
      omega
    · -- (6) `w ∈ S₀` hitting `u0 ∈ U` with `outN D N u0 = ∅` (`B2b`): `m₂ ≥ q + 2`, `m₃ ≥ 1 + P0 2 - (q + 1 - h)`!
      rintro w hwS₀ ⟨u0, hu0U, hDwu0, hu0_noN⟩
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have heu0 : eMap u0 ∈ Uc := heMem u0 (mem_union_left _ hu0U)
      have hFwu0 : F (eMap w) (eMap u0) = true := by rw [hFarc_e]; exact hDwu0
      have hu0_outU : ∀ y, y ∈ outN D V u0 → y ∈ U := fun y hy => by
        rcases mem_union.mp (hclosedU u0 hu0U hy) with hyU | hyN
        · exact hyU
        · have hmem : y ∈ outN D N u0 := mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩
          rw [hu0_noN] at hmem; exact absurd hmem (notMem_empty y)
      have h1 : d ≤ (puncture F Uc (eMap w) 1).card := by
        rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hFfree (by omega) hew]
        exact hFdeg (eMap w) hew
      have h2_q2 : q + 2 ≤ (puncture F Uc (eMap w) 2).card := by
        have hsub : insert (eMap u0) ((outN D V u0).image eMap) ⊆ puncture F Uc (eMap w) 2 := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hximg
          · have hne : eMap u0 ≠ eMap w := fun h0 => hFfree (eMap w) 1 (by omega) (by omega)
              (.step hew (h0 ▸ hFwu0) (.refl _))
            have hb : eMap u0 ∈ ball F Uc (eMap w) 2 :=
              mem_ball.mpr ⟨heu0, 1, by omega, .step heu0 hFwu0 (.refl _)⟩
            rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
            exact hb.resolve_left hne
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp hximg
            have hyU : y ∈ U := hu0_outU y hy
            have hey : eMap y ∈ Uc := heMem y (mem_union_left _ hyU)
            have hFuy : F (eMap u0) (eMap y) = true := by rw [hFarc_e]; exact (mem_outN.mp hy).2
            have hne : eMap y ≠ eMap w := fun h0 => hFfree (eMap w) 2 (by omega) (by omega)
              (.step heu0 hFwu0 (.step hew (h0 ▸ hFuy) (.refl _)))
            have hb : eMap y ∈ ball F Uc (eMap w) 2 :=
              mem_ball.mpr ⟨hey, 2, le_rfl, .step heu0 hFwu0 (.step hey hFuy (.refl _))⟩
            rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
            exact hb.resolve_left hne
        have hu_not : eMap u0 ∉ (outN D V u0).image eMap := by
          intro hm; obtain ⟨y, hy, heq⟩ := mem_image.mp hm
          have hyeq : y = u0 := heInj heq; rw [hyeq] at hy
          exact free u0 1 (by omega) (by omega) (.step (hUV hu0U) (mem_outN.mp hy).2 (.refl u0))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hu_not, card_image_of_injective _ heInj] at hc
        have hdu := deg u0 (hUV hu0U); omega
      have h3_p2 : 1 + P0 2 - (q + 1 - h) ≤ (puncture F Uc (eMap w) 3).card := by
        have hsub : insert (eMap u0) ((puncture D V u0 2 \ (N \ S)).image eMap) ⊆
            puncture F Uc (eMap w) 3 := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hximg
          · have hne : eMap u0 ≠ eMap w := fun h0 => hFfree (eMap w) 1 (by omega) (by omega)
              (.step hew (h0 ▸ hFwu0) (.refl _))
            have hb : eMap u0 ∈ ball F Uc (eMap w) 3 :=
              mem_ball.mpr ⟨heu0, 1, by omega, .step heu0 hFwu0 (.refl _)⟩
            rw [ball_eq_insert_puncture hew 3, mem_insert] at hb
            exact hb.resolve_left hne
          · obtain ⟨y, hy, rfl⟩ := mem_image.mp hximg
            obtain ⟨hyp, hyNS⟩ := Finset.mem_sdiff.mp hy
            obtain ⟨m, hm, hym⟩ := mem_biUnion.mp hyp
            obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
            have hwk := bfs_depth m y hym
            have hwkUS : Walk D (U ∪ S) u0 y m := by
              cases hwk with
              | refl => omega
              | step hv1 h1' wk1 =>
                have hv1U : _ ∈ U := hu0_outU _ (mem_outN.mpr ⟨hv1, h1'⟩)
                cases wk1 with
                | refl => exact .step (mem_union_left _ hv1U) h1' (.refl _)
                | step hv2 h2' wk2 =>
                  cases wk2 with
                  | refl =>
                    have hv2US : y ∈ U ∪ S := by
                      rcases mem_union.mp (hclosedU _ hv1U (mem_outN.mpr ⟨hv2, h2'⟩)) with h2U | h2N
                      · exact mem_union_left _ h2U
                      · by_cases hyS : y ∈ S
                        · exact mem_union_right _ hyS
                        · exact (hyNS (Finset.mem_sdiff.mpr ⟨h2N, hyS⟩)).elim
                    exact .step (mem_union_left _ hv1U) h1' (.step hv2US h2' (.refl _))
                  | step _ _ _ => omega
            have hyUS : y ∈ U ∪ S := by
              cases hwkUS with
              | refl => exact mem_union_left _ hu0U
              | step hv1 _ wk1 =>
                cases wk1 with
                | refl => exact hv1
                | step hv2 _ wk2 =>
                  cases wk2 with | refl => exact hv2 | step _ _ _ => omega
            have hwF := lift_walk_w6e heMem hFarc_e hwkUS
            have hne : eMap y ≠ eMap w := fun h0 => by
              have hcyc : Walk F Uc (eMap w) (eMap w) (m + 1) := by
                simpa [Nat.add_comm] using Walk.step heu0 hFwu0 (h0 ▸ hwF)
              exact hFfree (eMap w) (m + 1) (by omega) (by omega) hcyc
            have hb : eMap y ∈ ball F Uc (eMap w) 3 :=
              mem_ball.mpr ⟨heMem y hyUS, m + 1, by omega, by simpa [Nat.add_comm] using Walk.step heu0 hFwu0 hwF⟩
            rw [ball_eq_insert_puncture hew 3, mem_insert] at hb
            exact hb.resolve_left hne
        have hu_not : eMap u0 ∉ (puncture D V u0 2 \ (N \ S)).image eMap := by
          intro hm; obtain ⟨y, hy, heq⟩ := mem_image.mp hm
          have hyeq : y = u0 := heInj heq; rw [hyeq] at hy
          exact root_not_mem_puncture (Finset.mem_sdiff.mp hy).1
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hu_not, card_image_of_injective _ heInj] at hc
        have hc1 := hP0_low2 u0 hu0U
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V u0 2) (t := N \ S)
        omega
      set m2 := max (dpIter q d 1 0 d false) (q + 2)
      set m3 := max (dpIter q d 1 d m2 false) (1 + P0 2 - (q + 1 - h))
      have hm2_le : m2 ≤ (puncture F Uc (eMap w) 2).card :=
        max_le (dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 1 0 d (by omega)
          (fun _ => by simp [puncture_zero]) h1 (Nat.zero_le d)) h2_q2
      have hm2_le_m3 : m2 ≤ m3 := by
        have hle_it : m2 ≤ dpIter q d 1 d m2 false := by
          unfold dpIter; split_ifs <;> [exact le_rfl; exact Nat.le_add_right _ _]
        exact hle_it.trans (le_max_left _ _)
      have hR_bound : (if R = 2 then m2 else dpIter q d (R - 3) m2 m3 false) ≤
          (puncture F Uc (eMap w) R).card := by
        split_ifs with hR2eq
        · subst hR2eq; exact hm2_le
        · have hm3_le : m3 ≤ (puncture F Uc (eMap w) 3).card :=
            max_le (dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 2 d m2 (by omega)
              (fun _ => h1) hm2_le (by dsimp only [m2]; omega)) h3_p2
          have hiter := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq (R - 3) 3 m2 m3 (by omega)
            (fun _ => hm2_le) hm3_le hm2_le_m3
          rwa [show 3 + (R - 3) = R by omega] at hiter
      exact (Nat.sub_le_sub_right hR_bound bl).trans (hproj_W w hwW)
  -- 3. Combine standard `h_d` and full-collar `h = q + 1` bounds per radius `R ∈ {q - b, b}`:
  have hbill_nested_eq : ∀ d ∈ ds,
      let h_d := max hW (max 1 (q + 1 + d - (q + 1)))
      ((h_d - hW) + h_d * (d - (loss + 1)) + (if h_d = q + 1 then 0 else 1)) ≤
        billNested q (q + 1) loss (q + 1) hW d := by
    intro d _
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    unfold billNested
    have hps : peelSharp q (q + 1) h_d = 1 := by
      have hhd1 : 1 ≤ h_d := by dsimp only [h_d]; omega
      obtain ⟨m, hm⟩ : ∃ m, h_d = m + 1 := ⟨h_d - 1, by omega⟩
      rw [hm]; unfold peelSharp
      rw [ite_eq_right (by omega : ¬ q + 1 ≤ q), ite_eq_right (by omega : ¬ 2 * q < q + 1)]
      have hk1eq : q + 1 - q = 1 := by omega
      rw [hk1eq]; simp
    dsimp only [h_d] at hps ⊢
    rw [ite_eq_right (by omega : ¬ (loss = 0 ∧ q + 1 = q + 1)), hps]
    split_ifs <;> omega
  have hrad_U : ∀ R, 2 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      max (ellNested (q + 1) k R (q + 1) hW loss (Pz z) j)
          (deltaMaxNoSink q k R hW loss (Pz z) ds j) ≤
        (W.filter (fun x => RelV D V R z x)).card := by
    intro R hR2 hRq j hj z hz
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    refine max_le (houtW_ell R j hj z hz (Pz z) (hPz_low z hzU)) ?_
    refine foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _) fun d hd => ?_
    have hdq := (hds d hd).2
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have h1 := (hcomp_arc R hR2 hRq d hd h_d (by dsimp only [h_d]; omega)
      (by dsimp only [h_d]; omega) (by dsimp only [h_d]; omega)).1 j hj z hz
    have h2 := (hcomp_arc R hR2 hRq d hd (q + 1) hhW le_rfl (by omega)).1 j hj z hz
    have hbn := hbill_nested_eq d hd
    have hbf : (q + 1 - hW) + (q + 1) * (d - (loss + 1)) + (if q + 1 = q + 1 then 0 else 1) =
        billFullCollar q loss hW d := by unfold billFullCollar; simp
    rw [hbf, Nat.sub_self] at h2
    unfold deltaNoSink deltaNested
    dsimp only [h_d] at h1 hbn ⊢
    exact max_le ((Nat.sub_le_sub_left hbn _).trans h1) h2
  have hrad_chord : ∀ R, 2 ≤ R → R < q → ∀ u ∈ L k, ∀ degU : ℕ, degU ≤ (outN D U u).card →
      max (ellNested (q + 1) k R (q + 1) hW loss P0 k) (deltaMaxChordW6 q R hW loss degU ds) ≤
        (W.filter (fun x => RelV D V R u x)).card := by
    intro R hR2 hRq u huLk degU hdegU
    have huU : u ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, huLk⟩
    refine max_le (houtW_ell R k (mem_Icc.mpr ⟨by omega, le_rfl⟩) u huLk P0
      (hP0_low u huU)) ?_
    refine foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _) fun d hd => ?_
    have hdq := (hds d hd).2
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have h1 := (hcomp_arc R hR2 hRq d hd h_d (by dsimp only [h_d]; omega)
      (by dsimp only [h_d]; omega) (by dsimp only [h_d]; omega)).2.1 u huLk degU hdegU
    have h2 := (hcomp_arc R hR2 hRq d hd (q + 1) hhW le_rfl (by omega)).2.1 u huLk degU hdegU
    have hbn := hbill_nested_eq d hd
    have hbf : (q + 1 - hW) + (q + 1) * (d - (loss + 1)) + (if q + 1 = q + 1 then 0 else 1) =
        billFullCollar q loss hW d := by unfold billFullCollar; simp
    rw [hbf] at h2
    dsimp only [h_d] at h1 hbn
    exact max_le ((Nat.sub_le_sub_left hbn _).trans h1) h2
  have hrad_std : ∀ R, 2 ≤ R → R < q → ∀ w ∈ S₀,
      sReachNoSinkStd q loss hW R P0 ds ≤ (W.filter (fun x => RelV D V R w x)).card := by
    intro R hR2 hRq w hwS₀
    refine foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _) fun d hd => ?_
    have hdq := (hds d hd).2
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have h1 := (hcomp_arc R hR2 hRq d hd h_d (by dsimp only [h_d]; omega)
      (by dsimp only [h_d]; omega) (by dsimp only [h_d]; omega)).2.2.1 w hwS₀
    have h2 := (hcomp_arc R hR2 hRq d hd (q + 1) hhW le_rfl (by omega)).2.2.2.1 rfl w hwS₀
    have hbn := hbill_nested_eq d hd
    unfold sStepNoSinkStd; dsimp only [h_d] at h1 hbn ⊢
    rw [ite_eq_right (by omega : R ≠ 1)]
    exact max_le ((Nat.sub_le_sub_left hbn _).trans h1) h2
  have hrad_b1 : ∀ R, 2 ≤ R → R < q → ∀ w ∈ S₀,
      (∃ j0 ∈ Icc 1 (k - 1), ∃ u ∈ L j0, D w u = true) →
      sReachNoSinkB1 q loss hW R P0 ds ≤ (W.filter (fun x => RelV D V R w x)).card := by
    intro R hR2 hRq w hwS₀ hhit
    refine foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _) fun d hd => ?_
    have hdq := (hds d hd).2
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have h1 := (hcomp_arc R hR2 hRq d hd h_d (by dsimp only [h_d]; omega)
      (by dsimp only [h_d]; omega) (by dsimp only [h_d]; omega)).2.2.2.2.1 w hwS₀ hhit
    have h2 := (hcomp_arc R hR2 hRq d hd (q + 1) hhW le_rfl (by omega)).2.2.2.2.1 w hwS₀ hhit
    have hbn := hbill_nested_eq d hd
    have hbf : (q + 1 - hW) + (q + 1) * (d - (loss + 1)) + (if q + 1 = q + 1 then 0 else 1) =
        billFullCollar q loss hW d := by unfold billFullCollar; simp
    rw [hbf, Nat.sub_self] at h2
    unfold sStepNoSinkB1; dsimp only [h_d] at h1 hbn ⊢
    exact max_le ((Nat.sub_le_sub_left hbn _).trans h1) h2
  have hrad_b2b : ∀ R, 2 ≤ R → R < q → ∀ w ∈ S₀,
      (∃ u ∈ U, D w u = true ∧ outN D N u = ∅) →
      sReachNoSinkB2b q loss hW R P0 ds ≤ (W.filter (fun x => RelV D V R w x)).card := by
    intro R hR2 hRq w hwS₀ hhit
    refine foldl_max_le_of_all_w6e ds 0 (Nat.zero_le _) fun d hd => ?_
    have hdq := (hds d hd).2
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have h1 := (hcomp_arc R hR2 hRq d hd h_d (by dsimp only [h_d]; omega)
      (by dsimp only [h_d]; omega) (by dsimp only [h_d]; omega)).2.2.2.2.2 w hwS₀ hhit
    have h2 := (hcomp_arc R hR2 hRq d hd (q + 1) hhW le_rfl (by omega)).2.2.2.2.2 w hwS₀ hhit
    have hbn := hbill_nested_eq d hd
    have hbf : (q + 1 - hW) + (q + 1) * (d - (loss + 1)) + (if q + 1 = q + 1 then 0 else 1) =
        billFullCollar q loss hW d := by unfold billFullCollar; simp
    rw [hbf, Nat.sub_self, Nat.sub_zero] at h2
    unfold sStepNoSinkB2b; dsimp only [h_d] at h1 hbn ⊢
    rw [ite_eq_right (by omega : R ≠ 1), ite_eq_right (by omega : R ≠ 1)]
    exact max_le ((Nat.sub_le_sub_left hbn _).trans h1) h2
  -- 4. Symmetric double counting on `W = U ∪ S₀` for `(q - b, b)`:
  set a := q - b
  have ha2 : 2 ≤ a := by dsimp only [a]; omega
  have haq : a < q := by dsimp only [a]; omega
  have hbq : b < q := by omega
  have hpt_pair : ∀ z ∈ W,
      (W.filter (fun y => RelV D V b y z)).card + (W.filter (fun x => RelV D V a z x)).card + 1 ≤ W.card := by
    intro z hzW
    let inB := W.filter (fun y => RelV D V b y z)
    let outA := W.filter (fun x => RelV D V a z x)
    have hdisj : Disjoint inB outA := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2a, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by dsimp only [a] at hm2a; omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outA := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outA) ⊆ W :=
      insert_subset hzW (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outA] at hc; omega
  have hsum_in_out : ∑ z ∈ W, (W.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ W, (W.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]; exact sum_comm
  have hsum_upper : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) ≤ W.card * (W.card - 1) := by
    have h1 : ∑ z ∈ W, ((W.filter (fun y => RelV D V b y z)).card +
          (W.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ W, W.card :=
      sum_le_sum fun z hz => hpt_pair z hz
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul,
        sum_add_distrib, hsum_in_out] at h1
    rw [sum_add_distrib]
    have hmul : W.card * W.card = W.card * (W.card - 1) + W.card := by
      rcases Nat.eq_zero_or_pos W.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show W.card = (W.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hsum_split :
      (∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card)) +
      (∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card)) ≤
      (U.card + hW) * (U.card + hW - 1) := by
    rw [← sum_biUnion hdisjU]
    change (∑ z ∈ U, _) + (∑ w ∈ S₀, _) ≤ _
    rw [← sum_union hdisj_US₀, ← hWcard]
    exact hsum_upper
  dsimp only
  refine ⟨fun z => (W.filter (fun x => RelV D V a z x)).card + (W.filter (fun x => RelV D V b z x)).card,
    hS₀sub, hS₀card, hw_start_S₀, ?_, ?_, ?_, ?_, ?_, ?_, hsum_split⟩
  · intro j hj z hz
    exact Nat.add_le_add (hrad_U a ha2 haq j hj z hz) (hrad_U b hb2 hbq j hj z hz)
  · intro u huLk hin1
    have huU : u ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, huLk⟩
    have hdegU := c_q1_outN_U_ge_of_in_one free (by omega) hNV hNq1 hmin1 (hUV huU)
      (hclosedU u huU) (deg u (hUV huU)) hin1
    exact Nat.add_le_add (hrad_chord a ha2 haq u huLk (q - 1) hdegU)
      (hrad_chord b hb2 hbq u huLk (q - 1) hdegU)
  · intro u huLk hin3
    have huU : u ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, huLk⟩
    have hdegU := (c_q1_outN_U_ge_of_in_three free (by omega) hNV hNq1 hmin1 (hUV huU)
      (hclosedU u huU) (deg u (hUV huU)) hin3).2
    exact Nat.add_le_add (hrad_chord a ha2 haq u huLk (q + 1) hdegU)
      (hrad_chord b hb2 hbq u huLk (q + 1) hdegU)
  · intro w hwS₀
    exact Nat.add_le_add (hrad_std a ha2 haq w hwS₀) (hrad_std b hb2 hbq w hwS₀)
  · intro w hwS₀ hhit
    exact Nat.add_le_add
      (max_le (hrad_std a ha2 haq w hwS₀) (hrad_b1 a ha2 haq w hwS₀ hhit))
      (max_le (hrad_std b hb2 hbq w hwS₀) (hrad_b1 b hb2 hbq w hwS₀ hhit))
  · intro w hwS₀ hhit
    exact Nat.add_le_add
      (max_le (hrad_std a ha2 haq w hwS₀) (hrad_b2b a ha2 haq w hwS₀ hhit))
      (max_le (hrad_std b hb2 hbq w hwS₀) (hrad_b2b b hb2 hbq w hwS₀ hhit))

/-! ### 5. Pure Graph-Theoretic 4-Way (Weapon 6C) & 7-Way (Weapon 6D) Case Splits -/

/-- Pure graph-theoretic 4-way structural split for sink-free `|N| = q + 1`, `loss ≥ 1` (Weapon 6C). -/
theorem c_q1_noSink_four_cases {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card) :
    let N := L (k + 1)
    (∀ w ∈ N, ∃ j ∈ Icc 1 (k - 1), ∃ u ∈ L j, D w u = true) ∨
    ((∃ w1 ∈ N, ∃ j ∈ Icc 1 (k - 1), ∃ u ∈ L j, D w1 u = true) ∧
      ∃ u0 ∈ L k, 1 ≤ (inN D N u0).card) ∨
    (2 ≤ ((L k).filter (fun u => 1 ≤ (inN D N u).card)).card) ∨
    (∃ u0 ∈ L k, ∀ w ∈ N, D w u0 = true) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hNcard : N.card = q + 1 := hNq1
  have hTshort : T.card + loss < q + 1 := short
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set hNV) hNq1 hmin1
  have htoU : ∀ w ∈ N, ∃ u ∈ U, D w u = true := by
    intro w hw
    have hsplit : outN D V w ⊆ outN D U w ∪ outN D N w ∪ T := by
      intro y hy
      rcases mem_union.mp (hclosedN w hw hy) with hun | hyT
      · rcases mem_union.mp hun with hyU | hyN
        · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩))
      · exact mem_union_right _ hyT
    have hc := (deg w (hNV hw)).trans ((card_le_card hsplit).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [hdeg1 w hw] at hc
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (outN D U w).card)
    exact ⟨u, (mem_outN.mp hu).1, (mem_outN.mp hu).2⟩
  let Uprev := (Icc 1 (k - 1)).biUnion L
  let A := N.filter (fun w => 1 ≤ (outN D Uprev w).card)
  let K := (L k).filter (fun u => 1 ≤ (inN D N u).card)
  have hA_iff : ∀ w ∈ N, w ∈ A ↔ ∃ j ∈ Icc 1 (k - 1), ∃ u ∈ L j, D w u = true := by
    intro w hw
    constructor
    · intro hwA
      obtain ⟨u, hu⟩ := card_pos.mp (by have := (mem_filter.mp hwA).2; omega : 0 < (outN D Uprev w).card)
      obtain ⟨huU, hDwu⟩ := mem_outN.mp hu
      obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huU
      exact ⟨j, hj, u, huj, hDwu⟩
    · rintro ⟨j, hj, u, huj, hDwu⟩
      exact mem_filter.mpr ⟨hw, card_pos.mpr ⟨u, mem_outN.mpr ⟨mem_biUnion.mpr ⟨j, hj, huj⟩, hDwu⟩⟩⟩
  have hnotA_toK : ∀ w ∈ N, w ∉ A → ∃ u ∈ K, D w u = true := by
    intro w hw hnotA
    obtain ⟨u, huU, hDwu⟩ := htoU w hw
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huU
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    by_cases hjeq : j = k
    · subst hjeq
      have hin1 : 1 ≤ (inN D N u).card := card_pos.mpr ⟨w, mem_inN.mpr ⟨hw, hDwu⟩⟩
      exact ⟨u, mem_filter.mpr ⟨huj, hin1⟩, hDwu⟩
    · exfalso
      exact hnotA ((hA_iff w hw).mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, u, huj, hDwu⟩)
  by_cases hA_all : A = N
  · left
    intro w hw
    have hwN : w ∈ N := hw
    rw [← hA_all] at hwN
    exact (hA_iff w hw).mp hwN
  · by_cases hA_ne : A.Nonempty
    · right; left
      obtain ⟨w1, hw1A⟩ := hA_ne
      have hNA_ne : (N \ A).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hemp
        exact hA_all (eq_of_subset_of_card_le (filter_subset _ N)
          (by have := sdiff_eq_empty_iff_subset.mp hemp; exact card_le_card this))
      obtain ⟨w2, hw2NA⟩ := hNA_ne
      obtain ⟨hw2N, hw2notA⟩ := Finset.mem_sdiff.mp hw2NA
      obtain ⟨u0, hu0K, _⟩ := hnotA_toK w2 hw2N hw2notA
      have hw1N : w1 ∈ N := (mem_filter.mp hw1A).1
      exact ⟨⟨w1, hw1N, (hA_iff w1 hw1N).mp hw1A⟩,
        u0, (mem_filter.mp hu0K).1, (mem_filter.mp hu0K).2⟩
    · rw [not_nonempty_iff_eq_empty] at hA_ne
      by_cases hK2 : 2 ≤ K.card
      · right; right; left; exact hK2
      · right; right; right
        obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
        obtain ⟨u0, hu0K, _⟩ := hnotA_toK w0 hw0N (by rw [hA_ne]; exact notMem_empty w0)
        have hK1 : K.card = 1 := by
          have := card_pos.mpr ⟨u0, hu0K⟩; omega
        obtain ⟨u1, hKu1⟩ := card_eq_one.mp hK1
        have hu1Lk : u1 ∈ L k := by
          have : u1 ∈ K := by rw [hKu1]; exact mem_singleton_self u1
          exact (mem_filter.mp this).1
        refine ⟨u1, hu1Lk, fun w hw => ?_⟩
        obtain ⟨u, huK, hDwu⟩ := hnotA_toK w hw (by rw [hA_ne]; exact notMem_empty w)
        rw [hKu1, mem_singleton] at huK
        exact huK ▸ hDwu

/-- Pure graph-theoretic 7-way structural split for sink-free `|N| = q + 1`, `loss ≥ 1` (Weapon 6D). -/
theorem c_q1_noSink_seven_cases {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk2 : 2 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card) :
    let N := L (k + 1)
    let A := N.filter (fun w => 1 ≤ (outN D ((Icc 1 (k - 1)).biUnion L) w).card)
    let K := (L k).filter (fun u => 1 ≤ (inN D N u).card)
    (∀ w ∈ N, ∃ j ∈ Icc 1 (k - 1), ∃ u ∈ L j, D w u = true) ∨
    (∃ u0 ∈ L k, ∀ w ∈ N, D w u0 = true) ∨
    (3 ≤ K.card) ∨
    (∃ u1 ∈ L k, ∃ u2 ∈ L k, u1 ≠ u2 ∧ (q + 2) / 2 ≤ (inN D N u1).card ∧ 1 ≤ (inN D N u2).card) ∨
    (A.Nonempty ∧ 2 ≤ K.card) ∨
    (A.Nonempty ∧ ∃ u0 ∈ L k, 3 ≤ (inN D N u0).card ∧ ∀ w ∈ N, w ∈ A ∨ D w u0 = true) ∨
    (q - 1 ≤ A.card ∧ ∃ u0 ∈ L k, 1 ≤ (inN D N u0).card) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hNcard : N.card = q + 1 := hNq1
  have hTshort : T.card + loss < q + 1 := short
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz y hy => by
    obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hy)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show y ∈ L (k + 1) from hak1 ▸ hya))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show y ∈ L (k + 2) from haeq ▸ hya)
  have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set hNV) hNq1 hmin1
  have htoU : ∀ w ∈ N, ∃ u ∈ U, D w u = true := by
    intro w hw
    have hsplit : outN D V w ⊆ outN D U w ∪ outN D N w ∪ T := by
      intro y hy
      rcases mem_union.mp (hclosedN w hw hy) with hun | hyT
      · rcases mem_union.mp hun with hyU | hyN
        · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩))
      · exact mem_union_right _ hyT
    have hc := (deg w (hNV hw)).trans ((card_le_card hsplit).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [hdeg1 w hw] at hc
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (outN D U w).card)
    exact ⟨u, (mem_outN.mp hu).1, (mem_outN.mp hu).2⟩
  let A := N.filter (fun w => 1 ≤ (outN D ((Icc 1 (k - 1)).biUnion L) w).card)
  let K := (L k).filter (fun u => 1 ≤ (inN D N u).card)
  have hA_iff : ∀ w ∈ N, w ∈ A ↔ ∃ j ∈ Icc 1 (k - 1), ∃ u ∈ L j, D w u = true := by
    intro w hw
    constructor
    · intro hwA
      obtain ⟨u, hu⟩ := card_pos.mp
        (by have := (mem_filter.mp hwA).2; omega : 0 < (outN D ((Icc 1 (k - 1)).biUnion L) w).card)
      obtain ⟨huU, hDwu⟩ := mem_outN.mp hu
      obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huU
      exact ⟨j, hj, u, huj, hDwu⟩
    · rintro ⟨j, hj, u, huj, hDwu⟩
      exact mem_filter.mpr ⟨hw, card_pos.mpr ⟨u, mem_outN.mpr ⟨mem_biUnion.mpr ⟨j, hj, huj⟩, hDwu⟩⟩⟩
  have hnotA_toK : ∀ w ∈ N, w ∉ A → ∃ u ∈ K, D w u = true := by
    intro w hw hnotA
    obtain ⟨u, huU, hDwu⟩ := htoU w hw
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huU
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    by_cases hjeq : j = k
    · subst hjeq
      have hin1 : 1 ≤ (inN D N u).card := card_pos.mpr ⟨w, mem_inN.mpr ⟨hw, hDwu⟩⟩
      exact ⟨u, mem_filter.mpr ⟨huj, hin1⟩, hDwu⟩
    · exfalso
      exact hnotA ((hA_iff w hw).mpr ⟨j, mem_Icc.mpr ⟨hj1, by omega⟩, u, huj, hDwu⟩)
  by_cases hA_all : A = N
  · left
    intro w hw
    have hwN : w ∈ N := hw
    rw [← hA_all] at hwN
    exact (hA_iff w hw).mp hwN
  · by_cases hA_ne : A.Nonempty
    · -- `A.Nonempty ∧ A ≠ N`: `B12-i`, `B12-ii`, `B12-iii`!
      have hNA_ne : (N \ A).Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hemp
        exact hA_all (eq_of_subset_of_card_le (filter_subset _ N)
          (card_le_card (sdiff_eq_empty_iff_subset.mp hemp)))
      by_cases hK2 : 2 ≤ K.card
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA_ne, hK2⟩))))
      · obtain ⟨w2, hw2NA⟩ := hNA_ne
        obtain ⟨hw2N, hw2notA⟩ := Finset.mem_sdiff.mp hw2NA
        obtain ⟨u2, hu2K, _⟩ := hnotA_toK w2 hw2N hw2notA
        have hK1 : K.card = 1 := by have := card_pos.mpr ⟨u2, hu2K⟩; omega
        obtain ⟨u0, hKu0⟩ := card_eq_one.mp hK1
        have hu0K : u0 ∈ K := by rw [hKu0]; exact mem_singleton_self u0
        obtain ⟨hu0Lk, hu0in1⟩ := mem_filter.mp hu0K
        have hNA_to_u0 : ∀ w ∈ N \ A, D w u0 = true := by
          intro w hw
          obtain ⟨hwN, hwnotA⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨u, huK, hDwu⟩ := hnotA_toK w hwN hwnotA
          rw [hKu0, mem_singleton] at huK; exact huK ▸ hDwu
        by_cases hNA3 : 3 ≤ (N \ A).card
        · -- `B12-ii`
          have hsub_in : N \ A ⊆ inN D N u0 := fun w hw =>
            mem_inN.mpr ⟨(Finset.mem_sdiff.mp hw).1, hNA_to_u0 w hw⟩
          have hin3 : 3 ≤ (inN D N u0).card := hNA3.trans (card_le_card hsub_in)
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA_ne, u0, hu0Lk, hin3, fun w hw => ?_⟩)))))
          by_cases hwA : w ∈ A
          · exact Or.inl hwA
          · exact Or.inr (hNA_to_u0 w (Finset.mem_sdiff.mpr ⟨hw, hwA⟩))
        · -- `B12-iii`
          have hA_card : q - 1 ≤ A.card := by
            have hsubA : A ⊆ N := filter_subset _ N
            have := card_sdiff_add_card_eq_card hsubA
            omega
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA_card, u0, hu0Lk, hu0in1⟩)))))
    · -- `A = ∅`: `B2b_one`, `B2a-i`, `B2a-ii`!
      rw [not_nonempty_iff_eq_empty] at hA_ne
      by_cases hK3 : 3 ≤ K.card
      · exact Or.inr (Or.inr (Or.inl hK3))
      · obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
        obtain ⟨u0, hu0K, _⟩ := hnotA_toK w0 hw0N (by rw [hA_ne]; exact notMem_empty w0)
        have hKpos : 1 ≤ K.card := card_pos.mpr ⟨u0, hu0K⟩
        rcases (by omega : K.card = 1 ∨ K.card = 2) with hK1 | hK2
        · -- `B2b_one`
          obtain ⟨u1, hKu1⟩ := card_eq_one.mp hK1
          have hu1K : u1 ∈ K := by rw [hKu1]; exact mem_singleton_self u1
          have hu1Lk : u1 ∈ L k := (mem_filter.mp hu1K).1
          refine Or.inr (Or.inl ⟨u1, hu1Lk, fun w hw => ?_⟩)
          obtain ⟨u, huK, hDwu⟩ := hnotA_toK w hw (by rw [hA_ne]; exact notMem_empty w)
          rw [hKu1, mem_singleton] at huK; exact huK ▸ hDwu
        · -- `B2a-ii`
          obtain ⟨u1, u2, hne12, hKpair⟩ := card_eq_two.mp hK2
          have hu1K : u1 ∈ K := by rw [hKpair]; exact mem_insert_self _ _
          have hu2K : u2 ∈ K := by rw [hKpair]; exact mem_insert_of_mem (mem_singleton_self _)
          obtain ⟨hu1Lk, hu1in1⟩ := mem_filter.mp hu1K
          obtain ⟨hu2Lk, hu2in1⟩ := mem_filter.mp hu2K
          have hN_cover : N ⊆ inN D N u1 ∪ inN D N u2 := by
            intro w hw
            obtain ⟨u, huK, hDwu⟩ := hnotA_toK w hw (by rw [hA_ne]; exact notMem_empty w)
            rw [hKpair, mem_insert, mem_singleton] at huK
            rcases huK with rfl | rfl
            · exact mem_union_left _ (mem_inN.mpr ⟨hw, hDwu⟩)
            · exact mem_union_right _ (mem_inN.mpr ⟨hw, hDwu⟩)
          have hsum_in : q + 1 ≤ (inN D N u1).card + (inN D N u2).card := by
            have := (card_le_card hN_cover).trans (card_union_le _ _); omega
          rcases (by omega : (q + 2) / 2 ≤ (inN D N u1).card ∨ (q + 2) / 2 ≤ (inN D N u2).card) with h1 | h2
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u1, hu1Lk, u2, hu2Lk, hne12, h1, hu2in1⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u2, hu2Lk, u1, hu1Lk, hne12.symm, h2, hu1in1⟩)))

/-! ### 6. Individual Sum-Inequality Lemmas & Unified Weapon 6C / Weapon 6D Theorems -/

private theorem sum_Lk_boost_subset {Lk Kpick : Finset ℕ} {f reach : ℕ → ℕ} {gBase gBoost : ℕ}
    (hKsub : Kpick ⊆ Lk) (hf_le : ∀ z ∈ Lk, f z ≤ reach z)
    (hf_eq : ∀ u ∈ Kpick, f u = gBase)
    (hboost : ∀ u ∈ Kpick, gBoost ≤ reach u) :
    (∑ z ∈ Lk, f z) + Kpick.card * (gBoost - gBase) ≤ ∑ z ∈ Lk, reach z := by
  classical
  rw [← sum_sdiff hKsub, ← sum_sdiff (f := reach) hKsub]
  have h1 : ∑ z ∈ Lk \ Kpick, f z ≤ ∑ z ∈ Lk \ Kpick, reach z :=
    sum_le_sum fun z hz => hf_le z (Finset.mem_sdiff.mp hz).1
  have h2 : (∑ u ∈ Kpick, f u) + Kpick.card * (gBoost - gBase) ≤ ∑ u ∈ Kpick, reach u := by
    calc (∑ u ∈ Kpick, f u) + Kpick.card * (gBoost - gBase)
        = (∑ _u ∈ Kpick, gBase) + ∑ _u ∈ Kpick, (gBoost - gBase) := by
          rw [sum_congr rfl hf_eq]; congr 1; rw [sum_const, smul_eq_mul]
      _ = ∑ _u ∈ Kpick, (gBase + (gBoost - gBase)) := by rw [← sum_add_distrib]
      _ ≤ ∑ u ∈ Kpick, reach u := sum_le_sum fun u hu => by
          have ha := hf_le u (hKsub hu); rw [hf_eq u hu] at ha
          have hb := hboost u hu; omega
  omega

private theorem sum_Lk_boost_two_diff {Lk : Finset ℕ} {u1 u2 : ℕ} {f reach : ℕ → ℕ}
    {gBase gBoost1 gBoost2 : ℕ}
    (hu1 : u1 ∈ Lk) (hu2 : u2 ∈ Lk) (hne : u1 ≠ u2)
    (hf_le : ∀ z ∈ Lk, f z ≤ reach z)
    (hf1 : f u1 = gBase) (hf2 : f u2 = gBase)
    (hb1 : gBoost1 ≤ reach u1) (hb2 : gBoost2 ≤ reach u2) :
    (∑ z ∈ Lk, f z) + ((gBoost1 - gBase) + (gBoost2 - gBase)) ≤ ∑ z ∈ Lk, reach z := by
  classical
  have hpair_sub : ({u1, u2} : Finset ℕ) ⊆ Lk := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx'
    · exact hu1
    · rw [mem_singleton.mp hx']; exact hu2
  rw [← sum_sdiff hpair_sub, ← sum_sdiff (f := reach) hpair_sub,
    sum_pair hne, sum_pair hne]
  have hrest : ∑ z ∈ Lk \ {u1, u2}, f z ≤ ∑ z ∈ Lk \ {u1, u2}, reach z :=
    sum_le_sum fun z hz => hf_le z (Finset.mem_sdiff.mp hz).1
  have ha1 := hf_le u1 hu1; rw [hf1] at ha1
  have ha2 := hf_le u2 hu2; rw [hf2] at ha2
  rw [hf1, hf2]; omega

private theorem sum_S0_weighted {S₀ B : Finset ℕ} {reach : ℕ → ℕ} {sLo sHi m : ℕ}
    (hBsub : B ⊆ S₀) (hlo : sLo ≤ sHi) (hm : m ≤ B.card)
    (hAll : ∀ w ∈ S₀, sLo ≤ reach w) (hHi : ∀ w ∈ B, sHi ≤ reach w) :
    m * sHi + (S₀.card - m) * sLo ≤ ∑ w ∈ S₀, reach w := by
  classical
  have hBcard_le : B.card ≤ S₀.card := card_le_card hBsub
  rw [← sum_sdiff hBsub]
  have h1 : (S₀.card - B.card) * sLo ≤ ∑ w ∈ S₀ \ B, reach w := by
    have hs : (S₀ \ B).card = S₀.card - B.card := by
      have := card_sdiff_add_card_eq_card hBsub; omega
    calc (S₀.card - B.card) * sLo = ∑ _w ∈ S₀ \ B, sLo := by rw [sum_const, smul_eq_mul, hs]
      _ ≤ ∑ w ∈ S₀ \ B, reach w := sum_le_sum fun w hw => hAll w (Finset.mem_sdiff.mp hw).1
  have h2 : B.card * sHi ≤ ∑ w ∈ B, reach w := by
    calc B.card * sHi = ∑ _w ∈ B, sHi := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ B, reach w := sum_le_sum hHi
  have hmon : m * sHi + (S₀.card - m) * sLo ≤ B.card * sHi + (S₀.card - B.card) * sLo := by
    have hsplit1 : B.card * sHi = m * sHi + (B.card - m) * sHi := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hm]
    have hsplit2 : (S₀.card - m) * sLo = (B.card - m) * sLo + (S₀.card - B.card) * sLo := by
      rw [← Nat.add_mul, show (B.card - m) + (S₀.card - B.card) = S₀.card - m by omega]
    have hmid : (B.card - m) * sLo ≤ (B.card - m) * sHi := Nat.mul_le_mul_left _ hlo
    omega
  omega

/-- Helper: splitting `Icc 1 k` into `Icc 1 (k - 1)` and `{k}` to apply an `L k` boost cleanly. -/
private theorem sum_Icc_boost_Lk {L : ℕ → Finset ℕ} {k gain : ℕ} {f : ℕ → ℕ → ℕ} {reach : ℕ → ℕ}
    (hk1 : 1 ≤ k)
    (hprev : ∀ j ∈ Icc 1 (k - 1), ∀ z ∈ L j, f j z ≤ reach z)
    (hLk : (∑ z ∈ L k, f k z) + gain ≤ ∑ z ∈ L k, reach z) :
    (∑ j ∈ Icc 1 k, ∑ z ∈ L j, f j z) + gain ≤ ∑ j ∈ Icc 1 k, ∑ z ∈ L j, reach z := by
  have heq : Icc 1 k = insert k (Icc 1 (k - 1)) := by
    ext j; simp only [mem_Icc, mem_insert]; omega
  have hnot : k ∉ Icc 1 (k - 1) := by simp; omega
  rw [heq, sum_insert hnot, sum_insert hnot]
  have h1 : ∑ j ∈ Icc 1 (k - 1), ∑ z ∈ L j, f j z ≤
      ∑ j ∈ Icc 1 (k - 1), ∑ z ∈ L j, reach z :=
    sum_le_sum fun j hj => sum_le_sum fun z hz => hprev j hj z hz
  omega

/-- **Weapon 6C (Unified 4-Way Non-Bi-Regular Tight-Collar Sum Theorem):**
When `|N| = q + 1`, `loss ≥ 1`, `2 ≤ k`, `N` has NO sink, and each of the 4 exhaustive branches
(`B1_all`, `B12_mix`, `B2a_two`, `B2b_one`) is supplied its own `(hW, b, ds)` configuration,
at least one of the 4 pure-`ℕ` sum inequalities holds! -/
theorem closed_layer_noSink_weapon6C_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss : ℕ} {P0 : ℕ → ℕ} {Pz : ℕ → ℕ → ℕ}
    {hW1 b1 hW2 b2 hW3 b3 hW4 b4 : ℕ} {ds1 ds2 ds3 ds4 : List ℕ}
    (free : QFree D V q) (hq3 : 3 ≤ q) (hk2 : 2 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hP0_mono : ∀ s, P0 s ≤ P0 (s + 1))
    (hP0_low : ∀ u ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → P0 s ≤ (puncture D V u s).card)
    (hP0_low2 : ∀ u ∈ (Icc 1 k).biUnion L, P0 2 ≤ (puncture D V u 2).card)
    (hPz_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Pz z s ≤ Pz z (s + 1))
    (hPz_low : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card)
    (hPz_Lk : ∀ u ∈ L k, Pz u = P0)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card)
    (hcfg1 : 1 ≤ hW1 ∧ hW1 ≤ q + 1 ∧ 2 ≤ b1 ∧ b1 + 2 ≤ q ∧ ∀ d ∈ ds1, 2 ≤ d ∧ d ≤ q)
    (hcfg2 : 1 ≤ hW2 ∧ hW2 ≤ q + 1 ∧ 2 ≤ b2 ∧ b2 + 2 ≤ q ∧ ∀ d ∈ ds2, 2 ≤ d ∧ d ≤ q)
    (hcfg3 : 1 ≤ hW3 ∧ hW3 ≤ q + 1 ∧ 2 ≤ b3 ∧ b3 + 2 ≤ q ∧ ∀ d ∈ ds3, 2 ≤ d ∧ d ≤ q)
    (hcfg4 : 1 ≤ hW4 ∧ hW4 ≤ q + 1 ∧ 2 ≤ b4 ∧ b4 + 2 ≤ q ∧ ∀ d ∈ ds4, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    -- Branch 1 (`B1_all`): all `hW1` vertices of `S₀` get `sNoSinkB1`
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b1 hW1 loss (Pz z) ds1 j) +
      hW1 * sNoSinkB1 q b1 loss hW1 P0 ds1 ≤ (U.card + hW1) * (U.card + hW1 - 1)) ∨
    -- Branch 2 (`B12_mix`): 1 vertex in `S₀` gets `sNoSinkB1` + 1 vertex in `L k` gets `q - 1` chord
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b2 hW2 loss (Pz z) ds2 j) +
      (gChordW6 q k b2 hW2 loss (q - 1) P0 ds2 - gNoSink q k b2 hW2 loss P0 ds2 k) +
      sNoSinkB1 q b2 loss hW2 P0 ds2 + (hW2 - 1) * sNoSinkStd q b2 loss hW2 P0 ds2 ≤
      (U.card + hW2) * (U.card + hW2 - 1)) ∨
    -- Branch 3 (`B2a_two`): 2 distinct vertices in `L k` get `q - 1` chord
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b3 hW3 loss (Pz z) ds3 j) +
      2 * (gChordW6 q k b3 hW3 loss (q - 1) P0 ds3 - gNoSink q k b3 hW3 loss P0 ds3 k) +
      hW3 * sNoSinkStd q b3 loss hW3 P0 ds3 ≤ (U.card + hW3) * (U.card + hW3 - 1)) ∨
    -- Branch 4 (`B2b_one`): unique `u0 ∈ L k` gets `q + 1` chord + all `hW4` vertices of `S₀` get `sNoSinkB2b`
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b4 hW4 loss (Pz z) ds4 j) +
      (gChordW6 q k b4 hW4 loss (q + 1) P0 ds4 - gNoSink q k b4 hW4 loss P0 ds4 k) +
      hW4 * sNoSinkB2b q b4 loss hW4 P0 ds4 ≤ (U.card + hW4) * (U.card + hW4 - 1)) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  have hNcard : N.card = q + 1 := hNq1
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  rcases c_q1_noSink_four_cases free (by omega) hk2 sub stepL deg short hloss1 hNq1 hmin1 with
    hB1 | ⟨⟨w1, hw1N, hw1hit⟩, u0, hu0Lk, hu0in1⟩ | hB2a | ⟨u0, hu0Lk, hu0all⟩
  · -- Branch 1 (`B1_all`)
    left
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    obtain ⟨reachW, hS₀sub, hS₀card, _, hU_pt, _, _, _, hB1_pt, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg1.2.2.1 hcfg1.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg1.1 hcfg1.2.1 hmin1
        hf_step hf_mem hf_inj hcfg1.2.2.2.2
    let S₀ := (Finset.range hW1).image (fun i => f^[i] w0)
    have h1 : ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b1 hW1 loss (Pz z) ds1 j ≤
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, reachW z :=
      sum_le_sum fun j hj => sum_le_sum fun z hz => hU_pt j hj z hz
    have h2 : hW1 * sNoSinkB1 q b1 loss hW1 P0 ds1 ≤ ∑ w ∈ S₀, reachW w := by
      calc hW1 * sNoSinkB1 q b1 loss hW1 P0 ds1
          = ∑ _w ∈ S₀, sNoSinkB1 q b1 loss hW1 P0 ds1 := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ ∑ w ∈ S₀, reachW w := sum_le_sum fun w hw => hB1_pt w hw (hB1 w (hS₀sub hw))
    exact (Nat.add_le_add h1 h2).trans hsum
  · -- Branch 2 (`B12_mix`)
    right; left
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw1N
    obtain ⟨reachW, _, hS₀card, hw1S₀, hU_pt, hCh1_pt, _, hStd_pt, hB1_pt, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg2.2.2.1 hcfg2.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg2.1 hcfg2.2.1 hmin1
        hf_step hf_mem hf_inj hcfg2.2.2.2.2
    let S₀ := (Finset.range hW2).image (fun i => f^[i] w1)
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := {u0}) (reach := reachW)
          (gBase := gNoSink q k b2 hW2 loss P0 ds2 k)
          (gBoost := gChordW6 q k b2 hW2 loss (q - 1) P0 ds2)
          (singleton_subset_iff.mpr hu0Lk)
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [mem_singleton.mp hu, hPz_Lk u0 hu0Lk])
          (fun u hu => by rw [mem_singleton.mp hu]; exact hCh1_pt u0 hu0Lk hu0in1)
        rw [card_singleton, one_mul] at h; exact h)
    have hS_lo : sNoSinkB1 q b2 loss hW2 P0 ds2 + (hW2 - 1) * sNoSinkStd q b2 loss hW2 P0 ds2 ≤
        ∑ w ∈ S₀, reachW w := by
      have h := sum_S0_weighted (S₀ := S₀) (B := {w1}) (reach := reachW) (m := 1)
        (singleton_subset_iff.mpr hw1S₀) sNoSinkStd_le_sNoSinkB1 (by simp) hStd_pt
        (fun w hw => by rw [mem_singleton.mp hw]; exact hB1_pt w1 hw1S₀ hw1hit)
      rw [hS₀card, one_mul] at h; exact h
    have htot := (Nat.add_le_add hU_lo hS_lo).trans hsum
    omega
  · -- Branch 3 (`B2a_two`)
    right; right; left
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    obtain ⟨reachW, _, hS₀card, _, hU_pt, hCh1_pt, _, hStd_pt, _, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg3.2.2.1 hcfg3.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg3.1 hcfg3.2.1 hmin1
        hf_step hf_mem hf_inj hcfg3.2.2.2.2
    let S₀ := (Finset.range hW3).image (fun i => f^[i] w0)
    obtain ⟨Kpick, hKpick_sub, hKpick_card⟩ := exists_subset_card_eq hB2a
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := Kpick) (reach := reachW)
          (hKpick_sub.trans (filter_subset _ _))
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [hPz_Lk u (mem_filter.mp (hKpick_sub hu)).1])
          (fun u hu => hCh1_pt u (mem_filter.mp (hKpick_sub hu)).1 (mem_filter.mp (hKpick_sub hu)).2)
        rw [hKpick_card] at h; exact h)
    have hS_lo : hW3 * sNoSinkStd q b3 loss hW3 P0 ds3 ≤ ∑ w ∈ S₀, reachW w := by
      calc hW3 * sNoSinkStd q b3 loss hW3 P0 ds3
          = ∑ _w ∈ S₀, sNoSinkStd q b3 loss hW3 P0 ds3 := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ ∑ w ∈ S₀, reachW w := sum_le_sum hStd_pt
    exact (Nat.add_le_add hU_lo hS_lo).trans hsum
  · -- Branch 4 (`B2b_one`)
    right; right; right
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    obtain ⟨reachW, hS₀sub, hS₀card, _, hU_pt, _, hCh3_pt, _, _, hB2b_pt, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg4.2.2.1 hcfg4.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg4.1 hcfg4.2.1 hmin1
        hf_step hf_mem hf_inj hcfg4.2.2.2.2
    let S₀ := (Finset.range hW4).image (fun i => f^[i] w0)
    have hu0U : u0 ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, hu0Lk⟩
    have hu0V : u0 ∈ V := sub k (by omega) (by omega) hu0Lk
    have hin_eq : inN D N u0 = N := by
      ext w; simp only [mem_inN, and_iff_left_iff_imp]; exact hu0all w
    have hin3 : 3 ≤ (inN D N u0).card := by rw [hin_eq, hNq1]; omega
    have hu0_noN : outN D N u0 = ∅ :=
      c_q1_in_edge_zero_of_three_in free (by omega) hNV hNq1 hmin1 hu0V hin3
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := {u0}) (reach := reachW)
          (gBase := gNoSink q k b4 hW4 loss P0 ds4 k)
          (gBoost := gChordW6 q k b4 hW4 loss (q + 1) P0 ds4)
          (singleton_subset_iff.mpr hu0Lk)
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [mem_singleton.mp hu, hPz_Lk u0 hu0Lk])
          (fun u hu => by rw [mem_singleton.mp hu]; exact hCh3_pt u0 hu0Lk hin3)
        rw [card_singleton, one_mul] at h; exact h)
    have hS_lo : hW4 * sNoSinkB2b q b4 loss hW4 P0 ds4 ≤ ∑ w ∈ S₀, reachW w := by
      calc hW4 * sNoSinkB2b q b4 loss hW4 P0 ds4
          = ∑ _w ∈ S₀, sNoSinkB2b q b4 loss hW4 P0 ds4 := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ ∑ w ∈ S₀, reachW w := sum_le_sum fun w hw => hB2b_pt w hw ⟨u0, hu0U, hu0all w (hS₀sub hw), hu0_noN⟩
    exact (Nat.add_le_add hU_lo hS_lo).trans hsum

set_option maxHeartbeats 800000 in
/-- **Weapon 6D (Unified 7-Way Non-Bi-Regular Tight-Collar Sum Theorem):**
Refines Weapon 6C into 7 exhaustive branches (`B1_all`, `B2b_one`, `B2a-i`, `B2a-ii`, `B12-i`,
`B12-ii`, `B12-iii`), each with its own `(hW, b, ds)` configuration and per-vertex floors `Pz` on `U`,
closing ALL remaining non-bi-regular even-`q` exceptional tuples including `q = 14, k = 6, c_k = 1`! -/
theorem closed_layer_noSink_weapon6D_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss : ℕ} {P0 : ℕ → ℕ} {Pz : ℕ → ℕ → ℕ}
    {hW1 b1 hW2 b2 hW3 b3 hW4 b4 hW5 b5 hW6 b6 hW7 b7 : ℕ}
    {ds1 ds2 ds3 ds4 ds5 ds6 ds7 : List ℕ}
    (free : QFree D V q) (hq4 : 4 ≤ q) (hk2 : 2 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hP0_mono : ∀ s, P0 s ≤ P0 (s + 1))
    (hP0_low : ∀ u ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → P0 s ≤ (puncture D V u s).card)
    (hP0_low2 : ∀ u ∈ (Icc 1 k).biUnion L, P0 2 ≤ (puncture D V u 2).card)
    (hPz_mono : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, Pz z s ≤ Pz z (s + 1))
    (hPz_low : ∀ z ∈ (Icc 1 k).biUnion L, ∀ s, s ≤ k + 1 → Pz z s ≤ (puncture D V z s).card)
    (hPz_Lk : ∀ u ∈ L k, Pz u = P0)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card)
    (hcfg1 : 1 ≤ hW1 ∧ hW1 ≤ q + 1 ∧ 2 ≤ b1 ∧ b1 + 2 ≤ q ∧ ∀ d ∈ ds1, 2 ≤ d ∧ d ≤ q)
    (hcfg2 : 1 ≤ hW2 ∧ hW2 ≤ q + 1 ∧ 2 ≤ b2 ∧ b2 + 2 ≤ q ∧ ∀ d ∈ ds2, 2 ≤ d ∧ d ≤ q)
    (hcfg3 : 1 ≤ hW3 ∧ hW3 ≤ q + 1 ∧ 2 ≤ b3 ∧ b3 + 2 ≤ q ∧ ∀ d ∈ ds3, 2 ≤ d ∧ d ≤ q)
    (hcfg4 : 1 ≤ hW4 ∧ hW4 ≤ q + 1 ∧ 2 ≤ b4 ∧ b4 + 2 ≤ q ∧ ∀ d ∈ ds4, 2 ≤ d ∧ d ≤ q)
    (hcfg5 : 1 ≤ hW5 ∧ hW5 ≤ q + 1 ∧ 2 ≤ b5 ∧ b5 + 2 ≤ q ∧ ∀ d ∈ ds5, 2 ≤ d ∧ d ≤ q)
    (hcfg6 : 1 ≤ hW6 ∧ hW6 ≤ q + 1 ∧ 2 ≤ b6 ∧ b6 + 2 ≤ q ∧ ∀ d ∈ ds6, 2 ≤ d ∧ d ≤ q)
    (hcfg7 : 1 ≤ hW7 ∧ hW7 ≤ q + 1 ∧ 2 ≤ b7 ∧ b7 + 2 ≤ q ∧ ∀ d ∈ ds7, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    -- 1. `B1_all`: all `hW1` vertices of `S₀` get `sNoSinkB1`
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b1 hW1 loss (Pz z) ds1 j) +
      hW1 * sNoSinkB1 q b1 loss hW1 P0 ds1 ≤ (U.card + hW1) * (U.card + hW1 - 1)) ∨
    -- 2. `B2b_one`: unique `u0 ∈ L k` gets `q + 1` chord + all `hW2` of `S₀` get `sNoSinkB2b`
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b2 hW2 loss (Pz z) ds2 j) +
      (gChordW6 q k b2 hW2 loss (q + 1) P0 ds2 - gNoSink q k b2 hW2 loss P0 ds2 k) +
      hW2 * sNoSinkB2b q b2 loss hW2 P0 ds2 ≤ (U.card + hW2) * (U.card + hW2 - 1)) ∨
    -- 3. `B2a-i`: 3 distinct vertices in `L k` get `q - 1` chord
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b3 hW3 loss (Pz z) ds3 j) +
      3 * (gChordW6 q k b3 hW3 loss (q - 1) P0 ds3 - gNoSink q k b3 hW3 loss P0 ds3 k) +
      hW3 * sNoSinkStd q b3 loss hW3 P0 ds3 ≤ (U.card + hW3) * (U.card + hW3 - 1)) ∨
    -- 4. `B2a-ii`: `u1` gets `q + 1` chord, `u2` gets `q - 1` chord, `nhit` of `S₀` get `sNoSinkB2b`
    (let nhit := (hW4 * ((q + 2) / 2) + q) / (q + 1)
     (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b4 hW4 loss (Pz z) ds4 j) +
      (gChordW6 q k b4 hW4 loss (q + 1) P0 ds4 - gNoSink q k b4 hW4 loss P0 ds4 k) +
      (gChordW6 q k b4 hW4 loss (q - 1) P0 ds4 - gNoSink q k b4 hW4 loss P0 ds4 k) +
      nhit * sNoSinkB2b q b4 loss hW4 P0 ds4 +
      (hW4 - nhit) * sNoSinkStd q b4 loss hW4 P0 ds4 ≤
      (U.card + hW4) * (U.card + hW4 - 1)) ∨
    -- 5. `B12-i`: 1 vertex in `S₀` gets `sNoSinkB1` + 2 distinct vertices in `L k` get `q - 1` chord
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b5 hW5 loss (Pz z) ds5 j) +
      2 * (gChordW6 q k b5 hW5 loss (q - 1) P0 ds5 - gNoSink q k b5 hW5 loss P0 ds5 k) +
      sNoSinkB1 q b5 loss hW5 P0 ds5 + (hW5 - 1) * sNoSinkStd q b5 loss hW5 P0 ds5 ≤
      (U.card + hW5) * (U.card + hW5 - 1)) ∨
    -- 6. `B12-ii`: `u0 ∈ L k` gets `q + 1` chord, `w1 ∈ S₀` gets `sNoSinkB1`, rest of `S₀` get `min B1 B2b`
    ((∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b6 hW6 loss (Pz z) ds6 j) +
      (gChordW6 q k b6 hW6 loss (q + 1) P0 ds6 - gNoSink q k b6 hW6 loss P0 ds6 k) +
      sNoSinkB1 q b6 loss hW6 P0 ds6 +
      (hW6 - 1) * min (sNoSinkB1 q b6 loss hW6 P0 ds6) (sNoSinkB2b q b6 loss hW6 P0 ds6) ≤
      (U.card + hW6) * (U.card + hW6 - 1)) ∨
    -- 7. `B12-iii`: `na` of `S₀` get `sNoSinkB1` by cyclic-arc pigeonhole + `u0 ∈ L k` gets `q - 1` chord
    (let na := (hW7 * (q - 1) + q) / (q + 1)
     (∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b7 hW7 loss (Pz z) ds7 j) +
      (gChordW6 q k b7 hW7 loss (q - 1) P0 ds7 - gNoSink q k b7 hW7 loss P0 ds7 k) +
      na * sNoSinkB1 q b7 loss hW7 P0 ds7 +
      (hW7 - na) * sNoSinkStd q b7 loss hW7 P0 ds7 ≤
      (U.card + hW7) * (U.card + hW7 - 1)) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  have hNcard : N.card = q + 1 := hNq1
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hq3 : 3 ≤ q := by omega
  have hA_hit : ∀ w, 1 ≤ (outN D ((Icc 1 (k - 1)).biUnion L) w).card →
      ∃ j ∈ Icc 1 (k - 1), ∃ u ∈ L j, D w u = true := by
    intro w hw1
    obtain ⟨u, hu⟩ := card_pos.mp
      (by omega : 0 < (outN D ((Icc 1 (k - 1)).biUnion L) w).card)
    obtain ⟨huU, hDwu⟩ := mem_outN.mp hu
    obtain ⟨j, hj, huj⟩ := mem_biUnion.mp huU
    exact ⟨j, hj, u, huj, hDwu⟩
  rcases c_q1_noSink_seven_cases free (by omega) hk2 sub stepL deg short hloss1 hNq1 hmin1 with
    hB1 | ⟨u0, hu0Lk, hu0all⟩ | hB2ai | ⟨u1, hu1Lk, u2, hu2Lk, hne12, hu1in, hu2in⟩ |
    ⟨hAne, hK2⟩ | ⟨hAne, u0, hu0Lk, hu0in3, hNcover⟩ | ⟨hAcard, u0, hu0Lk, hu0in1⟩
  · -- 1. `B1_all`
    left
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    obtain ⟨reachW, hS₀sub, hS₀card, _, hU_pt, _, _, _, hB1_pt, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg1.2.2.1 hcfg1.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg1.1 hcfg1.2.1 hmin1
        hf_step hf_mem hf_inj hcfg1.2.2.2.2
    let S₀ := (Finset.range hW1).image (fun i => f^[i] w0)
    have h1 : ∑ j ∈ Icc 1 k, ∑ z ∈ L j, gNoSink q k b1 hW1 loss (Pz z) ds1 j ≤
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, reachW z :=
      sum_le_sum fun j hj => sum_le_sum fun z hz => hU_pt j hj z hz
    have h2 : hW1 * sNoSinkB1 q b1 loss hW1 P0 ds1 ≤ ∑ w ∈ S₀, reachW w := by
      calc hW1 * sNoSinkB1 q b1 loss hW1 P0 ds1
          = ∑ _w ∈ S₀, sNoSinkB1 q b1 loss hW1 P0 ds1 := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ ∑ w ∈ S₀, reachW w := sum_le_sum fun w hw => hB1_pt w hw (hB1 w (hS₀sub hw))
    exact (Nat.add_le_add h1 h2).trans hsum
  · -- 2. `B2b_one`
    right; left
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    obtain ⟨reachW, hS₀sub, hS₀card, _, hU_pt, _, hCh3_pt, _, _, hB2b_pt, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg2.2.2.1 hcfg2.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg2.1 hcfg2.2.1 hmin1
        hf_step hf_mem hf_inj hcfg2.2.2.2.2
    let S₀ := (Finset.range hW2).image (fun i => f^[i] w0)
    have hu0U : u0 ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, hu0Lk⟩
    have hu0V : u0 ∈ V := sub k (by omega) (by omega) hu0Lk
    have hin_eq : inN D N u0 = N := by
      ext w; simp only [mem_inN, and_iff_left_iff_imp]; exact hu0all w
    have hin3 : 3 ≤ (inN D N u0).card := by rw [hin_eq, hNq1]; omega
    have hu0_noN : outN D N u0 = ∅ :=
      c_q1_in_edge_zero_of_three_in free (by omega) hNV hNq1 hmin1 hu0V hin3
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := {u0}) (reach := reachW)
          (gBase := gNoSink q k b2 hW2 loss P0 ds2 k)
          (gBoost := gChordW6 q k b2 hW2 loss (q + 1) P0 ds2)
          (singleton_subset_iff.mpr hu0Lk)
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [mem_singleton.mp hu, hPz_Lk u0 hu0Lk])
          (fun u hu => by rw [mem_singleton.mp hu]; exact hCh3_pt u0 hu0Lk hin3)
        rw [card_singleton, one_mul] at h; exact h)
    have hS_lo : hW2 * sNoSinkB2b q b2 loss hW2 P0 ds2 ≤ ∑ w ∈ S₀, reachW w := by
      calc hW2 * sNoSinkB2b q b2 loss hW2 P0 ds2
          = ∑ _w ∈ S₀, sNoSinkB2b q b2 loss hW2 P0 ds2 := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ ∑ w ∈ S₀, reachW w := sum_le_sum fun w hw => hB2b_pt w hw ⟨u0, hu0U, hu0all w (hS₀sub hw), hu0_noN⟩
    exact (Nat.add_le_add hU_lo hS_lo).trans hsum
  · -- 3. `B2a-i` (`3 ≤ K.card`)
    right; right; left
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    obtain ⟨reachW, _, hS₀card, _, hU_pt, hCh1_pt, _, hStd_pt, _, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg3.2.2.1 hcfg3.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg3.1 hcfg3.2.1 hmin1
        hf_step hf_mem hf_inj hcfg3.2.2.2.2
    let S₀ := (Finset.range hW3).image (fun i => f^[i] w0)
    obtain ⟨Kpick, hKpick_sub, hKpick_card⟩ := exists_subset_card_eq hB2ai
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := Kpick) (reach := reachW)
          (hKpick_sub.trans (filter_subset _ _))
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [hPz_Lk u (mem_filter.mp (hKpick_sub hu)).1])
          (fun u hu => hCh1_pt u (mem_filter.mp (hKpick_sub hu)).1 (mem_filter.mp (hKpick_sub hu)).2)
        rw [hKpick_card] at h; exact h)
    have hS_lo : hW3 * sNoSinkStd q b3 loss hW3 P0 ds3 ≤ ∑ w ∈ S₀, reachW w := by
      calc hW3 * sNoSinkStd q b3 loss hW3 P0 ds3
          = ∑ _w ∈ S₀, sNoSinkStd q b3 loss hW3 P0 ds3 := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ ∑ w ∈ S₀, reachW w := sum_le_sum hStd_pt
    exact (Nat.add_le_add hU_lo hS_lo).trans hsum
  · -- 4. `B2a-ii` (`u1` has `≥ (q + 2) / 2 ≥ 3` in-neighbors, `u2` has `≥ 1`, cyclic-arc pigeonhole!)
    right; right; right; left
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, himg_eq, hwrap⟩ :=
      c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    have hN1_sub : inN D N u1 ⊆ N := fun w hw => (mem_inN.mp hw).1
    obtain ⟨r0, hr0, hdiv⟩ := c_q1_cyclic_arc_pigeonhole_div hf_inj himg_eq hwrap hN1_sub hcfg4.2.1
    let w_s := f^[r0] w0
    have hws_mem : ∀ m, f^[m] w_s ∈ N := fun m => by
      dsimp only [w_s]; rw [← Function.iterate_add_apply]; exact hf_mem (m + r0)
    have hws_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w_s = f^[j] w_s → i = j := by
      intro i j hi hj heq
      dsimp only [w_s] at heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
      have heq' : f^[(i + r0) % (q + 1)] w0 = f^[(j + r0) % (q + 1)] w0 := by
        rw [← cycle_iter_mod hwrap (i + r0), ← cycle_iter_mod hwrap (j + r0)]
        exact heq
      exact mod_add_inj hi hj hr0 (hf_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq')
    obtain ⟨reachW, _, hS₀card, _, hU_pt, hCh1_pt, hCh3_pt, hStd_pt, _, hB2b_pt, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg4.2.2.1 hcfg4.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg4.1 hcfg4.2.1 hmin1
        hf_step hws_mem hws_inj hcfg4.2.2.2.2
    have hu1U : u1 ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, hu1Lk⟩
    have hu1V : u1 ∈ V := sub k (by omega) (by omega) hu1Lk
    have hu1in3 : 3 ≤ (inN D N u1).card := by
      have hu1in' : (q + 2) / 2 ≤ (inN D N u1).card := hu1in
      omega
    have hu1_noN : outN D N u1 = ∅ :=
      c_q1_in_edge_zero_of_three_in free (by omega) hNV hNq1 hmin1 hu1V hu1in3
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_two_diff (Lk := L k) (reach := reachW) hu1Lk hu2Lk hne12
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (by rw [hPz_Lk u1 hu1Lk]) (by rw [hPz_Lk u2 hu2Lk])
          (hCh3_pt u1 hu1Lk hu1in3) (hCh1_pt u2 hu2Lk hu2in)
        exact h)
    let S₀ := (Finset.range hW4).image (fun i => f^[i] w_s)
    set nhit := (hW4 * ((q + 2) / 2) + q) / (q + 1)
    have hnhit_le : nhit ≤ (S₀ ∩ inN D N u1).card :=
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left hW4 hu1in) q)).trans hdiv
    have hS_lo : nhit * sNoSinkB2b q b4 loss hW4 P0 ds4 +
        (hW4 - nhit) * sNoSinkStd q b4 loss hW4 P0 ds4 ≤ ∑ w ∈ S₀, reachW w := by
      have h := sum_S0_weighted (S₀ := S₀) (B := S₀ ∩ inN D N u1) (reach := reachW) inter_subset_left
        sNoSinkStd_le_sNoSinkB2b hnhit_le hStd_pt
        (fun w hw => hB2b_pt w (mem_inter.mp hw).1 ⟨u1, hu1U, (mem_inN.mp (mem_inter.mp hw).2).2, hu1_noN⟩)
      rw [hS₀card] at h; exact h
    have htot := (Nat.add_le_add hU_lo hS_lo).trans hsum
    dsimp only; omega
  · -- 5. `B12-i` (`A.Nonempty ∧ 2 ≤ K.card`)
    right; right; right; right; left
    obtain ⟨w1, hw1A⟩ := hAne
    have hw1N : w1 ∈ N := (mem_filter.mp hw1A).1
    have hw1hit := hA_hit w1 (mem_filter.mp hw1A).2
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw1N
    obtain ⟨reachW, _, hS₀card, hw1S₀, hU_pt, hCh1_pt, _, hStd_pt, hB1_pt, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg5.2.2.1 hcfg5.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg5.1 hcfg5.2.1 hmin1
        hf_step hf_mem hf_inj hcfg5.2.2.2.2
    let S₀ := (Finset.range hW5).image (fun i => f^[i] w1)
    obtain ⟨Kpick, hKpick_sub, hKpick_card⟩ := exists_subset_card_eq hK2
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := Kpick) (reach := reachW)
          (hKpick_sub.trans (filter_subset _ _))
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [hPz_Lk u (mem_filter.mp (hKpick_sub hu)).1])
          (fun u hu => hCh1_pt u (mem_filter.mp (hKpick_sub hu)).1 (mem_filter.mp (hKpick_sub hu)).2)
        rw [hKpick_card] at h; exact h)
    have hS_lo : sNoSinkB1 q b5 loss hW5 P0 ds5 + (hW5 - 1) * sNoSinkStd q b5 loss hW5 P0 ds5 ≤
        ∑ w ∈ S₀, reachW w := by
      have h := sum_S0_weighted (S₀ := S₀) (B := {w1}) (reach := reachW) (m := 1)
        (singleton_subset_iff.mpr hw1S₀) sNoSinkStd_le_sNoSinkB1 (by simp) hStd_pt
        (fun w hw => by rw [mem_singleton.mp hw]; exact hB1_pt w1 hw1S₀ hw1hit)
      rw [hS₀card, one_mul] at h; exact h
    have htot := (Nat.add_le_add hU_lo hS_lo).trans hsum
    omega
  · -- 6. `B12-ii` (`A.Nonempty`, `u0 ∈ L k` has `≥ 3` in-neighbors, every `w ∈ N` is in `A` or hits `u0`)
    right; right; right; right; right; left
    obtain ⟨w1, hw1A⟩ := hAne
    have hw1N : w1 ∈ N := (mem_filter.mp hw1A).1
    have hw1hit := hA_hit w1 (mem_filter.mp hw1A).2
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ := c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw1N
    obtain ⟨reachW, hS₀sub, hS₀card, hw1S₀, hU_pt, _, hCh3_pt, _, hB1_pt, hB2b_pt, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg6.2.2.1 hcfg6.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg6.1 hcfg6.2.1 hmin1
        hf_step hf_mem hf_inj hcfg6.2.2.2.2
    let S₀ := (Finset.range hW6).image (fun i => f^[i] w1)
    have hu0U : u0 ∈ U := mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, hu0Lk⟩
    have hu0V : u0 ∈ V := sub k (by omega) (by omega) hu0Lk
    have hu0_noN : outN D N u0 = ∅ :=
      c_q1_in_edge_zero_of_three_in free (by omega) hNV hNq1 hmin1 hu0V hu0in3
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := {u0}) (reach := reachW)
          (gBase := gNoSink q k b6 hW6 loss P0 ds6 k)
          (gBoost := gChordW6 q k b6 hW6 loss (q + 1) P0 ds6)
          (singleton_subset_iff.mpr hu0Lk)
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [mem_singleton.mp hu, hPz_Lk u0 hu0Lk])
          (fun u hu => by rw [mem_singleton.mp hu]; exact hCh3_pt u0 hu0Lk hu0in3)
        rw [card_singleton, one_mul] at h; exact h)
    have hall_min : ∀ w ∈ S₀,
        min (sNoSinkB1 q b6 loss hW6 P0 ds6) (sNoSinkB2b q b6 loss hW6 P0 ds6) ≤ reachW w := by
      intro w hw
      rcases hNcover w (hS₀sub hw) with hwA | hDwu0
      · exact (min_le_left _ _).trans (hB1_pt w hw (hA_hit w (mem_filter.mp hwA).2))
      · exact (min_le_right _ _).trans (hB2b_pt w hw ⟨u0, hu0U, hDwu0, hu0_noN⟩)
    have hS_lo : sNoSinkB1 q b6 loss hW6 P0 ds6 +
        (hW6 - 1) * min (sNoSinkB1 q b6 loss hW6 P0 ds6) (sNoSinkB2b q b6 loss hW6 P0 ds6) ≤
        ∑ w ∈ S₀, reachW w := by
      have h := sum_S0_weighted (S₀ := S₀) (B := {w1}) (reach := reachW) (m := 1)
        (sLo := min (sNoSinkB1 q b6 loss hW6 P0 ds6) (sNoSinkB2b q b6 loss hW6 P0 ds6))
        (sHi := sNoSinkB1 q b6 loss hW6 P0 ds6)
        (singleton_subset_iff.mpr hw1S₀) (min_le_left _ _) (by simp) hall_min
        (fun w hw => by rw [mem_singleton.mp hw]; exact hB1_pt w1 hw1S₀ hw1hit)
      rw [hS₀card, one_mul] at h; exact h
    have htot := (Nat.add_le_add hU_lo hS_lo).trans hsum
    omega
  · -- 7. `B12-iii` (`q - 1 ≤ A.card`, `u0 ∈ L k` has `≥ 1` in-neighbor, cyclic-arc pigeonhole!)
    right; right; right; right; right; right
    obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
    obtain ⟨f, hf_step, hf_mem, _, hf_inj, himg_eq, hwrap⟩ :=
      c_q1_cycle_param free (by omega) hNV hNq1 hmin1 hw0N
    let A := N.filter (fun w => 1 ≤ (outN D ((Icc 1 (k - 1)).biUnion L) w).card)
    have hAN : A ⊆ N := filter_subset _ N
    obtain ⟨r0, hr0, hdiv⟩ := c_q1_cyclic_arc_pigeonhole_div hf_inj himg_eq hwrap hAN hcfg7.2.1
    let w_s := f^[r0] w0
    have hws_mem : ∀ m, f^[m] w_s ∈ N := fun m => by
      dsimp only [w_s]; rw [← Function.iterate_add_apply]; exact hf_mem (m + r0)
    have hws_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w_s = f^[j] w_s → i = j := by
      intro i j hi hj heq
      dsimp only [w_s] at heq
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
      have heq' : f^[(i + r0) % (q + 1)] w0 = f^[(j + r0) % (q + 1)] w0 := by
        rw [← cycle_iter_mod hwrap (i + r0), ← cycle_iter_mod hwrap (j + r0)]
        exact heq
      exact mod_add_inj hi hj hr0 (hf_inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq')
    obtain ⟨reachW, _, hS₀card, _, hU_pt, hCh1_pt, _, hStd_pt, hB1_pt, _, hsum⟩ :=
      noSink_arc_double_count_core free hq3 hk2 hcfg7.2.2.1 hcfg7.2.2.2.1 sub disj stepL deg
        hP0_mono hP0_low hP0_low2 hPz_mono hPz_low short hloss1 hNq1 hcfg7.1 hcfg7.2.1 hmin1
        hf_step hws_mem hws_inj hcfg7.2.2.2.2
    have hU_lo := sum_Icc_boost_Lk (L := L) (k := k) (reach := reachW) (by omega)
      (fun j hj z hz => hU_pt j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩) z hz)
      (by
        have h := sum_Lk_boost_subset (Lk := L k) (Kpick := {u0}) (reach := reachW)
          (gBase := gNoSink q k b7 hW7 loss P0 ds7 k)
          (gBoost := gChordW6 q k b7 hW7 loss (q - 1) P0 ds7)
          (singleton_subset_iff.mpr hu0Lk)
          (hU_pt k (mem_Icc.mpr ⟨by omega, le_rfl⟩))
          (fun u hu => by rw [mem_singleton.mp hu, hPz_Lk u0 hu0Lk])
          (fun u hu => by rw [mem_singleton.mp hu]; exact hCh1_pt u0 hu0Lk hu0in1)
        rw [card_singleton, one_mul] at h; exact h)
    let S₀ := (Finset.range hW7).image (fun i => f^[i] w_s)
    set na := (hW7 * (q - 1) + q) / (q + 1)
    have hna_le : na ≤ (S₀ ∩ A).card :=
      (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left hW7 hAcard) q)).trans hdiv
    have hS_lo : na * sNoSinkB1 q b7 loss hW7 P0 ds7 +
        (hW7 - na) * sNoSinkStd q b7 loss hW7 P0 ds7 ≤ ∑ w ∈ S₀, reachW w := by
      have h := sum_S0_weighted (S₀ := S₀) (B := S₀ ∩ A) (reach := reachW) inter_subset_left
        sNoSinkStd_le_sNoSinkB1 hna_le hStd_pt
        (fun w hw => hB1_pt w (mem_inter.mp hw).1 (hA_hit w (mem_filter.mp (mem_inter.mp hw).2).2))
      rw [hS₀card] at h; exact h
    have htot := (Nat.add_le_add hU_lo hS_lo).trans hsum
    dsimp only; omega

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.c_q1_in_edge_zero_of_three_in' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.c_q1_in_edge_zero_of_three_in
/-- info: 'LeanCH.Subdiagonal.c_q1_cyclic_arc_pigeonhole_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.c_q1_cyclic_arc_pigeonhole_div
/-- info: 'LeanCH.Subdiagonal.closed_layer_sink_peel0_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_layer_sink_peel0_pointwise
/-- info: 'LeanCH.Subdiagonal.closed_layer_noSink_weapon6C_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_layer_noSink_weapon6C_sum
/-- info: 'LeanCH.Subdiagonal.closed_layer_noSink_weapon6D_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_layer_noSink_weapon6D_sum

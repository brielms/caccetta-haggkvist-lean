import checkpoints.subdiagonal.NestedSuperRelV

/-!
# Weapon 6 (`$C_{q+1}$-Collar & `$C_{q+1}$-Chord Pivot Boost`)
(`checkpoints/subdiagonal/Weapon6ChordPivot.lean`)

100% **non-bi-regular** structural dichotomy at the tight collar boundary
`N.card = q + 1`, `loss ≥ 1`, `T.card + loss < q + 1`:

1. **Branch A (`closed_layer_sink_peel0_sum`):**
   If `N` contains a sink `w₀` (`outN D N w₀ = ∅`), peeling `w₀` first reduces `N \ {w₀}`
   to an acyclic `q`-vertex set, giving **zero peeling cost (`peel = 0`)** for EVERY `d`
   and EVERY nested base size `hW ≤ q + 1`.
2. **Branch B (No sink in `N`):**
   By `qfree_card_succ_outdeg_one`, `D[N]` is a single directed `(q + 1)`-cycle `C_{q+1}`
   with unique successor `f : N → N`, and every `w ∈ N` has at least `loss ≥ 1` out-neighbors in `U`.
   We prove TWO clean, general, non-bi-regular theorems:
   - **`c_q1_in_edge_le_two` (The `$C_{q+1}$-Chord Lemma`):** Any vertex `u ∈ V \ N` receiving
     an edge from some `w₀ ∈ N` can send **at most `2`** edges back into `N`
     (only to `f w₀` and `f (f w₀)`), hence `q - 1 ≤ (outN D U u).card` whenever `u ∈ U`.
   - **`closed_layer_noSink_fullCollar_m3_sum` (Weapon 6A):**
     Uses both standard `h_d` (`peel = 1`) and full collar `S = N` (`peel = 0`, `N \ S = ∅`),
     where every `w ∈ S₀` achieves `|P_F(e w, 2)| ≥ q + 2` and
     `|P_F(e w, 3)| ≥ 1 + P 2 - (q - loss)` (closes `q = 12`, `gap = -8`, zero bi-regularity!).
   - **`closed_layer_noSink_chord_pivot_sum` (Weapon 6B):**
     Picks `w₀ ∈ N`, `u₀ ∈ outN D U w₀`, and contiguous nested cycle arcs `S_h = {f^[i] w₀ : i < h}`:
     - **B1 (`u₀ ∈ S(k - 1)`):** `w₀ ∈ S₀` gets `|P_F(e w₀, R)| ≥ 1 + dpMonoSharp(..., R - 1, 1)`.
     - **B2 (`u₀ ∈ L_k`):** `u₀ ∈ L_k` gets `|P_F(e u₀, 1)| ≥ q - 1` by `c_q1_in_edge_le_two`,
       boosting `u₀` to `dpIter q d (R - 1) 0 (max d (q - 1))`
       (closes `q = 14`, `B1 = -6, B2 = -8`, zero bi-regularity!).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Exact `C_{q+1}` Cycle Structure & The `$C_{q+1}$-Chord Lemma` -/

private theorem walk_in_layers_w6 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j u x, 1 ≤ j → j + m ≤ k + 2 →
      u ∈ (Icc 1 j).biUnion L → Walk D V u x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (∀ B, j + m ≤ B → Walk D ((Icc 1 B).biUnion L) u x m)
  | 0, j, u, _, _, _, hu, .refl _ => ⟨hu, fun B hB => .refl u⟩
  | m + 1, j, u, x, hj1, hjm, hu, .step (b := v) hv huv wk => by
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (stepL i hi1 (by omega) u hui (mem_outN.mpr ⟨hv, huv⟩))
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      obtain ⟨hx_in, hwkB⟩ := walk_in_layers_w6 stepL m (j + 1) v x (by omega) (by omega) hv_in wk
      have heq_jm : j + 1 + m = j + (m + 1) := by omega
      refine ⟨heq_jm ▸ hx_in, fun B hB => ?_⟩
      have hvB : v ∈ (Icc 1 B).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hvB huv (hwkB B (by omega))

private theorem walk_into_US_w6 {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j u x}, 1 ≤ j → j + m ≤ k + 1 →
      u ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V u x m → Walk D ((Icc 1 k).biUnion L ∪ S) u x m
  | 0, _, _, _, _, _, _, _, .refl u => .refl u
  | 1, j, u, x, hj1, hjm, _, hxUS, .step _ huv (.refl _) => .step hxUS huv (.refl x)
  | m + 2, j, u, x, hj1, hjm, hu, hxUS, .step (b := v) hv huv wk => by
      obtain ⟨i, hi, hui⟩ := mem_biUnion.mp hu
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp (stepL i hi1 (by omega) u hui (mem_outN.mpr ⟨hv, huv⟩))
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step (mem_union_left _ hvU) huv (walk_into_US_w6 stepL (by omega) (by omega) hv_in hxUS wk)

private theorem lift_walk_w6 {D F : CH.Digraph} {US Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ u ∈ US, e u ∈ Uc) (harc : ∀ u v, F (e u) (e v) = D u v) :
    ∀ {u v m}, Walk D US u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_w6 he harc w)

private theorem proj_walk_w6 {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_w6 hp harc w)

/-- Explicit cycle parameterization of a sink-free `q`-free `(q + 1)`-vertex set `N`. -/
theorem c_q1_cycle_param {D : CH.Digraph} {V N : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (nv : N ⊆ V) (hNcard : N.card = q + 1)
    (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card) {w0 : ℕ} (hw0 : w0 ∈ N) :
    ∃ f : ℕ → ℕ,
      (∀ x ∈ N, f x ∈ N ∧ D x (f x) ∧ ∀ y ∈ N, D x y → y = f x) ∧
      (∀ m, f^[m] w0 ∈ N) ∧
      (∀ x ∈ N, ∀ m, Walk D N x (f^[m] x) m) ∧
      (∀ i j, i < q + 1 → j < q + 1 → f^[i] w0 = f^[j] w0 → i = j) ∧
      ((Finset.range (q + 1)).image (fun i => f^[i] w0) = N) ∧
      (f^[q + 1] w0 = w0) := by
  classical
  have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set nv) hNcard hmin1
  let f : ℕ → ℕ := fun x =>
    if h : (outN D N x).Nonempty then Classical.choose h else x
  have hf_step : ∀ x ∈ N, f x ∈ N ∧ D x (f x) ∧ ∀ y ∈ N, D x y → y = f x := by
    intro x hx
    have hne : (outN D N x).Nonempty := card_pos.mp (by have := hmin1 x hx; omega)
    have hmem : f x ∈ outN D N x := by dsimp only [f]; simp only [hne, ↓reduceDIte]; exact Classical.choose_spec hne
    obtain ⟨hfxN, hDxfx⟩ := mem_outN.mp hmem
    refine ⟨hfxN, hDxfx, fun y hyN hDxy => ?_⟩
    have hy_in : y ∈ outN D N x := mem_outN.mpr ⟨hyN, hDxy⟩
    obtain ⟨a, ha⟩ := card_eq_one.mp (hdeg1 x hx)
    rw [ha, mem_singleton] at hmem hy_in
    omega
  have hf_iter_mem : ∀ x ∈ N, ∀ m, f^[m] x ∈ N := by
    intro x hx m
    induction m with
    | zero => simpa
    | succ m ih => rw [Function.iterate_succ_apply']; exact (hf_step _ ih).1
  have hf_walk : ∀ x ∈ N, ∀ m, Walk D N x (f^[m] x) m := by
    intro x hx m
    induction m generalizing x with
    | zero => simpa using Walk.refl x
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      exact .step (hf_step x hx).1 (hf_step x hx).2.1 (ih (f x) (hf_step x hx).1)
  have hf_inj : ∀ i j, i < q + 1 → j < q + 1 → f^[i] w0 = f^[j] w0 → i = j := by
    intro i j hi hj heq
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi heq.symm (Ne.symm hne) (by omega)
    have hiter : f^[j - i] (f^[i] w0) = f^[i] w0 := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact heq.symm
    have hwk := (hf_walk (f^[i] w0) (hf_iter_mem w0 hw0 i) (j - i)).mono nv
    rw [hiter] at hwk
    exact free (f^[i] w0) (j - i) (by omega) (by omega) hwk
  have himg_sub : (Finset.range (q + 1)).image (fun i => f^[i] w0) ⊆ N := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact hf_iter_mem w0 hw0 i
  have himg_card : ((Finset.range (q + 1)).image (fun i => f^[i] w0)).card = q + 1 := by
    rw [card_image_of_injOn]
    · exact card_range (q + 1)
    · intro i hi j hj heq
      exact hf_inj i j (mem_range.mp hi) (mem_range.mp hj) heq
  have himg_eq : (Finset.range (q + 1)).image (fun i => f^[i] w0) = N :=
    eq_of_subset_of_card_le himg_sub (by omega)
  have hwrap : f^[q + 1] w0 = w0 := by
    have hmem : f^[q + 1] w0 ∈ (Finset.range (q + 1)).image (fun i => f^[i] w0) := by
      rw [himg_eq]; exact hf_iter_mem w0 hw0 (q + 1)
    obtain ⟨j, hj, hjeq⟩ := mem_image.mp hmem
    have hjlt : j < q + 1 := mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simpa using hjeq.symm
    · exfalso
      have hiter : f^[q + 1 - j] (f^[j] w0) = f^[j] w0 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hjeq.symm
      have hwk := (hf_walk (f^[j] w0) (hf_iter_mem w0 hw0 j) (q + 1 - j)).mono nv
      rw [hiter] at hwk
      exact free (f^[j] w0) (q + 1 - j) (by omega) (by omega) hwk
  exact ⟨f, hf_step, hf_iter_mem w0 hw0, hf_walk, hf_inj, himg_eq, hwrap⟩

/-- **The `$C_{q+1}$-Chord Lemma`:**
If `N` is a sink-free `q`-free `(q + 1)`-vertex set and `w₀ ∈ N` sends an edge to `u ∈ V`,
then `u` can send **at most `2`** edges back into `N`! -/
theorem c_q1_in_edge_le_two {D : CH.Digraph} {V N : Finset ℕ} {q : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (nv : N ⊆ V) (hNcard : N.card = q + 1)
    (hmin1 : ∀ x ∈ N, 1 ≤ (outN D N x).card)
    {w0 u : ℕ} (hw0 : w0 ∈ N) (huV : u ∈ V) (hDw0u : D w0 u) :
    (outN D N u).card ≤ 2 := by
  classical
  obtain ⟨f, _, hf_mem, hf_walk, _, himg_eq, hwrap⟩ :=
    c_q1_cycle_param free hq2 nv hNcard hmin1 hw0
  have hsub : outN D N u ⊆ ({f w0, f (f w0)} : Finset ℕ) := by
    intro y hy
    obtain ⟨hyN, hDuy⟩ := mem_outN.mp hy
    have hyimg : y ∈ (Finset.range (q + 1)).image (fun i => f^[i] w0) := by rwa [himg_eq]
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hyimg
    have hjlt : j < q + 1 := mem_range.mp hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ 3 ≤ j) with rfl | rfl | rfl | hj3
    · exfalso
      have hwk : Walk D V w0 w0 2 :=
        .step huV hDw0u (.step (nv hw0) (by simpa using hDuy) (.refl w0))
      exact free w0 2 (by omega) hq2 hwk
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exfalso
      have htail := (hf_walk (f^[j] w0) (hf_mem j) (q + 1 - j)).mono nv
      have hend : f^[q + 1 - j] (f^[j] w0) = w0 := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]; exact hwrap
      rw [hend] at htail
      have hwk : Walk D V w0 w0 (q + 1 - j + 1 + 1) :=
        .step huV hDw0u (.step (nv (hf_mem j)) hDuy htail)
      exact free w0 (q + 1 - j + 1 + 1) (by omega) (by omega) hwk
  exact (card_le_card hsub).trans (card_le_two)

/-! ### 2. Branch A: Sink-in-`N` Zero-Peel Sum (`peel = 0` for all `d`) -/

/-- Bill with zero peeling cost (`peel = 0`), valid whenever `N` has a sink and `|N| = q + 1`. -/
def billSink (r loss nCard hW d : ℕ) : ℕ :=
  let h := max hW (max 1 (nCard + d - r))
  (h - hW) + h * (d - (loss + 1))

def deltaSink (q r k R nCard hW loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  let h := max hW (max 1 (nCard + d - r))
  dpMonoSharp q d R (nCard - h) P (k - j) - billSink r loss nCard hW d

def deltaMaxSink (q r k R nCard hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaSink q r k R nCard hW loss d P j)) 0

def gSink (q r k b nCard hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellNested r k (q - b) nCard hW loss P j) (deltaMaxSink q r k (q - b) nCard hW loss P ds j) +
  max (ellNested r k b nCard hW loss P j) (deltaMaxSink q r k b nCard hW loss P ds j)

def sReachSink (q r R nCard hW loss : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (dpIter q d R 0 0 false - billSink r loss nCard hW d)) 0

def sSink (q r b nCard hW loss : ℕ) (ds : List ℕ) : ℕ :=
  sReachSink q r (q - b) nCard hW loss ds + sReachSink q r b nCard hW loss ds

private theorem foldl_max_le_of_all_w6 {f : ℕ → ℕ} {B : ℕ} :
    ∀ (ds : List ℕ) (acc : ℕ), acc ≤ B → (∀ d ∈ ds, f d ≤ B) →
      ds.foldl (fun a d => max a (f d)) acc ≤ B
  | [], _, hacc, _ => hacc
  | d :: rest, acc, hacc, hall =>
      foldl_max_le_of_all_w6 rest (max acc (f d))
        (max_le hacc (hall d (by simp))) (fun x hx => hall x (by simp [hx]))

private theorem peelSink_exists {D : CH.Digraph} {V U N T : Finset ℕ} {q loss hW : ℕ}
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
        (free.mono_set ((erase_subset w0 N).trans nv)) (by nlinarith only [hq2, hN'card]) (h_d - 1) (by dsimp only [h_d]; omega)
    have hw0_notS' : w0 ∉ S' := fun hm => (mem_erase.mp (hS'sub hm)).1 rfl
    let S := insert w0 S'
    have hSsub : S ⊆ N := insert_subset hw0N (hS'sub.trans (erase_subset w0 N))
    have hScard : S.card = h_d := by rw [card_insert_of_notMem hw0_notS', hS'card]; dsimp only [h_d]; omega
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
        (free.mono_set ((erase_subset w0 N).trans nv)) (by nlinarith only [hq2, hN'card]) (hW - 1) (by omega)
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
    have hScard : S.card = h_d := by rw [card_union_of_disjoint hdisj, hS₀card, hS''card]; dsimp only [h_d]; omega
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
/-- **Weapon 6 Branch A (Sink in `N`, `peel = 0`):**
Zero-peel nested symmetric `SuperRelV` bound whenever `|N| = q + 1` and `N` has a sink! -/
theorem closed_layer_sink_peel0_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hhW : hW ≤ q + 1)
    (hsink : ∃ w0 ∈ L (k + 1), (outN D (L (k + 1)) w0).card = 0)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    (∑ j ∈ Icc 1 k, (L j).card * gSink q (q + 1) k b (q + 1) hW loss P ds j) +
      hW * sSink q (q + 1) b (q + 1) hW loss ds ≤
    (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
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
  have hNcard : N.card = q + 1 := hNq1
  obtain ⟨S₀, hS₀sub, hS₀card, hExt⟩ :=
    peelSink_exists (U := U) (N := N) (T := T) (loss := loss) (hW := hW)
      free hq2 hNV hUN hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      hNcard (by omega) short hsink
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = (q + 1) - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  have houtW_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellNested (q + 1) k R (q + 1) hW loss P j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]; exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - (q + 1 - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 1) (by omega)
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
          have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  have houtW_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds,
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        deltaSink q (q + 1) k R (q + 1) hW loss d P j ≤ (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ w ∈ S₀,
        dpIter q d R 0 0 false - billSink (q + 1) loss (q + 1) hW d ≤
          (W.filter (fun x => RelV D V R w x)).card) := by
    intro R hR1 hRq d hd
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
      have := card_sdiff_add_card_eq_card sn; omega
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
          have hwkD := proj_walk_w6 hpV hFarc (bfs_depth m (eMap x) hwm)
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
      have hpref : ∀ s ≤ min t R, P s ≤ (puncture F Uc (eMap z) s).card := by
        intro s hs
        have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have ⟨hw_in, hwkU⟩ := walk_in_layers_w6 stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU k (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_w6 heMem hFarc_e hwkUS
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
        exact (low z (hUV hzU) s (by omega)).trans hc
      have hjump : t + 1 ≤ R → P (t + 1) - (q + 1 - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_w6 stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_w6 stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_w6 heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := low z (hUV hzU) (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3; omega
      have hdp := dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
      have hpr := hproj_W z hzW
      unfold deltaSink; dsimp only [h_d, t] at hdp ⊢; rw [hNq1] at hdp; omega
    · intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hdp := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq R 0 0 0 (by omega)
        (fun h0 => by omega) (by simp [puncture_zero]) le_rfl
      rw [Nat.zero_add] at hdp
      exact (Nat.sub_le_sub_right hdp _).trans (hproj_W w hwW)
  -- Double counting on `W = U ∪ S₀` for `(b, q - b)`:
  set a := q - b
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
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
  have hU_lower : ∑ j ∈ Icc 1 k, (L j).card * gSink q (q + 1) k b (q + 1) hW loss P ds j ≤
      ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => ?_
    calc (L j).card * gSink q (q + 1) k b (q + 1) hW loss P ds j
        = ∑ _z ∈ L j, gSink q (q + 1) k b (q + 1) hW loss P ds j := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ L j, ((W.filter (fun x => RelV D V a z x)).card +
            (W.filter (fun x => RelV D V b z x)).card) :=
          sum_le_sum fun z hz => by
            unfold gSink deltaMaxSink
            have ha_ell := houtW_ell a ha1 haq j hj z hz
            have ha_del := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => (houtW_delta a ha1 haq d hd).1 j hj z hz
            have hb_ell := houtW_ell b hb1 hbq j hj z hz
            have hb_del := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => (houtW_delta b hb1 hbq d hd).1 j hj z hz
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
            have ha_s := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => (houtW_delta a ha1 haq d hd).2 w hw
            have hb_s := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => (houtW_delta b hb1 hbq d hd).2 w hw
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

/-! ### 3. Shared Cycle-Arc Peeling for Sink-Free `|N| = q + 1` -/

private theorem peelCycleArc_budget {D : CH.Digraph} {V U N T : Finset ℕ} {q loss hW d h : ℕ}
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

/-! ### 4. Weapon 6A: Sink-Free Full-Collar `m₃` Boost (Closes `q = 12` Without Bi-Regularity!) -/

def billFullCollar (q loss hW d : ℕ) : ℕ :=
  (q + 1 - hW) + (q + 1) * (d - (loss + 1))

def sStepFullCollar (q loss hW d R : ℕ) (P : ℕ → ℕ) : ℕ :=
  let m2 := max (dpIter q d 1 0 d false) (q + 2)
  let m3 := max (dpIter q d 1 d m2 false) (1 + P 2 - (q - loss))
  (if R = 1 then d else if R = 2 then m2 else dpIter q d (R - 3) m2 m3 false) -
    billFullCollar q loss hW d

def sReachFullCollar (q loss hW R : ℕ) (P : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (sStepFullCollar q loss hW d R P)) 0

def sFullCollar (q b loss hW : ℕ) (P : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  sReachFullCollar q loss hW (q - b) P ds + sReachFullCollar q loss hW b P ds

set_option maxHeartbeats 800000 in
/-- **Weapon 6A (`closed_layer_noSink_fullCollar_m3_sum`):**
When `|N| = q + 1`, `loss ≥ 1`, and `N` has NO sink, every `w ∈ S₀` achieves in the full-collar
completion (`S = N`, `peel = 0`): `|P_F(e w, 2)| ≥ q + 2` and `|P_F(e w, 3)| ≥ 1 + P 2 - (q - loss)`!
Meanwhile every `z ∈ L_j` STILL gets `gNested` (from standard `h_d`)! -/
theorem closed_layer_noSink_fullCollar_m3_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq3 : 3 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (hlow2 : ∀ v ∈ V, P 2 ≤ (puncture D V v 2).card)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hhW1 : 1 ≤ hW) (hhW : hW ≤ q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    (∑ j ∈ Icc 1 k, (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j) +
      hW * sFullCollar q b loss hW P ds ≤
    (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hUT : Disjoint U T := disjoint_left.mpr fun v hvU hvT => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 2) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) le_rfl (by have := (mem_Icc.mp hi).2; omega)) hvi hvT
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
  have hNcard : N.card = q + 1 := hNq1
  have hTcard : T.card + loss < q + 1 := short
  obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
  obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ :=
    c_q1_cycle_param free (by omega) hNV hNcard hmin1 hw0N
  have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set hNV) hNcard hmin1
  have htoU : ∀ w ∈ N, ∃ u ∈ U, D w u := by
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
  let S₀ := (Finset.range hW).image (fun i => f^[i] w0)
  have hS₀sub : S₀ ⊆ N := fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hf_mem i
  have hS₀card : S₀.card = hW := by
    rw [card_image_of_injOn]
    · exact card_range hW
    · intro i hi j hj heq; exact hf_inj i j (by have := mem_range.mp hi; omega)
        (by have := mem_range.mp hj; omega) heq
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = (q + 1) - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  -- 1. `ellNested` bound inside `W`:
  have houtW_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellNested (q + 1) k R (q + 1) hW loss P j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]; exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - (q + 1 - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 1) (by omega)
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
          have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  -- 2. Standard `deltaNested` bound for `z ∈ L_j` using cycle arcs `S_{h_d}`:
  have houtW_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      deltaNested q (q + 1) k R (q + 1) hW loss d P j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq d hd j hj z hz
    obtain ⟨hd2, hdq⟩ := hds d hd
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have hhd_le : h_d ≤ q + 1 := by dsimp only [h_d]; omega
    obtain ⟨_, _, hSsub, hS₀S, hScard, hpos, hcost⟩ :=
      peelCycleArc_budget (U := U) (N := N) (T := T) (loss := loss) (hW := hW) (d := d) (h := h_d)
        hUN hclosedU hclosedN (fun v hv => deg v (hUV hv)) (fun x hx => deg x (hNV hx))
        hNq1 hf_step hf_mem hf_inj short hloss1 (by omega) (by dsimp only [h_d]; omega)
        (by dsimp only [h_d]; omega) hhd_le (by dsimp only [h_d]; omega)
    let S := (Finset.range h_d).image (fun i => f^[i] w0)
    have hUSV : U ∪ S ⊆ V := union_subset hUV (hSsub.trans hNV)
    have hWsubUS : W ⊆ U ∪ S := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hbill_le : ((h_d - hW) + h_d * (d - (loss + 1)) + (if h_d = q + 1 then 0 else 1)) ≤
        billNested q (q + 1) loss (q + 1) hW d := by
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
    have hUc_le : Uc.card ≤ W.card + billNested q (q + 1) loss (q + 1) hW d := by
      have hcost' : (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          W.card + ((h_d - hW) + h_d * (d - (loss + 1)) + (if h_d = q + 1 then 0 else 1)) := hcost
      omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = (q + 1) - h_d := by
      have hsub' : S ⊆ N := hSsub
      have hsc' : S.card = h_d := hScard
      have := card_sdiff_add_card_eq_card hsub'; omega
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hzW : z ∈ W := mem_union_left _ hzU
    have hez : eMap z ∈ Uc := heMem z (hWsubUS hzW)
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hpref : ∀ s ≤ min t R, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨_, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_w6 stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU k (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hwF := lift_walk_w6 heMem hFarc_e hwkUS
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
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ R → P (t + 1) - (q + 1 - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro _
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨_, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers_w6 stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_w6 stepL hj1 (by omega) hz_in hwUS hwk
        have hwF := lift_walk_w6 heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := low z (hUV hzU) (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc3; omega
    have hdp := dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
    let A := W.filter (fun x => RelV D V R z x)
    have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ W.image eMap) := by
      intro w hw
      have hwUc : w ∈ Uc := puncture_sub hez hw
      by_cases hwW : w ∈ W.image eMap
      · obtain ⟨x, hxW, rfl⟩ := mem_image.mp hwW
        have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨_, hmR⟩ := mem_Icc.mp hm
        have hwkD := proj_walk_w6 hpV hFarc (bfs_depth m (eMap x) hwm)
        rw [hpe z, hpe x] at hwkD
        exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxW, hne, m, hmR, hwkD⟩, rfl⟩)
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwW⟩)
    have heW_sub : W.image eMap ⊆ Uc := fun w hw => by
      obtain ⟨x, hxW, rfl⟩ := mem_image.mp hw; exact heMem x (hWsubUS hxW)
    have hc_part := card_sdiff_add_card_eq_card heW_sub
    rw [card_image_of_injective _ heInj] at hc_part
    have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
    rw [card_image_of_injective _ heInj] at hc_sub
    unfold deltaNested; dsimp only [h_d, t, A] at hdp hc_sub ⊢; omega
  -- 3. Full-collar `S = N` `m₂, m₃` boost for every `w ∈ S₀`:
  have houtW_sFull : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds, ∀ w ∈ S₀,
      sStepFullCollar q loss hW d R P ≤ (W.filter (fun x => RelV D V R w x)).card := by
    intro R hR1 hRq d hd w hwS₀
    obtain ⟨hd2, hdq⟩ := hds d hd
    obtain ⟨_, _, hSsub, hS₀S, hScard, hpos, hcost⟩ :=
      peelCycleArc_budget (U := U) (N := N) (T := T) (loss := loss) (hW := hW) (d := d) (h := q + 1)
        hUN hclosedU hclosedN (fun v hv => deg v (hUV hv)) (fun x hx => deg x (hNV hx))
        hNq1 hf_step hf_mem hf_inj short hloss1 (by omega) (by omega) hhW le_rfl (by omega)
    let SN := (Finset.range (q + 1)).image (fun i => f^[i] w0)
    have hSNeqN : SN = N := by
      have hsub' : SN ⊆ N := hSsub
      have hsc' : SN.card = q + 1 := hScard
      exact eq_of_subset_of_card_le hsub' (by omega)
    have hUSV : U ∪ SN ⊆ V := union_subset hUV (hSsub.trans hNV)
    have hWsubUS : W ⊆ U ∪ SN := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ W.card + billFullCollar q loss hW d := by
      have hcost' : (U ∪ SN).card + ∑ v ∈ U ∪ SN, (d - (outN D (U ∪ SN) v).card) ≤
          W.card + ((q + 1 - hW) + (q + 1) * (d - (loss + 1)) + 0) := by simpa using hcost
      unfold billFullCollar; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hwN : w ∈ N := hS₀sub hwS₀
    have hwW : w ∈ W := mem_union_right _ hwS₀
    have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
    obtain ⟨u, huU, hDwu⟩ := htoU w hwN
    have heu : eMap u ∈ Uc := heMem u (mem_union_left _ huU)
    have hFwu : F (eMap w) (eMap u) := by rw [hFarc_e]; exact hDwu
    -- `|P_F(e w, 1)| ≥ d`
    have h1 : d ≤ (puncture F Uc (eMap w) 1).card := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hFfree (by omega) hew]
      exact hFdeg (eMap w) hew
    -- `|P_F(e w, 2)| ≥ q + 2`
    have h2_q2 : q + 2 ≤ (puncture F Uc (eMap w) 2).card := by
      have hsub : insert (eMap u) ((outN D V u).image eMap) ⊆ puncture F Uc (eMap w) 2 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hximg
        · have hne : eMap u ≠ eMap w := fun h => hFfree (eMap w) 1 (by omega) (by omega)
            (.step hew (h ▸ hFwu) (.refl _))
          have hb : eMap u ∈ ball F Uc (eMap w) 2 :=
            mem_ball.mpr ⟨heu, 1, by omega, .step heu hFwu (.refl _)⟩
          rw [ball_eq_insert_puncture hew 2, mem_insert] at hb
          exact hb.resolve_left hne
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hximg
          have hyUS : y ∈ U ∪ SN := by rw [hSNeqN]; exact hclosedU u huU hy
          have hey : eMap y ∈ Uc := heMem y hyUS
          have hFuy : F (eMap u) (eMap y) := by rw [hFarc_e]; exact (mem_outN.mp hy).2
          have hne : eMap y ≠ eMap w := fun h => hFfree (eMap w) 2 (by omega) (by omega)
            (.step heu hFwu (.step hew (h ▸ hFuy) (.refl _)))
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
    -- `|P_F(e w, 3)| ≥ 1 + P 2 - (q - loss)`
    have h3_p2 : 1 + P 2 - (q - loss) ≤ (puncture F Uc (eMap w) 3).card := by
      have hsub : insert (eMap u) ((puncture D V u 2 \ T).image eMap) ⊆ puncture F Uc (eMap w) 3 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hximg
        · have hne : eMap u ≠ eMap w := fun h => hFfree (eMap w) 1 (by omega) (by omega)
            (.step hew (h ▸ hFwu) (.refl _))
          have hb : eMap u ∈ ball F Uc (eMap w) 3 :=
            mem_ball.mpr ⟨heu, 1, by omega, .step heu hFwu (.refl _)⟩
          rw [ball_eq_insert_puncture hew 3, mem_insert] at hb
          exact hb.resolve_left hne
        · obtain ⟨y, hy, rfl⟩ := mem_image.mp hximg
          obtain ⟨hyp, hyT⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨m, hm, hym⟩ := mem_biUnion.mp hyp
          obtain ⟨hm1, hm2⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m y hym
          have hwkUS : Walk D (U ∪ SN) u y m := by
            rw [hSNeqN]
            cases hwk with
            | refl => omega
            | step hv1 h1 wk1 =>
              have hv1UN : _ ∈ U ∪ N := hclosedU u huU (mem_outN.mpr ⟨hv1, h1⟩)
              cases wk1 with
              | refl => exact .step hv1UN h1 (.refl _)
              | step hv2 h2 wk2 =>
                cases wk2 with
                | refl =>
                  have hv2UN : y ∈ U ∪ N := by
                    rcases mem_union.mp hv1UN with h1U | h1N
                    · exact hclosedU _ h1U (mem_outN.mpr ⟨hv2, h2⟩)
                    · rcases mem_union.mp (hclosedN _ h1N (mem_outN.mpr ⟨hv2, h2⟩)) with hUN' | hT'
                      · exact hUN'
                      · exact (hyT hT').elim
                  exact .step hv1UN h1 (.step hv2UN h2 (.refl _))
                | step _ _ _ => omega
          have hyUS : y ∈ U ∪ SN := by
            cases hwkUS with
            | refl => exact mem_union_left _ huU
            | step hv1 _ wk1 =>
              cases wk1 with
              | refl => exact hv1
              | step hv2 _ wk2 =>
                cases wk2 with | refl => exact hv2 | step _ _ _ => omega
          have hwF := lift_walk_w6 heMem hFarc_e hwkUS
          have hne : eMap y ≠ eMap w := fun h => by
            have hcycle : Walk F Uc (eMap w) (eMap w) (m + 1) := by
              have hs := Walk.step heu hFwu (h ▸ hwF)
              simpa [Nat.add_comm] using hs
            exact hFfree (eMap w) (m + 1) (by omega) (by omega) hcycle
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
      have hc1 := hlow2 u (hUV huU)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V u 2) (t := T)
      dsimp only [T] at hc hc2; omega
    -- Combine into `|P_F(e w, R)|` via `dpIter_sound_le_q`:
    set m2 := max (dpIter q d 1 0 d false) (q + 2)
    set m3 := max (dpIter q d 1 d m2 false) (1 + P 2 - (q - loss))
    have hm2_le : m2 ≤ (puncture F Uc (eMap w) 2).card := by
      have hstep1' := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 1 0 d (by omega)
        (fun _ => by simp [puncture_zero]) h1 (Nat.zero_le d)
      exact max_le hstep1' h2_q2
    have hm3_le : 3 < q → m3 ≤ (puncture F Uc (eMap w) 3).card := by
      intro hq4
      have hstep2 := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq 1 2 d m2 (by omega)
        (fun _ => h1) hm2_le (by dsimp only [m2]; omega)
      exact max_le hstep2 h3_p2
    have hm2_le_m3 : m2 ≤ m3 := by
      have hle_iter : m2 ≤ dpIter q d 1 d m2 false := by
        unfold dpIter; split_ifs <;> [exact le_rfl; exact Nat.le_add_right _ _]
      exact hle_iter.trans (le_max_left _ _)
    have hR_bound : (if R = 1 then d else if R = 2 then m2 else dpIter q d (R - 3) m2 m3 false) ≤
        (puncture F Uc (eMap w) R).card := by
      split_ifs with hR1eq hR2eq
      · subst hR1eq; exact h1
      · subst hR2eq; exact hm2_le
      · have hR3 : 3 ≤ R := by omega
        have hiter := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq (R - 3) 3 m2 m3 (by omega)
          (fun _ => hm2_le) (hm3_le (by omega)) hm2_le_m3
        rwa [show 3 + (R - 3) = R by omega] at hiter
    let A := W.filter (fun x => RelV D V R w x)
    have hsub_Uc : puncture F Uc (eMap w) R ⊆ A.image eMap ∪ (Uc \ W.image eMap) := by
      intro x hx
      have hxUc : x ∈ Uc := puncture_sub hew hx
      by_cases hxW : x ∈ W.image eMap
      · obtain ⟨y, hyW, rfl⟩ := mem_image.mp hxW
        have hne : w ≠ y := fun heq => root_not_mem_puncture (heq ▸ hx)
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨_, hmR⟩ := mem_Icc.mp hm
        have hwkD := proj_walk_w6 hpV hFarc (bfs_depth m (eMap y) hxm)
        rw [hpe w, hpe y] at hwkD
        exact mem_union_left _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨hyW, hne, m, hmR, hwkD⟩, rfl⟩)
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hxUc, hxW⟩)
    have heW_sub : W.image eMap ⊆ Uc := fun x hx => by
      obtain ⟨y, hyW, rfl⟩ := mem_image.mp hx; exact heMem y (hWsubUS hyW)
    have hc_part := card_sdiff_add_card_eq_card heW_sub
    rw [card_image_of_injective _ heInj] at hc_part
    have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
    rw [card_image_of_injective _ heInj] at hc_sub
    unfold sStepFullCollar; dsimp only [m2, m3, A] at hR_bound hc_sub ⊢; omega
  -- 4. Double counting on `W = U ∪ S₀` for `(b, q - b)`:
  set a := q - b
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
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
  have hU_lower : ∑ j ∈ Icc 1 k, (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j ≤
      ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => ?_
    calc (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j
        = ∑ _z ∈ L j, gNested q (q + 1) k b (q + 1) hW loss P ds j := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ L j, ((W.filter (fun x => RelV D V a z x)).card +
            (W.filter (fun x => RelV D V b z x)).card) :=
          sum_le_sum fun z hz => by
            unfold gNested deltaMaxNested
            have ha_ell := houtW_ell a ha1 haq j hj z hz
            have ha_del := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => houtW_delta a ha1 haq d hd j hj z hz
            have hb_ell := houtW_ell b hb1 hbq j hj z hz
            have hb_del := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => houtW_delta b hb1 hbq d hd j hj z hz
            dsimp only [a] at ha_ell ha_del
            exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  have hS₀_lower : hW * sFullCollar q b loss hW P ds ≤
      ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card) := by
    calc hW * sFullCollar q b loss hW P ds
        = ∑ _w ∈ S₀, sFullCollar q b loss hW P ds := by rw [sum_const, smul_eq_mul, hS₀card]
      _ ≤ ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
            (W.filter (fun x => RelV D V b w x)).card) :=
          sum_le_sum fun w hw => by
            unfold sFullCollar sReachFullCollar
            have ha_s := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => houtW_sFull a ha1 haq d hd w hw
            have hb_s := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
              fun d hd => houtW_sFull b hb1 hbq d hd w hw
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

/-! ### 5. Weapon 6B: `$C_{q+1}$-Chord Pivot Boost` (Closes `q = 14` Without Bi-Regularity!) -/

def sReachPivotB1 (q r R hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d =>
    let h := max hW (max 1 (q + 1 + d - r))
    max acc (1 + dpMonoSharp q d (R - 1) (q + 1 - h) P 1 - billNested q r loss (q + 1) hW d)) 0

def sPivotB1 (q r b hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  max (sReachNested q r (q - b) (q + 1) hW loss ds) (sReachPivotB1 q r (q - b) hW loss P ds) +
  max (sReachNested q r b (q + 1) hW loss ds) (sReachPivotB1 q r b hW loss P ds)

def deltaMaxChordB2 (q r R hW loss : ℕ) (ds : List ℕ) : ℕ :=
  ds.foldl (fun acc d =>
    max acc (dpIter q d (R - 1) 0 (max d (q - 1)) false - billNested q r loss (q + 1) hW d)) 0

def gChordB2 (q r k b hW loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) : ℕ :=
  max (ellNested r k (q - b) (q + 1) hW loss P k) (deltaMaxChordB2 q r (q - b) hW loss ds) +
  max (ellNested r k b (q + 1) hW loss P k) (deltaMaxChordB2 q r b hW loss ds)

set_option maxHeartbeats 800000 in
/-- **Weapon 6B (`closed_layer_noSink_chord_pivot_sum`):**
When `|N| = q + 1`, `loss ≥ 1`, `2 ≤ k`, and `N` has NO sink, EITHER:
- **B1 (`u₀ ∈ S(k - 1)`):** `w₀ ∈ S₀` achieves `sPivotB1` (giving `sPivotB1 + (hW - 1) * sNested`), OR
- **B2 (`u₀ ∈ L_k`):** `u₀ ∈ L_k` achieves `gChordB2` via `c_q1_in_edge_le_two` (`|outN_U(u₀)| ≥ q - 1`)! -/
theorem closed_layer_noSink_chord_pivot_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b hW loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq3 : 3 ≤ q) (hk2 : 2 ≤ k) (hb2 : 2 ≤ b) (hbq2 : b + 2 ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1) (hloss1 : 1 ≤ loss)
    (hNq1 : (L (k + 1)).card = q + 1)
    (hhW1 : 1 ≤ hW) (hhW : hW ≤ q + 1)
    (hmin1 : ∀ x ∈ L (k + 1), 1 ≤ (outN D (L (k + 1)) x).card)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    ((∑ j ∈ Icc 1 k, (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j) +
        (hW - 1) * sNested q (q + 1) b (q + 1) hW loss ds + sPivotB1 q (q + 1) b hW loss P ds ≤
      (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1)) ∨
    (1 ≤ (L k).card ∧
      (∑ j ∈ Icc 1 (k - 1), (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j) +
        ((L k).card - 1) * gNested q (q + 1) k b (q + 1) hW loss P ds k +
        max (gNested q (q + 1) k b (q + 1) hW loss P ds k) (gChordB2 q (q + 1) k b hW loss P ds) +
        hW * sNested q (q + 1) b (q + 1) hW loss ds ≤
      (((Icc 1 k).biUnion L).card + hW) * (((Icc 1 k).biUnion L).card + hW - 1)) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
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
  have hNcard : N.card = q + 1 := hNq1
  have hTcard : T.card + loss < q + 1 := short
  obtain ⟨w0, hw0N⟩ := card_pos.mp (by omega : 0 < N.card)
  obtain ⟨f, hf_step, hf_mem, _, hf_inj, _, _⟩ :=
    c_q1_cycle_param free (by omega) hNV hNcard hmin1 hw0N
  have hdeg1 := qfree_card_succ_outdeg_one (by omega : 1 ≤ q) (free.mono_set hNV) hNcard hmin1
  -- Pick `u0 ∈ outN D U w0`!
  have ⟨u0, hu0U, hDw0u0⟩ : ∃ u ∈ U, D w0 u := by
    have hsplit : outN D V w0 ⊆ outN D U w0 ∪ outN D N w0 ∪ T := by
      intro y hy
      rcases mem_union.mp (hclosedN w0 hw0N hy) with hun | hyT
      · rcases mem_union.mp hun with hyU | hyN
        · exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩))
      · exact mem_union_right _ hyT
    have hc := (deg w0 (hNV hw0N)).trans ((card_le_card hsplit).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    rw [hdeg1 w0 hw0N] at hc
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (outN D U w0).card)
    exact ⟨u, (mem_outN.mp hu).1, (mem_outN.mp hu).2⟩
  let S₀ := (Finset.range hW).image (fun i => f^[i] w0)
  have hS₀sub : S₀ ⊆ N := fun y hy => by obtain ⟨i, _, rfl⟩ := mem_image.mp hy; exact hf_mem i
  have hS₀card : S₀.card = hW := by
    rw [card_image_of_injOn]
    · exact card_range hW
    · intro i hi j hj heq; exact hf_inj i j (by have := mem_range.mp hi; omega)
        (by have := mem_range.mp hj; omega) heq
  have hw0S₀ : w0 ∈ S₀ := mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  let W := U ∪ S₀
  have hdisj_US₀ : Disjoint U S₀ := hUN.mono_right hS₀sub
  have hWcard : W.card = U.card + hW := by rw [card_union_of_disjoint hdisj_US₀, hS₀card]
  have hNS₀_card : (N \ S₀).card = (q + 1) - hW := by
    have := card_sdiff_add_card_eq_card hS₀sub; omega
  -- 1. `ellNested` bound inside `W`:
  have houtW_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellNested (q + 1) k R (q + 1) hW loss P j ≤ (W.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ W.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨_, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨mem_union_left _ hxU, hne, m, by omega, hw⟩
    unfold ellNested ellTrue; dsimp only [t]
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]; exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (W.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - (q + 1 - hW) ≤ (W.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ (N \ S₀) ⊆ W.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNS⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨_, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 1) (by omega)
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
          have hmem := (walk_in_layers_w6 stepL m j z x hj1 (by omega) hz_in hw).1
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
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := (N \ S₀) ∪ T)
        have hc3 := card_union_le (N \ S₀) T
        have hc4 := card_le_card hsub; dsimp only [T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  -- 2. Unified per-`d` deficiency completion giving standard `deltaNested` + `sReachNested` + B1/B2!
  have houtW_all : ∀ R, 2 ≤ R → R < q → ∀ d ∈ ds,
      (∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        deltaNested q (q + 1) k R (q + 1) hW loss d P j ≤ (W.filter (fun x => RelV D V R z x)).card) ∧
      (∀ w ∈ S₀,
        dpIter q d R 0 0 false - billNested q (q + 1) loss (q + 1) hW d ≤
          (W.filter (fun x => RelV D V R w x)).card) ∧
      ((∃ j0 ∈ Icc 1 (k - 1), u0 ∈ L j0) →
        1 + dpMonoSharp q d (R - 1) (q + 1 - max hW (max 1 (q + 1 + d - (q + 1)))) P 1 -
            billNested q (q + 1) loss (q + 1) hW d ≤
          (W.filter (fun x => RelV D V R w0 x)).card) ∧
      (u0 ∈ L k →
        dpIter q d (R - 1) 0 (max d (q - 1)) false - billNested q (q + 1) loss (q + 1) hW d ≤
          (W.filter (fun x => RelV D V R u0 x)).card) := by
    intro R hR2 hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    set h_d := max hW (max 1 (q + 1 + d - (q + 1)))
    have hhd_le : h_d ≤ q + 1 := by dsimp only [h_d]; omega
    obtain ⟨_, _, hSsub, hS₀S, hScard, hpos, hcost⟩ :=
      peelCycleArc_budget (U := U) (N := N) (T := T) (loss := loss) (hW := hW) (d := d) (h := h_d)
        hUN hclosedU hclosedN (fun v hv => deg v (hUV hv)) (fun x hx => deg x (hNV hx))
        hNq1 hf_step hf_mem hf_inj short hloss1 (by omega) (by dsimp only [h_d]; omega)
        (by dsimp only [h_d]; omega) hhd_le (by dsimp only [h_d]; omega)
    let S := (Finset.range h_d).image (fun i => f^[i] w0)
    have hUSV : U ∪ S ⊆ V := union_subset hUV (hSsub.trans hNV)
    have hWsubUS : W ⊆ U ∪ S := union_subset subset_union_left (hS₀S.trans subset_union_right)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hbill_le : ((h_d - hW) + h_d * (d - (loss + 1)) + (if h_d = q + 1 then 0 else 1)) ≤
        billNested q (q + 1) loss (q + 1) hW d := by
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
    have hUc_le : Uc.card ≤ W.card + billNested q (q + 1) loss (q + 1) hW d := by
      have hcost' : (U ∪ S).card + ∑ v ∈ U ∪ S, (d - (outN D (U ∪ S) v).card) ≤
          W.card + ((h_d - hW) + h_d * (d - (loss + 1)) + (if h_d = q + 1 then 0 else 1)) := hcost
      omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = (q + 1) - h_d := by
      have hsub' : S ⊆ N := hSsub
      have hsc' : S.card = h_d := hScard
      have := card_sdiff_add_card_eq_card hsub'; omega
    have hproj_W : ∀ z ∈ W, (puncture F Uc (eMap z) R).card - billNested q (q + 1) loss (q + 1) hW d ≤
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
          have hwkD := proj_walk_w6 hpV hFarc (bfs_depth m (eMap x) hwm)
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
    -- Helper: `dpMonoSharp` inside `F` for ANY `z ∈ L_j` and ANY radius `R' < q`:
    have hdp_F : ∀ R', 1 ≤ R' → R' < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
        dpMonoSharp q d R' (q + 1 - h_d) P (k - j) ≤ (puncture F Uc (eMap z) R').card := by
      intro R' hR'1 hR'q j hj z hz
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
          have ⟨hw_in, hwkU⟩ := walk_in_layers_w6 stepL m j z w hj1 (by omega) hz_in hwk
          have hwkUS : Walk D (U ∪ S) z w m :=
            (hwkU k (by omega)).mono fun u hu => by
              obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
              exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
                by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
          have hwF := lift_walk_w6 heMem hFarc_e hwkUS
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
        exact (low z (hUV hzU) s (by omega)).trans hc
      have hjump : t + 1 ≤ R' → P (t + 1) - (q + 1 - h_d) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
        intro _
        have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
          intro x hx
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
          obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
          obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
          obtain ⟨_, hmt⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m w hwm
          have hw_in := (walk_in_layers_w6 stepL m j z w hj1 (by omega) hz_in hwk).1
          have hwUS : w ∈ U ∪ S := by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
            by_cases hck : c ≤ k
            · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
            · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
              have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
              by_cases hwS : w ∈ S
              · exact mem_union_right _ hwS
              · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
          have hwkUS := walk_into_US_w6 stepL hj1 (by omega) hz_in hwUS hwk
          have hwF := lift_walk_w6 heMem hFarc_e hwkUS
          have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
          have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
          rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
          exact hball.resolve_left hne
        have hc1 := low z (hUV hzU) (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
        have hc3 := card_le_card hsub
        rw [card_image_of_injective _ heInj] at hc3; omega
      exact dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j hj z hz
      have hdp := hdp_F R (by omega) hRq j hj z hz
      have hpr := hproj_W z (mem_union_left _ (mem_biUnion.mpr ⟨j, hj, hz⟩))
      unfold deltaNested; dsimp only [h_d] at hdp ⊢; omega
    · intro w hwS₀
      have hwW : w ∈ W := mem_union_right _ hwS₀
      have hew : eMap w ∈ Uc := heMem w (hWsubUS hwW)
      have hdp := dpIter_sound_le_q hFfree hew hFdeg hd2 hdq R 0 0 0 (by omega)
        (fun h0 => by omega) (by simp [puncture_zero]) le_rfl
      rw [Nat.zero_add] at hdp
      exact (Nat.sub_le_sub_right hdp _).trans (hproj_W w hwW)
    · rintro ⟨j0, hj0, hu0j0⟩
      have hew0 : eMap w0 ∈ Uc := heMem w0 (hWsubUS (mem_union_right _ hw0S₀))
      have heu0 : eMap u0 ∈ Uc := heMem u0 (mem_union_left _ hu0U)
      have hFw0u0 : F (eMap w0) (eMap u0) := by rw [hFarc_e]; exact hDw0u0
      have hsub : insert (eMap u0) (puncture F Uc (eMap u0) (R - 1)) ⊆ puncture F Uc (eMap w0) R := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxp
        · have hne : eMap u0 ≠ eMap w0 := fun h => hFfree (eMap w0) 1 (by omega) (by omega)
            (.step hew0 (h ▸ hFw0u0) (.refl _))
          have hb : eMap u0 ∈ ball F Uc (eMap w0) R :=
            mem_ball.mpr ⟨heu0, 1, by omega, .step heu0 hFw0u0 (.refl _)⟩
          rw [ball_eq_insert_puncture hew0 R, mem_insert] at hb
          exact hb.resolve_left hne
        · obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmR⟩ := mem_Icc.mp hm
          have hwk := bfs_depth m x hxm
          have hxUc : x ∈ Uc := puncture_sub heu0 hxp
          have hne : x ≠ eMap w0 := fun h => by
            have hcyc : Walk F Uc (eMap w0) (eMap w0) (m + 1) := by
              simpa [Nat.add_comm] using Walk.step heu0 hFw0u0 (h ▸ hwk)
            exact hFfree (eMap w0) (m + 1) (by omega) (by omega) hcyc
          have hb : x ∈ ball F Uc (eMap w0) R :=
            mem_ball.mpr ⟨hxUc, m + 1, by omega, by simpa [Nat.add_comm] using Walk.step heu0 hFw0u0 hwk⟩
          rw [ball_eq_insert_puncture hew0 R, mem_insert] at hb
          exact hb.resolve_left hne
      have hc := card_le_card hsub
      rw [card_insert_of_notMem root_not_mem_puncture] at hc
      have hj0k : j0 ∈ Icc 1 k := mem_Icc.mpr ⟨(mem_Icc.mp hj0).1, by have := (mem_Icc.mp hj0).2; omega⟩
      have hdp_u0 := hdp_F (R - 1) (by omega) (by omega) j0 hj0k u0 hu0j0
      have hmono_t : ∀ t1 t2, t1 ≤ t2 →
          dpMonoSharp q d (R - 1) (q + 1 - h_d) P t1 ≤ dpMonoSharp q d (R - 1) (q + 1 - h_d) P t2 := by
        intro t1 t2 hle
        induction hle with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (le_max_left _ _)
      have ht1 : 1 ≤ k - j0 := by have := (mem_Icc.mp hj0).2; omega
      have h1_dp := (hmono_t 1 (k - j0) ht1).trans hdp_u0
      have hpr := hproj_W w0 (mem_union_right _ hw0S₀)
      dsimp only [h_d] at h1_dp ⊢; omega
    · intro hu0k
      have heu0 : eMap u0 ∈ Uc := heMem u0 (mem_union_left _ hu0U)
      -- By `$C_{q+1}$-Chord Lemma`: `(outN D N u0).card ≤ 2`, hence `q - 1 ≤ (outN D U u0).card`!
      have hchord : (outN D N u0).card ≤ 2 :=
        c_q1_in_edge_le_two free (by omega) hNV hNq1 hmin1 hw0N (hUV hu0U) hDw0u0
      have hsplit : outN D V u0 ⊆ outN D U u0 ∪ outN D N u0 := fun y hy => by
        rcases mem_union.mp (hclosedU u0 hu0U hy) with hyU | hyN
        · exact mem_union_left _ (mem_outN.mpr ⟨hyU, (mem_outN.mp hy).2⟩)
        · exact mem_union_right _ (mem_outN.mpr ⟨hyN, (mem_outN.mp hy).2⟩)
      have hUdeg : q - 1 ≤ (outN D U u0).card := by
        have hc := (deg u0 (hUV hu0U)).trans ((card_le_card hsplit).trans (card_union_le _ _))
        omega
      have hsub1 : (outN D U u0).image eMap ⊆ puncture F Uc (eMap u0) 1 := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        obtain ⟨hyU, hDuy⟩ := mem_outN.mp hy
        have hey : eMap y ∈ Uc := heMem y (mem_union_left _ hyU)
        have hFuy : F (eMap u0) (eMap y) := by rw [hFarc_e]; exact hDuy
        have hne : eMap y ≠ eMap u0 := fun h => hFfree (eMap u0) 1 (by omega) (by omega)
          (.step heu0 (h ▸ hFuy) (.refl _))
        have hb : eMap y ∈ ball F Uc (eMap u0) 1 :=
          mem_ball.mpr ⟨hey, 1, le_rfl, .step hey hFuy (.refl _)⟩
        rw [ball_eq_insert_puncture heu0 1, mem_insert] at hb
        exact hb.resolve_left hne
      have h1_qm1 : q - 1 ≤ (puncture F Uc (eMap u0) 1).card := by
        have hc := card_le_card hsub1; rw [card_image_of_injective _ heInj] at hc; omega
      have h1_d : d ≤ (puncture F Uc (eMap u0) 1).card := by
        rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN hFfree (by omega) heu0]
        exact hFdeg (eMap u0) heu0
      have hiter := dpIter_sound_le_q hFfree heu0 hFdeg hd2 hdq (R - 1) 1 0 (max d (q - 1)) (by omega)
        (fun _ => by simp [puncture_zero]) (max_le h1_d h1_qm1) (Nat.zero_le _)
      rw [show 1 + (R - 1) = R by omega] at hiter
      exact (Nat.sub_le_sub_right hiter _).trans (hproj_W u0 (mem_union_left _ hu0U))
  -- 3. Double counting on `W = U ∪ S₀` for `(b, q - b)`:
  set a := q - b
  have ha2 : 2 ≤ a := by dsimp only [a]; omega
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
  have hpt_U : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      gNested q (q + 1) k b (q + 1) hW loss P ds j ≤
        (W.filter (fun x => RelV D V a z x)).card + (W.filter (fun x => RelV D V b z x)).card := by
    intro j hj z hz
    unfold gNested deltaMaxNested
    have ha_ell := houtW_ell a (by omega) haq j hj z hz
    have ha_del := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
      fun d hd => (houtW_all a ha2 haq d hd).1 j hj z hz
    have hb_ell := houtW_ell b (by omega) (by omega) j hj z hz
    have hb_del := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
      fun d hd => (houtW_all b hb2 (by omega) d hd).1 j hj z hz
    dsimp only [a] at ha_ell ha_del
    exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  have hpt_S₀ : ∀ w ∈ S₀,
      sNested q (q + 1) b (q + 1) hW loss ds ≤
        (W.filter (fun x => RelV D V a w x)).card + (W.filter (fun x => RelV D V b w x)).card := by
    intro w hw
    unfold sNested sReachNested
    have ha_s := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
      fun d hd => (houtW_all a ha2 haq d hd).2.1 w hw
    have hb_s := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
      fun d hd => (houtW_all b hb2 (by omega) d hd).2.1 w hw
    dsimp only [a] at ha_s
    exact Nat.add_le_add ha_s hb_s
  have hsum_split : ∑ z ∈ W, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card) =
      (∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
        (W.filter (fun x => RelV D V b z x)).card)) +
      (∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
        (W.filter (fun x => RelV D V b w x)).card)) :=
    sum_union hdisj_US₀
  -- Split on `u0 ∈ L_k` vs `u0 ∈ S(k - 1)`:
  obtain ⟨j0, hj0, hu0j0⟩ := mem_biUnion.mp hu0U
  obtain ⟨hj01, hj0k⟩ := mem_Icc.mp hj0
  by_cases hj0_eq : j0 = k
  · -- Branch B2: `u0 ∈ L_k`!
    rw [hj0_eq] at hu0j0
    right
    have hLk_pos : 1 ≤ (L k).card := card_pos.mpr ⟨u0, hu0j0⟩
    have hpt_u0 : max (gNested q (q + 1) k b (q + 1) hW loss P ds k)
        (gChordB2 q (q + 1) k b hW loss P ds) ≤
        (W.filter (fun x => RelV D V a u0 x)).card + (W.filter (fun x => RelV D V b u0 x)).card := by
      refine max_le (hpt_U k (mem_Icc.mpr ⟨by omega, le_rfl⟩) u0 hu0j0) ?_
      unfold gChordB2 deltaMaxChordB2
      have ha_ell := houtW_ell a (by omega) haq k (mem_Icc.mpr ⟨by omega, le_rfl⟩) u0 hu0j0
      have ha_ch := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
        fun d hd => (houtW_all a ha2 haq d hd).2.2.2 hu0j0
      have hb_ell := houtW_ell b (by omega) (by omega) k (mem_Icc.mpr ⟨by omega, le_rfl⟩) u0 hu0j0
      have hb_ch := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
        fun d hd => (houtW_all b hb2 (by omega) d hd).2.2.2 hu0j0
      dsimp only [a] at ha_ell ha_ch
      exact Nat.add_le_add (max_le ha_ell ha_ch) (max_le hb_ell hb_ch)
    have hIcc_split : Icc 1 k = insert k (Icc 1 (k - 1)) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hk_not : k ∉ Icc 1 (k - 1) := by simp; omega
    have hU_lower : (∑ j ∈ Icc 1 (k - 1), (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j) +
        ((L k).card - 1) * gNested q (q + 1) k b (q + 1) hW loss P ds k +
        max (gNested q (q + 1) k b (q + 1) hW loss P ds k) (gChordB2 q (q + 1) k b hW loss P ds) ≤
        ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
          (W.filter (fun x => RelV D V b z x)).card) := by
      change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
      rw [sum_biUnion hdisjU, hIcc_split, sum_insert hk_not]
      have h1 : ∑ j ∈ Icc 1 (k - 1), (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j ≤
          ∑ j ∈ Icc 1 (k - 1), ∑ z ∈ L j, ((W.filter (fun x => RelV D V a z x)).card +
            (W.filter (fun x => RelV D V b z x)).card) :=
        sum_le_sum fun j hj => by
          have hjk' : j ∈ Icc 1 k := mem_Icc.mpr ⟨(mem_Icc.mp hj).1, by have := (mem_Icc.mp hj).2; omega⟩
          rw [← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun z hz => hpt_U j hjk' z hz
      have h2 : ((L k).card - 1) * gNested q (q + 1) k b (q + 1) hW loss P ds k +
          max (gNested q (q + 1) k b (q + 1) hW loss P ds k) (gChordB2 q (q + 1) k b hW loss P ds) ≤
          ∑ z ∈ L k, ((W.filter (fun x => RelV D V a z x)).card +
            (W.filter (fun x => RelV D V b z x)).card) := by
        rw [← sum_erase_add _ _ hu0j0]
        have hrem : ((L k).card - 1) * gNested q (q + 1) k b (q + 1) hW loss P ds k ≤
            ∑ z ∈ (L k).erase u0, ((W.filter (fun x => RelV D V a z x)).card +
              (W.filter (fun x => RelV D V b z x)).card) := by
          rw [← card_erase_of_mem hu0j0, ← smul_eq_mul, ← sum_const]
          exact sum_le_sum fun z hz => hpt_U k (mem_Icc.mpr ⟨by omega, le_rfl⟩) z (mem_of_mem_erase hz)
        omega
      omega
    have hS₀_lower : hW * sNested q (q + 1) b (q + 1) hW loss ds ≤
        ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
          (W.filter (fun x => RelV D V b w x)).card) := by
      calc hW * sNested q (q + 1) b (q + 1) hW loss ds
          = ∑ _w ∈ S₀, sNested q (q + 1) b (q + 1) hW loss ds := by rw [sum_const, smul_eq_mul, hS₀card]
        _ ≤ _ := sum_le_sum hpt_S₀
    refine ⟨hLk_pos, ?_⟩
    rw [← hWcard]; omega
  · -- Branch B1: `u0 ∈ S(k - 1)`!
    left
    have hu0_sk1 : ∃ j1 ∈ Icc 1 (k - 1), u0 ∈ L j1 := ⟨j0, mem_Icc.mpr ⟨hj01, by omega⟩, hu0j0⟩
    have hpt_w0 : sPivotB1 q (q + 1) b hW loss P ds ≤
        (W.filter (fun x => RelV D V a w0 x)).card + (W.filter (fun x => RelV D V b w0 x)).card := by
      unfold sPivotB1 sReachNested sReachPivotB1
      have ha_std := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
        fun d hd => (houtW_all a ha2 haq d hd).2.1 w0 hw0S₀
      have ha_b1 := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
        fun d hd => (houtW_all a ha2 haq d hd).2.2.1 hu0_sk1
      have hb_std := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
        fun d hd => (houtW_all b hb2 (by omega) d hd).2.1 w0 hw0S₀
      have hb_b1 := foldl_max_le_of_all_w6 ds 0 (Nat.zero_le _)
        fun d hd => (houtW_all b hb2 (by omega) d hd).2.2.1 hu0_sk1
      dsimp only [a] at ha_std ha_b1
      exact Nat.add_le_add (max_le ha_std ha_b1) (max_le hb_std hb_b1)
    have hU_lower : ∑ j ∈ Icc 1 k, (L j).card * gNested q (q + 1) k b (q + 1) hW loss P ds j ≤
        ∑ z ∈ U, ((W.filter (fun x => RelV D V a z x)).card +
          (W.filter (fun x => RelV D V b z x)).card) := by
      change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
      rw [sum_biUnion hdisjU]
      exact sum_le_sum fun j hj => by
        rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun z hz => hpt_U j hj z hz
    have hS₀_lower : (hW - 1) * sNested q (q + 1) b (q + 1) hW loss ds + sPivotB1 q (q + 1) b hW loss P ds ≤
        ∑ w ∈ S₀, ((W.filter (fun x => RelV D V a w x)).card +
          (W.filter (fun x => RelV D V b w x)).card) := by
      rw [← sum_erase_add _ _ hw0S₀]
      have hrem : (hW - 1) * sNested q (q + 1) b (q + 1) hW loss ds ≤
          ∑ w ∈ S₀.erase w0, ((W.filter (fun x => RelV D V a w x)).card +
            (W.filter (fun x => RelV D V b w x)).card) := by
        calc (hW - 1) * sNested q (q + 1) b (q + 1) hW loss ds
            = ∑ _w ∈ S₀.erase w0, sNested q (q + 1) b (q + 1) hW loss ds := by
                rw [sum_const, smul_eq_mul, card_erase_of_mem hw0S₀, hS₀card]
          _ ≤ _ := sum_le_sum fun w hw => hpt_S₀ w (mem_of_mem_erase hw)
      omega
    rw [← hWcard]; omega

end LeanCH.Subdiagonal

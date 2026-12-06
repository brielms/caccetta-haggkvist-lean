import checkpoints.shen_extension.FlatExchangeTriangle
import checkpoints.shen_extension.ThreePetalNativeMerge
import checkpoints.shen_extension.ThreePetalAsymmetry

/-!
# Capstone Bridge: Constructing `ThreePetal` Directly from `FlatExchangeTriangle.Packet`

In `Capstone.lean`, the `neg.inl.*` branch (`hEveryChildFlat` + `hConstantOmissionSize`) produces
`FlatExchangeTriangle.Packet` witnesses (`hFlatPacket`) whenever `2 * (B \ C).card = q + 1`.
This module bridges `FlatExchangeTriangle.bank_return` directly to
`ThreePetalNativeMerge.ThreePetal`, unlocking every all-odd-`q` and `q = 3` Door-2 theorem
directly on `Capstone`'s `dualSource` / `dualFamily` orbit:

1. **`ThreePetalFromPackets.of_packets`:** From two consecutive `FlatExchangeTriangle.Packet`
   and `Marked` steps `(A, B, C)` and `(B, C, D)` on a `QFree E V q` carrier (`3 ≤ q`),
   constructs explicit petal enumerations `f, g, h` and a full `ThreePetalNativeMerge.ThreePetal`
   witness on `P = B \ C`, `Q = A \ B`, `H = B ∩ C`, `W = V \ ((P ∪ Q) ∪ H)`.
   Notably, ALL six cross-petal arc equivalences (`pqArc`..`hqArc`) follow from pure `QFree E V q`
   and `(q + 1)`-cycle degree-1 structure, without needing `CrossOrder` or `Sat`.
2. **Direct Capstone-ready corollaries:**
   - `of_packets_no_module_native_merge`: every module 3-petal packet orbit directly triggers
     `ForwardMerge.NativeMergePays q D V` (contradicting `ForwardMerge.no_native_merge`!).
   - `of_packets_smallRow_without_nonuniform_exit`: all-odd-`q` `SmallRow q _ V` after deleting
     non-uniform exit `W`-arcs.
   - `of_packets_q3_smallRow_without_bridges`: sharp `q = 3` `SmallRow 3 _ V` after deleting
     ONLY `(U₀ \ U₁) → (V₁ \ V₀)`.
   - `of_packets_q3_petal_ratio_window`: sharp `q = 3` petal ratio window and bridge-tail mass floor.
-/

set_option autoImplicit false

namespace LeanCH.BR.Closure.ThreePetalFromPackets
open Finset BRq2 BRq3 BR45 BRsub WeightedSD ShenCycleSuccessor FlatExchangeChain
open FlatExchangeTriangle ForwardMerge ThreePetalNativeMerge

private lemma walk_trans_local {G : CH.Digraph} {S : Finset ℕ} {a b c k l : ℕ}
    (w1 : Walk G S a b k) (w2 : Walk G S b c l) : Walk G S a c (k + l) := by
  induction w1 with
  | refl => simpa using w2
  | @step x y _ n hy hxy _ ih =>
    have := Walk.step hy hxy (ih w2)
    simpa [Nat.succ_add] using this

private lemma walk_chain_local {E : CH.Digraph} {V L : Finset ℕ} {fn : ℕ → ℕ} {m : ℕ}
    (hc : Chain E L fn) (hcard : L.card = m) (hL : L ⊆ V) {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
    Walk E V (fn i) (fn j) (j - i) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  clear hij
  induction d with
  | zero => simp only [Nat.add_zero]; exact .refl _
  | succ d ih =>
    have hstep : Walk E V (fn (i + d)) (fn (i + d + 1)) 1 :=
      .step (hL (hc.mem (hcard.symm ▸ (by omega : i + d + 1 < m))))
        ((hc.edge (i + d) (hcard.symm ▸ (by omega)) (i + d + 1)
          (hcard.symm ▸ (by omega))).mpr rfl) (.refl _)
    have := walk_trans_local (ih (by omega)) hstep
    simpa [Nat.add_assoc] using this

/-- Given a `(q + 1)`-cycle `U = L₁ ∪ L₂` partitioned into two disjoint equal-length chains
`L₁, L₂` of length `m` (`2 ≤ m`, `2 * m = q + 1`) in a `QFree E V q` digraph, the unique
cross-arcs from `L₁` to `L₂` (and `L₂` to `L₁`) are the cycle bridges `fn₁ (m - 1) → fn₂ 0`
and `fn₂ (m - 1) → fn₁ 0`. -/
private lemma cycle_two_chains_bridges {q m : ℕ} {E : CH.Digraph} {V U L₁ L₂ : Finset ℕ}
    {fn₁ fn₂ : ℕ → ℕ} (hm : 2 ≤ m) (hbal : 2 * m = q + 1) (free : QFree E V q)
    (cU : Cycle E V q U) (hU : L₁ ∪ L₂ = U) (hdisj : Disjoint L₁ L₂)
    (hc₁ : Chain E L₁ fn₁) (hc₂ : Chain E L₂ fn₂) (hm₁ : L₁.card = m) (hm₂ : L₂.card = m) :
    (∀ i < m, ∀ j < m, E (fn₁ i) (fn₂ j) = true ↔ i = m - 1 ∧ j = 0) ∧
    (∀ i < m, ∀ j < m, E (fn₂ i) (fn₁ j) = true ↔ i = m - 1 ∧ j = 0) := by
  have hL₁U : L₁ ⊆ U := hU ▸ subset_union_left
  have hL₂U : L₂ ⊆ U := hU ▸ subset_union_right
  have hL₁V : L₁ ⊆ V := hL₁U.trans cU.sub
  have hL₂V : L₂ ⊆ V := hL₂U.trans cU.sub
  have hbridge : ∀ {A B : Finset ℕ} {fa fb : ℕ → ℕ},
      A ∪ B = U → Disjoint A B → Chain E A fa → Chain E B fb → A.card = m → B.card = m →
      E (fa (m - 1)) (fb 0) = true := by
    intro A B fa fb hAB hABdisj hcA hcB hAm hBm
    have hAU : A ⊆ U := hAB ▸ subset_union_left
    have hBU : B ⊆ U := hAB ▸ subset_union_right
    have haMem : fa (m - 1) ∈ A := hcA.mem (hAm.symm ▸ (by omega))
    have hcard1 : (outN E U (fa (m - 1))).card = 1 := cU.heads (fa (m - 1)) (hAU haMem)
    obtain ⟨y, hy⟩ := card_pos.mp (by omega : 0 < (outN E U (fa (m - 1))).card)
    have hyU := (mem_outN.mp hy).1
    have hay := (mem_outN.mp hy).2
    rw [← hAB] at hyU
    rcases mem_union.mp hyU with hyA | hyB
    · obtain ⟨j, hj, rfl⟩ := hcA.index hyA
      rw [hAm] at hj
      have hstep := (hcA.edge (m - 1) (hAm.symm ▸ (by omega)) j (hAm.symm ▸ hj)).mp hay
      omega
    · obtain ⟨j, hj, rfl⟩ := hcB.index hyB
      rw [hBm] at hj
      cases j with
      | zero => exact hay
      | succ j' =>
        have hprev : E (fb j') (fb (j' + 1)) = true :=
          (hcB.edge j' (hBm.symm ▸ (by omega)) (j' + 1) (hBm.symm ▸ hj)).mpr rfl
        have hfbMem : fb j' ∈ B := hcB.mem (hBm.symm ▸ (by omega))
        have hin1 : (inN E U (fb (j' + 1))).card = 1 := cU.incoming (fb (j' + 1)) (hBU hyB)
        have heq := card_le_one.mp hin1.le
          (fa (m - 1)) (mem_inN.mpr ⟨hAU haMem, hay⟩)
          (fb j') (mem_inN.mpr ⟨hBU hfbMem, hprev⟩)
        exact (disjoint_left.mp hABdisj haMem (heq ▸ hfbMem)).elim
  have hb12 : E (fn₁ (m - 1)) (fn₂ 0) = true := hbridge hU hdisj hc₁ hc₂ hm₁ hm₂
  have hb21 : E (fn₂ (m - 1)) (fn₁ 0) = true :=
    hbridge (union_comm L₁ L₂ ▸ hU) hdisj.symm hc₂ hc₁ hm₂ hm₁
  have hiff : ∀ {A B : Finset ℕ} {fa fb : ℕ → ℕ},
      A ⊆ V → B ⊆ V → Chain E A fa → Chain E B fb → A.card = m → B.card = m →
      E (fa (m - 1)) (fb 0) = true → E (fb (m - 1)) (fa 0) = true →
      ∀ i < m, ∀ j < m, E (fa i) (fb j) = true ↔ i = m - 1 ∧ j = 0 := by
    intro A B fa fb hAV hBV hcA hcB hAm hBm hba hab i hi j hj
    constructor
    · intro hij
      by_contra hne
      have w1 : Walk E V (fa i) (fb j) 1 :=
        .step (hBV (hcB.mem (hBm.symm ▸ hj))) hij (.refl _)
      have w2 : Walk E V (fb j) (fb (m - 1)) (m - 1 - j) :=
        walk_chain_local hcB hBm hBV (by omega) (by omega)
      have w3 : Walk E V (fb (m - 1)) (fa 0) 1 :=
        .step (hAV (hcA.mem (hAm.symm ▸ (by omega)))) hab (.refl _)
      have w4 : Walk E V (fa 0) (fa i) (i - 0) :=
        walk_chain_local hcA hAm hAV (Nat.zero_le i) hi
      have w12 := walk_trans_local w1 w2
      have w123 := walk_trans_local w12 w3
      have wfull := walk_trans_local w123 w4
      exact free (fa i) _ (by omega) (by omega) wfull
    · rintro ⟨rfl, rfl⟩
      exact hba
  exact ⟨hiff hL₁V hL₂V hc₁ hc₂ hm₁ hm₂ hb12 hb21, hiff hL₂V hL₁V hc₂ hc₁ hm₂ hm₁ hb21 hb12⟩

private lemma copy_chain {E : CH.Digraph} {V L R : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (c : Copy E V L R) (hc : Chain E L f) (hm : L.card = m) :
    R.card = m ∧
    Chain E R (fun i => if hi : i < m then (c.equiv ⟨f i, hc.mem (hm.symm ▸ hi)⟩ : ℕ) else 0) := by
  classical
  let g : ℕ → ℕ := fun i => if hi : i < m then (c.equiv ⟨f i, hc.mem (hm.symm ▸ hi)⟩ : ℕ) else 0
  have hRm : R.card = m := by
    have hcard : L.card = R.card := by
      simpa only [Fintype.card_coe] using Fintype.card_congr c.equiv
    exact hcard.symm.trans hm
  have hg_val : ∀ i (hi : i < m), g i = (c.equiv ⟨f i, hc.mem (hm.symm ▸ hi)⟩ : ℕ) := by
    intro i hi; simp [g, hi]
  have hspan : (range R.card).image g = R := by
    rw [hRm]
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      rw [hg_val i (mem_range.mp hi)]
      exact (c.equiv _).property
    · intro hy
      let x := c.equiv.symm ⟨y, hy⟩
      obtain ⟨i, hi, hfi⟩ := hc.index x.property
      rw [hm] at hi
      refine mem_image.mpr ⟨i, mem_range.mpr hi, ?_⟩
      rw [hg_val i hi]
      have hx : (⟨f i, hc.mem (hm.symm ▸ hi)⟩ : ↥L) = x := Subtype.ext hfi
      rw [hx, Equiv.apply_symm_apply]
  have hinj : Set.InjOn g (range R.card) := by
    rw [hRm]
    intro i hi j hj heq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [hg_val i hi', hg_val j hj'] at heq
    have hsub := congrArg Subtype.val (c.equiv.injective (Subtype.ext heq))
    exact hc.injective (mem_coe.mpr (mem_range.mpr (hm.symm ▸ hi')))
      (mem_coe.mpr (mem_range.mpr (hm.symm ▸ hj'))) hsub
  have hedge : ∀ i < R.card, ∀ j < R.card, E (g i) (g j) = true ↔ j = i + 1 := by
    rw [hRm]
    intro i hi j hj
    rw [hg_val i hi, hg_val j hj, ← c.arcs]
    exact hc.edge i (hm.symm ▸ hi) j (hm.symm ▸ hj)
  exact ⟨hRm, ⟨hspan, hinj, hedge⟩⟩

private def copy_symm {E : CH.Digraph} {V L R : Finset ℕ} (c : Copy E V L R) :
    Copy E V R L where
  equiv := c.equiv.symm
  arcs := fun i j => by simpa using (c.arcs (c.equiv.symm i) (c.equiv.symm j)).symm
  contacts := fun w hw i => by
    have h := c.contacts w (by rwa [union_comm]) (c.equiv.symm i)
    simpa using And.intro h.1.symm h.2.symm

/-- **Main Capstone Bridge Theorem:**
From two consecutive `FlatExchangeTriangle.Packet` and `Marked` steps `(A, B, C)` and `(B, C, D)`
on a `QFree E V q` carrier (`3 ≤ q`), there exist petal enumerations `f, g, h` forming a complete
`ThreePetalNativeMerge.ThreePetal q (B \ C).card E V (B \ C) (A \ B) (B ∩ C) (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f g h`. -/
theorem of_packets {q : ℕ} {E : CH.Digraph} {V A B C D : Finset ℕ}
    (hq : 3 ≤ q) (free : QFree E V q)
    (ca : Cycle E V q A) (cb : Cycle E V q B) (cc : Cycle E V q C) (cd : Cycle E V q D)
    (first : Packet E V A B C) (second : Packet E V B C D)
    (one : Marked E A B C) (two : Marked E B C D) :
    ∃ f g h : ℕ → ℕ,
      ThreePetal q (B \ C).card E V (B \ C) (A \ B) (B ∩ C)
        (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f g h := by
  classical
  let P := B \ C
  let Q := A \ B
  let H := B ∩ C
  let W := V \ ((P ∪ Q) ∪ H)
  let m := P.card
  have hret := bank_return free ca cb cc cd first second one two
  have hCB : C \ B = Q := hret.1
  have hPQ : Disjoint P Q := by
    rw [disjoint_left]
    intro x hxP hxQ
    exact (mem_sdiff.mp hxQ).2 (mem_sdiff.mp hxP).1
  have hPH : Disjoint P H := by
    rw [disjoint_left]
    intro x hxP hxH
    exact (mem_sdiff.mp hxP).2 (mem_inter.mp hxH).2
  have hQH : Disjoint Q H := by
    rw [disjoint_left]
    intro x hxQ hxH
    exact (mem_sdiff.mp hxQ).2 (mem_inter.mp hxH).1
  have hPQH_sub : (P ∪ Q) ∪ H ⊆ V := by
    refine union_subset (union_subset ?_ ?_) ?_
    · exact sdiff_subset.trans cb.sub
    · exact sdiff_subset.trans ca.sub
    · exact inter_subset_left.trans cb.sub
  have hcover : ((P ∪ Q) ∪ H) ∪ W = V := union_sdiff_of_subset hPQH_sub
  have hPW : Disjoint P W := disjoint_sdiff_self_right.mono_left (subset_union_left.trans subset_union_left)
  have hQW : Disjoint Q W := disjoint_sdiff_self_right.mono_left (subset_union_right.trans subset_union_left)
  have hHW : Disjoint H W := disjoint_sdiff_self_right.mono_left subset_union_right
  obtain ⟨f, hf⟩ := first.leftPath
  obtain ⟨cPQ⟩ := first.copy
  have hHP_copy : Nonempty (Copy E V H P) := by
    dsimp only [H, P]; rw [second.overlap]; exact second.copy
  obtain ⟨cHP⟩ := hHP_copy
  let cPH : Copy E V P H := copy_symm cHP
  have hQres := copy_chain cPQ hf rfl
  have hHres := copy_chain cPH hf rfl
  let g : ℕ → ℕ := fun i => if hi : i < m then (cPQ.equiv ⟨f i, hf.mem hi⟩ : ℕ) else 0
  let h : ℕ → ℕ := fun i => if hi : i < m then (cPH.equiv ⟨f i, hf.mem hi⟩ : ℕ) else 0
  have hQcard : Q.card = m := hQres.1
  have hHcard : H.card = m := hHres.1
  have hqChain : Chain E Q g := hQres.2
  have hhChain : Chain E H h := hHres.2
  have hPUH : P ∪ H = B := sdiff_union_inter B C
  have hPUQ : P ∪ Q = A := by
    rw [show P = A ∩ B from first.overlap.symm, union_comm]
    exact sdiff_union_inter A B
  have hQUH : Q ∪ H = C := by
    rw [← hCB, show H = C ∩ B from inter_comm B C]
    exact sdiff_union_inter C B
  have hbal : 2 * m = q + 1 := by
    have hBcard : B.card = P.card + H.card := by
      rw [← hPUH, card_union_of_disjoint hPH]
    rw [cb.size, hHcard] at hBcard
    dsimp only [m]
    omega
  have hm : 2 ≤ m := by omega
  have hAB := cycle_two_chains_bridges hm hbal free ca hPUQ hPQ hf hqChain rfl hQcard
  have hBC := cycle_two_chains_bridges hm hbal free cb hPUH hPH hf hhChain rfl hHcard
  have hCA := cycle_two_chains_bridges hm hbal free cc hQUH hQH hqChain hhChain hQcard hHcard
  have hout_in : (∀ i < m, ∀ w ∈ W, E (f i) w = E (g i) w ∧ E (g i) w = E (h i) w) ∧
      (∀ i < m, ∀ w ∈ W, E w (f i) = E w (g i) ∧ E w (g i) = E w (h i)) := by
    have hcontact_PQ : ∀ i < m, ∀ w ∈ W, E w (f i) = E w (g i) ∧ E (f i) w = E (g i) w := by
      intro i hi w hw
      have hwV : w ∈ V := (mem_sdiff.mp hw).1
      have hwNot : w ∉ (P ∪ Q) ∪ H := (mem_sdiff.mp hw).2
      have hwPQ : w ∈ V \ (P ∪ Q) := mem_sdiff.mpr ⟨hwV, fun h1 => hwNot (mem_union_left H h1)⟩
      have hc := cPQ.contacts w hwPQ ⟨f i, hf.mem hi⟩
      simpa only [g, dite_eq_left hi] using hc
    have hcontact_PH : ∀ i < m, ∀ w ∈ W, E w (f i) = E w (h i) ∧ E (f i) w = E (h i) w := by
      intro i hi w hw
      have hwV : w ∈ V := (mem_sdiff.mp hw).1
      have hwNot : w ∉ (P ∪ Q) ∪ H := (mem_sdiff.mp hw).2
      have hwPH : w ∈ V \ (P ∪ H) := mem_sdiff.mpr ⟨hwV, fun h1 => by
        rcases mem_union.mp h1 with hP | hH
        · exact hwNot (mem_union_left H (mem_union_left Q hP))
        · exact hwNot (mem_union_right (P ∪ Q) hH)⟩
      have hc := cPH.contacts w hwPH ⟨f i, hf.mem hi⟩
      simpa only [h, dite_eq_left hi] using hc
    refine ⟨fun i hi w hw => ?_, fun i hi w hw => ?_⟩
    · have h1 := (hcontact_PQ i hi w hw).2
      have h2 := (hcontact_PH i hi w hw).2
      exact ⟨h1, h1.symm.trans h2⟩
    · have h1 := (hcontact_PQ i hi w hw).1
      have h2 := (hcontact_PH i hi w hw).1
      exact ⟨h1, h1.symm.trans h2⟩
  exact ⟨f, g, h,
    { hm := hm
      bal := hbal
      cover := hcover
      disjPQ := hPQ
      disjPH := hPH
      disjQH := hQH
      disjPW := hPW
      disjQW := hQW
      disjHW := hHW
      pChain := hf
      qChain := hqChain
      hChain := hhChain
      pCard := rfl
      qCard := hQcard
      hCard := hHcard
      pqArc := hAB.1
      qpArc := hAB.2
      phArc := hBC.1
      hpArc := hBC.2
      qhArc := hCA.1
      hqArc := hCA.2
      outW := hout_in.1
      inW := hout_in.2 }⟩

private lemma walk_sub_digraph {E D : CH.Digraph} {V : Finset ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true) {a b k : ℕ} (w : Walk E V a b k) :
    Walk D V a b k := by
  induction w with
  | refl => exact .refl _
  | step hv hed _ ih => exact .step hv (hsub _ _ hed) ih

private lemma qfree_sub_digraph {q : ℕ} {E D : CH.Digraph} {V : Finset ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true) (freeD : QFree D V q) : QFree E V q :=
  fun a k hk1 hk2 w => freeD a k hk1 hk2 (walk_sub_digraph hsub w)

/-- **Direct Capstone Module-Flower Kill (`ForwardMerge.NativeMergePays`):**
on ANY `FlatExchangeTriangle.Packet` pair `(A, B, C), (B, C, D)` of a subgraph `E ⊆ D`
(`3 ≤ q`, `QFree D V q`, `SmallerSmallRow q V.card`, `¬SmallRow q E V`), the petals CANNOT
form a module (nor even satisfy uniform exterior entry on `j < m - 1`)! -/
theorem of_packets_no_module {q : ℕ} {D E : CH.Digraph} {V A B C D' : Finset ℕ}
    (hq : 3 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card) (bad : ¬SmallRow q E V)
    (ca : Cycle E V q A) (cb : Cycle E V q B) (cc : Cycle E V q C) (cd : Cycle E V q D')
    (first : Packet E V A B C) (second : Packet E V B C D')
    (one : Marked E A B C) (two : Marked E B C D')
    (huni : ∀ x ∈ B \ C, ∀ y ∈ B \ C, ∀ u ∈ V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C)),
      E x u = true → E y u = true) : False := by
  have freeE : QFree E V q := qfree_sub_digraph hsub freeD
  obtain ⟨f, g, h, F⟩ := of_packets hq freeE ca cb cc cd first second one two
  have hmerge : NativeMergePays q D V := F.no_module_native_merge hsub freeE small bad
    (fun j hj u hu r hr => huni (f j) (F.fMem (by omega)) (f r) (F.fMem hr) u
      (mem_outN.mp hu).1 (mem_outN.mp hu).2)
  exact ForwardMerge.no_native_merge (by omega) freeD small hmerge

/-- **Direct Capstone All-Odd-`q` Non-Uniform Exit Arc Criticality:**
on ANY `FlatExchangeTriangle.Packet` pair of `E ⊆ D` (`3 ≤ q`), deleting all `W → W` arcs
entering non-uniform exit vertices unconditionally restores `SmallRow q _ V`! -/
theorem of_packets_smallRow_without_nonuniform_exit {q : ℕ} {D E : CH.Digraph} {V A B C D' : Finset ℕ}
    (hq : 3 ≤ q) (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V q) (small : SmallerSmallRow q V.card)
    (ca : Cycle E V q A) (cb : Cycle E V q B) (cc : Cycle E V q C) (cd : Cycle E V q D')
    (first : Packet E V A B C) (second : Packet E V B C D')
    (one : Marked E A B C) (two : Marked E B C D') :
    ∃ f g h : ℕ → ℕ, ∃ F : ThreePetal q (B \ C).card E V (B \ C) (A \ B) (B ∩ C)
        (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f g h,
      SmallRow q F.withoutNonuniformExitWArcs V := by
  have freeE : QFree E V q := qfree_sub_digraph hsub freeD
  obtain ⟨f, g, h, F⟩ := of_packets hq freeE ca cb cc cd first second one two
  exact ⟨f, g, h, F, F.smallRow_without_nonuniform_exit_W_arcs hsub freeD small⟩

/-- **Direct Capstone Bridge-Critical `SmallRow` (`q = 3`):**
on ANY `q = 3` `FlatExchangeTriangle.Packet` pair of `E ⊆ D`, deleting ONLY the asymmetric
bridge arcs `(U₀ \ U₁) → (V₁ \ V₀)` inside `W` unconditionally restores `SmallRow 3 _ V`! -/
theorem of_packets_q3_smallRow_without_bridges {D E : CH.Digraph} {V A B C D' : Finset ℕ}
    (hsub : ∀ u v, E u v = true → D u v = true)
    (freeD : QFree D V 3) (small : SmallerSmallRow 3 V.card)
    (ca : Cycle E V 3 A) (cb : Cycle E V 3 B) (cc : Cycle E V 3 C) (cd : Cycle E V 3 D')
    (first : Packet E V A B C) (second : Packet E V B C D')
    (one : Marked E A B C) (two : Marked E B C D') :
    ∃ f : ℕ → ℕ,
      Chain E (B \ C) f ∧
      SmallRow 3 (ThreePetal.withoutAsymBridges E (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f) V := by
  have freeE : QFree E V 3 := qfree_sub_digraph hsub freeD
  obtain ⟨f, g, h, F⟩ := of_packets (by decide : 3 ≤ 3) freeE ca cb cc cd first second one two
  have hm2 : (B \ C).card = 2 := by have := F.bal; omega
  have F32 : ThreePetal 3 2 E V (B \ C) (A \ B) (B ∩ C)
      (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f g h := hm2 ▸ F
  exact ⟨f, F32.pChain, F32.q3_smallRow_without_bridges hsub freeD small⟩

/-- Convert `ThreePetalNativeMerge.ThreePetal` to `ThreePetalAsymmetry.ThreePetal` (identical fields). -/
theorem toAsymmetry {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) :
    ThreePetalAsymmetry.ThreePetal q m E V P Q H W f g h where
  hm := F.hm
  bal := F.bal
  cover := F.cover
  disjPQ := F.disjPQ
  disjPH := F.disjPH
  disjQH := F.disjQH
  disjPW := F.disjPW
  disjQW := F.disjQW
  disjHW := F.disjHW
  pChain := F.pChain
  qChain := F.qChain
  hChain := F.hChain
  pCard := F.pCard
  qCard := F.qCard
  hCard := F.hCard
  pqArc := F.pqArc
  qpArc := F.qpArc
  phArc := F.phArc
  hpArc := F.hpArc
  qhArc := F.qhArc
  hqArc := F.hqArc
  outW := F.outW
  inW := F.inW

/-- `P ↔ H` symmetrization on `U₁ = (P ∪ H) ∪ W` (extended symmetrically to `Q` so `hp_sym` holds
on all three petals `f, g, h`). Any flat column dual `p` on `U₁` averages to a flat symmetric
column dual `symU1 F p` with `symU1 F p (g i) = symU1 F p (f i)` and `symU1 F p (h i) = symU1 F p (f i)`. -/
noncomputable def symU1 {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) (p : ℕ → ℝ) (u : ℕ) : ℝ := by
  classical
  exact if hP : u ∈ P then
    let i := (F.pChain.index hP).choose
    (p (f i) + p (h i)) / 2
  else if hQ : u ∈ Q then
    let i := (F.qChain.index hQ).choose
    (p (f i) + p (h i)) / 2
  else if hH : u ∈ H then
    let i := (F.hChain.index hH).choose
    (p (f i) + p (h i)) / 2
  else
    p u

private lemma symU1_f {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) (p : ℕ → ℝ) {i : ℕ} (hi : i < m) :
    symU1 F p (f i) = (p (f i) + p (h i)) / 2 := by
  classical
  have hP : f i ∈ P := F.fMem hi
  simp only [symU1, dite_eq_left hP]
  have hspec := (F.pChain.index hP).choose_spec
  have heq : (F.pChain.index hP).choose = i :=
    F.pChain.injective (mem_coe.mpr (mem_range.mpr hspec.1))
      (mem_coe.mpr (mem_range.mpr (F.pCard.symm ▸ hi))) hspec.2
  rw [heq]

private lemma symU1_g {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) (p : ℕ → ℝ) {i : ℕ} (hi : i < m) :
    symU1 F p (g i) = (p (f i) + p (h i)) / 2 := by
  classical
  have hQ : g i ∈ Q := F.gMem hi
  have hnotP : g i ∉ P := disjoint_right.mp F.disjPQ hQ
  simp only [symU1, dite_eq_right hnotP, dite_eq_left hQ]
  have hspec := (F.qChain.index hQ).choose_spec
  have heq : (F.qChain.index hQ).choose = i :=
    F.qChain.injective (mem_coe.mpr (mem_range.mpr hspec.1))
      (mem_coe.mpr (mem_range.mpr (F.qCard.symm ▸ hi))) hspec.2
  rw [heq]

private lemma symU1_h {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) (p : ℕ → ℝ) {i : ℕ} (hi : i < m) :
    symU1 F p (h i) = (p (f i) + p (h i)) / 2 := by
  classical
  have hH : h i ∈ H := F.hMem hi
  have hnotP : h i ∉ P := disjoint_right.mp F.disjPH hH
  have hnotQ : h i ∉ Q := disjoint_right.mp F.disjQH hH
  simp only [symU1, dite_eq_right hnotP, dite_eq_right hnotQ, dite_eq_left hH]
  have hspec := (F.hChain.index hH).choose_spec
  have heq : (F.hChain.index hH).choose = i :=
    F.hChain.injective (mem_coe.mpr (mem_range.mpr hspec.1))
      (mem_coe.mpr (mem_range.mpr (F.hCard.symm ▸ hi))) hspec.2
  rw [heq]

private lemma symU1_W {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) (p : ℕ → ℝ) {u : ℕ} (hu : u ∈ W) :
    symU1 F p u = p u := by
  classical
  have hnotP : u ∉ P := disjoint_right.mp F.disjPW hu
  have hnotQ : u ∉ Q := disjoint_right.mp F.disjQW hu
  have hnotH : u ∉ H := disjoint_right.mp F.disjHW hu
  simp only [symU1, dite_eq_right hnotP, dite_eq_right hnotQ, dite_eq_right hnotH]

private lemma sum_petal_R {E : CH.Digraph} {L : Finset ℕ} {fn : ℕ → ℕ} {m : ℕ}
    (hc : Chain E L fn) (hcard : L.card = m) (φ : ℕ → ℝ) :
    ∑ u ∈ L, φ u = ∑ i ∈ range m, φ (fn i) := by
  conv_lhs => rw [← hc.span, sum_image hc.injective, hcard]

private lemma symU1_flat_col {q m : ℕ} {E : CH.Digraph} {V P Q H W : Finset ℕ} {f g h : ℕ → ℕ}
    (F : ThreePetal q m E V P Q H W f g h) {p : ℕ → ℝ}
    (hpos : ∀ u ∈ (P ∪ H) ∪ W, 0 < p u)
    (hmass : realMass ((P ∪ H) ∪ W) p = 1)
    (hcol : ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) p u = 1) :
    (∀ i < m, symU1 F p (g i) = symU1 F p (f i) ∧ symU1 F p (h i) = symU1 F p (f i)) ∧
    (∀ u ∈ (P ∪ H) ∪ W, 0 < symU1 F p u) ∧
    realMass ((P ∪ H) ∪ W) (symU1 F p) = 1 ∧
    ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) (symU1 F p) u = 1 := by
  have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
  have hU1_split : ∀ φ : ℕ → ℝ, ∑ u ∈ (P ∪ H) ∪ W, φ u = (∑ u ∈ P, φ u) + (∑ u ∈ H, φ u) + (∑ u ∈ W, φ u) := by
    intro φ; simp only [sum_union dPHW, sum_union F.disjPH]
  have hsym : ∀ i < m, symU1 F p (g i) = symU1 F p (f i) ∧ symU1 F p (h i) = symU1 F p (f i) := by
    intro i hi; rw [symU1_f F p hi, symU1_g F p hi, symU1_h F p hi]; exact ⟨rfl, rfl⟩
  have hposS : ∀ u ∈ (P ∪ H) ∪ W, 0 < symU1 F p u := by
    intro u hu
    rcases mem_union.mp hu with hPH | huW
    · rcases mem_union.mp hPH with huP | huH
      · obtain ⟨i, hi, rfl⟩ := F.pChain.index huP
        rw [F.pCard] at hi; rw [symU1_f F p hi]
        linarith [hpos _ (mem_union_left _ (mem_union_left _ (F.fMem hi))),
          hpos _ (mem_union_left _ (mem_union_right _ (F.hMem hi)))]
      · obtain ⟨i, hi, rfl⟩ := F.hChain.index huH
        rw [F.hCard] at hi; rw [symU1_h F p hi]
        linarith [hpos _ (mem_union_left _ (mem_union_left _ (F.fMem hi))),
          hpos _ (mem_union_left _ (mem_union_right _ (F.hMem hi)))]
    · rw [symU1_W F p huW]; exact hpos u (mem_union_right _ huW)
  have hmassS : realMass ((P ∪ H) ∪ W) (symU1 F p) = 1 := by
    rw [realMass, hU1_split]
    rw [realMass, hU1_split] at hmass
    have sP : ∑ u ∈ P, symU1 F p u = ((∑ u ∈ P, p u) + (∑ u ∈ H, p u)) / 2 := by
      rw [sum_petal_R F.pChain F.pCard, sum_petal_R F.pChain F.pCard, sum_petal_R F.hChain F.hCard,
        ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i hi => symU1_f F p (mem_range.mp hi)
    have sH : ∑ u ∈ H, symU1 F p u = ((∑ u ∈ P, p u) + (∑ u ∈ H, p u)) / 2 := by
      rw [sum_petal_R F.hChain F.hCard, sum_petal_R F.pChain F.pCard, sum_petal_R F.hChain F.hCard,
        ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun i hi => symU1_h F p (mem_range.mp hi)
    have sW : ∑ u ∈ W, symU1 F p u = ∑ u ∈ W, p u := sum_congr rfl fun u hu => symU1_W F p hu
    rw [sP, sH, sW]; linarith
  have hcol_avg : ∀ u ∈ (P ∪ H) ∪ W, realCol q E ((P ∪ H) ∪ W) (symU1 F p) u = 1 := by
    have hinW_sym : ∀ u, realInW E W (symU1 F p) u = realInW E W p u := fun u =>
      sum_congr rfl fun w hw => by rw [symU1_W F p hw]
    have hP_in_f : ∀ i < m, realInW E P (symU1 F p) (f i) + realInW E H (symU1 F p) (f i) =
        ((realInW E P p (f i) + realInW E H p (f i)) + (realInW E P p (h i) + realInW E H p (h i))) / 2 := by
      intro i hi
      simp only [realInW, sum_petal_R F.pChain F.pCard, sum_petal_R F.hChain F.hCard]
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_div]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [symU1_f F p hj', symU1_h F p hj']
      have epp : E (f j) (f i) = E (h j) (h i) := by
        apply Bool.eq_iff_iff.mpr
        rw [F.pChain.edge j (F.pCard.symm ▸ hj') i (F.pCard.symm ▸ hi),
          F.hChain.edge j (F.hCard.symm ▸ hj') i (F.hCard.symm ▸ hi)]
      have ehp : E (h j) (f i) = E (f j) (h i) := by
        apply Bool.eq_iff_iff.mpr
        rw [F.hpArc j hj' i hi, F.phArc j hj' i hi]
      rw [← epp, ← ehp]
      split_ifs <;> ring
    have hP_in_h : ∀ i < m, realInW E P (symU1 F p) (h i) + realInW E H (symU1 F p) (h i) =
        realInW E P (symU1 F p) (f i) + realInW E H (symU1 F p) (f i) := by
      intro i hi
      simp only [realInW, sum_petal_R F.pChain F.pCard, sum_petal_R F.hChain F.hCard]
      rw [← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      rw [symU1_f F p hj', symU1_h F p hj']
      have epp : E (f j) (f i) = E (h j) (h i) := by
        apply Bool.eq_iff_iff.mpr
        rw [F.pChain.edge j (F.pCard.symm ▸ hj') i (F.pCard.symm ▸ hi),
          F.hChain.edge j (F.hCard.symm ▸ hj') i (F.hCard.symm ▸ hi)]
      have ehp : E (h j) (f i) = E (f j) (h i) := by
        apply Bool.eq_iff_iff.mpr
        rw [F.hpArc j hj' i hi, F.phArc j hj' i hi]
      rw [← epp, ← ehp]
      split_ifs <;> ring
    intro u hu
    rcases mem_union.mp hu with hPH | huW
    · rcases mem_union.mp hPH with huP | huH
      · obtain ⟨i, hi, rfl⟩ := F.pChain.index huP
        rw [F.pCard] at hi
        have hcf := hcol (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
        have hch := hcol (h i) (mem_union_left _ (mem_union_right _ (F.hMem hi)))
        rw [realCol, realInW, hU1_split] at hcf hch ⊢
        change p (f i) + (q : ℝ) * (realInW E P p (f i) + realInW E H p (f i) + realInW E W p (f i)) = 1 at hcf
        change p (h i) + (q : ℝ) * (realInW E P p (h i) + realInW E H p (h i) + realInW E W p (h i)) = 1 at hch
        change symU1 F p (f i) + (q : ℝ) * (realInW E P (symU1 F p) (f i) + realInW E H (symU1 F p) (f i) +
          realInW E W (symU1 F p) (f i)) = 1
        have hW_eq : realInW E W p (h i) = realInW E W p (f i) :=
          sum_congr rfl fun w hw => by rw [← (F.inW i hi w hw).2, ← (F.inW i hi w hw).1]
        rw [symU1_f F p hi, hP_in_f i hi, hinW_sym]
        rw [hW_eq] at hch
        linarith
      · obtain ⟨i, hi, rfl⟩ := F.hChain.index huH
        rw [F.hCard] at hi
        have hcf := hcol (f i) (mem_union_left _ (mem_union_left _ (F.fMem hi)))
        have hch := hcol (h i) (mem_union_left _ (mem_union_right _ (F.hMem hi)))
        rw [realCol, realInW, hU1_split] at hcf hch ⊢
        change p (f i) + (q : ℝ) * (realInW E P p (f i) + realInW E H p (f i) + realInW E W p (f i)) = 1 at hcf
        change p (h i) + (q : ℝ) * (realInW E P p (h i) + realInW E H p (h i) + realInW E W p (h i)) = 1 at hch
        change symU1 F p (h i) + (q : ℝ) * (realInW E P (symU1 F p) (h i) + realInW E H (symU1 F p) (h i) +
          realInW E W (symU1 F p) (h i)) = 1
        have hW_eq : realInW E W p (h i) = realInW E W p (f i) :=
          sum_congr rfl fun w hw => by rw [← (F.inW i hi w hw).2, ← (F.inW i hi w hw).1]
        rw [symU1_h F p hi, hP_in_h i hi, hP_in_f i hi, hinW_sym, hW_eq]
        rw [hW_eq] at hch
        linarith
    · have hcw := hcol u (mem_union_right _ huW)
      rw [realCol, realInW, hU1_split] at hcw ⊢
      change p u + (q : ℝ) * (realInW E P p u + realInW E H p u + realInW E W p u) = 1 at hcw
      change symU1 F p u + (q : ℝ) * (realInW E P (symU1 F p) u + realInW E H (symU1 F p) u +
        realInW E W (symU1 F p) u) = 1
      have hPH_eq : realInW E P (symU1 F p) u + realInW E H (symU1 F p) u =
          realInW E P p u + realInW E H p u := by
        simp only [realInW, sum_petal_R F.pChain F.pCard, sum_petal_R F.hChain F.hCard]
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        have hi' := mem_range.mp hi
        rw [symU1_f F p hi', symU1_h F p hi', ← (F.outW i hi' u huW).2, ← (F.outW i hi' u huW).1]
        split_ifs <;> ring
      rw [symU1_W F p huW, hPH_eq, hinW_sym]
      exact hcw
  exact ⟨hsym, hposS, hmassS, hcol_avg⟩

/-- **Direct Capstone `q = 3` `ℝ`-Valued `U₁`-Flat Ratio Squeeze (NO `Sat`, NO `hp_sym`!):**
consumes `Capstone.lean`'s `FlatExchangeTriangle.Packet` pair, rational row equalizer `(w, c)`
on `V` (`c > 1`), and arbitrary `ℝ`-valued flat column dual `pU` on `U₁ = V \ (A \ B)` (`repairRaw`),
producing BOTH `9 * symU1 F pU (f 0) < 7 * symU1 F pU (f 1)` AND an explicit `v₁`-only vertex
`v ∈ W` (`E v (f 1) = true ∧ E v (f 0) = false`)! -/
theorem of_packets_q3_real_column_squeeze {E : CH.Digraph} {V A B C D' : Finset ℕ}
    (freeE : QFree E V 3) (small : SmallerSmallRow 3 V.card)
    (ca : Cycle E V 3 A) (cb : Cycle E V 3 B) (cc : Cycle E V 3 C) (cd : Cycle E V 3 D')
    (first : Packet E V A B C) (second : Packet E V B C D')
    (one : Marked E A B C) (two : Marked E B C D')
    {w : ℕ → ℚ} {c : ℚ} (hwpos : ∀ u ∈ V, 0 < w u) (hwmass : mass V w = 1) (hhigh : 1 < c)
    (hwrow : ∀ u ∈ V, WeightedSD.row 3 E V w u = c)
    {pU : ℕ → ℝ} (hpU_pos : ∀ u ∈ V \ (A \ B), 0 < pU u)
    (hpU_mass : realMass (V \ (A \ B)) pU = 1)
    (hpU_col : ∀ u ∈ V \ (A \ B), realCol 3 E (V \ (A \ B)) pU u = 1) :
    ∃ f g h : ℕ → ℕ, ∃ F : ThreePetal 3 2 E V (B \ C) (A \ B) (B ∩ C)
        (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f g h,
      9 * symU1 F pU (f 0) < 7 * symU1 F pU (f 1) ∧
      ∃ v ∈ V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C)), E v (f 1) = true ∧ E v (f 0) = false := by
  classical
  obtain ⟨f, g, h, F0⟩ := of_packets (by decide : 3 ≤ 3) freeE ca cb cc cd first second one two
  have hm2 : (B \ C).card = 2 := by have := F0.bal; omega
  have F : ThreePetal 3 2 E V (B \ C) (A \ B) (B ∩ C)
      (V \ (((B \ C) ∪ (A \ B)) ∪ (B ∩ C))) f g h := hm2 ▸ F0
  let P := B \ C
  let Q := A \ B
  let H := B ∩ C
  let W := V \ ((P ∪ Q) ∪ H)
  have hU1_eq : (P ∪ H) ∪ W = V \ Q := by
    have hPQH : ((P ∪ Q) ∪ H) ∪ W = V := F.cover
    ext u
    simp only [mem_union, mem_sdiff]
    constructor
    · rintro ((huP | huH) | huW)
      · exact ⟨F.subP huP, disjoint_left.mp F.disjPQ huP⟩
      · exact ⟨F.subH huH, disjoint_right.mp F.disjQH huH⟩
      · exact ⟨F.subW huW, disjoint_right.mp F.disjQW huW⟩
    · rintro ⟨huV, huQ⟩
      rw [← hPQH] at huV
      simp only [mem_union] at huV
      tauto
  rw [← hU1_eq] at hpU_pos hpU_mass hpU_col
  obtain ⟨hsymP, hposS, hmassS, hcolS⟩ := symU1_flat_col F hpU_pos hpU_mass hpU_col
  have hwstrict : ∀ u ∈ V, mass V w < WeightedSD.row 3 E V w u := fun u hu => by
    rw [hwmass, hwrow u hu]; exact hhigh
  have hwin := F.q3_petal_ratio_window freeE small
    (fun i hi => F.symWeight_sym w hi) (F.symWeight_pos hwpos) (F.symWeight_row_strict hwstrict)
  have hratioQ : 2 * (w (f 0) + w (g 0) + w (h 0)) < 3 * (w (f 1) + w (g 1) + w (h 1)) := by
    simpa only [F.symWeight_f w (by omega : 0 < 2), F.symWeight_f w (by omega : 1 < 2)] using hwin.1
  have hratioR : 2 * ((w (f 0) : ℝ) + (w (g 0) : ℝ) + (w (h 0) : ℝ)) <
      3 * ((w (f 1) : ℝ) + (w (g 1) : ℝ) + (w (h 1) : ℝ)) := by exact_mod_cast hratioQ
  have hxR_mass : realMass V (fun u => (w u : ℝ)) = 1 := by
    rw [realMass_rat, hwmass]; norm_num
  have hxR_row : ∀ u ∈ V, realRow 3 E V (fun u => (w u : ℝ)) u = (c : ℝ) := fun u hu => by
    rw [realRow_rat, hwrow u hu]
  have hsur := (toAsymmetry F).three_petal_exact_primal_surplus hsymP hmassS hcolS hxR_mass hxR_row
  dsimp only at hsur
  have herase : (range 2).erase 0 = {1} := by decide
  rw [herase, sum_singleton] at hsur
  norm_num at hsur
  let X0 : ℝ := (w (f 0) : ℝ) + (w (g 0) : ℝ) + (w (h 0) : ℝ)
  let X1 : ℝ := (w (f 1) : ℝ) + (w (g 1) : ℝ) + (w (h 1) : ℝ)
  have hX0_pos : 0 < X0 := by
    have h1 : (0 : ℝ) < (w (f 0) : ℝ) := by exact_mod_cast hwpos _ (F.subP (F.fMem (by omega)))
    have h2 : (0 : ℝ) < (w (g 0) : ℝ) := by exact_mod_cast hwpos _ (F.subQ (F.gMem (by omega)))
    have h3 : (0 : ℝ) < (w (h 0) : ℝ) := by exact_mod_cast hwpos _ (F.subH (F.hMem (by omega)))
    dsimp only [X0]; linarith
  have hX1_pos : 0 < X1 := by
    have h1 : (0 : ℝ) < (w (f 1) : ℝ) := by exact_mod_cast hwpos _ (F.subP (F.fMem (by omega)))
    have h2 : (0 : ℝ) < (w (g 1) : ℝ) := by exact_mod_cast hwpos _ (F.subQ (F.gMem (by omega)))
    have h3 : (0 : ℝ) < (w (h 1) : ℝ) := by exact_mod_cast hwpos _ (F.subH (F.hMem (by omega)))
    dsimp only [X1]; linarith
  have hc_high : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hhigh
  have hsur_pos : 0 < X0 * (3 * symU1 F pU (f 1) - symU1 F pU (f 0)) -
      X1 * (symU1 F pU (f 1) + 3 * symU1 F pU (f 0)) := by
    change 3 * ((c : ℝ) - 1) = X0 * (3 * symU1 F pU (f 1) - symU1 F pU (f 0)) -
      X1 * (symU1 F pU (f 1) + 3 * symU1 F pU (f 0)) at hsur
    linarith
  have hp0 : 0 < symU1 F pU (f 0) := hposS _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  have hp1 : 0 < symU1 F pU (f 1) := hposS _ (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
  have hpos_coeff : 0 < 3 * symU1 F pU (f 1) - symU1 F pU (f 0) := by
    by_contra! hle
    have h1 : X0 * (3 * symU1 F pU (f 1) - symU1 F pU (f 0)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX0_pos.le hle
    have h2 : 0 < X1 * (symU1 F pU (f 1) + 3 * symU1 F pU (f 0)) := mul_pos hX1_pos (by linarith)
    linarith
  have h97 : 9 * symU1 F pU (f 0) < 7 * symU1 F pU (f 1) := by
    have h1 : 2 * X0 * (3 * symU1 F pU (f 1) - symU1 F pU (f 0)) <
        3 * X1 * (3 * symU1 F pU (f 1) - symU1 F pU (f 0)) :=
      mul_lt_mul_of_pos_right hratioR hpos_coeff
    have h2 : 2 * X1 * (symU1 F pU (f 1) + 3 * symU1 F pU (f 0)) <
        2 * X0 * (3 * symU1 F pU (f 1) - symU1 F pU (f 0)) := by linarith
    have h3 : 0 < X1 * (7 * symU1 F pU (f 1) - 9 * symU1 F pU (f 0)) := by linarith
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hX1_pos.le (by linarith : 7 * symU1 F pU (f 1) - 9 * symU1 F pU (f 0) ≤ 0)
    linarith
  have hv1 : ∃ v ∈ W, E v (f 1) = true ∧ E v (f 0) = false := by
    by_contra! hno
    have himp : ∀ v ∈ W, E v (f 1) = true → E v (f 0) = true := by
      intro v hv h1
      cases h0 : E v (f 0)
      · exact (hno v hv h1 h0).elim
      · rfl
    have dPHW : Disjoint (P ∪ H) W := disjoint_union_left.mpr ⟨F.disjPW, F.disjHW⟩
    have dPH : Disjoint P H := F.disjPH
    have hU1_split : ∀ φ : ℕ → ℝ, ∑ u ∈ (P ∪ H) ∪ W, φ u = (∑ u ∈ P, φ u) + (∑ u ∈ H, φ u) + (∑ u ∈ W, φ u) := by
      intro φ; rw [sum_union dPHW, sum_union dPH]
    have hc0 : realCol 3 E ((P ∪ H) ∪ W) (symU1 F pU) (f 0) = 1 :=
      hcolS (f 0) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    have hc1 : realCol 3 E ((P ∪ H) ∪ W) (symU1 F pU) (f 1) = 1 :=
      hcolS (f 1) (mem_union_left _ (mem_union_left _ (F.fMem (by omega))))
    rw [realCol, realInW, hU1_split] at hc0 hc1
    have hP0 : realInW E P (symU1 F pU) (f 0) = 0 := by
      rw [realInW, sum_petal_R F.pChain F.pCard, sum_range_succ, sum_range_one]
      have a1 : E (f 0) (f 0) = false := by
        cases h' : E (f 0) (f 0); · rfl
        · have := (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      have a2 : E (f 1) (f 0) = false := by
        cases h' : E (f 1) (f 0); · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 0 (F.pCard.symm ▸ (by omega))).mp h'; omega
      simp [a1, a2]
    have hH0 : realInW E H (symU1 F pU) (f 0) = symU1 F pU (f 1) := by
      rw [realInW, sum_petal_R F.hChain F.hCard, sum_range_succ, sum_range_one]
      have a1 : E (h 0) (f 0) = false := by
        cases h' : E (h 0) (f 0); · rfl
        · have := ((F.hpArc 0 (by omega) 0 (by omega)).mp h').1; omega
      have a2 : E (h 1) (f 0) = true := (F.hpArc 1 (by omega) 0 (by omega)).mpr ⟨rfl, rfl⟩
      simp only [a1, a2, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact (hsymP 1 (by omega)).2
    have hP1 : realInW E P (symU1 F pU) (f 1) = symU1 F pU (f 0) := by
      rw [realInW, sum_petal_R F.pChain F.pCard, sum_range_succ, sum_range_one]
      have a1 : E (f 0) (f 1) = true :=
        (F.pChain.edge 0 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mpr rfl
      have a2 : E (f 1) (f 1) = false := by
        cases h' : E (f 1) (f 1); · rfl
        · have := (F.pChain.edge 1 (F.pCard.symm ▸ (by omega)) 1 (F.pCard.symm ▸ (by omega))).mp h'; omega
      simp [a1, a2]
    have hH1 : realInW E H (symU1 F pU) (f 1) = 0 := by
      rw [realInW, sum_petal_R F.hChain F.hCard, sum_range_succ, sum_range_one]
      have a1 : E (h 0) (f 1) = false := by
        cases h' : E (h 0) (f 1); · rfl
        · have := ((F.hpArc 0 (by omega) 1 (by omega)).mp h').2; omega
      have a2 : E (h 1) (f 1) = false := by
        cases h' : E (h 1) (f 1); · rfl
        · have := ((F.hpArc 1 (by omega) 1 (by omega)).mp h').2; omega
      simp [a1, a2]
    have hWle : realInW E W (symU1 F pU) (f 1) ≤ realInW E W (symU1 F pU) (f 0) := by
      apply sum_le_sum
      intro v hv
      by_cases h1 : E v (f 1) = true
      · rw [ite_eq_left h1, ite_eq_left (himp v hv h1)]
      · rw [ite_eq_right h1]; split_ifs
        · exact (hposS v (mem_union_right _ hv)).le
        · exact le_rfl
    change symU1 F pU (f 0) + 3 * (realInW E P (symU1 F pU) (f 0) + realInW E H (symU1 F pU) (f 0) +
      realInW E W (symU1 F pU) (f 0)) = 1 at hc0
    change symU1 F pU (f 1) + 3 * (realInW E P (symU1 F pU) (f 1) + realInW E H (symU1 F pU) (f 1) +
      realInW E W (symU1 F pU) (f 1)) = 1 at hc1
    rw [hP0, hH0] at hc0
    rw [hP1, hH1] at hc1
    linarith
  exact ⟨f, g, h, F, h97, hv1⟩

#print axioms of_packets
#print axioms of_packets_no_module
#print axioms of_packets_smallRow_without_nonuniform_exit
#print axioms of_packets_q3_smallRow_without_bridges
#print axioms of_packets_q3_real_column_squeeze

end LeanCH.BR.Closure.ThreePetalFromPackets

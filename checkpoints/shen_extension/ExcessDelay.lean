import checkpoints.shen_extension.FrontLayers

/-!
# Delayed cancellation of an excess: layer structure, returns, private lineage

Layers `L 1 … L h` of width `r`, `W = L (h+1)` of width `r + e`, then full layers
`F_j = L (h+1+j)`, `1 ≤ j ≤ b`, then a short layer. `Ball D V L q r h n` records the ball
facts up to layer `n` (`n = h + 1 + b`): out-degree `≥ r` and heads in layers `≤ i + 1` for
`i ≤ n`, a parent in layer `i` for every row of layer `i + 1 ≤ n`.

* `Ball.toLayers`: the prefix is a `FrontLayers.Layers`.
* `ball_chain`: a row heading all of `L (m+1)` reaches every row of `L k`, `m < k ≤ n`, in
  exactly `k - m` steps along parents.
* (a) `ball_no_far_return`: no row of `L k` (`k ≤ n`) heads `L m`, `1 ≤ m < h`, once
  `r + k ≤ q + m` (so `r + h + b ≤ q` excludes all far returns).
  `return_full_false`: no row of `L k` heads a row `u ∈ L m` that reaches, in `d` steps, a
  row heading all of `L (m+1)`, once `d + (k - m) + 1 ≤ q`.
* (b) `return_omits`: if `t → x`, `x` reaches `σ` in `d` steps and `w` reaches `t` in `l`
  steps, then `σ` does not head `w` once `l + d + 2 ≤ q`.
* (c) `private_lineage`: for sets `G 0, G 1, …, G n` (`|G j| = r` for `j ≥ 1`) and any `O`,
  the rows of `G j` not reached from `G 0 \ O` by a walk of at most `j` arcs number at most
  `|G 0 ∩ O| + j β`, when every row of `G j` (`j < n`) has out-degree `≥ r` and at most `β`
  heads outside `G j ∪ G (j+1)`. With `β = 0` (no back-heads): at most `|O|` private rows
  in every later layer.
-/

namespace LeanCH.BR.ExcessDelay
open Finset BRq2 BRq3 SinkReturnAncestors SinkDepthReturn WideLayerReturn FrontLayers

variable {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}

/-! ### (c) Private lineage -/

open scoped Classical in
/-- Rows of `G j` reached from `G 0 \ O` by a walk of at most `j` arcs. -/
noncomputable def lineage (D : CH.Digraph) (V : Finset ℕ) (G : ℕ → Finset ℕ) (O : Finset ℕ)
    (j : ℕ) : Finset ℕ :=
  (G j).filter (fun y => ∃ w ∈ G 0 \ O, ∃ k, k ≤ j ∧ Walk D V w y k)

/-- **Private lineage.** The `O`-private rows of `G j` (those not in `lineage j`) number at
most `|G 0 ∩ O| + j β`. -/
theorem private_lineage {G : ℕ → Finset ℕ} {O : Finset ℕ} {n β : ℕ} (free : QFree D V q)
    (gv : ∀ j, G j ⊆ V) (width : ∀ j, 1 ≤ j → j ≤ n → (G j).card = r)
    (size : ∀ j, j ≤ n → (G j).card ≤ q)
    (deg : ∀ j, j < n → ∀ v ∈ G j, r ≤ (outN D V v).card)
    (back : ∀ j, j < n → ∀ v ∈ G j, (outN D V v \ (G j ∪ G (j + 1))).card ≤ β)
    (base : (G 0 ∩ O).card < (G 0).card) (room : (G 0 ∩ O).card + n * β < r) :
    ∀ j, j ≤ n → ((G j) \ lineage D V G O j).card ≤ (G 0 ∩ O).card + j * β := by
  classical
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.zero_mul, Nat.add_zero]
    refine card_le_card (fun y hy => ?_)
    obtain ⟨yG, ynot⟩ := mem_sdiff.mp hy
    refine mem_inter.mpr ⟨yG, ?_⟩
    by_contra yO
    exact ynot (mem_filter.mpr ⟨yG, y, mem_sdiff.mpr ⟨yG, yO⟩, 0, le_rfl, .refl y⟩)
  | succ j ih =>
    intro jn
    have prev := ih (by omega)
    have lsub : lineage D V G O j ⊆ G j := filter_subset _ _
    -- the lineage of layer `j` is nonempty
    have ne : (lineage D V G O j).Nonempty := by
      rw [← card_pos]
      have := card_sdiff_of_subset lsub
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · omega
      · have wj := width j jpos (by omega)
        have : j * β ≤ n * β := Nat.mul_le_mul_right _ (by omega)
        omega
    obtain ⟨s, sm, stop⟩ := exists_sink ((free.mono_set ((lsub.trans (gv j)))))
      ne ((card_le_card lsub).trans (size j (by omega)))
    obtain ⟨sG, w, wm, k, kj, walk⟩ := mem_filter.mp sm
    have split : outN D V s ⊆ ((G j) \ lineage D V G O j) ∪ lineage D V G O (j + 1) ∪
        (outN D V s \ (G j ∪ G (j + 1))) := by
      intro z hz
      have arc := (mem_outN.mp hz).2
      by_cases zj : z ∈ G j
      · by_cases zl : z ∈ lineage D V G O j
        · exact (stop z zl arc).elim
        · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨zj, zl⟩))
      by_cases zj' : z ∈ G (j + 1)
      · refine mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨zj', w, wm, k + 1,
          by omega, walk.snoc (gv _ zj') arc⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hz, by simp [zj, zj']⟩)
    have c1 := card_le_card split
    have c2 := card_union_le (((G j) \ lineage D V G O j) ∪ lineage D V G O (j + 1))
      (outN D V s \ (G j ∪ G (j + 1)))
    have c3 := card_union_le ((G j) \ lineage D V G O j) (lineage D V G O (j + 1))
    have c4 := deg j (by omega) s sG
    have c5 := back j (by omega) s sG
    have c6 : ((G (j + 1)) \ lineage D V G O (j + 1)).card =
        (G (j + 1)).card - (lineage D V G O (j + 1)).card :=
      card_sdiff_of_subset (filter_subset _ _)
    have c7 := width (j + 1) (by omega) jn
    rw [Nat.succ_mul]
    omega

/-! ### The ball up to layer `n` -/

/-- Ball facts up to layer `n`: the prefix `L 1 … L h` has width `r`; rows of layers
`1 … n` have out-degree `≥ r` and head only layers `1 … i + 1`; rows of layers `2 … n`
have a parent in the previous layer. -/
structure Ball (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r h n : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  size : ∀ i, 1 ≤ i → i ≤ h → (L i).card = r
  quota : ∀ i, 1 ≤ i → i ≤ n → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ n → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, 1 ≤ j ∧ j ≤ i + 1 ∧ x ∈ L j
  parent : ∀ i, 1 ≤ i → i < n → ∀ y ∈ L (i + 1), ∃ p ∈ L i, D p y = true

variable {L : ℕ → Finset ℕ} {h n : ℕ}

/-- The prefix of a ball is a `Layers`. -/
theorem Ball.toLayers (P : Ball D V L q r h n) (hn : h + 1 ≤ n) : Layers D V L q r h :=
  ⟨P.free, P.sub, P.size, fun i hi ih => P.quota i hi (by omega),
    fun i hi ih => P.step i hi (by omega), fun i hi ih => P.parent i hi (by omega)⟩

/-- **Parent chain.** A row heading all of `L (m+1)` reaches every row of `L k`,
`m < k ≤ n`, in exactly `k - m` steps. -/
theorem ball_chain (P : Ball D V L q r h n) {m k σ x : ℕ} (hm : 1 ≤ m) (mk : m < k)
    (kn : k ≤ n) (full : L (m + 1) ⊆ outN D V σ) (xm : x ∈ L k) :
    Walk D V σ x (k - m) := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    by_cases e : k = m
    · subst e
      simpa only [Nat.add_sub_cancel_left] using
        (Walk.step (P.sub _ xm) (mem_outN.mp (full xm)).2 (.refl x) : Walk D V σ x 1)
    obtain ⟨p, pm, px⟩ := P.parent k (by omega) (by omega) x xm
    have w := ih (by omega) (by omega) pm
    simpa only [show k + 1 - m = k - m + 1 by omega] using w.snoc (P.sub _ xm) px

/-- (a) **Return into a full layer.** A row `u ∈ L m` that reaches, in `d` steps, a row `s`
heading all of `L (m+1)` is not headed by any row of `L k`, `m < k ≤ n`, once
`d + (k - m) + 1 ≤ q`. -/
theorem return_full_false (P : Ball D V L q r h n) {m k u s t d : ℕ} (hm : 1 ≤ m)
    (mk : m < k) (kn : k ≤ n) (um : u ∈ L m) (reach : Walk D V u s d)
    (full : L (m + 1) ⊆ outN D V s) (tm : t ∈ L k) (len : d + (k - m) + 1 ≤ q)
    (ret : D t u = true) : False := by
  have loop := (reach.append (ball_chain P hm mk kn full tm)).snoc (P.sub m um) ret
  exact P.free u _ (by omega) len loop

/-- (a) **No far return.** For `r + h ≤ q + 1`, no row of `L k` (`k ≤ n`) heads a row of
`L m`, `1 ≤ m < h`, once `r + k ≤ q + m`. -/
theorem ball_no_far_return (P : Ball D V L q r h n) (hn : h + 1 ≤ n) (time : r + h ≤ q + 1)
    {m k u t : ℕ} (hm : 1 ≤ m) (mh : m < h) (mk : m < k) (kn : k ≤ n) (len : r + k ≤ q + m)
    (um : u ∈ L m) (tm : t ∈ L k) (ret : D t u = true) : False := by
  have Q := P.toLayers hn
  have cm := P.size m hm mh.le
  obtain ⟨s, sm, stop, d, dl, walk⟩ :=
    reach_sink_of_card (P.free.mono_set (P.sub m)) (by omega : (L m).card ≤ q) um
  exact return_full_false P hm mk kn um (walk.mono (P.sub m))
    (sinks_full Q time hm mh s sm (fun z zm => stop z zm)) tm (by omega) ret

/-- (b) **Returns into `X` omit their ancestors.** If `t → x`, `x` reaches `σ` in `d`
steps and `w` reaches `t` in `l` steps, `σ` does not head `w` once `l + d + 2 ≤ q`. -/
theorem return_omits (free : QFree D V q) {x t w σ l d : ℕ} (xv : x ∈ V) (wv : w ∈ V)
    (up : Walk D V w t l) (ret : D t x = true) (down : Walk D V x σ d) (len : l + d + 2 ≤ q) :
    w ∉ outN D V σ := by
  intro hw
  have loop := Walk.step wv (mem_outN.mp hw).2 ((up.snoc xv ret).append down)
  exact free σ _ (by omega) (by omega) loop

#print axioms private_lineage
#print axioms ball_chain
#print axioms return_full_false
#print axioms ball_no_far_return
#print axioms return_omits

/-! ### Every middle row reaches `X` (trap argument) -/

/-- Heads of a row of a middle layer `L i` (`h < i ≤ n`) lie in `L h`, a middle layer, or
`L (n+1)`; far returns are excluded once `r + n ≤ q + 1`. -/
theorem middle_heads (P : Ball D V L q r h n) (hh : 1 ≤ h) (hn : h + 1 ≤ n)
    (far : r + n ≤ q + 1) {i v z : ℕ} (hi : h + 1 ≤ i) (iN : i ≤ n) (vm : v ∈ L i)
    (hz : z ∈ outN D V v) : ∃ j, h ≤ j ∧ j ≤ i + 1 ∧ z ∈ L j := by
  obtain ⟨j, hj, ji, zj⟩ := P.step i (by omega) iN v vm z hz
  by_cases jh : h ≤ j
  · exact ⟨j, jh, ji, zj⟩
  exact (ball_no_far_return P hn (by omega) (m := j) (k := i) hj (by omega) (by omega) iN
    (by omega) zj vm (mem_outN.mp hz).2).elim

/-- **Every middle row reaches `X`.** In a ball with `W = L (h+1)` of width `r + e`, full
layers `L (h+2) … L n` of width `r` and a last layer of width at most `r - e`, every row of
`L (h+1) … L n` reaches `X = L h` by a walk inside the middle layers. Rows that never reach
`X` would be closed under heads; a back-arc between them would land in a layer whose sink
(inside the trap) heads the whole next layer, closing a walk of length at most
`r + e + (n - h - 1)`; without back-arcs the deepest trap rows head only the short last
layer. -/
theorem middle_reaches (P : Ball D V L q r h n) {e : ℕ} (hh : 1 ≤ h) (hn : h + 1 ≤ n)
    (he : 1 ≤ e) (cy : (L (h + 1)).card = r + e)
    (cF : ∀ i, h + 2 ≤ i → i ≤ n → (L i).card = r) (cN : (L (n + 1)).card + e ≤ r)
    (far : r + n ≤ q + 1) (time : r + e + n ≤ q + h + 1) :
    ∀ i, h + 1 ≤ i → i ≤ n → ∀ y ∈ L i,
      ∃ x ∈ L h, ∃ k, Walk D ((Icc (h + 1) n).biUnion L ∪ L h) y x k := by
  classical
  set M := (Icc (h + 1) n).biUnion L with hM
  have memM {i z : ℕ} (hi : h + 1 ≤ i) (iN : i ≤ n) (zm : z ∈ L i) : z ∈ M :=
    mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi, iN⟩, zm⟩
  have MV : M ∪ L h ⊆ V := union_subset (biUnion_subset.mpr (fun i _ => P.sub i)) (P.sub h)
  let RX := fun y => ∃ x ∈ L h, ∃ k, Walk D (M ∪ L h) y x k
  set A := M.filter (fun y => ¬ RX y) with hA
  have closed {y z : ℕ} (ya : y ∈ A) (zM : z ∈ M) (arc : D y z = true) : z ∈ A := by
    refine mem_filter.mpr ⟨zM, fun ⟨x, xm, k, w⟩ => (mem_filter.mp ya).2 ?_⟩
    exact ⟨x, xm, k + 1, .step (mem_union_left _ zM) arc w⟩
  have noX {y z : ℕ} (ya : y ∈ A) (zm : z ∈ L h) (arc : D y z = true) : False :=
    (mem_filter.mp ya).2 ⟨z, zm, 1, .step (mem_union_right _ zm) arc (.refl z)⟩
  have width {i : ℕ} (hi : h + 1 ≤ i) (iN : i ≤ n) : (L i).card ≤ r + e := by
    by_cases e1 : i = h + 1
    · subst e1; omega
    · have := cF i (by omega) iN; omega
  -- no back-arc between trap rows
  have noBack : ∀ l, h + 1 ≤ l → l ≤ n → ∀ u ∈ A, u ∈ L l → ∀ k, l < k → k ≤ n →
      ∀ t ∈ L k, t ∈ A → D t u ≠ true := by
    intro l
    induction l using Nat.strong_induction_on with
    | h l ih =>
      intro hl lN u ua ul k lk kN t tm ta ret
      set S := A ∩ L l with hS
      have SV : S ⊆ V := (inter_subset_right).trans (P.sub l)
      have Sq : S.card ≤ q := (card_le_card inter_subset_right).trans
        ((width hl lN).trans (by omega))
      obtain ⟨s, sm, stop, d, dl, walk⟩ :=
        reach_sink_of_card (P.free.mono_set SV) Sq (mem_inter.mpr ⟨ua, ul⟩)
      obtain ⟨sa, sl⟩ := mem_inter.mp sm
      have sub : outN D V s ⊆ L (l + 1) := by
        intro z hz
        have arc := (mem_outN.mp hz).2
        obtain ⟨j, hj, jl, zj⟩ := middle_heads P hh hn far hl lN sl hz
        by_cases e1 : j = l + 1
        · exact e1 ▸ zj
        by_cases e2 : j = h
        · exact (noX sa (e2 ▸ zj) arc).elim
        have za : z ∈ A := closed sa (memM (i := j) (by omega) (by omega) zj) arc
        by_cases e3 : j = l
        · exact (stop z (mem_inter.mpr ⟨za, e3 ▸ zj⟩) arc).elim
        exact (ih j (by omega) (by omega) (by omega) z za zj l (by omega) lN s sl sa arc).elim
      have full : L (l + 1) ⊆ outN D V s :=
        (eq_of_subset_of_card_le sub (by
          rw [cF (l + 1) (by omega) (by omega)]; exact P.quota l (by omega) lN s sl)).symm.subset
      have dS : S.card ≤ r + e := (card_le_card (inter_subset_right : S ⊆ L l)).trans (width hl lN)
      have len : d + (k - l) + 1 ≤ q := by omega
      exact return_full_false P (by omega) lk kN ul (walk.mono SV) full tm len ret
  -- the trap is empty
  intro i hi iN y ym
  by_contra none
  have ya : y ∈ A := mem_filter.mpr ⟨memM hi iN ym, none⟩
  set I := (Icc (h + 1) n).filter (fun i => (A ∩ L i).Nonempty) with hI
  have Ine : I.Nonempty := ⟨i, mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, iN⟩, y, mem_inter.mpr ⟨ya, ym⟩⟩⟩
  set m := I.max' Ine
  have mI := I.max'_mem Ine
  obtain ⟨mIcc, mne⟩ := mem_filter.mp mI
  obtain ⟨hm, mN⟩ := mem_Icc.mp mIcc
  have Sq : (A ∩ L m).card ≤ q := (card_le_card inter_subset_right).trans
    ((width hm mN).trans (by omega))
  obtain ⟨s, sm, stop⟩ := exists_sink (P.free.mono_set ((inter_subset_right).trans (P.sub m)))
    mne Sq
  obtain ⟨sa, sl⟩ := mem_inter.mp sm
  have sub : outN D V s ⊆ L (n + 1) := by
    intro z hz
    have arc := (mem_outN.mp hz).2
    obtain ⟨j, hj, jl, zj⟩ := middle_heads P hh hn far hm mN sl hz
    by_cases e2 : j = h
    · exact (noX sa (e2 ▸ zj) arc).elim
    by_cases e0 : j = n + 1
    · exact e0 ▸ zj
    have za : z ∈ A := closed sa (memM (i := j) (by omega) (by omega) zj) arc
    by_cases e1 : j = m + 1
    · have : j ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, z, mem_inter.mpr ⟨za, zj⟩⟩
      have := I.le_max' j this
      omega
    by_cases e3 : j = m
    · exact (stop z (mem_inter.mpr ⟨za, e3 ▸ zj⟩) arc).elim
    exact (noBack j (by omega) (by omega) z za zj m (by omega) mN s sl sa arc).elim
  have := card_le_card sub
  have := P.quota m (by omega) mN s sl
  omega

#print axioms middle_heads
#print axioms middle_reaches

end LeanCH.BR.ExcessDelay

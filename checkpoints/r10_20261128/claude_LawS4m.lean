import checkpoints.r10_20261128.claude_LawS2
import checkpoints.laws_external_20261130.results.ext_uniform_far_engine
-- claude: module-path copy of claude_LawS4.lean (the original imports the bare oleans).

/-!
# Law S, part 5 (claude, 30 Nov): two adjacent unit-wide layers below the top, `q ≥ r + 3`.

`WideU`: a copy of `WideH` with the `narrow` field removed (the `WideH` lemmas copied here never use it).
It is applied one level down, at the layer `U = L (m-1)` of width `r + 1` with `W = L m` above it.
-/

namespace LeanCH.BR.ClaudeLawS2
open Finset BRq2 BRq3

structure WideU (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r + 1 ≤ q
  k3 : 3 ≤ k
  kr : k ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i ≤ k - 2 → (L i).card = r
  wide : (L (k-1)).card = r + 1
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  predW : ∀ c ∈ L (k-1), ∃ v ∈ L (k-2), D v c = true
  predN : ∀ z ∈ L k, ∃ p ∈ L (k-1), D p z = true
  disj : Disjoint (L (k-1)) (L k)

namespace WideU
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem noRoot (H : WideU D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kr; have := H.rq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- **The flat prefix is forward-closed** (slack `≥ 1`): a lowest tail `v ∈ L i` with back head
`y ∈ L j` is reached from `y` within `r` (`far_low`), closing a walk of length `≤ r + 1`. -/
theorem keep (H : WideU D V L q r k u) :
    ∀ i, 1 ≤ i → i ≤ k - 2 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i+1) := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik v vm y ym
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  obtain ⟨j, jle, yj⟩ := H.step i i1 (by omega) v vm y ym
  by_cases hj : j = i ∨ j = i + 1
  · rcases hj with e | e
    · rw [e] at yj; exact mem_union_left _ yj
    · rw [e] at yj; exact mem_union_right _ yj
  exfalso
  have j0 : j ≠ 0 := by
    intro e; rw [e] at yj; exact H.noRoot i1 (by omega) vm ym yj
  have ji : j < i := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i+1-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i+1-2) (by omega) (by omega)]; omega)
  have vm' : v ∈ L (i + 1 - 1) := by rwa [show i + 1 - 1 = i by omega]
  obtain ⟨w, wm, nw, lw⟩ := far_low (k := i+1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => IH i' (by omega) (by omega) (by omega))
    h0 hr yj vm' (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free v (n+1) (by omega) (by omega) (.step (H.sub j yj) (mem_outN.mp ym).2 wk))
  have hY : ∀ x ∈ L (i+1-2), outN D V x ⊆ L (i+1-2) ∪ L i := by
    intro x xm
    have := IH (i+1-2) (by omega) (by omega) (by omega) x xm
    rwa [show i + 1 - 2 + 1 = i by omega] at this
  have z0 : (outN D V w ∩ L (i+1-2)).card = 0 := by
    have := Y_in_le hr (V := V) wm; omega
  exact nw (Y_fan0 hY (H.quota _ (by omega) (by omega)) (H.size i i1 (by omega)) wm z0 v vm)

/-- **Reach into the wide layer.** `y ∈ L j` (`j ≤ k - 2`), `E` containing a vertex `p'` of
`L (k-1)` with a predecessor in `L (k-2)`, and no vertex of `L (k-2)` reached from `y` within
`r - 1` points into `E`. Then `|L (k-1) \ E| ≥ r` and `y` reaches all of `L (k-1) \ E` within
`r - 1`. -/
theorem rw_reach (H : WideU D V L q r k u) {y j : ℕ} (j1 : 1 ≤ j) (jk : j ≤ k - 2)
    (ym : y ∈ L j) (E : Finset ℕ) {v' p' : ℕ} (v'm : v' ∈ L (k - 2)) (p'E : p' ∈ E)
    (p'W : p' ∈ L (k - 1)) (arc : D v' p' = true)
    (nop : ∀ v ∈ L (k - 2), ∀ n, n ≤ r - 1 → Walk D V y v n → ∀ e ∈ E, ¬ D v e = true) :
    r ≤ (L (k-1) \ E).card ∧ ∀ x ∈ L (k-1), x ∉ E → Near D V y (r-1) x := by
  classical
  have r3 := H.r3; have rq := H.rq; have kr := H.kr; have k3 := H.k3
  have hP := H.size (k-2) (by omega) le_rfl
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set (H.sub _)) (by omega)
  have v'far : ∀ n, n ≤ r - 1 → ¬ Walk D V y v' n :=
    fun n hn wk => nop v' v'm n hn wk p' p'E arc
  obtain ⟨s, sm, ns, sk⟩ : ∃ s ∈ L (k-2), Near D V y (r-2) s ∧
      ∀ x ∈ L (k-2), ¬ D s x = true := by
    rcases eq_or_lt_of_le jk with e | lt
    · rw [e] at ym
      have v'R : v' ∉ Rch D (L (k-2)) y := by
        intro hv
        obtain ⟨n, hn, wk⟩ := Rch_short hr ym hv
        exact v'far n (by omega) (wk.mono (H.sub _))
      have Rc : (Rch D (L (k-2)) y).card + 1 ≤ r := by
        have : Rch D (L (k-2)) y ⊆ (L (k-2)).erase v' := fun x xm =>
          mem_erase.mpr ⟨fun ex => v'R (ex ▸ xm), Rch_sub xm⟩
        have := card_le_card this
        rw [card_erase_of_mem v'm, hP] at this
        have := card_pos.mpr ⟨y, Rch_self (D := D) ym⟩
        omega
      obtain ⟨s, sm, ns, sk⟩ := Rch_sink (H.sub (k-2)) hr ym
      exact ⟨s, Rch_sub sm, ns.mono (by omega), sk⟩
    · have e1 : k - 1 - 1 = k - 2 := by omega
      have rr := rigid_reach (k := k-1) (j := j) L H.free H.sub (by omega) (by omega) (by omega)
        (by omega) (fun i a b => H.size i (by omega) (by omega))
        (fun i a b => H.quota i (by omega) (by omega))
        (fun i a b => H.keep i (by omega) (by omega)) ym (by rw [e1]; exact v'm)
        (fun ⟨n, hn, wk⟩ => v'far n hn wk)
      rw [e1] at rr
      have Ene : ((L (k-2)).erase v').Nonempty := by
        rw [← card_pos, card_erase_of_mem v'm, hP]; omega
      obtain ⟨s, sm, sk⟩ := top_sink (D := D) (h := h)
        (fun x xm y ym arc => hr x (mem_of_mem_erase xm) y (mem_of_mem_erase ym) arc) Ene
      obtain ⟨n, hn, wk⟩ := rr s (mem_of_mem_erase sm) (ne_of_mem_erase sm)
      refine ⟨s, mem_of_mem_erase sm, ⟨n, by omega, wk⟩, fun x xm arc => ?_⟩
      by_cases ex : x = v'
      · rw [ex] at arc
        exact v'far (n+1) (by omega) (wk.snoc (H.sub _ v'm) arc)
      · exact sk x (mem_erase.mpr ⟨ex, xm⟩) arc
  obtain ⟨n0, hn0, wk0⟩ := ns
  have keepS : outN D V s ⊆ L (k-1) \ E := by
    intro x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xE => nop s sm n0 (by omega) wk0 x xE (mem_outN.mp xm).2⟩
  have qs := H.quota (k-2) (by omega) (by omega) s sm
  have small : (L (k-1) \ E).card ≤ r := by
    have : L (k-1) \ E ⊆ (L (k-1)).erase p' := fun x xm =>
      mem_erase.mpr ⟨fun ex => (mem_sdiff.mp xm).2 (ex ▸ p'E), (mem_sdiff.mp xm).1⟩
    have := card_le_card this
    rw [card_erase_of_mem p'W, H.wide] at this
    omega
  have eq := eq_of_subset_of_card_le keepS (small.trans qs)
  refine ⟨qs.trans (card_le_card keepS), fun x xm xE => ?_⟩
  have : x ∈ outN D V s := by rw [eq]; exact mem_sdiff.mpr ⟨xm, xE⟩
  exact ⟨n0 + 1, by omega, wk0.snoc (mem_outN.mp this).1 (mem_outN.mp this).2⟩

/-- A tail of `L (k-1)` has a back head in `L 1 … L (k-2)`. -/
theorem tail_head (H : WideU D V L q r k u) {c : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ k - 2 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step (k-1) (by omega) (by omega) c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.noRoot (i := k-1) (by omega) (by omega) cm wo)
    · exact e
  · by_contra hc
    rcases (show j = k - 1 ∨ j = k by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- **F1 (slack `≥ 2`)**: no arc from `L (k-1) ∪ L k` into a tail of `L (k-1)`. -/
theorem noIntoTail (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c x : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) (xm : x ∈ L (k - 1) ∪ L k) (arc : D x c = true) :
    False := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have cV := H.sub _ cm
  have cw := (mem_outN.mp wo).2
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  obtain ⟨-, reach⟩ := H.rw_reach j1 jk wj {c} v'm (mem_singleton_self c) cm v'c (by
    intro v vm n hn wk e eE ve
    rw [mem_singleton.mp eE] at ve
    exact H.free c (n+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV ve)))
  rcases mem_union.mp xm with xW | xN
  · have xc : x ≠ c := by
      rintro rfl; exact H.free x 1 le_rfl (by omega) (.step cV arc (.refl x))
    obtain ⟨m, hm, wk⟩ := reach x xW (by simpa using xc)
    exact H.free c (m+1+1) (by omega) (by omega) (.step (mem_outN.mp wo).1 cw (wk.snoc cV arc))
  · obtain ⟨x', x'W, x'x⟩ := H.predN x xN
    have xV := H.sub _ xN
    have x'c : x' ≠ c := by
      rintro rfl
      exact H.free x' 2 (by omega) (by omega) (.step xV x'x (.step cV arc (.refl x')))
    obtain ⟨m, hm, wk⟩ := reach x' x'W (by simpa using x'c)
    exact H.free c (m+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 cw ((wk.snoc xV x'x).snoc cV arc))

/-- **Back heads one layer down (slack `≥ 2`)**: every back head of a vertex of `L (k-1)` lies in
`L (k-2)` (`far_low` with `N = r` reaches every vertex of `L (k-2)`, the predecessor included). -/
theorem tail_back (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c w j : ℕ} (cm : c ∈ L (k - 1))
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jk : j ≤ k - 2) (wj : w ∈ L j) : j = k - 2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra hj
  obtain ⟨v', v'm, v'c⟩ := H.predW c cm
  have e1 : k - 1 - 1 = k - 2 := by omega
  have e2 : k - 1 - 2 = k - 3 := by omega
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (k-1-2)) (H.free.mono_set (H.sub _))
    (by rw [e2, H.size (k-3) (by omega) (by omega)]; omega)
  obtain ⟨x, xm, nx, lx⟩ := far_low (k := k-1) (j := j) (N := r) L H.free H.sub (by omega)
    (by omega) (by omega)
    (fun i a b => H.size i (by omega) (by omega))
    (fun i a b => H.quota i (by omega) (by omega))
    (fun i a b => H.keep i (by omega) (by omega))
    h0 hr wj (by rw [e1]; exact v'm) (by omega)
    (by
      rintro ⟨n, hn, wk⟩
      exact H.free c (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc (H.sub _ cm) v'c)))
  have hY : ∀ y ∈ L (k-1-2), outN D V y ⊆ L (k-1-2) ∪ L (k-2) := by
    intro y ym
    rw [e2] at ym ⊢
    have := H.keep (k-3) (by omega) (by omega) y ym
    rwa [show k - 3 + 1 = k - 2 by omega] at this
  have z0 : (outN D V x ∩ L (k-1-2)).card = 0 := by
    have := Y_in_le hr (V := V) xm; omega
  exact nx (Y_fan0 hY (fun y ym => H.quota (k-1-2) (by omega) (by omega) y ym)
    (H.size (k-2) (by omega) le_rfl) xm z0 v' v'm)

/-- A tail's back head lies in `L (k-2)` (slack `≥ 2`). -/
theorem tail_headP (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c : ℕ} (cm : c ∈ L (k - 1))
    (ct : ¬ outN D V c ⊆ L (k-1) ∪ L k) : ∃ w ∈ outN D V c, w ∈ L (k-2) := by
  obtain ⟨w, wo, j, j1, jk, wj⟩ := H.tail_head cm ct
  have := H.tail_back q2 cm wo j1 jk wj
  rw [this] at wj
  exact ⟨w, wo, wj⟩

/-- **At most one tail (slack `≥ 2`).** The in-layer reach sets of the two back heads are
disjoint (a common sink would miss both tails), so the two sinks are reached within `r - 2`
together, and each points to the other tail: a closed walk of length `≤ r + 2`. -/
theorem tail_unique (H : WideU D V L q r k u) (q2 : r + 2 ≤ q) {c1 c2 : ℕ}
    (c1m : c1 ∈ L (k - 1)) (c2m : c2 ∈ L (k - 1))
    (t1 : ¬ outN D V c1 ⊆ L (k-1) ∪ L k) (t2 : ¬ outN D V c2 ⊆ L (k-1) ∪ L k) : c1 = c2 := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3
  by_contra ne
  obtain ⟨w1, w1o, w1P⟩ := H.tail_headP q2 c1m t1
  obtain ⟨w2, w2o, w2P⟩ := H.tail_headP q2 c2m t2
  have hP := H.size (k-2) (by omega) le_rfl
  have PV := H.sub (k-2)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (k-2)) (H.free.mono_set PV) (by omega)
  have miss : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∀ v ∈ Rch D (L (k-2)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have headW : ∀ s ∈ L (k-2), (∀ x ∈ L (k-2), ¬ D s x = true) → outN D V s ⊆ L (k-1) := by
    intro s sm sk x xm
    have := H.keep (k-2) (by omega) le_rfl s sm xm
    rw [show k - 2 + 1 = k - 1 by omega] at this
    rcases mem_union.mp this with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  have disjR : Disjoint (Rch D (L (k-2)) w1) (Rch D (L (k-2)) w2) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L (k-1)).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2P σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1P σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m,
      H.wide] at this
    have := H.quota (k-2) (by omega) (by omega) σ σP
    omega
  have sumR : (Rch D (L (k-2)) w1).card + (Rch D (L (k-2)) w2).card ≤ r := by
    rw [← card_union_of_disjoint disjR, ← hP]
    exact card_le_card (union_subset Rch_sub Rch_sub)
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1P⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2P⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L (k-1) → w ∈ outN D V c → w ∈ L (k-2) →
      ∃ s ∈ L (k-2), Near D V w ((Rch D (L (k-2)) w).card - 1) s ∧
        ∀ x ∈ L (k-1), x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L (k-1)).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) sk xm⟩
      rintro rfl; exact miss cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (k-2) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wide]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1P
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2P
  have a12 := f1 c2 c2m (Ne.symm ne)
  have a21 := f2 c1 c1m ne
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

end WideU

/-- **Two adjacent unit-wide layers below the top.** `U = L (m-1)` and `W = L m` of width `r + 1`,
flat forward-closed `L 1 … L (m-2)` (from `WideU`), top `N = L (m+1)` of width `≤ r`, slack `q ≥ r + 3`. -/
structure WideC (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r m u : ℕ) : Prop
    extends WideU D V L q r m u where
  q2 : r + 2 ≤ q
  wideW : (L m).card = r + 1
  narrowN : (L (m+1)).card ≤ r
  depthN : ∀ x ∈ L (m+1), Walk D V u x (m+1)
  quotaN : ∀ v ∈ L (m+1), r ≤ (outN D V v).card
  stepN : ∀ v ∈ L (m+1), ∀ x ∈ outN D V v, ∃ j, j ≤ m + 2 ∧ x ∈ L j
  predT : ∀ z ∈ L (m+1), ∃ p ∈ L m, D p z = true
  disjT : Disjoint (L m) (L (m+1))

namespace WideC
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}

/-- A tail of `W` has a back head in `L 1 … L (m-1)`. -/
theorem tW_head (H : WideC D V L q r m u) {c : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ m - 1 ∧ w ∈ L j := by
  have k3 := H.k3
  obtain ⟨w, wo, wn⟩ := not_subset.mp ct
  obtain ⟨j, jle, wj⟩ := H.step m (by omega) le_rfl c cm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with e | e
    · rw [e] at wj; exact absurd wj (H.toWideU.noRoot (i := m) (by omega) le_rfl cm wo)
    · exact e
  · by_contra hc
    rcases (show j = m ∨ j = m + 1 by omega) with e | e
    · rw [e] at wj; exact wn (mem_union_left _ wj)
    · rw [e] at wj; exact wn (mem_union_right _ wj)

/-- Walks inside `U` from a non-tail of `U` end at non-tails (nothing in `U` points to a tail). -/
theorem ntU_walk (H : WideC D V L q r m u) (q2 : r + 2 ≤ q) :
    ∀ {a b n : ℕ}, Walk D (L (m-1)) a b n → a ∈ L (m-1) →
      outN D V a ⊆ L (m-1) ∪ L m → outN D V b ⊆ L (m-1) ∪ L m := by
  intro a b n wk
  induction wk with
  | refl a => exact fun _ h => h
  | @step a b c k hb hab _ ih =>
    intro ha _
    refine ih hb ?_
    by_contra hc
    exact H.toWideU.noIntoTail q2 hb hc (mem_union_left _ ha) hab

/-- **Sink in `U`.** A start `y ∈ L j` (`1 ≤ j ≤ m-1`, not a tail of `U`) with no walk of length
`≤ r + 1` into a nonempty `F ⊆ W` reaches, within `r - 1`, a vertex of `U` with all heads in `W \ F`. -/
theorem usink (H : WideC D V L q r m u) {y j : ℕ} {F : Finset ℕ} (j1 : 1 ≤ j) (jm : j ≤ m - 1)
    (yj : y ∈ L j) (ynt : j = m - 1 → outN D V y ⊆ L (m - 1) ∪ L m)
    (FW : F ⊆ L m) (Fne : F.Nonempty)
    (hfar : ∀ f ∈ F, ∀ n, n ≤ r + 1 → ¬ Walk D V y f n) :
    ∃ s ∈ L (m-1), Near D V y (r-1) s ∧ outN D V s ⊆ L m \ F := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have q2c := H.q2
  have q2 : r + 2 ≤ q := by omega
  have hU := H.wide
  obtain ⟨f0, f0F⟩ := Fne
  obtain ⟨e0, e0m, e0f⟩ := H.predN f0 (FW f0F)
  have headsU : ∀ s ∈ L (m-1), outN D V s ⊆ L (m-1) ∪ L m → ∀ n, n ≤ r - 1 →
      Walk D V y s n → (∀ x ∈ L (m-1), ¬ D s x = true) → outN D V s ⊆ L m \ F := by
    intro s sm snt n hn wk sk x xo
    rcases mem_union.mp (snt xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · exact mem_sdiff.mpr ⟨h1, fun xF => hfar x xF (n+1) (by omega)
        (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)⟩
  rcases eq_or_lt_of_le jm with e | lt
  · rw [e] at yj
    have ynt' := ynt e
    obtain ⟨h, hr⟩ := exists_rank (D := D) (L (m-1)) (H.free.mono_set (H.sub _)) (by omega)
    have e0R : e0 ∉ Rch D (L (m-1)) y := by
      intro hv
      obtain ⟨n, hn, wk⟩ := Rch_short hr yj hv
      exact hfar f0 f0F (n+1) (by omega) ((wk.mono (H.sub _)).snoc (H.sub _ (FW f0F)) e0f)
    have Rc : (Rch D (L (m-1)) y).card ≤ r := by
      have : Rch D (L (m-1)) y ⊆ (L (m-1)).erase e0 := fun x xm =>
        mem_erase.mpr ⟨fun ex => e0R (ex ▸ xm), Rch_sub xm⟩
      have := card_le_card this
      rw [card_erase_of_mem e0m, hU] at this
      omega
    obtain ⟨s, sR, ⟨n, hn, wk⟩, sk⟩ := Rch_sink (H.sub (m-1)) hr yj
    obtain ⟨-, n', wk'⟩ := mem_Rch.mp sR
    have snt := H.ntU_walk q2 wk' yj ynt'
    exact ⟨s, Rch_sub sR, ⟨n, by omega, wk⟩, headsU s (Rch_sub sR) snt n (by omega) wk sk⟩
  · set E := (L (m-1)).filter (fun e => ∃ f ∈ F, D e f = true) with hE
    have e0E : e0 ∈ E := mem_filter.mpr ⟨e0m, f0, f0F, e0f⟩
    obtain ⟨v', v'm, v'e⟩ := H.predW e0 e0m
    obtain ⟨big, reach⟩ := H.toWideU.rw_reach j1 (by omega) yj E v'm e0E e0m v'e (by
      intro v vm n hn wk e eE ve
      obtain ⟨-, f, fF, ef⟩ := mem_filter.mp eE
      exact hfar f fF (n+1+1) (by omega)
        ((wk.snoc (H.sub _ (mem_filter.mp eE).1) ve).snoc (H.sub _ (FW fF)) ef))
    obtain ⟨h, hr⟩ := exists_rank (D := D) (L (m-1)) (H.free.mono_set (H.sub _)) (by omega)
    set X := (L (m-1) \ E).filter (fun x => outN D V x ⊆ L (m-1) ∪ L m) with hX
    have Xne : X.Nonempty := by
      obtain ⟨a, am, b, bm, ab⟩ := one_lt_card.mp (show 1 < (L (m-1) \ E).card by omega)
      by_cases ha : outN D V a ⊆ L (m-1) ∪ L m
      · exact ⟨a, mem_filter.mpr ⟨am, ha⟩⟩
      by_cases hb : outN D V b ⊆ L (m-1) ∪ L m
      · exact ⟨b, mem_filter.mpr ⟨bm, hb⟩⟩
      exact absurd (H.toWideU.tail_unique q2 (mem_sdiff.mp am).1 (mem_sdiff.mp bm).1 ha hb) ab
    have XU : X ⊆ L (m-1) := fun x xm => (mem_sdiff.mp (mem_filter.mp xm).1).1
    obtain ⟨s, sX, sk⟩ := top_sink (D := D) (h := h)
      (fun x xm w wm arc => hr x (XU xm) w (XU wm) arc) Xne
    obtain ⟨sUE, snt⟩ := mem_filter.mp sX
    obtain ⟨sU, sE⟩ := mem_sdiff.mp sUE
    obtain ⟨n, hn, wk⟩ := reach s sU sE
    refine ⟨s, sU, ⟨n, hn, wk⟩, headsU s sU snt n hn wk ?_⟩
    intro x xU arc
    by_cases xE : x ∈ E
    · obtain ⟨-, f, fF, xf⟩ := mem_filter.mp xE
      exact hfar f fF (n+1+1) (by omega) ((wk.snoc (H.sub _ xU) arc).snoc (H.sub _ (FW fF)) xf)
    by_cases xt : outN D V x ⊆ L (m-1) ∪ L m
    · exact sk x (mem_filter.mpr ⟨mem_sdiff.mpr ⟨xU, xE⟩, xt⟩) arc
    · exact H.toWideU.noIntoTail q2 xU xt (mem_union_left _ sU) arc

/-- **Fan vertex of a tail of `W`.** A tail `c ∈ W` has a back head `w` and a vertex `s ∈ U`
reached from `w` within `r - 1` that points to every vertex of `W \ {c}`. -/
theorem fan (H : WideC D V L q r m u) {c : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) :
    ∃ w ∈ outN D V c, ∃ j, 1 ≤ j ∧ j ≤ m - 1 ∧ w ∈ L j ∧ ∃ s ∈ L (m-1), Near D V w (r-1) s ∧
      ∀ x ∈ L m, x ≠ c → D s x = true := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3
  obtain ⟨w, wo, j, j1, jm, wj⟩ := H.tW_head cm ct
  obtain ⟨s, sU, ns, hs⟩ := H.usink (F := {c}) j1 jm wj (by
      intro e
      by_contra hc
      rw [e] at wj
      exact H.toWideU.noIntoTail (by omega) wj hc (mem_union_right _ cm) (mem_outN.mp wo).2)
    (singleton_subset_iff.mpr cm) (singleton_nonempty c) (by
      intro f fF n hn wk
      rw [mem_singleton.mp fF] at wk
      exact H.free c (n+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 wk))
  refine ⟨w, wo, j, j1, jm, wj, s, sU, ns, ?_⟩
  have qs := H.quota (m-1) (by omega) (by omega) s sU
  have eq := eq_of_subset_of_card_le hs (by
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr cm), card_singleton, H.wideW]; omega)
  intro x xm xc
  have : x ∈ outN D V s := by rw [eq]; exact mem_sdiff.mpr ⟨xm, by simpa using xc⟩
  exact (mem_outN.mp this).2

/-- A tail of `W` has no in-neighbour in `W`. -/
theorem noInW (H : WideC D V L q r m u) {c t : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) (tm : t ∈ L m) (arc : D t c = true) : False := by
  have q2c := H.q2; have r3 := H.r3
  obtain ⟨w, wo, j, -, -, -, s, -, ⟨n, hn, wk⟩, hs⟩ := H.fan cm ct
  have tc : t ≠ c := by
    rintro rfl; exact H.free t 1 le_rfl (by omega) (.step (H.sub _ tm) arc (.refl t))
  exact H.free c (n+1+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      ((wk.snoc (H.sub _ tm) (hs t tm tc)).snoc (H.sub _ cm) arc))

/-- No arc from the top `N` into a tail of `W` (slack `≥ 3`). -/
theorem noNT (H : WideC D V L q r m u) (q3 : r + 3 ≤ q) {c z : ℕ} (cm : c ∈ L m)
    (ct : ¬ outN D V c ⊆ L m ∪ L (m+1)) (zm : z ∈ L (m + 1)) (arc : D z c = true) : False := by
  have q2c := H.q2; have r3 := H.r3
  obtain ⟨p, pm, pz⟩ := H.predT z zm
  by_cases pc : p = c
  · rw [pc] at pz
    exact H.free c 2 (by omega) (by omega)
      (.step (H.sub _ zm) pz (.step (H.sub _ cm) arc (.refl c)))
  obtain ⟨w, wo, j, -, -, -, s, -, ⟨n, hn, wk⟩, hs⟩ := H.fan cm ct
  exact H.free c (n+1+1+1+1) (by omega) (by omega)
    (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
      (((wk.snoc (H.sub _ pm) (hs p pm pc)).snoc (H.sub _ zm) pz).snoc (H.sub _ cm) arc))

/-- Three distinct tails of `W` with back heads in `U` are impossible (slack `≥ 2`): their reach
sets in `U` are pairwise disjoint, so two of them have total size `≤ r`, and the two fan vertices
close a walk of length `≤ r + 2`. -/
theorem mutual3 (H : WideC D V L q r m u) {c1 c2 c3 w1 w2 w3 : ℕ} (c1m : c1 ∈ L m)
    (c2m : c2 ∈ L m) (c3m : c3 ∈ L m) (ne : c1 ≠ c2) (n13 : c1 ≠ c3) (n23 : c2 ≠ c3)
    (w1o : w1 ∈ outN D V c1) (w2o : w2 ∈ outN D V c2) (w3o : w3 ∈ outN D V c3)
    (w1U : w1 ∈ L (m - 1)) (w2U : w2 ∈ L (m - 1)) (w3U : w3 ∈ L (m - 1)) : False := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3
  have q2 : r + 2 ≤ q := by omega
  have hP := H.wide
  have PV := H.sub (m-1)
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L (m-1)) (H.free.mono_set PV) (by omega)
  have ntw : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      outN D V w ⊆ L (m-1) ∪ L m := by
    intro c w cm wo wU; by_contra hc
    exact H.toWideU.noIntoTail q2 wU hc (mem_union_right _ cm) (mem_outN.mp wo).2
  have miss : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      ∀ v ∈ Rch D (L (m-1)) w, ¬ D v c = true := by
    intro c w cm wo wP v vm vc
    obtain ⟨n, hn, wk⟩ := Rch_short hr wP vm
    exact H.free c (n+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 ((wk.mono PV).snoc (H.sub _ cm) vc))
  have ntR : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      ∀ v ∈ Rch D (L (m-1)) w, outN D V v ⊆ L (m-1) ∪ L m := by
    intro c w cm wo wP v vm
    obtain ⟨-, n, wk⟩ := mem_Rch.mp vm
    exact H.ntU_walk q2 wk wP (ntw cm wo wP)
  have headW : ∀ s ∈ L (m-1), outN D V s ⊆ L (m-1) ∪ L m →
      (∀ x ∈ L (m-1), ¬ D s x = true) → outN D V s ⊆ L m := by
    intro s sm snt sk x xm
    rcases mem_union.mp (snt xm) with h1 | h1
    · exact absurd (mem_outN.mp xm).2 (sk x h1)
    · exact h1
  have disjR : ∀ {c1 c2 w1 w2 : ℕ}, c1 ∈ L m → c2 ∈ L m → c1 ≠ c2 → w1 ∈ outN D V c1 →
      w2 ∈ outN D V c2 → w1 ∈ L (m-1) → w2 ∈ L (m-1) →
      Disjoint (Rch D (L (m-1)) w1) (Rch D (L (m-1)) w2) := by
    intro c1 c2 w1 w2 c1m c2m ne w1o w2o w1U w2U
    rw [disjoint_iff_inter_eq_empty]
    by_contra hne
    have Xne := nonempty_iff_ne_empty.mpr hne
    obtain ⟨σ, σm, σk⟩ := top_sink (D := D) (h := h)
      (fun x xm y ym arc => hr x (Rch_sub (mem_inter.mp xm).1) y
        (Rch_sub (mem_inter.mp ym).1) arc) Xne
    obtain ⟨σ1, σ2⟩ := mem_inter.mp σm
    have σP := Rch_sub σ1
    have sub2 : outN D V σ ⊆ ((L m).erase c1).erase c2 := by
      intro x xm
      have xW := headW σ σP (ntR c1m w1o w1U σ σ1) (fun x xP arc => σk x (mem_inter.mpr
        ⟨Rch_closed σ1 xP arc, Rch_closed σ2 xP arc⟩) arc) xm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, xW⟩⟩
      · rintro rfl; exact miss c2m w2o w2U σ σ2 (mem_outN.mp xm).2
      · rintro rfl; exact miss c1m w1o w1U σ σ1 (mem_outN.mp xm).2
    have := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, c2m⟩), card_erase_of_mem c1m,
      H.wideW] at this
    have := H.quota (m-1) (by omega) (by omega) σ σP
    omega
  have d12 := disjR c1m c2m ne w1o w2o w1U w2U
  have d13 := disjR c1m c3m n13 w1o w3o w1U w3U
  have d23 := disjR c2m c3m n23 w2o w3o w2U w3U
  have sumR : (Rch D (L (m-1)) w1).card + (Rch D (L (m-1)) w2).card +
      (Rch D (L (m-1)) w3).card ≤ r + 1 := by
    rw [← card_union_of_disjoint d12, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨d13, d23⟩),
      ← hP]
    exact card_le_card (union_subset (union_subset Rch_sub Rch_sub) Rch_sub)
  have pos3 := card_pos.mpr ⟨w3, Rch_self (D := D) w3U⟩
  have pos1 := card_pos.mpr ⟨w1, Rch_self (D := D) w1U⟩
  have pos2 := card_pos.mpr ⟨w2, Rch_self (D := D) w2U⟩
  have fanS : ∀ {c w : ℕ}, c ∈ L m → w ∈ outN D V c → w ∈ L (m-1) →
      ∃ s ∈ L (m-1), Near D V w ((Rch D (L (m-1)) w).card - 1) s ∧
        ∀ x ∈ L m, x ≠ c → D s x = true := by
    intro c w cm wo wP
    obtain ⟨s, sm, ns, sk⟩ := Rch_sink PV hr wP
    refine ⟨s, Rch_sub sm, ns, ?_⟩
    have s1 : outN D V s ⊆ (L m).erase c := by
      intro x xm
      refine mem_erase.mpr ⟨?_, headW s (Rch_sub sm) (ntR cm wo wP s sm) sk xm⟩
      rintro rfl; exact miss cm wo wP s sm (mem_outN.mp xm).2
    have qs := H.quota (m-1) (by omega) (by omega) s (Rch_sub sm)
    have eq := eq_of_subset_of_card_le s1 (by rw [card_erase_of_mem cm, H.wideW]; omega)
    intro x xm xc
    have : x ∈ outN D V s := by rw [eq]; exact mem_erase.mpr ⟨xc, xm⟩
    exact (mem_outN.mp this).2
  obtain ⟨s1, -, ⟨m1, hm1, wk1⟩, f1⟩ := fanS c1m w1o w1U
  obtain ⟨s2, -, ⟨m2, hm2, wk2⟩, f2⟩ := fanS c2m w2o w2U
  have a12 := f1 c2 c2m (Ne.symm ne)
  have a21 := f2 c1 c1m ne
  have W12 : Walk D V w1 w2 (m1 + 1 + 1) :=
    (wk1.snoc (H.sub _ c2m) a12).snoc (mem_outN.mp w2o).1 (mem_outN.mp w2o).2
  have W21 : Walk D V w2 c1 (m2 + 1) := wk2.snoc (H.sub _ c1m) a21
  exact H.free c1 (m1 + 1 + 1 + (m2 + 1) + 1) (by omega) (by omega)
    (.step (mem_outN.mp w1o).1 (mem_outN.mp w1o).2 (W12.append W21))

/-- A tail of `W` with a deep back head excludes two further tails: their fan vertices are two
distinct `U`-in-neighbours of it, but `rw_reach` leaves it only one. -/
theorem deep_kill (H : WideC D V L q r m u) {c c' c'' w j : ℕ} (cm : c ∈ L m)
    (c'm : c' ∈ L m) (c''m : c'' ∈ L m)
    (ct' : ¬ outN D V c' ⊆ L m ∪ L (m+1)) (ct'' : ¬ outN D V c'' ⊆ L m ∪ L (m+1))
    (n1 : c' ≠ c) (n2 : c'' ≠ c) (n3 : c' ≠ c'')
    (wo : w ∈ outN D V c) (j1 : 1 ≤ j) (jm : j ≤ m - 2) (wj : w ∈ L j) : False := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3
  set E := (L (m-1)).filter (fun e => D e c = true) with hE
  obtain ⟨e0, e0m, e0c⟩ := H.predN c cm
  have e0E : e0 ∈ E := mem_filter.mpr ⟨e0m, e0c⟩
  obtain ⟨v', v'm, v'e⟩ := H.predW e0 e0m
  obtain ⟨big, -⟩ := H.toWideU.rw_reach j1 jm wj E v'm e0E e0m v'e (by
    intro v vm n hn wk e eE ve
    exact H.free c (n+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
        ((wk.snoc (H.sub _ (mem_filter.mp eE).1) ve).snoc (H.sub _ cm) (mem_filter.mp eE).2)))
  have Ec : E.card ≤ 1 := by
    rw [hE]
    have := card_le_card (filter_subset (fun e => D e c = true) (L (m-1)))
    rw [card_sdiff_of_subset (filter_subset _ _), H.wide] at big; omega
  obtain ⟨w', w'o, -, -, -, -, s', s'U, ⟨n', hn', wk'⟩, hs'⟩ := H.fan c'm ct'
  obtain ⟨-, -, -, -, -, -, s'', s''U, -, hs''⟩ := H.fan c''m ct''
  have s'E : s' ∈ E := mem_filter.mpr ⟨s'U, hs' c cm (Ne.symm n1)⟩
  have s''E : s'' ∈ E := mem_filter.mpr ⟨s''U, hs'' c cm (Ne.symm n2)⟩
  have eqs := card_le_one.mp Ec s' s'E s'' s''E
  rw [← eqs] at hs''
  exact H.free c' (n'+1+1) (by omega) (by omega)
    (.step (mem_outN.mp w'o).1 (mem_outN.mp w'o).2 (wk'.snoc (H.sub _ c'm) (hs'' c' c'm n3)))

/-- **At most two tails in `W`** (slack `≥ 2`). -/
theorem tails_le_two (H : WideC D V L q r m u) :
    ((L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1))).card ≤ 2 := by
  classical
  by_contra hc
  obtain ⟨c1, c1m, c2, c2m, c3, c3m, n12, n13, n23⟩ := two_lt_card.mp (show 2 < ((L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1))).card by omega)
  obtain ⟨c1W, t1⟩ := mem_filter.mp c1m
  obtain ⟨c2W, t2⟩ := mem_filter.mp c2m
  obtain ⟨c3W, t3⟩ := mem_filter.mp c3m
  obtain ⟨w1, w1o, j1, j11, j1m, w1j, -⟩ := H.fan c1W t1
  obtain ⟨w2, w2o, j2, j21, j2m, w2j, -⟩ := H.fan c2W t2
  obtain ⟨w3, w3o, j3, j31, j3m, w3j, -⟩ := H.fan c3W t3
  rcases (show j1 ≤ m - 2 ∨ j1 = m - 1 by omega) with d1 | e1
  · exact H.deep_kill c1W c2W c3W t2 t3 (Ne.symm n12) (Ne.symm n13) n23 w1o j11 d1 w1j
  rcases (show j2 ≤ m - 2 ∨ j2 = m - 1 by omega) with d2 | e2
  · exact H.deep_kill c2W c1W c3W t1 t3 n12 (Ne.symm n23) n13 w2o j21 d2 w2j
  rcases (show j3 ≤ m - 2 ∨ j3 = m - 1 by omega) with d3 | e3
  · exact H.deep_kill c3W c1W c2W t1 t2 n13 n23 n12 w3o j31 d3 w3j
  rw [e1] at w1j; rw [e2] at w2j; rw [e3] at w3j
  exact H.mutual3 c1W c2W c3W n12 n13 n23 w1o w2o w3o w1j w2j w3j

/-- **F2 (slack `≥ 3`)**: no vertex of the top `N` has a head in `L 1 … L (m-1)`. -/
theorem noDeep (H : WideC D V L q r m u) (q3 : r + 3 ≤ q) {z y j : ℕ} (zm : z ∈ L (m + 1)) (yo : y ∈ outN D V z)
    (j1 : 1 ≤ j) (jm : j ≤ m - 1) (yj : y ∈ L j) : False := by
  classical
  have r3 := H.r3; have q2c := H.q2; have k3 := H.k3; have kr := H.kr
  have zy := (mem_outN.mp yo).2
  have yV := (mem_outN.mp yo).1
  have zV := H.sub _ zm
  by_cases yt : j = m - 1 ∧ ¬ outN D V y ⊆ L (m-1) ∪ L m
  · obtain ⟨e, yt⟩ := yt
    rw [e] at yj
    obtain ⟨p, pm, pz⟩ := H.predT z zm
    obtain ⟨p', p'm, p'p⟩ := H.predN p pm
    by_cases hp : p' = y
    · rw [hp] at p'p
      exact H.free y 3 (by omega) (by omega)
        (.step (H.sub _ pm) p'p (.step zV pz (.step yV zy (.refl y))))
    obtain ⟨w, wo, j', j'1, j'm, wj'⟩ := H.toWideU.tail_head yj yt
    obtain ⟨v', v'm, v'y⟩ := H.predW y yj
    obtain ⟨-, reach⟩ := H.toWideU.rw_reach j'1 j'm wj' {y} v'm (mem_singleton_self y) yj v'y (by
      intro v vm n hn wk e eE ve
      rw [mem_singleton.mp eE] at ve
      exact H.free y (n+1+1) (by omega) (by omega)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc yV ve)))
    obtain ⟨n, hn, wk⟩ := reach p' p'm (by simpa using hp)
    exact H.free y (n+1+1+1+1) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2
        (((wk.snoc (H.sub _ pm) p'p).snoc zV pz).snoc yV zy))
  have yt' : j = m - 1 → outN D V y ⊆ L (m-1) ∪ L m := by
    intro e; by_contra hc; exact yt ⟨e, hc⟩
  set F := (L m).filter (fun e => D e z = true) with hF
  have FW : F ⊆ L m := filter_subset _ _
  obtain ⟨p, pm, pz⟩ := H.predT z zm
  have pF : p ∈ F := mem_filter.mpr ⟨pm, pz⟩
  obtain ⟨s, sU, ⟨n0, hn0, wk0⟩, hs⟩ := H.usink j1 jm yj yt' FW ⟨p, pF⟩ (by
    intro f fF n hn wk
    exact H.free z (n+1+1) (by omega) (by omega) (.step yV zy (wk.snoc zV (mem_filter.mp fF).2)))
  have qs := H.quota (m-1) (by omega) (by omega) s sU
  have Fc := card_pos.mpr ⟨p, pF⟩
  have cWF : (L m \ F).card + F.card = r + 1 := by
    have := card_le_card FW
    rw [H.wideW] at this
    rw [card_sdiff_of_subset FW, H.wideW]; omega
  have eq := eq_of_subset_of_card_le hs (by omega)
  have big : r ≤ (L m \ F).card := qs.trans (card_le_card hs)
  set C := (L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1)) with hC
  have Cc : C.card ≤ 2 := H.tails_le_two
  set X := (L m \ F) \ C with hX
  have Xne : X.Nonempty := by
    rw [← card_pos, hX]
    have := card_le_card_sdiff_add_card (s := L m \ F) (t := C)
    omega
  have XW : X ⊆ L m := fun x xm => (mem_sdiff.mp (mem_sdiff.mp xm).1).1
  obtain ⟨h, hr⟩ := exists_rank (D := D) (L m) (H.free.mono_set (H.sub _))
    (by rw [H.wideW]; omega)
  obtain ⟨t, tX, tk⟩ := top_sink (D := D) (h := h)
    (fun x xm w wm arc => hr x (XW xm) w (XW wm) arc) Xne
  obtain ⟨tWF, tC⟩ := mem_sdiff.mp tX
  obtain ⟨tW, tF⟩ := mem_sdiff.mp tWF
  have ts : D s t = true := by
    have : t ∈ outN D V s := by rw [eq]; exact tWF
    exact (mem_outN.mp this).2
  have nt : outN D V t ⊆ L m ∪ L (m+1) := by
    by_contra hc; exact tC (mem_filter.mpr ⟨tW, hc⟩)
  have heads : outN D V t ⊆ (L (m+1)).erase z := by
    intro x xo
    have tx := (mem_outN.mp xo).2
    rcases mem_union.mp (nt xo) with xW | xN
    · exfalso
      by_cases xF : x ∈ F
      · exact H.free z (n0+1+1+1+1) (by omega) (by omega)
          (.step yV zy (((wk0.snoc (H.sub _ tW) ts).snoc (H.sub _ xW) tx).snoc zV
            (mem_filter.mp xF).2))
      by_cases xC : x ∈ C
      · exact H.noInW xW (mem_filter.mp xC).2 tW tx
      · exact tk x (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xW, xF⟩, xC⟩) tx
    · refine mem_erase.mpr ⟨?_, xN⟩
      rintro rfl; exact tF (mem_filter.mpr ⟨tW, tx⟩)
  have := card_le_card heads
  rw [card_erase_of_mem zm] at this
  have := H.quota m (by omega) le_rfl t tW
  have := H.narrowN
  omega

end WideC

/-- **Law S, two adjacent unit-wide layers below the top, slack `q ≥ r + 3`.** Profile
`(r^{m-2}, r+1, r+1, ≤ r)`: `WideC` (flat forward-closed `L 1 … L (m-2)`, `|L (m-1)| = |L m| = r + 1`,
`|L (m+1)| ≤ r`, `3 ≤ m ≤ r`, `r + 3 ≤ q`, BFS hypotheses). Some `z ∈ L (m+1)` has all heads in
`L (m+2)`, so `r ≤ |L (m+2)|`. No range condition on `m` beyond `m ≤ r`, and `r ≥ 3`.
Proof: `cv_inner_core2` with `T` = tails of `L m` (no in-arcs from `L m` by `noInW`, none from the top
by `noNT`), F2 by `noDeep`. -/
theorem lawS_C_slack3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}
    (H : WideC D V L q r m u) (q3 : r + 3 ≤ q) (ne : (L (m + 1)).Nonempty) :
    ∃ z ∈ L (m+1), outN D V z ⊆ L (m+2) ∧ r ≤ (L (m+2)).card := by
  classical
  have r3 := H.r3; have kr := H.kr; have k3 := H.k3; have q2c := H.q2
  set T := (L m).filter (fun c => ¬ outN D V c ⊆ L m ∪ L (m+1)) with hT
  have TW : T ⊆ L m := filter_subset _ _
  obtain ⟨z, zm, hz⟩ := cv_inner_core2 (D := D) (V := V) (q := q) (r := r) (P := L m)
    (N := L (m+1)) (T := T) (Top := L (m+2)) H.disjT H.free (H.sub _) (H.sub _) H.r3
    (by rw [H.wideW]; omega) (by rw [H.wideW]; omega) H.narrowN TW
    (fun p pm _ => H.quota m (by omega) le_rfl p pm)
    (fun p pm pT => by by_contra hc; exact pT (mem_filter.mpr ⟨pm, hc⟩))
    (fun x xP _ s sT arc => H.noInW (TW sT) (mem_filter.mp sT).2 xP arc)
    (fun x xN s sT arc => H.noNT q3 (TW sT) (mem_filter.mp sT).2 xN arc)
    (by
      intro z zm y yo
      obtain ⟨j, jle, yj⟩ := H.stepN z zm y yo
      rcases Nat.eq_zero_or_pos j with e | e
      · exfalso; rw [e] at yj
        have e0 := walk_zero (H.depth 0 (by omega) y yj)
        have wk := H.depthN z zm
        rw [e0] at wk
        exact H.free y (m+1+1) (by omega) (by omega)
          (wk.snoc (mem_outN.mp yo).1 (mem_outN.mp yo).2)
      by_cases jk : j ≤ m - 1
      · exact (H.noDeep q3 zm yo e jk yj).elim
      rcases (show j = m ∨ j = m + 1 ∨ j = m + 2 by omega) with e' | e' | e'
      · rw [e'] at yj; exact mem_union_left _ (mem_union_left _ yj)
      · rw [e'] at yj; exact mem_union_left _ (mem_union_right _ yj)
      · rw [e'] at yj; exact mem_union_right _ yj)
    ne
  exact ⟨z, zm, hz, (H.quotaN z zm).trans (card_le_card hz)⟩

#print axioms WideC.tails_le_two
#print axioms WideC.noDeep
#print axioms lawS_C_slack3

/-! ### (C) at slack two through the closed-core far engine (`ExtUniformFar.uniform_cv_step`) -/

/-- The closed core of a layer: its non-tails. -/
def coreY (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (ℓ : ℕ) : Finset ℕ :=
  (L ℓ).filter (fun v => outN D V v ⊆ L ℓ ∪ L (ℓ+1))

theorem mem_coreY {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {ℓ x : ℕ} :
    x ∈ coreY D V L ℓ ↔ x ∈ L ℓ ∧ outN D V x ⊆ L ℓ ∪ L (ℓ+1) := mem_filter

namespace WideC
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}

/-- The suffix excess of the profile `(r^{m-2}, r+1, r+1)`. -/
theorem sE_val (H : WideC D V L q r m u) : ∀ d ℓ, ℓ + d = m →
    ExtUniformFar.suffixExcess L r ℓ (m+1) = if d = 0 then 0 else if d = 1 then 1 else 2 := by
  have k3 := H.k3
  intro d
  induction d with
  | zero =>
    intro ℓ hl
    have e : ℓ = m + 1 - 1 := by omega
    rw [e, ExtUniformFar.suffixExcess_self L r (m+1) (by omega)]; simp
  | succ d ih =>
    intro ℓ hl
    rw [ExtUniformFar.suffixExcess_step L r ℓ (m+1) (by omega), ih (ℓ+1) (by omega)]
    rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with e | e | e
    · have hc : (L (ℓ+1)).card = r + 1 := by rw [show ℓ + 1 = m by omega]; exact H.wideW
      subst e; rw [hc]; push_cast; simp
    · have hc : (L (ℓ+1)).card = r + 1 := by rw [show ℓ + 1 = m - 1 by omega]; exact H.wide
      subst e; rw [hc]; push_cast; norm_num
    · have hc : (L (ℓ+1)).card = r := H.size (ℓ+1) (by omega) (by omega)
      rw [hc, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

theorem sE_bounds (H : WideC D V L q r m u) {ℓ : ℕ} (hl : ℓ ≤ m) :
    0 ≤ ExtUniformFar.suffixExcess L r ℓ (m+1) ∧ ExtUniformFar.suffixExcess L r ℓ (m+1) ≤ 2 ∧
    (ℓ + 1 = m → ExtUniformFar.suffixExcess L r ℓ (m+1) = 1) := by
  have := H.sE_val (m - ℓ) ℓ (by omega)
  rw [this]
  split_ifs with h1 h2
  · exact ⟨by omega, by omega, fun h => by omega⟩
  · exact ⟨by omega, by omega, fun _ => rfl⟩
  · exact ⟨by omega, by omega, fun h => by omega⟩

/-- Core sizes: `r` on the flat layers and on `U` (at most one tail), `≥ r - 1` on `W`. -/
theorem core_card (H : WideC D V L q r m u) {ℓ : ℕ} (l1 : 1 ≤ ℓ) (lm : ℓ ≤ m) :
    r - 1 ≤ (coreY D V L ℓ).card ∧ (coreY D V L ℓ).card ≤ r + 1 := by
  have k3 := H.k3
  have Lc : (L ℓ).card ≤ r + 1 := by
    rcases (show ℓ ≤ m - 2 ∨ ℓ = m - 1 ∨ ℓ = m by omega) with h | h | h
    · rw [H.size ℓ l1 h]; omega
    · rw [h, H.wide]
    · rw [h, H.wideW]
  have split := card_filter_add_card_filter_not (s := L ℓ)
    (fun v => outN D V v ⊆ L ℓ ∪ L (ℓ+1))
  refine ⟨?_, (card_le_card (filter_subset _ _)).trans Lc⟩
  unfold coreY
  rcases (show ℓ ≤ m - 2 ∨ ℓ = m - 1 ∨ ℓ = m by omega) with h | h | h
  · have : (L ℓ).filter (fun v => ¬ outN D V v ⊆ L ℓ ∪ L (ℓ+1)) = ∅ := by
      rw [filter_eq_empty_iff]; intro v vm hv; exact hv (H.toWideU.keep ℓ l1 h v vm)
    rw [this, card_empty, H.size ℓ l1 h] at split; omega
  · subst h
    have t1 : ((L (m-1)).filter (fun v => ¬ outN D V v ⊆ L (m-1) ∪ L (m-1+1))).card ≤ 1 := by
      rw [card_le_one]; intro a am b bm
      obtain ⟨aU, at'⟩ := mem_filter.mp am
      obtain ⟨bU, bt⟩ := mem_filter.mp bm
      rw [show m - 1 + 1 = m by omega] at at' bt
      exact H.toWideU.tail_unique H.q2 aU bU at' bt
    rw [H.wide] at split; omega
  · subst h
    have t2 := H.tails_le_two
    rw [H.wideW] at split; omega

/-- The core is closed: heads of a non-tail inside its layer are non-tails. -/
theorem core_closed (H : WideC D V L q r m u) {ℓ v : ℕ} (l1 : 1 ≤ ℓ) (lm : ℓ ≤ m)
    (vY : v ∈ coreY D V L ℓ) : outN D V v ⊆ coreY D V L ℓ ∪ L (ℓ+1) := by
  have k3 := H.k3
  obtain ⟨vL, vnt⟩ := mem_coreY.mp vY
  intro x xo
  rcases mem_union.mp (vnt xo) with xL | xL
  · refine mem_union_left _ (mem_coreY.mpr ⟨xL, ?_⟩)
    rcases (show ℓ ≤ m - 2 ∨ ℓ = m - 1 ∨ ℓ = m by omega) with h | h | h
    · exact H.toWideU.keep ℓ l1 h x xL
    · subst h
      rw [show m - 1 + 1 = m by omega] at *
      by_contra hc
      exact H.toWideU.noIntoTail H.q2 xL hc (mem_union_left _ vL) (mem_outN.mp xo).2
    · subst h
      by_contra hc
      exact H.noInW xL hc vL (mem_outN.mp xo).2
  · exact mem_union_right _ xL

/-- One escape certificate for `uniform_cv_step`: a walk of length `1` or `2` into a core vertex
of `L j'` (`1 ≤ j' ≤ m - 1`), budget `β = r`. -/
theorem esc (H : WideC D V L q r m u) (hR : 2 * (r + 1) ≤ (r - m - 1) * (r - m))
    {a y' d j' : ℕ} (j1 : 1 ≤ j') (jm : j' ≤ m - 1) (ym : y' ∈ coreY D V L j')
    (wk : Walk D V a y' d) (d1 : 1 ≤ d) (d2 : d ≤ 2) :
    ∃ (j'' y'' d' β C : ℕ), 1 ≤ j'' ∧ j'' ≤ m + 1 - 2 ∧ y'' ∈ coreY D V L j'' ∧
      Walk D V a y'' d' ∧ 1 ≤ d' ∧ d' + β ≤ q ∧
      (∀ m', j'' < m' → m' ≤ m + 1 - 1 →
        (β : ℤ) - ((m + 1 - m' : ℕ) : ℤ) - ExtUniformFar.suffixExcess L r m' (m + 1) ≤
          ((coreY D V L m').card : ℤ)) ∧
      (C : ℤ) ≤ (β : ℤ) - ((m + 1 - 1 - j'' : ℕ) : ℤ) - ExtUniformFar.suffixExcess L r j'' (m + 1) ∧
      2 * (coreY D V L j'').card ≤ C * (C + 1) := by
  have k3 := H.k3; have q2 := H.q2; have r3 := H.r3
  have rm : m + 2 ≤ r := by
    by_contra hc
    have e : r - m - 1 = 0 := by omega
    rw [e, zero_mul] at hR; omega
  have hs := H.sE_bounds (ℓ := j') (by omega)
  refine ⟨j', y', d, r, r - (m - j') - (if j' + 1 = m then 1 else 2), j1, by omega, ym, wk, d1,
    by omega, ?_, ?_, ?_⟩
  · intro m' h1 h2
    have := H.sE_bounds (ℓ := m') (by omega)
    have := (H.core_card (ℓ := m') (by omega) (by omega)).1
    omega
  · split_ifs with h
    · have := hs.2.2 h; omega
    · omega
  · have hc := (H.core_card j1 (by omega)).2
    have hC : r - m - 1 ≤ r - (m - j') - (if j' + 1 = m then 1 else 2) := by
      split_ifs <;> omega
    calc 2 * (coreY D V L j').card ≤ 2 * (r + 1) := by omega
      _ ≤ (r - m - 1) * (r - m) := hR
      _ ≤ _ := Nat.mul_le_mul hC (by omega)

end WideC

/-- **Law S, two adjacent unit-wide layers below the top, slack `q ≥ r + 2`.** `WideC` and the range
condition `2 (r + 1) ≤ (r - m - 1)(r - m)` (true on the whole Law S range `m + 2 ≤ ⌈q/2⌉` at
`q = r + 2` for `r ≥ 8`): some `z ∈ L (m+1)` has all heads in `L (m+2)`.
Proof: `ExtUniformFar.uniform_cv_step` with the cores `coreY` (non-tails); Core-Floor from
`core_card` (`|Y_W| ≥ r - 1` by `tails_le_two`); deep heads escape in one step, or in two through the
back head of `U`'s tail; heads into tails of `W` escape through the tail's back head. -/
theorem lawS_C_slack2 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r m u : ℕ}
    (H : WideC D V L q r m u) (hR : 2 * (r + 1) ≤ (r - m - 1) * (r - m))
    (ne : (L (m + 1)).Nonempty) :
    ∃ z ∈ L (m+1), outN D V z ⊆ L (m+2) ∧ r ≤ (L (m+2)).card := by
  have k3 := H.k3; have q2 := H.q2; have kr := H.kr; have r3 := H.r3
  have P : ExtUniformFar.ClosedCorePrefix D V L (coreY D V L) q r (m+1) u :=
    { free := H.free, sub := H.sub, r3 := H.r3, rq := by have := H.rq; omega,
      k2 := by omega, kq := by omega,
      depth := by
        intro i hi x xm
        rcases (show i ≤ m ∨ i = m + 1 by omega) with h | h
        · exact H.depth i h x xm
        · subst h; exact H.depthN x xm
      topPrevLo := by rw [show m + 1 - 1 = m by omega, H.wideW]; omega
      topPrevHi := by rw [show m + 1 - 1 = m by omega, H.wideW]; omega
      narrow := H.narrowN
      disj := by rw [show m + 1 - 1 = m by omega]; exact H.disjT
      quota := by
        intro i i1 hi v vm
        rcases (show i ≤ m ∨ i = m + 1 by omega) with h | h
        · exact H.quota i i1 h v vm
        · subst h; exact H.quotaN v vm
      step := by
        intro i i1 hi v vm x xo
        rcases (show i ≤ m ∨ i = m + 1 by omega) with h | h
        · exact H.step i i1 h v vm x xo
        · subst h; exact H.stepN v vm x xo
      YL := fun ℓ _ _ => filter_subset _ _
      Ysmall := fun ℓ l1 lm => (H.core_card l1 (by omega)).2.trans (by omega)
      Ycl := fun ℓ l1 lm v vY => H.core_closed l1 (by omega) vY }
  have res := ExtUniformFar.uniform_cv_step P ne
    (by
      intro z zm y yo j j1 jk yj
      by_cases yc : y ∈ coreY D V L j
      · exact H.esc hR j1 (by omega) yc (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.refl y))
          le_rfl (by omega)
      · have yt : ¬ outN D V y ⊆ L j ∪ L (j+1) := fun h => yc (mem_coreY.mpr ⟨yj, h⟩)
        have jU : j = m - 1 := by
          by_contra hne
          exact yt (H.toWideU.keep j j1 (by omega) y yj)
        subst jU
        rw [show m - 1 + 1 = m by omega] at yt
        obtain ⟨w, wo, j', j'1, j'm, wj'⟩ := H.toWideU.tail_head yj yt
        have wc : w ∈ coreY D V L j' := mem_coreY.mpr ⟨wj', H.toWideU.keep j' j'1 j'm w wj'⟩
        exact H.esc hR j'1 (by omega) wc
          (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2
            (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega) le_rfl)
    (by
      intro x xm s sm arc
      rw [show m + 1 - 1 = m by omega] at sm
      obtain ⟨sW, sc⟩ := mem_sdiff.mp sm
      have st : ¬ outN D V s ⊆ L m ∪ L (m+1) := fun h => sc (mem_coreY.mpr ⟨sW, h⟩)
      obtain ⟨w, wo, j', j'1, j'm, wj'⟩ := H.tW_head sW st
      have wc : w ∈ coreY D V L j' := by
        refine mem_coreY.mpr ⟨wj', ?_⟩
        rcases (show j' ≤ m - 2 ∨ j' = m - 1 by omega) with h | h
        · exact H.toWideU.keep j' j'1 h w wj'
        · subst h
          rw [show m - 1 + 1 = m by omega]
          by_contra hc
          exact H.toWideU.noIntoTail H.q2 wj' hc (mem_union_right _ sW) (mem_outN.mp wo).2
      exact H.esc hR j'1 j'm wc
        (.step (H.sub _ sW) arc (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)))
        (by omega) le_rfl)
  obtain ⟨z, zm, hz, hc⟩ := res
  exact ⟨z, zm, hz, hc⟩

#print axioms lawS_C_slack2

end LeanCH.BR.ClaudeLawS2

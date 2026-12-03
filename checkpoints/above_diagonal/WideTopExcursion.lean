import checkpoints.above_diagonal.RelV
import checkpoints.shen_extension.R10FlatDiagonal

/-!
# Generalized Wide-Top Excursion, Shaved-Suffix Detachment, and First-Excursion Closure
(`checkpoints/above_diagonal/WideTopExcursion.lean`)

Self-contained module sitting directly on `RelV` and `R10FlatDiagonal` (zero dependency on the
legacy `claude_LawS*` or `ext_*` stacks), proving:

1. `flat_far_parent` & `short_access`: every raw back-arc from `L kTop` above a flat prefix
   `L 1 … L (kTop - 1)` (`10 ≤ r ≤ q`, `2 ≤ kTop ≤ (r + 1) / 2`) reaches `safe (kTop - 1)` in
   at most `2` steps.
2. `e_excess_proper`: arbitrary-`e ≥ 0` generalization of `two_excess_proper`, showing that the
   in-layer tail closure `Tl` of `L kTop` (`|L kTop| = r + e`) is strictly proper (`|Tl| < |L kTop|`).
3. `flat_killed_sound`: combines `e_excess_proper` with `CHdegAt` strong induction on `G = L kTop \ Tl`
   to kill EVERY flat-prefix dip (`r + e ≤ q + loss` or `r + e ≤ 2 * q ∧ 1 ≤ loss`).
4. `proper_core_fans`, `flat_prefix_exit`, and `shaved_suffix_closed`: on the diagonal `q = r` with
   `A = 1`, `G = L (m0 + 1)` is a complete fan onto `L (m0 + 2)` (`|L (m0 + 2)| = r - 1`), and
   `U_tail = L (m0 + 2) ∪ … ∪ L k` detaches cleanly as a closed layer family up to `L (k + 2)`.
5. `dropZeroCheck_sound`: zero-recursion first-excursion split (`[j0 + 1 .. m0 + 1]`) closing EVERY
   `x = 0` configuration via `flat_killed_sound`, `utail_rampV3_close`, and `rampV3_close`.
-/

set_option linter.style.longLine false

namespace LeanCH.AboveDiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3
open LeanCH.BR.ClaudeTsmall (DiagH NT TF above Near above_card_lt exists_head Y_in_le Y_descend)

/-! ### 1. Tail Closure, Ancestors, and Ranked-Hit Primitives -/

/-- Backward-closure inside `L k` of all vertices of `L k` having a back-arc below `L k`. -/
noncomputable def Tl (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (k : ℕ) : Finset ℕ := by
  classical exact (L k).filter fun x => ∃ b ∈ L k, (∃ n, Walk D (L k) x b n) ∧ ¬ NT D V L k b

theorem mem_Tl {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k x : ℕ} :
    x ∈ Tl D V L k ↔ x ∈ L k ∧ ∃ b ∈ L k, (∃ n, Walk D (L k) x b n) ∧ ¬ NT D V L k b := by
  classical exact mem_filter

theorem Tl_sub {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ} :
    Tl D V L k ⊆ L k := by
  classical exact filter_subset _ _

/-- Closed core `L k \ Tl`: every vertex of `L k \ Tl` sends all its out-arcs into `(L k \ Tl) ∪ L (k + 1)`. -/
theorem core_closed {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k v : ℕ}
    (hv : v ∈ L k \ Tl D V L k) :
    outN D V v ⊆ (L k \ Tl D V L k) ∪ L (k + 1) := by
  obtain ⟨vk, vnt⟩ := mem_sdiff.mp hv
  have hNT : NT D V L k v := by
    by_contra bad
    exact vnt (mem_Tl.mpr ⟨vk, v, vk, ⟨0, .refl v⟩, bad⟩)
  intro w hw
  rcases mem_union.mp (hNT hw) with wk | wk1
  · refine mem_union_left _ (mem_sdiff.mpr ⟨wk, fun wtl => vnt ?_⟩)
    obtain ⟨_, b, bk, ⟨n, path⟩, bad⟩ := mem_Tl.mp wtl
    exact mem_Tl.mpr ⟨vk, b, bk, ⟨n + 1, .step wk (mem_outN.mp hw).2 path⟩, bad⟩
  · exact mem_union_right _ wk1

/-- Non-tail vertices of layer `i`. -/
private noncomputable def safe (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (i : ℕ) : Finset ℕ := by
  classical exact (L i).filter (NT D V L i)

/-- Vertices of `B` reaching `b` inside `B`. -/
private noncomputable def ancestors (D : CH.Digraph) (B : Finset ℕ) (b : ℕ) : Finset ℕ := by
  classical exact B.filter fun x => ∃ n, Walk D B x b n

/-- Vertices of `B` reaching `b` inside `B` in at most `t` steps. -/
private noncomputable def within (D : CH.Digraph) (B : Finset ℕ) (b t : ℕ) : Finset ℕ := by
  classical exact B.filter fun x => Near D B x t b

private theorem within_sub {D : CH.Digraph} {B : Finset ℕ} {b t : ℕ} :
    within D B b t ⊆ ancestors D B b := by
  classical
  intro x hx
  obtain ⟨xB, n, _, w⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xB, n, w⟩

private theorem within_growth {D : CH.Digraph} {B : Finset ℕ} {b : ℕ} (hb : b ∈ B) (t : ℕ) :
    min (ancestors D B b).card (t + 1) ≤ (within D B b t).card := by
  classical
  induction t with
  | zero =>
    have mem : b ∈ within D B b 0 := mem_filter.mpr ⟨hb, 0, le_rfl, .refl b⟩
    exact (min_le_right _ _).trans (card_pos.mpr ⟨b, mem⟩)
  | succ t ih =>
    have inc : within D B b t ⊆ within D B b (t + 1) := by
      intro x hx
      obtain ⟨xm, n, nt, w⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xm, n, by omega, w⟩
    by_cases eq : within D B b (t + 1) ⊆ within D B b t
    · have pull : ∀ {x z n}, Walk D B x z n → x ∈ B → z ∈ within D B b t → x ∈ within D B b t := by
        intro x z n w
        induction w with
        | refl => exact fun _ h => h
        | step ym xy _ ihw =>
          intro xm hz
          obtain ⟨_, n, nt, path⟩ := mem_filter.mp (ihw ym hz)
          exact eq (mem_filter.mpr ⟨xm, n + 1, by omega, .step ym xy path⟩)
      apply (min_le_left _ _).trans (card_le_card ?_)
      intro x hx
      obtain ⟨xm, n, w⟩ := mem_filter.mp hx
      exact inc (pull w xm (mem_filter.mpr ⟨hb, 0, by omega, .refl b⟩))
    · have grow := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc, fun h => eq h.ge⟩)
      omega

private theorem ranked_hit {D : CH.Digraph} {V A B P : Finset ℕ} {r m : ℕ}
    {rank : ℕ → ℕ} (order : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (price : (B \ P).card + m ≤ r) (mpos : 0 < m) :
    ∀ t a, a ∈ A → (above rank A a).card < m * t → ∃ z ∈ P, Near D V a t z := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    intro a aA room
    by_cases hit : ∃ z ∈ P, z ∈ outN D V a
    · obtain ⟨z, zP, az⟩ := hit
      exact ⟨z, zP, 1, by omega, .step (mem_outN.mp az).1 (mem_outN.mp az).2 (.refl z)⟩
    have split : outN D V a ⊆ (outN D V a ∩ A) ∪ (B \ P) := by
      intro z az
      rcases mem_union.mp (rows a aA az) with za | zb
      · exact mem_union_left _ (mem_inter.mpr ⟨az, za⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨zb, fun zP => hit ⟨z, zP, az⟩⟩)
    have counts := (card_le_card split).trans (card_union_le _ _)
    have degree := deg a aA
    have heads : m ≤ (outN D V a ∩ A).card := by omega
    obtain ⟨w, hw, drop⟩ := exists_head rank (X := A) (x := a) inter_subset_right
      (card_pos.mp (mpos.trans_le heads))
      (fun v hv => order a aA v (mem_inter.mp hv).2 (mem_outN.mp (mem_inter.mp hv).1).2)
    rw [Nat.mul_succ] at room
    obtain ⟨z, zP, n, nt, path⟩ := ih w (mem_inter.mp hw).2 (by omega)
    have aw := mem_outN.mp (mem_inter.mp hw).1
    exact ⟨z, zP, n + 1, by omega, .step aw.1 aw.2 path⟩

private theorem return_cap_width {D : CH.Digraph} {V A B : Finset ℕ} {b q r m t j a : ℕ}
    {rank : ℕ → ℕ} (free : QFree D V q) (bv : B ⊆ V) (hb : b ∈ B)
    (order : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (am : a ∈ A) {s : ℕ} (ba : Walk D V b a s) (sp : 0 < s)
    (budget : s + t + j ≤ q) (capacity : A.card ≤ m * t) (mpos : 0 < m)
    (priceBound : B.card + m ≤ r + (j + 1)) :
    (ancestors D B b).card ≤ j := by
  classical
  by_contra! large
  let P := within D B b j
  have count := within_growth (D := D) hb j
  change min _ _ ≤ P.card at count
  have PS : P ⊆ B := filter_subset _ _
  rw [min_eq_right large] at count
  have rem := card_sdiff_add_card_eq_card PS
  have price : (B \ P).card + m ≤ r := by omega
  obtain ⟨x, xP, n, nt, ax⟩ := ranked_hit order rows deg price mpos t a am
    ((above_card_lt (h := rank) am).trans capacity)
  obtain ⟨_, k, kj, xb⟩ := mem_filter.mp xP
  exact free b (s + n + k) (by omega) (by omega) ((ba.append ax).append (xb.mono bv))

open Classical in
/-- Asymmetry double-counting on `T`: when `2 * t ≤ q`, some `z ∈ T` reaches strictly fewer than
`|T| / 2` other vertices of `T` in `≤ t` steps inside `V`. -/
private theorem relV_two_traversals {D : CH.Digraph} {V T : Finset ℕ} {q t : ℕ}
    (free : QFree D V q) (budget : 2 * t ≤ q) (ne : T.Nonempty) :
    ∃ z ∈ T, 2 * (T.filter (fun x => RelV D V t z x)).card < T.card := by
  classical
  by_contra! hall
  have hsum_eq := sum_outR_eq_sum_inR (U := T) (RelV D V t)
  have hpair : ∀ z ∈ T, (T.filter (fun x => RelV D V t z x)).card +
      (T.filter (fun y => RelV D V t y z)).card + 1 ≤ T.card := by
    intro z hz
    let outR := T.filter (fun x => RelV D V t z x)
    let inR := T.filter (fun y => RelV D V t y z)
    have hdisj : Disjoint outR inR := disjoint_left.mpr fun w h1 h2 =>
      relV_asymm free budget (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsub : insert z (outR ∪ inR) ⊆ T := by
      intro w hw; rcases mem_insert.mp hw with rfl | hw'
      · exact hz
      · rcases mem_union.mp hw' with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [outR, inR, relV_irrefl]), card_union_of_disjoint hdisj] at hc
    omega
  have h1 : T.card * T.card ≤ 2 * ∑ z ∈ T, (T.filter (fun x => RelV D V t z x)).card := by
    calc T.card * T.card = ∑ _z ∈ T, T.card := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ ∑ z ∈ T, (2 * (T.filter (fun x => RelV D V t z x)).card) := sum_le_sum hall
      _ = 2 * ∑ z ∈ T, (T.filter (fun x => RelV D V t z x)).card := (mul_sum _ _ _).symm
  have h2 : 2 * ∑ z ∈ T, (T.filter (fun x => RelV D V t z x)).card + T.card ≤ T.card * T.card := by
    calc 2 * ∑ z ∈ T, (T.filter (fun x => RelV D V t z x)).card + T.card
        = ∑ z ∈ T, ((T.filter (fun x => RelV D V t z x)).card +
            (T.filter (fun y => RelV D V t y z)).card + 1) := by
          rw [sum_add_distrib, sum_add_distrib, ← hsum_eq, sum_const_nat (fun _ _ => rfl), mul_one]; ring
      _ ≤ ∑ _z ∈ T, T.card := sum_le_sum hpair
      _ = T.card * T.card := sum_const_nat fun _ _ => rfl
  have hpos := card_pos.mpr ne
  omega

/-! ### 2. Flat-Prefix Safe March, Triangular Far-Bound, and `short_access` -/

private theorem above_count {h : ℕ → ℕ} {X S : Finset ℕ} {m : ℕ} (SX : S ⊆ X) (ne : S.Nonempty)
    (hS : ∀ w ∈ S, m ≤ (above h X w).card) : S.card + m ≤ X.card := by
  classical
  obtain ⟨w0, w0S, hw0⟩ := exists_max_image S h ne
  have dj : Disjoint S (above h X w0) := by
    rw [disjoint_left]
    intro w wS wa
    have h1 := (mem_filter.mp wa).2
    have h2 := hw0 w wS
    omega
  have c := card_le_card (union_subset SX (filter_subset (fun y => h w0 < h y) X))
  dsimp only [above] at dj
  rw [card_union_of_disjoint dj] at c
  have := hS w0 w0S
  dsimp only [above] at this
  omega

private theorem far_base {D : CH.Digraph} {V Y N : Finset ℕ} {r β y x : ℕ} {hY : ℕ → ℕ}
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, D a b = true → hY a < hY b)
    (Ycl : ∀ v ∈ Y, outN D V v ⊆ Y ∪ N) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hN : N.card ≤ r) (xN : x ∈ N) (far : ¬ Near D V y β x) :
    ∀ c, ∀ w ∈ Y, ∀ m, Near D V y m w → m + c + 1 = β → c + 1 ≤ (above hY Y w).card := by
  classical
  have pos : ∀ w ∈ Y, ∀ m, Near D V y m w → m + 1 ≤ β → (outN D V w ∩ Y).Nonempty := by
    intro w wY m nw hm
    have nx : x ∉ outN D V w := fun hx => far ((nw.next hx).mono hm)
    have sp : outN D V w ⊆ (outN D V w ∩ Y) ∪ N.erase x := by
      intro z zm
      rcases mem_union.mp (Ycl w wY zm) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨fun e => nx (e ▸ zm), h⟩)
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V w ∩ Y) (N.erase x)
    have c3 := card_erase_of_mem xN
    have := qY w wY
    have := card_pos.mpr ⟨x, xN⟩
    exact card_pos.mp (by omega)
  intro c
  induction c with
  | zero =>
    intro w wY m nw hm
    have := Y_in_le hr (V := V) wY
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega
  | succ c ih =>
    intro w wY m nw hm
    obtain ⟨w', w'Y, nw', -, le⟩ := Y_descend hr wY nw (pos w wY m nw (by omega))
    have := ih w' w'Y (m + 1) nw' (by omega)
    have := card_pos.mpr (pos w wY m nw (by omega))
    omega

private theorem tri_descent {D : CH.Digraph} {V X : Finset ℕ} {h : ℕ → ℕ} {y C : ℕ}
    (hr : ∀ a ∈ X, ∀ b ∈ X, D a b = true → h a < h b)
    (lv : ∀ v ∈ X, ∀ n, Near D V y n v → C - n ≤ (outN D V v ∩ X).card) :
    ∀ t m, m + t = C → ∀ v ∈ X, Near D V y m v → t * (t + 1) ≤ 2 * (above h X v).card := by
  intro t
  induction t with
  | zero => intros; simp
  | succ t ih =>
    intro m hm v vm nv
    have hv := lv v vm m nv
    have hpos : (outN D V v ∩ X).Nonempty := card_pos.mp (by omega)
    obtain ⟨v', v'm, nv', -, le⟩ := Y_descend hr vm nv hpos
    have ih' := ih (m + 1) (by omega) v' v'm nv'
    have hstep : (t + 1) * (t + 1 + 1) = t * (t + 1) + 2 * (t + 1) := by ring
    omega

/-- Flat-prefix far-bound level propagation across closed cores `Y ℓ ⊆ L ℓ` (`|L m| = r`). -/
private theorem far_level_flat {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y x j : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 1 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (Lflat : ∀ m, j < m → m ≤ k - 1 → (L m).card = r)
    (coreFloor : ∀ m, j < m → m ≤ k - 1 → β ≤ (k - m) + (Y m).card)
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) :
    ∀ i ℓ, ℓ + i = k - 1 → j ≤ ℓ → ∀ v ∈ Y ℓ, ∀ n, Near D V y n v →
      β ≤ n + i + (above (h ℓ) (Y ℓ) v).card ∧
      (1 ≤ i → β ≤ n + i + (outN D V v ∩ Y ℓ).card) := by
  classical
  have base := far_base (hr (k - 1) (by omega) le_rfl)
    (fun v hv => by have := Ycl (k - 1) (by omega) le_rfl v hv; rwa [show k - 1 + 1 = k by omega] at this)
    (qY (k - 1) (by omega) le_rfl) hN xN far
  intro i
  induction i with
  | zero =>
    intro ℓ hℓ hj v vm n nv
    have eℓ : ℓ = k - 1 := by omega
    subst eℓ
    refine ⟨?_, fun h1 => by omega⟩
    by_cases hn : n + 1 ≤ β
    · have hb := base (β - n - 1) v vm n nv (by omega); omega
    · omega
  | succ i ih =>
    intro ℓ hℓ hj v vm n nv
    have hℓlt : ℓ + 1 ≤ k - 1 := by omega
    set S := outN D V v ∩ Y (ℓ + 1)
    set F := L (ℓ + 1) \ Y (ℓ + 1)
    have Sbig : S.card + (β - (n + (i + 1))) ≤ (Y (ℓ + 1)).card := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]
        have hcf := coreFloor (ℓ + 1) (by omega) hℓlt
        omega
      · refine above_count (h := h (ℓ + 1)) inter_subset_right ne fun w wm => ?_
        have hw := (ih (ℓ + 1) (by omega) (by omega) w (mem_inter.mp wm).2 (n + 1)
          (nv.next (mem_inter.mp wm).1)).1
        omega
    have sp : outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F) := by
      intro z zm
      rcases mem_union.mp (Ycl ℓ hj (by omega) v vm zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · by_cases zY : z ∈ Y (ℓ + 1)
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨zm, zY⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h1, zY⟩))
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ Y ℓ) (S ∪ F)
    have c3 := card_union_le S F
    have hsplit : F.card + (Y (ℓ + 1)).card = (L (ℓ + 1)).card :=
      card_sdiff_add_card_eq_card (YL (ℓ + 1) (by omega) hℓlt)
    have hLf := Lflat (ℓ + 1) (by omega) hℓlt
    have hq := qY ℓ hj (by omega) v vm
    have hin : β ≤ n + (i + 1) + (outN D V v ∩ Y ℓ).card := by omega
    have hab := Y_in_le (hr ℓ hj (by omega)) (V := V) vm
    exact ⟨by omega, fun _ => hin⟩

private theorem bfs_diag {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (kr : k + 1 ≤ r)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r) :
    DiagH D V (bfs D V u) q r k u :=
  ⟨free, bfs_sub hu, r3, rq, kr, fun i _ => bfs_depth i, flat,
    fun i _ _ v vi => deg v (bfs_sub hu i vi), fun i _ _ _ hv _ hx => bfs_step hu i hv hx⟩

private theorem another {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : DiagH D V L q r k u) {i z : ℕ} (i1 : 1 ≤ i) (ik : i < k) (zm : z ∈ L i) :
    ∃ v ∈ L i, v ≠ z := by
  have width := H.size i i1 ik
  have r3 := H.r3
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < ((L i).erase z).card by rw [card_erase_of_mem zm]; omega)
  exact ⟨v, (mem_erase.mp hv).2, (mem_erase.mp hv).1⟩

private theorem safe_rows {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : DiagH D V L q r k u) {i x : ℕ} (i1 : 1 ≤ i) (ik : i < k) (hx : x ∈ safe D V L i) :
    outN D V x ⊆ safe D V L i ∪ L (i + 1) := by
  classical
  obtain ⟨xm, nt⟩ := mem_filter.mp hx
  intro z hz
  rcases mem_union.mp (nt hz) with zm | zn
  · refine mem_union_left _ (mem_filter.mpr ⟨zm, ?_⟩)
    by_contra bad
    obtain ⟨_, _, _, _, blind, _⟩ := H.tail_facts i i1 ik z zm bad
    exact blind x xm (fun e => bad (e ▸ nt)) (mem_outN.mp hz).2
  · exact mem_union_right _ zn

private theorem safe_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : DiagH D V L q r k u) {i x : ℕ} (i1 : 1 ≤ i) (ik : i + 1 < k) (hx : x ∈ safe D V L i) :
    ∃ z ∈ safe D V L (i + 1), D x z = true := by
  classical
  obtain ⟨xm, nt⟩ := mem_filter.mp hx
  by_cases clean : ∀ z ∈ L (i + 1), NT D V L (i + 1) z
  · by_contra! none
    have sub : outN D V x ⊆ (L i).erase x := by
      intro z hz
      rcases mem_union.mp (nt hz) with zm | zn
      · exact mem_erase.mpr ⟨fun e => loopfree H.free (by have := H.r3; have := H.rq; omega)
          (H.sub i xm) (e ▸ (mem_outN.mp hz).2), zm⟩
      · exact (none z (mem_filter.mpr ⟨zn, clean z zn⟩) (mem_outN.mp hz).2).elim
    have le := (H.quota i i1 (by omega) x xm).trans (card_le_card sub)
    rw [card_erase_of_mem xm, H.size i i1 (by omega)] at le
    have := H.r3; omega
  · push Not at clean
    obtain ⟨s, sm, bad⟩ := clean
    obtain ⟨_, _, fan, others, _, _⟩ := H.tail_facts (i + 1) (by omega) ik s sm bad
    obtain ⟨z, zm, ne⟩ := another H (by omega) ik sm
    exact ⟨z, mem_filter.mpr ⟨zm, others z zm ne⟩, fan x (by simpa using xm) z zm ne⟩

private theorem safe_march {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : DiagH D V L q r k u) {i j x : ℕ} (i1 : 1 ≤ i) (ij : i ≤ j) (jk : j < k)
    (hx : x ∈ safe D V L i) : ∃ z ∈ safe D V L j, Walk D V x z (j - i) := by
  classical
  induction j, ij using Nat.le_induction with
  | base => exact ⟨x, hx, by simpa using (Walk.refl (D := D) (W := V) x)⟩
  | succ j ij ih =>
    obtain ⟨v, hv, w⟩ := ih (by omega)
    obtain ⟨z, hz, vz⟩ := safe_step H (by omega) jk hv
    refine ⟨z, hz, ?_⟩
    rw [show j + 1 - i = (j - i) + 1 by omega]
    exact w.snoc (H.sub _ (mem_filter.mp hz).1) vz

private theorem safe_size {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : DiagH D V L q r k u) {i : ℕ} (i1 : 1 ≤ i) (ik : i < k) : r ≤ (safe D V L i).card + 1 := by
  classical
  rw [← H.size i i1 ik]
  by_cases all : ∀ v ∈ L i, NT D V L i v
  · have hsub : L i ⊆ safe D V L i := fun v vm => mem_filter.mpr ⟨vm, all v vm⟩
    have := card_le_card hsub; omega
  · push Not at all
    obtain ⟨v, vm, nt⟩ := all
    obtain ⟨_, _, _, others, _, _⟩ := H.tail_facts i i1 ik v vm nt
    have sub : (L i).erase v ⊆ safe D V L i := fun w wm =>
      mem_filter.mpr ⟨(mem_erase.mp wm).2, others w (mem_erase.mp wm).2 (mem_erase.mp wm).1⟩
    have := card_le_card sub
    rw [card_erase_of_mem vm] at this; omega

private theorem parent_chain {D : CH.Digraph} {V : Finset ℕ} {u j k : ℕ}
    (hu : u ∈ V) (_j1 : 1 ≤ j) (jk : j ≤ k) :
    ∀ b ∈ bfs D V u k, ∃ v ∈ bfs D V u j, Walk D V v b (k - j) := by
  induction k, jk using Nat.le_induction with
  | base => exact fun b bm => ⟨b, bm, by simpa using (Walk.refl (D := D) (W := V) b)⟩
  | succ k jk ih =>
    intro b bm
    obtain ⟨p, pm, pb⟩ := bfs_parent hu (by omega) bm
    simp only [Nat.add_sub_cancel] at pm
    obtain ⟨v, vm, vp⟩ := ih p pm
    exact ⟨v, vm, by rw [show k + 1 - j = (k - j) + 1 by omega]; exact vp.snoc (bfs_sub hu _ bm) pb⟩

private theorem flat_far_parent {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : DiagH D V L q r k u) (r10 : 10 ≤ r) (half : k ≤ (r + 1) / 2)
    {j y p : ℕ} (j1 : 1 ≤ j) (deep : j + 3 ≤ k) (ys : y ∈ safe D V L j) (pm : p ∈ L (k - 1)) :
    Near D V y (r - 2) p := by
  classical
  by_contra far
  have ranks (i : ℕ) : ∃ h : ℕ → ℕ, 1 ≤ i → i < k →
      ∀ v ∈ safe D V L i, ∀ w ∈ safe D V L i, D v w = true → h v < h w := by
    by_cases bounds : 1 ≤ i ∧ i < k
    · have sub : safe D V L i ⊆ L i := filter_subset _ _
      obtain ⟨h, order⟩ := exists_rank (D := D) (safe D V L i)
        (H.free.mono_set (sub.trans (H.sub i)))
        ((card_le_card sub).trans ((H.size i bounds.1 bounds.2).le.trans H.rq))
      exact ⟨h, fun _ _ => order⟩
    · exact ⟨fun _ => 0, fun i1 ik => (bounds ⟨i1, ik⟩).elim⟩
  choose h order using ranks
  have sub (i : ℕ) : safe D V L i ⊆ L i := filter_subset _ _
  have cap := (card_le_card (sub j)).trans (H.size j j1 (by omega)).le
  have lv := far_level_flat (D := D) (V := V) (L := L) (Y := safe D V L)
    (r := r) (k := k - 1) (β := r - 2) (y := y) (x := p) (j := j) h (by omega)
    (fun ℓ hℓ1 hℓ2 => order ℓ (by omega) (by omega))
    (fun ℓ _ _ => sub ℓ)
    (fun ℓ hℓ1 hℓ2 _ vm => safe_rows H (by omega) (by omega) vm)
    (fun ℓ hℓ1 hℓ2 v vm => H.quota ℓ (by omega) (by omega) v (sub ℓ vm))
    (fun m hm1 hm2 => H.size m (by omega) (by omega))
    (fun m hm1 hm2 => by have := safe_size H (i := m) (by omega) (by omega); omega)
    (H.size (k - 1) (by omega) (by omega)).le pm far
    (k - 2 - j) j (by omega) le_rfl
  have td := tri_descent (C := r / 2) (order j j1 (by omega)) (fun v vm n nv => by
    have hlv := (lv v vm n nv).2 (by omega)
    omega) (r / 2) 0 (by omega) y ys ⟨0, le_rfl, .refl y⟩
  have top := above_card_lt (h := h j) ys
  have hsq : 2 * (safe D V L j).card ≤ (r / 2) * (r / 2 + 1) := by
    calc 2 * (safe D V L j).card ≤ (r / 2) * 5 := by omega
      _ ≤ (r / 2) * (r / 2 + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Every raw back-arc from `L k` above a flat prefix reaches `safe (k - 1)` in `1 ≤ s ≤ 2` steps. -/
private theorem short_access {D : CH.Digraph} {V : Finset ℕ} {u q r k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r10 : 10 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (half : k ≤ (r + 1) / 2)
    (flat : ∀ i, 1 ≤ i → i < k → (bfs D V u i).card = r)
    {b : ℕ} (bm : b ∈ bfs D V u k) (bad : ¬ NT D V (bfs D V u) k b) :
    ∃ a ∈ safe D V (bfs D V u) (k - 1), ∃ s, 0 < s ∧ s ≤ 2 ∧ Walk D V b a s := by
  classical
  let L := bfs D V u
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  obtain ⟨y, byEdge, j, j1, jk, ym⟩ := H.tail_back (by omega) le_rfl bm bad
  have byWalk : Walk D V b y 1 := .step (mem_outN.mp byEdge).1 (mem_outN.mp byEdge).2 (.refl y)
  have ys : y ∈ safe D V L j := by
    refine mem_filter.mpr ⟨ym, ?_⟩
    by_contra ny
    obtain ⟨_, _, fan, _, _, w, wm, yw⟩ := H.tail_facts j j1 jk y ym ny
    obtain ⟨v, vm, vb⟩ := parent_chain hu j1 jk.le b bm
    by_cases same : v = y
    · subst v; exact free b _ (by omega) (by omega) (byWalk.append vb)
    · have yv : Walk D V y v 2 :=
        .step (H.sub _ wm) yw (.step (H.sub _ vm) (fan w wm v vm same) (.refl v))
      exact free b _ (by omega) (by omega) ((byWalk.append yv).append vb)
  have nearDepth : k ≤ j + 2 := by
    by_contra! deep
    obtain ⟨p, pm, pb⟩ := bfs_parent hu (by omega : 1 ≤ k) bm
    obtain ⟨n, nt, yp⟩ := flat_far_parent H r10 half j1 (by omega) ys pm
    exact free b _ (by omega) (by omega) ((byWalk.append yp).snoc (H.sub _ bm) pb)
  obtain ⟨a, am, ya⟩ := safe_march H j1 (show j ≤ k - 1 by omega) (by omega) ys
  exact ⟨a, am, _, by omega, by omega, byWalk.append ya⟩

/-! ### 3. Generalized `e_excess_proper` (Arbitrary `e ≥ 0`) & `flat_killed_sound` -/

/-- Decidable check for `e_excess_proper` at `(q, r, kTop, e)`. -/
def eExcessProperCheck (q r kTop e : ℕ) : Bool :=
  if 10 ≤ r ∧ r ≤ q ∧ 2 ≤ kTop ∧ 2 * kTop ≤ r + 1 then
    let Rmax := (r + e - 1) / 2
    if Rmax < r then
      let mp := r - Rmax
      let tp := (r + mp - 1) / mp
      (List.range r).any fun m0 =>
        let m := m0 + 1
        let tAnc := (r + m - 1) / m
        let j := max 1 (e + m - 1)
        decide (2 + tAnc + j ≤ q ∧ 2 * (j + 1 + tp) ≤ q)
    else false
  else false

/-- **Generalized `e_excess_proper`:** for arbitrary `e ≥ 0`, if `eExcessProperCheck q r kTop e = true`,
then above a flat prefix `bfs 1 … bfs (kTop - 1)` of width `r`, the tail closure `Tl` of `bfs kTop`
(width `r + e`) is strictly proper (`|Tl| < |bfs kTop|`)! -/
theorem e_excess_proper {D : CH.Digraph} {V : Finset ℕ} {u q r kTop e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (flat : ∀ i, 1 ≤ i → i < kTop → (bfs D V u i).card = r)
    (top : (bfs D V u kTop).card = r + e)
    (hcheck : eExcessProperCheck q r kTop e = true) :
    (Tl D V (bfs D V u) kTop).card < (bfs D V u kTop).card := by
  classical
  unfold eExcessProperCheck at hcheck
  dsimp only at hcheck
  by_cases hbase : 10 ≤ r ∧ r ≤ q ∧ 2 ≤ kTop ∧ 2 * kTop ≤ r + 1
  swap
  · rw [ite_eq_right hbase] at hcheck; exact Bool.noConfusion hcheck
  rw [ite_eq_left hbase] at hcheck
  obtain ⟨r10, rq, k2, hhalf⟩ := hbase
  set Rmax := (r + e - 1) / 2
  by_cases hRmax : Rmax < r
  swap
  · rw [ite_eq_right hRmax] at hcheck; exact Bool.noConfusion hcheck
  rw [ite_eq_left hRmax] at hcheck
  set mp := r - Rmax
  set tp := (r + mp - 1) / mp
  have hmp_pos : 0 < mp := by dsimp only [mp]; omega
  have htp_cap : r ≤ mp * tp := by
    have hrem := Nat.lt_div_mul_add (a := r + mp - 1) hmp_pos
    rw [Nat.mul_comm] at hrem; dsimp only [tp]; omega
  obtain ⟨m0, _, hm0_ok⟩ := List.any_eq_true.mp hcheck
  obtain ⟨hret_clk, hpow_clk⟩ := of_decide_eq_true hm0_ok
  set m := m0 + 1
  set tAnc := (r + m - 1) / m
  set j := max 1 (e + m - 1)
  have hm_pos : 0 < m := by omega
  have htAnc_cap : r ≤ m * tAnc := by
    have hrem := Nat.lt_div_mul_add (a := r + m - 1) hm_pos
    rw [Nat.mul_comm] at hrem; dsimp only [tAnc]; omega
  let L := bfs D V u
  let A := safe D V L (kTop - 1)
  let B := L kTop
  have H := bfs_diag free hu deg (by omega) rq (by omega) flat
  have av : A ⊆ L (kTop - 1) := filter_subset _ _
  have aSize : A.card ≤ r := (card_le_card av).trans (flat (kTop - 1) (by omega) (by omega)).le
  obtain ⟨h, up⟩ := exists_rank A (free.mono_set (av.trans (bfs_sub hu _))) (aSize.trans rq)
  have rows : ∀ x ∈ A, outN D V x ⊆ A ∪ B := fun x xm => by
    simpa only [show kTop - 1 + 1 = kTop by omega] using safe_rows H (by omega) (by omega) xm
  have bSize : B.card = r + e := top
  change (Tl D V L kTop).card < B.card
  by_contra! all
  have eq : Tl D V L kTop = B := eq_of_subset_of_card_le Tl_sub all
  set Tclk := j + 1 + tp
  obtain ⟨z, zm, sparse⟩ := relV_two_traversals (T := B) (t := Tclk) free hpow_clk
    (card_pos.mp (by omega))
  have zt : z ∈ Tl D V L kTop := eq.symm ▸ zm
  obtain ⟨_, b, bm, ⟨n, path⟩, back⟩ := mem_Tl.mp zt
  obtain ⟨a, am, s, sp, st, ba⟩ := short_access free hu deg r10 rq k2 (by omega) flat bm back
  have hjcap : (ancestors D B b).card ≤ j := return_cap_width free (bfs_sub hu kTop) bm up rows
    (fun v vm => deg v (bfs_sub hu _ (av vm))) am ba sp (t := tAnc)
    (by omega) (aSize.trans htAnc_cap) hm_pos (by dsimp only [j]; omega)
  have short : within D B b (j - 1) = ancestors D B b := by
    apply eq_of_subset_of_card_le within_sub
    have hj1 : j - 1 + 1 = j := by dsimp only [j]; omega
    have hbnd : (ancestors D B b).card ≤ (j - 1) + 1 := by omega
    exact (min_eq_left hbnd) ▸ (within_growth (D := D) (B := B) bm (j - 1))
  have za : z ∈ ancestors D B b := mem_filter.mpr ⟨zm, n, path⟩
  obtain ⟨_, jw, jwle, zb⟩ := mem_filter.mp (short.symm ▸ za)
  let R := B.filter (fun x => RelV D V Tclk z x)
  let P := B \ R
  have rs : R ⊆ B := filter_subset _ _
  have remain : (B \ P).card = R.card := by
    change (B \ (B \ R)).card = R.card
    rw [Finset.sdiff_sdiff_eq_self rs]
  have hRle : R.card ≤ Rmax := by dsimp only [R, Rmax]; omega
  have price : (B \ P).card + mp ≤ r := by rw [remain]; dsimp only [mp]; omega
  have room := above_card_lt (X := A) (h := h) am
  obtain ⟨x, xP, l, ltp, ax⟩ := ranked_hit up rows (fun v vm => deg v (bfs_sub hu _ (av vm)))
    price hmp_pos tp a am (lt_of_lt_of_le room (aSize.trans htp_cap))
  have zx := ((zb.mono (bfs_sub hu kTop)).append ba).append ax
  have pos : 1 ≤ jw + s + l := by omega
  have len : jw + s + l ≤ Tclk := by dsimp only [Tclk, j] at jwle ⊢; omega
  have ne : z ≠ x := by
    rintro rfl
    exact free z _ pos (by omega) zx
  have hxR : x ∈ R := mem_filter.mpr ⟨(mem_sdiff.mp xP).1, ne, jw + s + l, len, zx⟩
  exact (mem_sdiff.mp xP).2 hxR

/-- `e_excess_proper` holds analytically at `e = 1` for EVERY `10 ≤ r ≤ q` and `2 ≤ kTop ≤ (r + 1) / 2`! -/
theorem eExcessProperCheck_one {q r kTop : ℕ} (r10 : 10 ≤ r) (rq : r ≤ q)
    (k2 : 2 ≤ kTop) (half : 2 * kTop ≤ r + 1) :
    eExcessProperCheck q r kTop 1 = true := by
  unfold eExcessProperCheck
  dsimp only
  have h1 : 10 ≤ r ∧ r ≤ q ∧ 2 ≤ kTop ∧ 2 * kTop ≤ r + 1 := ⟨r10, rq, k2, half⟩
  have h2 : (r + 1 - 1) / 2 < r := by omega
  rw [ite_eq_left h1, ite_eq_left h2, List.any_eq_true]
  refine ⟨1, List.mem_range.mpr (by omega), decide_eq_true ⟨?_, ?_⟩⟩
  · omega
  · have htp : (r + (r - (r + 1 - 1) / 2) - 1) / (r - (r + 1 - 1) / 2) ≤ 2 :=
      (Nat.div_le_iff_le_mul_add_pred (by omega : 0 < r - (r + 1 - 1) / 2)).mpr (by omega)
    omega

/-- Decidable flat-prefix killer predicate. -/
def flatKilledCheck (q r k e loss : ℕ) : Bool :=
  eExcessProperCheck q r (k + 1) e &&
    (decide (r + e ≤ q + loss) || decide (r + e ≤ 2 * q ∧ 1 ≤ loss))

/-- Strong-induction order lower bound on a proper core `G = L kTop \ Tl`! -/
theorem core_order_lower {D : CH.Digraph} {V : Finset ℕ} {u q r kTop loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r2 : 2 ≤ r) (_rq : r ≤ q) (short : (bfs D V u (kTop + 1)).card + loss < r)
    (proper : (Tl D V (bfs D V u) kTop).card < (bfs D V u kTop).card)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    let G := bfs D V u kTop \ Tl D V (bfs D V u) kTop
    q * (min (r - 1) (r - (bfs D V u (kTop + 1)).card)) < G.card := by
  intro G
  have hGsub : G ⊆ V := sdiff_subset.trans (bfs_sub hu kTop)
  have hGne : G.Nonempty := by
    apply card_pos.mp
    have := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := bfs D V u) (k := kTop))
    change 0 < (bfs D V u kTop \ Tl D V (bfs D V u) kTop).card; omega
  set m := min (r - 1) (r - (bfs D V u (kTop + 1)).card)
  have hm1 : 1 ≤ m := by dsimp only [m]; omega
  have hmr : m < r := by dsimp only [m]; omega
  have hdegG : ∀ v ∈ G, m ≤ (outN D G v).card := by
    intro v hv
    have hcl := core_closed hv
    have hsub : outN D V v ⊆ outN D G v ∪ bfs D V u (kTop + 1) := by
      intro w hw
      rcases mem_union.mp (hcl hw) with h1 | h2
      · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp hw).2⟩)
      · exact mem_union_right _ h2
    have hc := (deg v (hGsub hv)).trans ((card_le_card hsub).trans (card_union_le _ _))
    dsimp only [m]; omega
  exact hInd m hm1 hmr D G hGne hdegG (free.mono_set hGsub)

/-- **`flat_killed_sound`:** kills EVERY flat-prefix dip whenever `flatKilledCheck q r k e loss = true`. -/
theorem flat_killed_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k e loss : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (flat : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = r)
    (top : (bfs D V u (k + 1)).card = r + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hcheck : flatKilledCheck q r k e loss = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  obtain ⟨hexc, hcond⟩ := Bool.and_eq_true_iff.mp (by unfold flatKilledCheck at hcheck; exact hcheck)
  have hbase : 10 ≤ r ∧ r ≤ q := by
    unfold eExcessProperCheck at hexc
    dsimp only at hexc
    by_cases h : 10 ≤ r ∧ r ≤ q ∧ 2 ≤ k + 1 ∧ 2 * (k + 1) ≤ r + 1
    · exact ⟨h.1, h.2.1⟩
    · rw [ite_eq_right h] at hexc; exact Bool.noConfusion hexc
  obtain ⟨r10, rq⟩ := hbase
  have hproper := e_excess_proper free hu deg (fun i i1 ik => flat i i1 (by omega)) top hexc
  have hG := core_order_lower (kTop := k + 1) free hu deg (by omega) rq
    (by rwa [show k + 1 + 1 = k + 2 by omega]) hproper hInd
  dsimp only at hG
  have hGle : (bfs D V u (k + 1) \ Tl D V (bfs D V u) (k + 1)).card ≤ r + e :=
    (card_le_card sdiff_subset).trans top.le
  rw [show k + 1 + 1 = k + 2 by omega] at hG
  have hm_ge : min (r - 1) (loss + 1) ≤ min (r - 1) (r - (bfs D V u (k + 2)).card) := by omega
  rcases Bool.or_eq_true_iff.mp hcond with h1 | h2
  · have hle := of_decide_eq_true h1
    by_cases hloss0 : loss = 0
    · have hm1 : 1 ≤ min (r - 1) (r - (bfs D V u (k + 2)).card) := by omega
      have : q * 1 ≤ q * min (r - 1) (r - (bfs D V u (k + 2)).card) := Nat.mul_le_mul_left q hm1
      omega
    · have hm2 : 2 ≤ min (r - 1) (r - (bfs D V u (k + 2)).card) := by omega
      have : q * 2 ≤ q * min (r - 1) (r - (bfs D V u (k + 2)).card) := Nat.mul_le_mul_left q hm2
      omega
  · obtain ⟨h2q, hloss1⟩ := of_decide_eq_true h2
    have hm2 : 2 ≤ min (r - 1) (r - (bfs D V u (k + 2)).card) := by omega
    have : q * 2 ≤ q * min (r - 1) (r - (bfs D V u (k + 2)).card) := Nat.mul_le_mul_left q hm2
    omega

/-! ### 4. Complete Fan (`proper_core_fans`), `flat_prefix_exit`, and Shaved Suffix (`shaved_suffix_closed`) -/

/-- A `q`-free digraph on `q + 1` vertices with min out-degree `≥ 1` has out-degree EXACTLY `1` everywhere. -/
private theorem qfree_card_succ_out_eq_one {D : CH.Digraph} {G : Finset ℕ} {q : ℕ}
    (free : QFree D G q) (hq : 1 ≤ q) (hcard : G.card = q + 1)
    (hmin : ∀ v ∈ G, 1 ≤ (outN D G v).card) :
    ∀ v ∈ G, (outN D G v).card = 1 := by
  classical
  have hchoose : ∀ x, ∃ y, x ∈ G → y ∈ G ∧ D x y = true := fun x => by
    by_cases hx : x ∈ G
    · obtain ⟨y, hy⟩ := card_pos.mp (hmin x hx); exact ⟨y, fun _ => mem_outN.mp hy⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  choose nxt hnxt using hchoose
  intro v hv
  let f : ℕ → ℕ := fun i => nxt^[i] v
  have hf_mem : ∀ i, f i ∈ G := fun i => by
    induction i with
    | zero => exact hv
    | succ i ih => simp only [f, Function.iterate_succ_apply']; exact (hnxt _ ih).1
  have hf_walk : ∀ i d, Walk D G (f i) (f (i + d)) d := fun i d => by
    induction d with
    | zero => simpa using Walk.refl (D := D) (W := G) (f i)
    | succ d ih =>
      have hstep : f (i + (d + 1)) = nxt (f (i + d)) := by
        simp only [f, show i + (d + 1) = (i + d) + 1 by omega, Function.iterate_succ_apply']
      rw [hstep]
      exact ih.snoc (hnxt _ (hf_mem _)).1 (hnxt _ (hf_mem _)).2
  have hf_inj : ∀ i j, i ≤ q → j ≤ q → f i = f j → i = j := by
    intro i j hi hj heq
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hw := hf_walk i (j - i)
      rw [Nat.add_sub_cancel' hlt.le, ← heq] at hw
      exact free (f i) (j - i) (by omega) (by omega) hw
    · have hw := hf_walk j (i - j)
      rw [Nat.add_sub_cancel' hgt.le, heq] at hw
      exact free (f j) (i - j) (by omega) (by omega) hw
  have himg : (range (q + 1)).image f = G := by
    refine eq_of_subset_of_card_le (fun x hx => by obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact hf_mem i) ?_
    rw [card_image_of_injOn (fun a ha b hb h => hf_inj a b (by have := mem_range.mp ha; omega)
      (by have := mem_range.mp hb; omega) h), card_range, hcard]
  have hf_cyc : f (q + 1) = v := by
    have hmem : f (q + 1) ∈ (range (q + 1)).image f := himg.symm ▸ hf_mem (q + 1)
    obtain ⟨i, hi, heq⟩ := mem_image.mp hmem
    have hiq := mem_range.mp hi
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simpa [f] using heq.symm
    · have hw := hf_walk i (q + 1 - i)
      rw [Nat.add_sub_cancel' (by omega), ← heq] at hw
      exact (free (f i) (q + 1 - i) (by omega) (by omega) hw).elim
  have hsub : outN D G v ⊆ {f 1} := by
    intro w hw
    have hwG := (mem_outN.mp hw).1
    have hvw := (mem_outN.mp hw).2
    have hmem : w ∈ (range (q + 1)).image f := himg.symm ▸ hwG
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
    have hiq := mem_range.mp hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | hi2
    · exact absurd hvw (loopfree free hq hv)
    · exact mem_singleton_self _
    · have hw_back := hf_walk i (q + 1 - i)
      rw [Nat.add_sub_cancel' (by omega), hf_cyc] at hw_back
      exact (free v (q + 1 - i + 1) (by omega) (by omega)
        (Walk.step hwG hvw hw_back)).elim
  have hle := (card_le_card hsub).trans (card_singleton _).le
  have hge := hmin v hv
  omega

/-- **`proper_core_fans`:** on the diagonal `q = r` with `|L kTop| = r + 1`, `|L (kTop + 1)| = r - 1`,
and proper tail closure, EVERY vertex of `L kTop` points to EVERY vertex of `L (kTop + 1)`. -/
theorem proper_core_fans {D : CH.Digraph} {V : Finset ℕ} {u r kTop : ℕ}
    (free : QFree D V r) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r2 : 2 ≤ r) (top : (bfs D V u kTop).card = r + 1)
    (next : (bfs D V u (kTop + 1)).card = r - 1)
    (proper : (Tl D V (bfs D V u) kTop).card < (bfs D V u kTop).card)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt r m) :
    ∀ v ∈ bfs D V u kTop, ∀ z ∈ bfs D V u (kTop + 1), D v z = true := by
  let G := bfs D V u kTop \ Tl D V (bfs D V u) kTop
  have hGgt := core_order_lower (q := r) (loss := 0) free hu deg r2 le_rfl (by omega) proper hInd
  dsimp only at hGgt
  have hm1 : min (r - 1) (r - (bfs D V u (kTop + 1)).card) = 1 := by omega
  rw [hm1, Nat.mul_one] at hGgt
  have hGeq : G = bfs D V u kTop := eq_of_subset_of_card_le sdiff_subset (by dsimp only [G]; omega)
  have hGcard : G.card = r + 1 := by rw [hGeq, top]
  have hmin1 : ∀ v ∈ G, 1 ≤ (outN D G v).card := by
    intro v hv
    have hcl := core_closed hv
    have hsub : outN D V v ⊆ outN D G v ∪ bfs D V u (kTop + 1) := by
      intro w hw
      rcases mem_union.mp (hcl hw) with h1 | h2
      · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp hw).2⟩)
      · exact mem_union_right _ h2
    have hc := (deg v (bfs_sub hu _ (sdiff_subset hv))).trans ((card_le_card hsub).trans (card_union_le _ _))
    omega
  have hout1 := qfree_card_succ_out_eq_one (free.mono_set (sdiff_subset.trans (bfs_sub hu kTop)))
    (by omega) hGcard hmin1
  intro v hv z hz
  have hvG : v ∈ G := hGeq.symm ▸ hv
  have hcl := core_closed hvG
  have hsub : outN D V v \ outN D G v ⊆ bfs D V u (kTop + 1) := by
    intro w hw
    obtain ⟨hwV, hwG⟩ := mem_sdiff.mp hw
    rcases mem_union.mp (hcl hwV) with h1 | h2
    · exact (hwG (mem_outN.mpr ⟨h1, (mem_outN.mp hwV).2⟩)).elim
    · exact h2
  have hdisj : outN D G v ⊆ outN D V v := fun w hw =>
    mem_outN.mpr ⟨bfs_sub hu kTop (sdiff_subset (mem_outN.mp hw).1), (mem_outN.mp hw).2⟩
  have hcard_sdiff := card_sdiff_add_card_eq_card hdisj
  have heq : outN D V v \ outN D G v = bfs D V u (kTop + 1) :=
    eq_of_subset_of_card_le hsub (by
      have hdv := deg v (bfs_sub hu kTop hv)
      have hgv : (outN D G v).card = 1 := hout1 v hvG
      omega)
  have hz_mem : z ∈ outN D V v \ outN D G v := heq.symm ▸ hz
  exact (mem_outN.mp (mem_sdiff.mp hz_mem).1).2

/-- **`flat_prefix_exit`:** every vertex `x ∈ bfs j` (`1 ≤ j < kTop`) in a flat prefix reaches
`bfs kTop` in at most `kTop - j + 2` steps. -/
theorem flat_prefix_exit {D : CH.Digraph} {V : Finset ℕ} {u q r kTop j x : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (rq : r ≤ q) (kr : kTop + 1 ≤ r)
    (flat : ∀ i, 1 ≤ i → i < kTop → (bfs D V u i).card = r)
    (j1 : 1 ≤ j) (jk : j < kTop) (xm : x ∈ bfs D V u j) :
    ∃ w ∈ bfs D V u kTop, ∃ n ≤ kTop - j + 2, Walk D V x w n := by
  classical
  let L := bfs D V u
  have H := bfs_diag free hu deg r3 rq kr flat
  have start : ∃ z ∈ safe D V L j, ∃ n ≤ 2, Walk D V x z n := by
    by_cases nt : NT D V L j x
    · exact ⟨x, mem_filter.mpr ⟨xm, nt⟩, 0, by decide, .refl _⟩
    obtain ⟨_, _, fan, others, _, p, pm, xp⟩ := H.tail_facts j j1 jk x xm nt
    obtain ⟨z, zm, ne⟩ := another H j1 jk xm
    exact ⟨z, mem_filter.mpr ⟨zm, others z zm ne⟩, 2, le_rfl,
      .step (H.sub _ pm) xp (.step (H.sub _ zm) (fan p pm z zm ne) (.refl _))⟩
  obtain ⟨z, zm, n, nt, xz⟩ := start
  obtain ⟨a, am, za⟩ := safe_march H j1 (show j ≤ kTop - 1 by omega) (by omega) zm
  have am' := (mem_filter.mp am).1
  have exit : ∃ w ∈ L kTop, D a w = true := by
    by_contra! none
    have sub : outN D V a ⊆ (L (kTop - 1)).erase a := by
      intro w hw
      have row := (mem_filter.mp am).2 hw
      rw [show kTop - 1 + 1 = kTop by omega] at row
      have edge := (mem_outN.mp hw).2
      exact mem_erase.mpr ⟨fun e => loopfree free (by omega) (H.sub _ am') (e ▸ edge),
        (mem_union.mp row).resolve_right (fun wk => none w wk edge)⟩
    have le := (deg a (H.sub _ am')).trans (card_le_card sub)
    rw [card_erase_of_mem am', H.size _ (by omega) (by omega)] at le
    omega
  obtain ⟨w, wm, aw⟩ := exit
  exact ⟨w, wm, _, by omega, (xz.append za).snoc (H.sub _ wm) aw⟩

/-- **`shaved_suffix_closed`:** on `q = r` with `k + 3 ≤ r`, flat `bfs 1..m0` of width `r`, and
complete fan from `bfs (m0 + 1)` onto `bfs (m0 + 2)`, no vertex of `bfs (m0 + 2)..bfs (k + 1)`
can send an arc back into `bfs 0..bfs (m0 + 1)`! Thus `L' a := bfs (m0 + 1 + a)` (`1 ≤ a ≤ k - m0`)
satisfies `stepL` of `utail_rampV3_close`! -/
theorem shaved_suffix_closed {D : CH.Digraph} {V : Finset ℕ} {u r k m0 : ℕ}
    (free : QFree D V r) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r3 : 3 ≤ r) (hm1 : 1 ≤ m0) (hmk : m0 + 2 ≤ k) (hkq : k + 3 ≤ r)
    (flat : ∀ i, 1 ≤ i → i ≤ m0 → (bfs D V u i).card = r)
    (fan : ∀ w ∈ bfs D V u (m0 + 1), ∀ z ∈ bfs D V u (m0 + 2), D w z = true) :
    let L' : ℕ → Finset ℕ := fun a => bfs D V u (m0 + 1 + a)
    ∀ a, 1 ≤ a → a ≤ k - m0 → ∀ v ∈ L' a, outN D V v ⊆ (Icc 1 (a + 1)).biUnion L' := by
  intro L' a ha1 hak v hv y hy
  have hi_le : m0 + 1 + a ≤ k + 1 := by omega
  obtain ⟨j, hjle, hyj⟩ := bfs_step hu (m0 + 1 + a) hv hy
  -- Show `m0 + 2 ≤ j`: otherwise a cycle of length `≤ k + 3 ≤ r` forms!
  have hj_gt : m0 + 2 ≤ j := by
    by_contra! hsmall
    rcases (by omega : j = 0 ∨ (1 ≤ j ∧ j ≤ m0) ∨ j = m0 + 1) with rfl | ⟨hj1, hjm⟩ | rfl
    · rw [bfs_zero, mem_singleton] at hyj; subst y
      exact free u (m0 + 1 + a + 1) (by omega) (by omega)
        ((bfs_depth (m0 + 1 + a) v hv).snoc (mem_outN.mp hy).1 (mem_outN.mp hy).2)
    · obtain ⟨w, hwm, n, hnle, wyw⟩ := flat_prefix_exit (kTop := m0 + 1) free hu deg r3 le_rfl (by omega)
        (fun i i1 im => flat i i1 (by omega)) hj1 (by omega) hyj
      obtain ⟨z, hzm, wzv⟩ := parent_chain hu (j := m0 + 2) (k := m0 + 1 + a) (by omega) (by omega) v hv
      have hcycle := ((wyw.snoc (bfs_sub hu _ hzm) (fan w hwm z hzm)).append wzv).snoc
        (mem_outN.mp hy).1 (mem_outN.mp hy).2
      exact free y (n + 1 + (m0 + 1 + a - (m0 + 2)) + 1) (by omega) (by omega) hcycle
    · obtain ⟨z, hzm, wzv⟩ := parent_chain hu (j := m0 + 2) (k := m0 + 1 + a) (by omega) (by omega) v hv
      have hcycle := (Walk.step (bfs_sub hu _ hzm) (fan y hyj z hzm) wzv).snoc
        (mem_outN.mp hy).1 (mem_outN.mp hy).2
      exact free y (m0 + 1 + a - (m0 + 2) + 1 + 1) (by omega) (by omega) hcycle
  exact mem_biUnion.mpr ⟨j - (m0 + 1), mem_Icc.mpr ⟨by omega, by omega⟩,
    by dsimp only [L']; rwa [show m0 + 1 + (j - (m0 + 1)) = j by omega]⟩

/-! ### 5. Decidable Point, Shaved-Suffix, and Zero-Recursion First-Excursion Checkers -/

/-- Decidable exact `ℤ` ramp check at `(q, r, k, b, e, nCard, loss, ds)`. -/
def rampCheckZ (q r k b e nCard loss : ℕ) (ds : List ℕ) : Bool :=
  if 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ nCard ≤ r + e ∧ nCard ≤ 2 * q ∧
      (1 ≤ loss ∨ nCard ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (nCard + d - r) ≤ nCard)) then
    let x := r + e - nCard
    let f := fRelVZ q r k b nCard loss ds
    let sumF : ℤ := (List.range k).foldl (fun acc i => acc + f (i + 1)) 0
    let lhs : ℤ := (r : ℤ) * sumF + (x : ℤ) * f k
    let rhs : ℤ := (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
      2 * ((nCard : ℤ) - r) * x
    decide (rhs < lhs)
  else false

/-- Decidable exact `ℤ` shaved-suffix check on `U_tail` (`q = r`, `kNew = k - m0 - 1`). -/
def utailCheckZ (q r k m0 e loss bNew : ℕ) (ds : List ℕ) : Bool :=
  let kNew := k - m0 - 1
  if q = r ∧ 10 ≤ r ∧ 1 ≤ m0 ∧ m0 + 2 ≤ k ∧ 2 * (m0 + 1) ≤ r + 1 ∧ k + 3 ≤ r ∧ 1 ≤ bNew ∧ bNew ≤ kNew ∧
      2 * bNew ≤ q ∧ r + e ≤ 2 * q ∧ (1 ≤ loss ∨ r + e ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) then
    let f := fRelVZ q r kNew bNew (r + e) loss ds
    let sumF : ℤ := (List.range kNew).foldl (fun acc i => acc + f (i + 1)) 0
    let lhs : ℤ := (r : ℤ) * sumF - f 1
    let rhs : ℤ := (r : ℤ) * kNew * ((r : ℤ) - 1) + 2 * (r : ℤ) * kNew * e - 2 * (r : ℤ) + 2 - 2 * e
    decide (rhs < lhs)
  else false

private theorem foldl_range_eq_sum_Icc (g : ℕ → ℤ) :
    ∀ k (acc : ℤ), (List.range k).foldl (fun a i => a + g (i + 1)) acc = acc + ∑ j ∈ Icc 1 k, g j := by
  intro k
  induction k with
  | zero => intro acc; simp
  | succ k ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

theorem rampCheckZ_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k b e loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (rq : r ≤ q) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hcheck : rampCheckZ q r k b e (bfs D V u (k + 1)).card loss ds = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  unfold rampCheckZ at hcheck
  dsimp only at hcheck
  by_cases hcond : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ (bfs D V u (k + 1)).card ≤ r + e ∧
      (bfs D V u (k + 1)).card ≤ 2 * q ∧ (1 ≤ loss ∨ (bfs D V u (k + 1)).card ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 ((bfs D V u (k + 1)).card + d - r) ≤ (bfs D V u (k + 1)).card))
  swap
  · rw [ite_eq_right hcond] at hcheck; exact Bool.noConfusion hcheck
  rw [ite_eq_left hcond] at hcheck
  obtain ⟨hb1, hbk, h2b, hNle, hnq, hsafe, hds_all⟩ := hcond
  have hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((bfs D V u (k + 1)).card + d - r) ≤ (bfs D V u (k + 1)).card :=
    fun d hd => of_decide_eq_true (List.all_eq_true.mp hds_all d hd)
  have hPeq := puncture_next_card D V u k
  have hPge := low u hu k (by omega)
  let x := r + e - (bfs D V u (k + 1)).card
  have hUcard : ((Icc 1 k).biUnion (bfs D V u)).card = r * k + x := by
    change (puncture D V u k).card = r * k + x
    rw [Nat.mul_succ] at prev; dsimp only [x]; omega
  have hNcard : (bfs D V u (k + 1)).card + x = r + e := by dsimp only [x]; omega
  have hclose := rampV3_close (L := bfs D V u) (q := q) (r := r) (k := k) (b := b) (e := e)
    (x := x) (loss := loss) (ds := ds) free rq hk1 hb1 hbk h2b
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) (fun v hv s hs => low v hv s (by omega))
    (fun j hj1 hjk => low u hu j (by omega)) hUcard hNcard short hnq hsafe hds hInd
  have hlt := of_decide_eq_true hcheck
  rw [foldl_range_eq_sum_Icc, zero_add] at hlt
  dsimp only [x] at hclose hlt
  linarith

theorem utailCheckZ_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k m0 e loss bNew : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (flat : ∀ i, 1 ≤ i → i ≤ m0 → (bfs D V u i).card = r)
    (hA1 : (bfs D V u (m0 + 1)).card = r + 1)
    (hdrop : (bfs D V u (m0 + 2)).card = r - 1)
    (hUk : (puncture D V u k).card = r * k)
    (hN : (bfs D V u (k + 1)).card = r + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hcheck : utailCheckZ q r k m0 e loss bNew ds = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  by_contra! short
  unfold utailCheckZ at hcheck
  dsimp only at hcheck
  by_cases hcond : q = r ∧ 10 ≤ r ∧ 1 ≤ m0 ∧ m0 + 2 ≤ k ∧ 2 * (m0 + 1) ≤ r + 1 ∧ k + 3 ≤ r ∧ 1 ≤ bNew ∧
      bNew ≤ k - m0 - 1 ∧ 2 * bNew ≤ q ∧ r + e ≤ 2 * q ∧ (1 ≤ loss ∨ r + e ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))
  swap
  · rw [ite_eq_right hcond] at hcheck; exact Bool.noConfusion hcheck
  rw [ite_eq_left hcond] at hcheck
  obtain ⟨rfl, r10, hm1, hmk, hmhalf, hkq, hb1, hbk, h2b, hnq, hsafe, hds_all⟩ := hcond
  have hds : ∀ d ∈ ds, 2 ≤ d ∧ d < q ∧ max 1 ((q + e) + d - q) ≤ q + e :=
    fun d hd => of_decide_eq_true (List.all_eq_true.mp hds_all d hd)
  have hexc : eExcessProperCheck q q (m0 + 1) 1 = true :=
    eExcessProperCheck_one r10 le_rfl (by omega) hmhalf
  have hproper := e_excess_proper free hu (fun v hv => (reg v hv).ge)
    (fun i i1 im => flat i i1 (by omega)) hA1 hexc
  have hfan := proper_core_fans free hu (fun v hv => (reg v hv).ge) (by omega) hA1 hdrop hproper hInd
  have hstepL := shaved_suffix_closed free hu (fun v hv => (reg v hv).ge) (by omega) hm1 hmk hkq flat hfan
  set kNew := k - m0 - 1
  let L' : ℕ → Finset ℕ := fun a => bfs D V u (m0 + 1 + a)
  have hP_m01 : (puncture D V u (m0 + 1)).card = q * (m0 + 1) + 1 := by
    rw [puncture_next_card, puncture_card]
    have hflatSum : ∑ i ∈ Icc 1 m0, (bfs D V u i).card = q * m0 := by
      calc ∑ i ∈ Icc 1 m0, (bfs D V u i).card = ∑ _i ∈ Icc 1 m0, q :=
            sum_congr rfl fun i hi => flat i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
        _ = q * m0 := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_comm]
    rw [hflatSum, hA1, Nat.mul_succ]; omega
  have htail_card : ∀ j', 1 ≤ j' → j' ≤ kNew →
      ((Icc 1 j').biUnion L').card + (puncture D V u (m0 + 1)).card =
        (puncture D V u (m0 + 1 + j')).card := by
    intro j' hj1 hjk
    rw [card_biUnion (fun a _ b _ hne => bfs_disj _ _ (by omega)), puncture_card, puncture_card]
    have hsplit : Icc 1 (m0 + 1 + j') = Icc 1 (m0 + 1) ∪ (Icc 1 j').image (fun a => m0 + 1 + a) := by
      ext x; simp only [mem_Icc, mem_union, mem_image]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hx : x ≤ m0 + 1
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨x - (m0 + 1), ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨h1, h2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
    have hdisj : Disjoint (Icc 1 (m0 + 1)) ((Icc 1 j').image (fun a => m0 + 1 + a)) := by
      apply disjoint_left.mpr; intro x hx1 hx2
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx2
      have := (mem_Icc.mp hx1).2; have := (mem_Icc.mp ha).1; omega
    rw [hsplit, sum_union hdisj, sum_image (fun a _ b _ h => by omega)]
    omega
  have hpref' : ∀ j', 1 ≤ j' → j' ≤ kNew → q * j' - 1 ≤ ((Icc 1 j').biUnion L').card := by
    intro j' hj1 hjk
    have h1 := htail_card j' hj1 hjk
    have h2 := low u hu (m0 + 1 + j') (by omega)
    rw [Nat.mul_add] at h2; omega
  have hUcard' : ((Icc 1 kNew).biUnion L').card = q * kNew - 1 := by
    have h1 := htail_card kNew (by omega) le_rfl
    rw [show m0 + 1 + kNew = k by omega, hUk] at h1
    have hmul : q * k = q * (m0 + 1) + q * kNew := by
      rw [← Nat.mul_add, show m0 + 1 + kNew = k by omega]
    omega
  have hN' : (L' (kNew + 1)).card = q + e := by
    dsimp only [L']; rwa [show m0 + 1 + (kNew + 1) = k + 1 by omega]
  have hT' : (L' (kNew + 2)).card + loss < q := by
    dsimp only [L']; rwa [show m0 + 1 + (kNew + 2) = k + 2 by omega]
  have hclose := utail_rampV3_close (L := L') (q := q) (r := q) (k := kNew) (b := bNew) (e := e)
    (loss := loss) (ds := ds) free (by omega) le_rfl (by omega) hb1 hbk h2b
    (fun i _ _ => bfs_sub hu _) (fun i j _ _ _ _ hne => bfs_disj _ _ (by omega))
    (fun a ha1 hak => hstepL a ha1 (by omega))
    (fun v hv => (reg v hv).ge) (fun v hv s hs => low v hv s (by omega))
    hpref' hUcard' hN' hT' (by omega) (by rw [hN']; exact hsafe)
    (fun d hd => by rw [hN']; exact hds d hd) hInd
  have hlt := of_decide_eq_true hcheck
  rw [foldl_range_eq_sum_Icc, zero_add] at hlt
  dsimp only at hclose
  rw [hN'] at hclose
  linarith

/-- Decidable zero-recursion first-excursion checker for `x = 0` (`|bfs (k+1)| = r + e`). -/
def dropZeroCheck (q r k e loss b : ℕ) (ds dsSub : List ℕ) : Bool :=
  if flatKilledCheck q r k e loss then
    if k < 3 then true
    else if 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ r + e ≤ 2 * q ∧ (1 ≤ loss ∨ r + e ≤ q) ∧
        ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) then
      let f := fRelVZ q r k b (r + e) loss ds
      let sumF : ℤ := (List.range k).foldl (fun acc i => acc + f (i + 1)) 0
      let lhs : ℤ := (r : ℤ) * sumF
      let rhs : ℤ := (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e)
      if rhs < lhs then true
      else
        let gap : ℕ := (rhs - lhs).toNat
        let fee (j : ℕ) : ℕ := (2 * (r : ℤ) + f j - f (j + 1)).toNat
        (List.range (k - 2)).all fun m0z =>
          let m0 := m0z + 1
          let fm1 := fee (m0 + 1)
          if fm1 = 0 then false
          else
            let aMax := min (r - 1) (gap / fm1)
            -- Case 1: `p = 0`, flat `1..m0`, drop `A → 0`
            let ok1 := (List.range aMax).all fun Az =>
              let A := Az + 1
              if r * (m0 + 1) + A ≤ q * A then true
              else if A = 1 then
                if r + 1 ≤ q then eExcessProperCheck q r (m0 + 1) 1
                else (List.range (k - m0 - 1)).any fun bz =>
                  utailCheckZ q r k m0 e loss (bz + 1) dsSub
              else
                flatKilledCheck q r m0 A (A - 1) ||
                (List.range m0).any fun bz => rampCheckZ q r m0 (bz + 1) A (r + A) (A - 1) dsSub
            -- Case 2: `m0 ≥ 2`, `p = X m0 ≥ 1`
            let ok2 := if m0 < 2 then true
              else
                let fm := fee m0
                if fm = 0 then false
                else (List.range aMax).all fun Az =>
                  let A := Az + 1
                  if r * (m0 + 1) + A ≤ q * A then true
                  else
                    let rem := gap - fm1 * A
                    let pMax := min (r + A - 1) (rem / fm)
                    (List.range pMax).all fun pz =>
                      let p := pz + 1
                      let Nm := r + A - p
                      decide (Nm ≤ 2 * q) &&
                        ([m0, m0 - 1, m0 - 2]).any (fun bm => rampCheckZ q r m0 bm A Nm (A - 1) dsSub)
            ok1 && ok2
    else false
  else false

set_option maxHeartbeats 800000 in
/-- **Soundness of `dropZeroCheck`:** closes EVERY `x = 0` configuration via zero-recursion
first-excursion splitting `[j0 + 1 .. m0 + 1]` + `flat_killed_sound` + `utailCheckZ_sound` + `rampCheckZ_sound`! -/
theorem dropZeroCheck_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k e loss b : ℕ} {ds dsSub : List ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (r2 : 2 ≤ r) (rq : r ≤ q) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (hUk : (puncture D V u k).card = r * k)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hcheck : dropZeroCheck q r k e loss b ds dsSub = true) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  classical
  by_contra! short
  have hN : (bfs D V u (k + 1)).card = r + e := by
    have := puncture_next_card D V u k; rw [Nat.mul_succ] at prev; omega
  unfold dropZeroCheck at hcheck
  dsimp only at hcheck
  by_cases hflat_chk : flatKilledCheck q r k e loss = true
  swap
  · rw [ite_eq_right hflat_chk] at hcheck; exact Bool.noConfusion hcheck
  rw [ite_eq_left hflat_chk] at hcheck
  by_cases hk3 : k < 3
  · -- `k < 3`: since `|bfs 1| = r` and `|puncture k| = r * k`, prefix `1..k` is AUTOMATICALLY FLAT!
    have hflat : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = r := by
      intro i hi1 hik
      have h1 : (bfs D V u 1).card = r := by rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
      rcases (by omega : i = 1 ∨ (k = 2 ∧ i = 2)) with rfl | ⟨rfl, rfl⟩
      · exact h1
      · have h2 : (puncture D V u 2).card = (puncture D V u 1).card + (bfs D V u 2).card :=
          puncture_next_card D V u 1
        have hp1 : (puncture D V u 1).card = r := by rw [puncture_card, Icc_self, sum_singleton]; exact h1
        omega
    have := flat_killed_sound free hu (fun v hv => (reg v hv).ge) hflat hN hInd hflat_chk
    omega
  rw [ite_eq_right hk3] at hcheck
  by_cases hcond : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ r + e ≤ 2 * q ∧ (1 ≤ loss ∨ r + e ≤ q) ∧
      ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e))
  swap
  · rw [ite_eq_right hcond] at hcheck; exact Bool.noConfusion hcheck
  rw [ite_eq_left hcond] at hcheck
  obtain ⟨hb1, hbk, h2b, hnq, hsafe, hds_all⟩ := hcond
  set f := fRelVZ q r k b (r + e) loss ds
  set sumF : ℤ := (List.range k).foldl (fun acc i => acc + f (i + 1)) 0
  set lhs : ℤ := (r : ℤ) * sumF
  set rhs : ℤ := (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e)
  by_cases hdirect : rhs < lhs
  · -- Direct ramp close at `(k, b, ds)`!
    have hrc : rampCheckZ q r k b e (bfs D V u (k + 1)).card loss ds = true := by
      unfold rampCheckZ; dsimp only; rw [hN]
      have hc : 1 ≤ b ∧ b ≤ k ∧ 2 * b ≤ q ∧ r + e ≤ r + e ∧ r + e ≤ 2 * q ∧
          (1 ≤ loss ∨ r + e ≤ q) ∧ ds.all (fun d => decide (2 ≤ d ∧ d < r ∧ max 1 (r + e + d - r) ≤ r + e)) :=
        ⟨hb1, hbk, h2b, le_rfl, hnq, hsafe, hds_all⟩
      rw [ite_eq_left hc]
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero, decide_eq_true_eq]
      exact hdirect
    have := rampCheckZ_sound free hu reg rq hk1 (by omega) low prev hInd hrc
    omega
  rw [ite_eq_right hdirect] at hcheck
  -- Non-direct `k ≥ 3`: split into flat prefix vs first excursion `[j0 + 1 .. m0 + 1]`!
  have hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((bfs D V u (k + 1)).card + d - r) ≤ (bfs D V u (k + 1)).card :=
    fun d hd => by rw [hN]; exact of_decide_eq_true (List.all_eq_true.mp hds_all d hd)
  let X : ℕ → ℕ := fun j => (puncture D V u j).card - r * j
  have hX1 : X 1 = 0 := by
    dsimp only [X]; rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu, reg u hu]; omega
  have hXk : X k = 0 := by dsimp only [X]; omega
  by_cases hall0 : ∀ j, 1 ≤ j → j ≤ k → X j = 0
  · -- Completely flat prefix!
    have hflat : ∀ i, 1 ≤ i → i ≤ k → (bfs D V u i).card = r := by
      intro i hi1 hik
      have h1 : (puncture D V u i).card = r * i := by
        have := low u hu i (by omega); have := hall0 i hi1 hik; dsimp only [X] at this; omega
      rcases Nat.eq_or_lt_of_le hi1 with rfl | hgt
      · rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
      · have h0 : (puncture D V u (i - 1)).card = r * (i - 1) := by
          have := low u hu (i - 1) (by omega); have := hall0 (i - 1) (by omega) (by omega)
          dsimp only [X] at this; omega
        have hnxt := puncture_next_card D V u (i - 1)
        rw [show i - 1 + 1 = i by omega] at hnxt
        have hmul : r * i = r * (i - 1) + r := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega]; rw [Nat.mul_succ]
        omega
    have := flat_killed_sound free hu (fun v hv => (reg v hv).ge) hflat hN hInd hflat_chk
    omega
  · -- Non-flat prefix: extract exact fee budget from `rampV3_budget`!
    push Not at hall0
    have hbud := rampV3_budget (L := bfs D V u) (q := q) (r := r) (k := k) (b := b) (e := e)
      (x := 0) (loss := loss) (ds := ds) free rq hk1 hb1 hbk h2b
      (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
      (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
        (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
      (fun v hv => (reg v hv).ge) (fun v hv s hs => low v hv s (by omega))
      (fun j hj1 hjk => low u hu j (by omega)) (by change (puncture D V u k).card = r * k + 0; omega) (by omega)
      short (by omega) (by rw [hN]; exact hsafe) hds hInd
    dsimp only at hbud
    rw [hN] at hbud
    have hsumF : sumF = ∑ j ∈ Icc 1 k, f j := by
      dsimp only [sumF]; rw [foldl_range_eq_sum_Icc, zero_add]
    set gap : ℕ := (rhs - lhs).toNat
    set fee : ℕ → ℕ := fun j => (2 * (r : ℤ) + f j - f (j + 1)).toNat
    have hfee_eq : ∀ j, 1 ≤ j → j ≤ k - 1 → ((fee j : ℕ) : ℤ) = 2 * (r : ℤ) + f j - f (j + 1) := fun j hj1 hjk => by
      have hstep := fRelVZ_step_le (q := q) (r := r) (k := k) (b := b) (nCard := r + e)
        (loss := loss) (ds := ds) (j := j) (by omega) (by omega)
      dsimp only [fee, f]; exact Int.toNat_of_nonneg (by linarith)
    have hgap_eq : (gap : ℤ) = rhs - lhs := Int.toNat_of_nonneg (by linarith)
    have hXsum_le : ∑ j ∈ Icc 1 (k - 1), X j * fee j ≤ gap := by
      have hZ : (∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (fee j : ℤ)) ≤ (gap : ℤ) := by
        have heq : ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (fee j : ℤ) =
            ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) :=
          sum_congr rfl fun j hj => by rw [hfee_eq j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2]
        have hbud' : (r : ℤ) * (∑ j ∈ Icc 1 k, f j) +
            ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) ≤ rhs := by
          change (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (0 : ℤ) * f k +
              ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) ≤
              rhs + (0 : ℤ) * ((0 : ℤ) - 1) + 2 * (((r + e : ℕ) : ℤ) - (r : ℤ)) * (0 : ℤ) at hbud
          linarith only [hbud]
        rw [heq, hgap_eq]; dsimp only [lhs]; rw [hsumF]; linarith only [hbud']
      exact_mod_cast hZ
    -- Find FIRST positive index `jPos = j0 + 1` and FIRST return to zero `mRet = m0 + 2`!
    have hexPos : ∃ j, 1 ≤ j ∧ j ≤ k ∧ X j ≠ 0 := hall0
    set jPos := Nat.find hexPos with hjPos_def
    have hjPos_spec : 1 ≤ jPos ∧ jPos ≤ k ∧ X jPos ≠ 0 := Nat.find_spec hexPos
    have hjPos_min : ∀ i < jPos, ¬ (1 ≤ i ∧ i ≤ k ∧ X i ≠ 0) := fun i hi => Nat.find_min hexPos hi
    have hjPos_ge2 : 2 ≤ jPos := by
      by_contra hlt; have : jPos = 1 := by omega
      rw [this] at hjPos_spec; exact hjPos_spec.2.2 hX1
    have hjPos_ltk : jPos < k := by
      by_contra hge; have : jPos = k := by omega
      rw [this] at hjPos_spec; exact hjPos_spec.2.2 hXk
    set j0 := jPos - 1
    have hj0_flat : ∀ i, 1 ≤ i → i ≤ j0 → X i = 0 := fun i hi1 hij => by
      by_contra hne; exact hjPos_min i (by omega) ⟨hi1, by omega, hne⟩
    have hexRet : ∃ i, jPos < i ∧ i ≤ k ∧ X i = 0 := ⟨k, hjPos_ltk, le_rfl, hXk⟩
    set mRet := Nat.find hexRet with hmRet_def
    have hmRet_spec : jPos < mRet ∧ mRet ≤ k ∧ X mRet = 0 := Nat.find_spec hexRet
    have hmRet_min : ∀ i < mRet, ¬ (jPos < i ∧ i ≤ k ∧ X i = 0) := fun i hi => Nat.find_min hexRet hi
    set m0 := mRet - 2
    have hm0_bounds : 1 ≤ m0 ∧ m0 ≤ k - 2 := by omega
    have hX_m01_pos : 1 ≤ X (m0 + 1) := by
      by_cases heq : m0 + 1 = jPos
      · rw [heq]; have := hjPos_spec.2.2; omega
      · by_contra h0; exact hmRet_min (m0 + 1) (by omega) ⟨by omega, by omega, by omega⟩
    have hX_m02_zero : X (m0 + 2) = 0 := by
      have : m0 + 2 = mRet := by omega
      rw [this]; exact hmRet_spec.2.2
    set A := X (m0 + 1)
    have hP_m01 : (puncture D V u (m0 + 1)).card = r * (m0 + 1) + A := by
      have := low u hu (m0 + 1) (by omega); dsimp only [A, X]; omega
    have hP_m02 : (puncture D V u (m0 + 2)).card = r * (m0 + 2) := by
      have := low u hu (m0 + 2) (by omega); dsimp only [X] at hX_m02_zero; omega
    have hdropA : (bfs D V u (m0 + 2)).card + A = r := by
      have hnxt := puncture_next_card D V u (m0 + 1)
      rw [show m0 + 1 + 1 = m0 + 2 by omega, hP_m01, hP_m02, Nat.mul_succ] at hnxt; omega
    have hA_lt_r' : A ≤ r - 1 := by
      by_contra hge
      have hbm0 : (bfs D V u (m0 + 2)).card = 0 := by omega
      have hPne : (puncture D V u (m0 + 1)).Nonempty := card_pos.mp (by omega)
      have hdegU : ∀ v ∈ puncture D V u (m0 + 1), r - 1 ≤ (outN D (puncture D V u (m0 + 1)) v).card := by
        intro v hv
        have hsub : outN D V v ⊆ outN D (puncture D V u (m0 + 1)) v := by
          intro w hw
          have hx1 := puncture_step free hu (by omega) hv hw
          rw [puncture_succ, show m0 + 1 + 1 = m0 + 2 by omega] at hx1
          rcases mem_union.mp hx1 with h1 | h2
          · exact mem_outN.mpr ⟨h1, (mem_outN.mp hw).2⟩
          · exact absurd h2 (card_eq_zero.mp hbm0 ▸ notMem_empty w)
        have := (reg v (puncture_sub hu hv)).symm ▸ card_le_card hsub; omega
      have hbig := hInd (r - 1) (by omega) (by omega) D (puncture D V u (m0 + 1)) hPne hdegU
        (free.mono_set (puncture_sub hu))
      have hcard : (puncture D V u (m0 + 1)).card = r * (m0 + 2) := by
        rw [hP_m01, show r * (m0 + 2) = r * (m0 + 1) + r by rw [Nat.mul_succ]]; omega
      have hmul : r * (m0 + 2) ≤ r * (q - q / 2 - 1) := Nat.mul_le_mul_left r (by omega)
      have h1 : 2 * (q - q / 2 - 1) ≤ q - 1 := by omega
      have h2 : 2 * (r * (q - q / 2 - 1)) ≤ r * (q - 1) := by
        calc 2 * (r * (q - q / 2 - 1)) = r * (2 * (q - q / 2 - 1)) := by ring
          _ ≤ r * (q - 1) := Nat.mul_le_mul_left r h1
      have h3 : q * (r - 1) + q = q * r := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      have h4 : r * (q - 1) + r = r * q := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
      have hcomm : q * r = r * q := Nat.mul_comm q r
      have h2q : 2 * q ≤ r * q := Nat.mul_le_mul_right q r2
      linarith only [hbig, hcard, hmul, h2, h3, h4, hcomm, h2q, show r ≥ 2 from r2]
    -- `puncture_deficit_local` rules out `r * (m0 + 1) + A ≤ q * A`!
    have hnot_pdl : ¬ r * (m0 + 1) + A ≤ q * A := by
      intro hle
      have hpd := puncture_deficit_local (d := r) (m := A) (k := m0 + 1) free hu (by omega)
        (fun v hv => (reg v hv).ge) (hInd A hX_m01_pos (by omega))
        (card_pos.mp (by omega)) (by omega)
      rw [show m0 + 1 + 1 = m0 + 2 by omega] at hpd; omega
    -- Extract the `m0` check from `hcheck`!
    have hm0_chk := List.all_eq_true.mp hcheck (m0 - 1) (List.mem_range.mpr (by omega))
    rw [show m0 - 1 + 1 = m0 by omega] at hm0_chk
    have hfm1_pos : (2 * (r : ℤ) + f (m0 + 1) - f (m0 + 1 + 1)).toNat ≠ 0 := by
      intro h0; rw [ite_eq_left h0] at hm0_chk; exact Bool.noConfusion hm0_chk
    rw [ite_eq_right hfm1_pos] at hm0_chk
    obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hm0_chk
    have hA_fee : A * fee (m0 + 1) ≤ gap := by
      have hsingle := single_le_sum (f := fun j => X j * fee j) (fun _ _ => Nat.zero_le _)
        (mem_Icc.mpr ⟨by omega, by omega⟩ : m0 + 1 ∈ Icc 1 (k - 1))
      exact hsingle.trans hXsum_le
    have hA_le_max : A ≤ min (r - 1) (gap / (2 * (r : ℤ) + f (m0 + 1) - f (m0 + 1 + 1)).toNat) := by
      refine le_min hA_lt_r' ((Nat.le_div_iff_mul_le (by omega : 0 < (2 * (r : ℤ) + f (m0 + 1) - f (m0 + 1 + 1)).toNat)).mpr ?_)
      exact hA_fee
    -- Split on `m0 = j0` (Case 1, `p = 0`) vs `j0 < m0` (Case 2, `m0 ≥ 2` and `p = X m0 ≥ 1`)!
    by_cases hm0_eq : m0 = j0
    · -- Case 1: `1..m0` are flat of size `r`, `|bfs (m0 + 1)| = r + A`, `|bfs (m0 + 2)| = r - A`!
      have hflat_m0 : ∀ i, 1 ≤ i → i ≤ m0 → (bfs D V u i).card = r := by
        intro i hi1 him
        have h1 : (puncture D V u i).card = r * i := by
          have := low u hu i (by omega); have := hj0_flat i hi1 (by omega); dsimp only [X] at this; omega
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hgt
        · rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
        · have h0 : (puncture D V u (i - 1)).card = r * (i - 1) := by
            have := low u hu (i - 1) (by omega); have := hj0_flat (i - 1) (by omega) (by omega)
            dsimp only [X] at this; omega
          have hnxt := puncture_next_card D V u (i - 1)
          rw [show i - 1 + 1 = i by omega] at hnxt
          have hmul : r * i = r * (i - 1) + r := by
            conv_lhs => rw [show i = (i - 1) + 1 by omega]; rw [Nat.mul_succ]
          omega
      have hP_m0 : (puncture D V u m0).card = r * m0 := by
        have := low u hu m0 (by omega); have := hj0_flat m0 (by omega) (by omega); dsimp only [X] at this; omega
      have hNm0 : (bfs D V u (m0 + 1)).card = r + A := by
        have := puncture_next_card D V u m0; rw [hP_m0, hP_m01, Nat.mul_succ] at this; omega
      have hA_chk := List.all_eq_true.mp hok1 (A - 1) (List.mem_range.mpr (by omega))
      rw [show A - 1 + 1 = A by omega, ite_eq_right hnot_pdl] at hA_chk
      by_cases hA1 : A = 1
      · rw [ite_eq_left hA1] at hA_chk
        by_cases hqgt : r + 1 ≤ q
        · rw [ite_eq_left hqgt] at hA_chk
          have hfk : flatKilledCheck q r m0 1 0 = true := by
            unfold flatKilledCheck; rw [hA_chk]; simp [hqgt]
          have := flat_killed_sound free hu (fun v hv => (reg v hv).ge) hflat_m0
            (by rw [hNm0, hA1]) hInd hfk
          omega
        · rw [ite_eq_right hqgt] at hA_chk
          obtain ⟨bz, _, hbu⟩ := List.any_eq_true.mp hA_chk
          have := utailCheckZ_sound free hu reg low hflat_m0 (by rw [hNm0, hA1])
            (by omega) hUk hN hInd hbu
          omega
      · rw [ite_eq_right hA1] at hA_chk
        rcases Bool.or_eq_true_iff.mp hA_chk with hfk | hramp
        · have := flat_killed_sound free hu (fun v hv => (reg v hv).ge) hflat_m0 hNm0 hInd hfk
          omega
        · obtain ⟨bz, _, hbr⟩ := List.any_eq_true.mp hramp
          have := rampCheckZ_sound (k := m0) (b := bz + 1) (e := A) (loss := A - 1) free hu reg rq
            (by omega) (by omega) (fun v hv j hj => low v hv j (by omega)) hP_m01 hInd (by rwa [hNm0])
          omega
    · -- Case 2: `j0 < m0`, so `m0 ≥ 2` and `p := X m0 ≥ 1`!
      have hm0_ge2 : ¬ m0 < 2 := by omega
      rw [ite_eq_right hm0_ge2] at hok2
      have hfm_pos : (2 * (r : ℤ) + f m0 - f (m0 + 1)).toNat ≠ 0 := by
        intro h0; rw [ite_eq_left h0] at hok2; exact Bool.noConfusion hok2
      rw [ite_eq_right hfm_pos] at hok2
      have hA_chk := List.all_eq_true.mp hok2 (A - 1) (List.mem_range.mpr (by omega))
      rw [show A - 1 + 1 = A by omega, ite_eq_right hnot_pdl] at hA_chk
      set p := X m0
      have hp_pos : 1 ≤ p := by
        by_cases heq : m0 = jPos
        · dsimp only [p]; rw [heq]; have := hjPos_spec.2.2; omega
        · by_contra h0; exact hmRet_min m0 (by omega) ⟨by omega, by omega, by omega⟩
      have hP_m0 : (puncture D V u m0).card = r * m0 + p := by
        have := low u hu m0 (by omega); dsimp only [p, X]; omega
      have hNm0 : (bfs D V u (m0 + 1)).card + p = r + A := by
        have := puncture_next_card D V u m0; rw [hP_m0, hP_m01, Nat.mul_succ] at this; omega
      have hNm0_pos : 1 ≤ (bfs D V u (m0 + 1)).card :=
        layer_next_pos free hu reg r2 rq (by omega) (by omega) hInd hP_m01 (by omega)
      have hNm0_eq : (bfs D V u (m0 + 1)).card = r + A - p := by omega
      have htwo_fee : A * fee (m0 + 1) + p * fee m0 ≤ gap := by
        have hsub : ({m0, m0 + 1} : Finset ℕ) ⊆ Icc 1 (k - 1) := by
          intro z hz; rcases mem_insert.mp hz with rfl | hz'
          · exact mem_Icc.mpr ⟨by omega, by omega⟩
          · rw [mem_singleton.mp hz']; exact mem_Icc.mpr ⟨by omega, by omega⟩
        have hle := sum_le_sum_of_subset_of_nonneg (f := fun j => X j * fee j) hsub (fun _ _ _ => Nat.zero_le _)
        rw [sum_pair (by omega : m0 ≠ m0 + 1)] at hle
        dsimp only [A, p] at hle ⊢; omega
      have hp_le_max : p ≤ min (r + A - 1) ((gap - (2 * (r : ℤ) + f (m0 + 1) - f (m0 + 1 + 1)).toNat * A) /
          (2 * (r : ℤ) + f m0 - f (m0 + 1)).toNat) := by
        refine le_min (by omega) ((Nat.le_div_iff_mul_le (by omega : 0 < (2 * (r : ℤ) + f m0 - f (m0 + 1)).toNat)).mpr ?_)
        have : fee (m0 + 1) * A = A * fee (m0 + 1) := Nat.mul_comm _ _
        dsimp only [fee] at this htwo_fee; omega
      have hp_chk := List.all_eq_true.mp hA_chk (p - 1) (List.mem_range.mpr (by omega))
      rw [show p - 1 + 1 = p by omega] at hp_chk
      obtain ⟨_, hramp⟩ := Bool.and_eq_true_iff.mp hp_chk
      obtain ⟨bm, _, hbm⟩ := List.any_eq_true.mp hramp
      have := rampCheckZ_sound (k := m0) (b := bm) (e := A) (loss := A - 1) free hu reg rq
        (by omega) (by omega) (fun v hv j hj => low v hv j (by omega)) hP_m01 hInd (by rwa [hNm0_eq])
      omega

end LeanCH.AboveDiagonal

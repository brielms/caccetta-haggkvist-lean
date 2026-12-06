import checkpoints.subdiagonal.RetainedJumpAll

/-!
# Subdiagonal Collar `RelV` Engine (`checkpoints/subdiagonal/CollarRelV.lean`)

Extends the `RelV` double-counting engine strictly below the diagonal (`r > q`) with ZERO edits
to `checkpoints/above_diagonal/`, using `RetainedJumpAll` (`d ≤ q` DP floor and `|N| ≤ q²` peeling):

1. **`closed_layer_relV_sum_subdiag`:** Master `RelV` double-counting inequality for ANY monotone
   prefix floor `P : ℕ → ℕ`, auxiliary degrees `d ≤ min q r`, `|N| ≤ q²`, and safety
   `(N.card - 1) / q ≤ loss`.
2. **`abel_antitone_lower` & `layer_next_pos_subdiag`:** Universal antitone Abel summation for
   arbitrary prefix floors `P`, plus a 15-line `r`-independent proof that `|L (k + 1)| ≥ 1`.
3. **Theorem 1 (`subdiag1_collar_floor_ge_236` + `subdiag1_collar_floor`):**
   Sharp all-root `r = q + 1` collar floor `|puncture(u, j)| ≥ (q + 1) * j - j / 2` for all
   `j ≤ q - q / 2`.
4. **Theorem 2 (`subdiag_lin_collar_floor`):**
   Sharp subdiagonal linear collar floor `|puncture(u, j)| ≥ (r - 1) * j + 1` for `q + 2 ≤ r ≤ 2 * q`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Subdiagonal `RelV` Definitions, Antitonicity & Master Double-Counting Theorem -/

/-- Generalized deficiency completion bill `|Uc| - |U|` using `|N| ≤ q²` peeling (`peelCap`). -/
def billSubdiag (q r loss nCard d : ℕ) : ℕ :=
  let h := max 1 (nCard + d - r)
  h + h * (d - (loss + 1)) + (peelCap q nCard - peelCap q (nCard - h))

/-- Exact `outR_V` lower bound at layer `j ∈ 1..k` (`t = k - j`) for arbitrary monotone floor `P`. -/
def ellSubdiag (r k b nCard loss : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  let t := k - j
  if b ≤ t then P b
  else if t = b - 1 then P (t + 1) - nCard
  else P (t + 2) + loss + 1 - r - nCard

/-- Net DP reach gain `dpMonoSubdiag - billSubdiag` at layer `j ∈ 1..k` for degree `d`. -/
def deltaSubdiag (q r k b nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSubdiag q r d (q - b) P (k - j) - billSubdiag q r loss nCard d

/-- Maximum net DP reach gain across a list of auxiliary degrees `ds`. -/
def deltaMaxSubdiag (q r k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaSubdiag q r k b nCard loss d P j)) 0

/-- Antitone per-layer weight `g(j) = max(ell(j), deltaMax(j)) + ell(j)` in `ℤ`. -/
def gSubdiag (q r k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℤ :=
  ((max (ellSubdiag r k b nCard loss P j) (deltaMaxSubdiag q r k b nCard loss P ds j) +
    ellSubdiag r k b nCard loss P j : ℕ) : ℤ)

theorem ellSubdiag_antitone_j {r k b nCard loss j : ℕ} {P : ℕ → ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r) (hj : j + 1 ≤ k) :
    ellSubdiag r k b nCard loss P (j + 1) ≤ ellSubdiag r k b nCard loss P j := by
  unfold ellSubdiag
  set t1 := k - (j + 1)
  set t2 := k - j
  have ht : t2 = t1 + 1 := by omega
  rw [ht]; dsimp only
  split_ifs with h1 h2 h3 h4 h5
  · exact le_rfl
  · omega
  · omega
  · have : t1 + 1 = b := by omega
    rw [this]; exact Nat.sub_le _ _
  · omega
  · omega
  · omega
  · have : t1 + 2 = t1 + 1 + 1 := by omega
    rw [this]; omega
  · have hP := hPmono (t1 + 2)
    have : t1 + 1 + 2 = t1 + 2 + 1 := by omega
    rw [this]; omega

theorem deltaSubdiag_antitone_j {q r k b nCard loss d j : ℕ} {P : ℕ → ℕ} (hj : j + 1 ≤ k) :
    deltaSubdiag q r k b nCard loss d P (j + 1) ≤ deltaSubdiag q r k b nCard loss d P j :=
  Nat.sub_le_sub_right (dpMonoSubdiag_mono_t q r d (q - b) P (by omega)) _

theorem deltaMaxSubdiag_antitone_j {q r k b nCard loss j : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hj : j + 1 ≤ k) :
    deltaMaxSubdiag q r k b nCard loss P ds (j + 1) ≤
      deltaMaxSubdiag q r k b nCard loss P ds j := by
  unfold deltaMaxSubdiag
  suffices ∀ (a1 a2 : ℕ) (l : List ℕ), a1 ≤ a2 →
      l.foldl (fun acc d => max acc (deltaSubdiag q r k b nCard loss d P (j + 1))) a1 ≤
      l.foldl (fun acc d => max acc (deltaSubdiag q r k b nCard loss d P j)) a2 from
    this 0 0 ds le_rfl
  intro a1 a2 l
  induction l generalizing a1 a2 with
  | nil => intro h; exact h
  | cons d rest ih =>
    intro h
    simp only [List.foldl_cons]
    exact ih _ _ (max_le_max h (deltaSubdiag_antitone_j hj))

theorem gSubdiag_antitone_j {q r k b nCard loss j : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r) (hj : j + 1 ≤ k) :
    gSubdiag q r k b nCard loss P ds (j + 1) ≤ gSubdiag q r k b nCard loss P ds j := by
  unfold gSubdiag
  have he := ellSubdiag_antitone_j (r := r) (k := k) (b := b) (nCard := nCard) (loss := loss)
    hPmono hloss hj
  have hd := deltaMaxSubdiag_antitone_j (q := q) (r := r) (k := k) (b := b) (nCard := nCard)
    (loss := loss) (P := P) (ds := ds) hj
  exact_mod_cast Nat.add_le_add (max_le_max he hd) he

private theorem walk_in_layers' {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ (m j x y : ℕ), 1 ≤ j → j + m ≤ k + 2 → x ∈ (Icc 1 j).biUnion L → Walk D V x y m →
      y ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) x y m) := by
  intro m
  induction m with
  | zero =>
    intro j x y _ _ hx w; cases w; exact ⟨hx, fun _ => .refl _⟩
  | succ m ih =>
    intro j x y hj1 hjm hx w
    cases w with
    | @step _ b _ _ hv hxv w' =>
      obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
      have hv1 : b ∈ (Icc 1 (i + 1)).biUnion L :=
        stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
      have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      obtain ⟨hy, hw'⟩ := ih (j + 1) b y (by omega) (by omega) hv2 w'
      have hidx : j + 1 + m = j + (m + 1) := by omega
      rw [hidx] at hy
      refine ⟨hy, fun hle => ?_⟩
      have hv_in : b ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hw'' := hw' (by omega)
      rw [hidx] at hw''
      exact .step hv_in hxv hw''

private theorem walk_into_US' {D : CH.Digraph} {V U S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (hU : U = (Icc 1 k).biUnion L)
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j x y : ℕ}, 1 ≤ j → j + m ≤ k + 1 → x ∈ (Icc 1 j).biUnion L → y ∈ U ∪ S →
      Walk D V x y m → Walk D (U ∪ S) x y m := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ w; cases w; exact .refl _
  | succ m ih =>
    intro j x y hj1 hjm hx hy w
    cases w with
    | @step _ b _ _ hv hxv w' =>
      cases m with
      | zero =>
        cases w'
        exact .step hy hxv (.refl _)
      | succ m' =>
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hv1 := stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
        have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        have hvU : b ∈ U := by
          rw [hU]
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        exact .step (mem_union_left _ hvU) hxv (ih (j := j + 1) (by omega) (by omega) hv2 hy w')

/-- **Master Subdiagonal `RelV` Layer Budget Theorem:**
Works for ANY monotone prefix floor `P : ℕ → ℕ`, ANY `r` (including `r > q`), `|N| ≤ q²`,
and auxiliary degrees `2 ≤ d ≤ min q r` using `above_diagonal_all`. -/
theorem closed_layer_relV_sum_subdiag {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < r)
    (hNpos : 1 ≤ (L (k + 1)).card)
    (nq : (L (k + 1)).card ≤ q * q)
    (safe : ((L (k + 1)).card - 1) / q ≤ loss)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q ∧ d ≤ r) :
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q r k b N.card loss P ds j ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
  classical
  intro U N
  let T := L (k + 2)
  have hUV : U ⊆ V := by
    intro x hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro x hxU hxN
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := by
    intro v hv x hx
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    have hx1 := stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx1
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show x ∈ L (k + 1) from haeq ▸ hxa)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := by
    intro z hz x hx
    have hx1 := stepL (k + 1) (by omega) le_rfl z hz hx
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx1
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show x ∈ L (k + 1) from hak1 ▸ hxa))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa)
  -- Step 1: Lower bound `ellSubdiag ≤ |outR_V(y)|` for every `y ∈ L j`
  have houtR : ∀ j ∈ Icc 1 k, ∀ y ∈ L j,
      ellSubdiag r k b N.card loss P j ≤ (U.filter (fun x => RelV D V b y x)).card := by
    intro j hj y hy
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hyV : y ∈ V := sub j hj1 (by omega) hy
    have hy_in : y ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hy⟩
    unfold ellSubdiag
    set t := k - j
    by_cases hbt : b ≤ t
    · simp only [hbt, ↓reduceIte]
      have hsub : puncture D V y b ⊆ U.filter (fun x => RelV D V b y x) := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
        have hw := bfs_depth m x hxm
        have hmem := (walk_in_layers' stepL m j y x hj1 (by omega) hy_in hw).1
        have hxU : x ∈ U := by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
            by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
        have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
        exact mem_filter.mpr ⟨hxU, hne, m, hmb, hw⟩
      exact (low y hyV b (by omega)).trans (card_le_card hsub)
    · simp only [hbt, ↓reduceIte]
      by_cases htb1 : t = b - 1
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 1) \ N ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers' stepL m j y x hj1 (by omega) hy_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
          have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low y hyV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 1)) (t := N)
        have hc3 := card_le_card hsub
        rw [htb1] at hc1 hc2 hc3
        omega
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers' stepL m j y x hj1 (by omega) hy_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · by_cases hak1 : a = k + 1
              · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : y ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low y hyV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 2)) (t := N ∪ T)
        have hc3 := card_union_le N T
        have hc4 := card_le_card hsub
        dsimp only [T] at hc2 hc3 hc4; omega
  -- Step 2: Upper bound `inR(z) + 1 + ellSubdiag ≤ |U|` from `2 * b ≤ q`
  have hinR_ell : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + ellSubdiag r k b N.card loss P j ≤ U.card := by
    intro j hj z hz
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    let inR := U.filter (fun y => RelV D V b y z)
    let outR := U.filter (fun x => RelV D V b z x)
    have hdisj1 : Disjoint inR outR := by
      apply disjoint_left.mpr; intro w h1 h2
      exact relV_asymm free h2b (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hnotin1 : z ∉ inR := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outR := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inR ∪ outR) ⊆ U := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hzU
      · rcases mem_union.mp hx' with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj1] at hc
    have hlo := houtR j hj z hz
    dsimp only [inR, outR] at hc; omega
  -- Step 3: Upper bound `inR(z) + 1 + deltaSubdiag d j ≤ |U|` for every `d ∈ ds`
  have hinR_d : ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaSubdiag q r k b N.card loss d P j ≤ U.card := by
    intro d hd
    obtain ⟨hd2, hdq, hdr⟩ := hds d hd
    let h := max 1 (N.card + d - r)
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_le_sq (U := U) (N := N) (T := T)
      (d := d) (h := h) (loss := loss) free hq1 hNV hUN hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      nq hdh (by dsimp only [h]; omega) safe (by omega) short
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billSubdiag q r loss N.card d := by
      dsimp only [billSubdiag, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ a b, F (eMap a) (eMap b) = D a b := fun a b => by rw [hFarc, hpe, hpe]
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hzUS : z ∈ U ∪ S := mem_union_left _ hzU
    have hez : eMap z ∈ Uc := heMem z hzUS
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    let a := q - b
    let t := k - j
    have hpref : ∀ s ≤ min t a, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨_, hwkU⟩ := walk_in_layers' stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono (by
            intro u hu; obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩))
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ (by
            have hm' := (walk_in_layers' stepL m j z w hj1 (by omega) hz_in hwk).1
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hm'
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ a → P (t + 1) + d - r ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hta
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers' stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US' (L := L) (k := k) rfl stepL hj1 (by omega) hz_in hwUS hwk
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc1
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_sdiff_add_card_eq_card sn
      have hlo := low z (hUV hzU) (t + 1) (by omega)
      dsimp only [h] at sc ⊢; omega
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono hdr hpref hjump hd2 hdq (by dsimp only [a]; omega)
    let inR := U.filter (fun y => RelV D V b y z)
    let Pz := puncture F Uc (eMap z) a
    have hdisj_inP : Disjoint (inR.image eMap) Pz := by
      apply disjoint_left.mpr; intro x hx1 hx2
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx1
      obtain ⟨m1, hm1, hm1b, wk1⟩ := relV_walk_pos (mem_filter.mp hw).2
      obtain ⟨m2, hm2, hwm2⟩ := mem_biUnion.mp hx2
      obtain ⟨hm21, hm2a⟩ := mem_Icc.mp hm2
      have wk2F := bfs_depth m2 (eMap w) hwm2
      have wk2D : Walk D V z w m2 := by
        have := proj_walk hpV hFarc wk2F; rwa [hpe, hpe] at this
      exact free z (m2 + m1) (by omega) (by omega) (wk2D.append wk1)
    have hnotin_in : eMap z ∉ inR.image eMap := by
      intro hx; obtain ⟨w, hw, hweq⟩ := mem_image.mp hx
      exact relV_irrefl ((heInj hweq) ▸ (mem_filter.mp hw).2)
    have hsub_Uc : insert (eMap z) (inR.image eMap ∪ Pz) ⊆ Uc := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hez
      · rcases mem_union.mp hx' with h1 | h2
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
          exact heMem w (mem_union_left _ (mem_filter.mp hw).1)
        · exact puncture_sub hez h2
    have hcard := card_le_card hsub_Uc
    rw [card_insert_of_notMem (by simp [Pz, hnotin_in, root_not_mem_puncture]),
      card_union_of_disjoint hdisj_inP, card_image_of_injective _ heInj] at hcard
    have hbase0 : inR.card + 1 ≤ U.card := by
      have hsub0 : insert z inR ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc0 := card_le_card hsub0
      rw [card_insert_of_notMem (by simp [inR, relV_irrefl])] at hc0
      omega
    dsimp only [deltaSubdiag, a, t, inR, Pz] at hdp hcard hbase0 ⊢
    omega
  -- Step 4: Fold `hinR_d` across `ds`
  have hinR_max : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaMaxSubdiag q r k b N.card loss P ds j ≤ U.card := by
    intro j hj z hz
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        (∀ d ∈ l, (U.filter (fun y => RelV D V b y z)).card + 1 +
          deltaSubdiag q r k b N.card loss d P j ≤ U.card) →
        (U.filter (fun y => RelV D V b y z)).card + 1 + acc ≤ U.card →
        (U.filter (fun y => RelV D V b y z)).card + 1 +
          l.foldl (fun a d => max a (deltaSubdiag q r k b N.card loss d P j)) acc ≤ U.card := by
      intro l
      induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons d rest ih =>
        intro acc hl hacc
        simp only [List.foldl_cons]
        apply ih _ (fun d' hd' => hl d' (List.mem_cons_of_mem d hd'))
        have hd0 := hl d List.mem_cons_self
        omega
    have h0 : (U.filter (fun y => RelV D V b y z)).card + 1 + 0 ≤ U.card := by
      have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
      have hsub : insert z (U.filter (fun y => RelV D V b y z)) ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc := card_le_card hsub
      rw [card_insert_of_notMem (by simp [relV_irrefl])] at hc
      omega
    exact hfold ds 0 (fun d hd => hinR_d d hd j hj z hz) h0
  -- Step 5: Sum over `U`
  have hpoint : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      gSubdiag q r k b N.card loss P ds j +
      ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) - 1 + ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    intro j hj z hz
    have h1 := hinR_ell j hj z hz
    have h2 := hinR_max j hj z hz
    have h3 := houtR j hj z hz
    have hmax : (U.filter (fun y => RelV D V b y z)).card + 1 +
        max (ellSubdiag r k b N.card loss P j) (deltaMaxSubdiag q r k b N.card loss P ds j) ≤ U.card := by
      omega
    dsimp only [gSubdiag]; zify at hmax h3 ⊢; linarith
  have hpair : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun a ha b' hb hne =>
    disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne
  have hsum_eq : (∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ)) =
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    exact_mod_cast (sum_outR_eq_sum_inR (U := U) (RelV D V b)).symm
  have hsum_le :
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q r k b N.card loss P ds j) +
      ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) +
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    have hL : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gSubdiag q r k b N.card loss P ds j =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, gSubdiag q r k b N.card loss P ds j := by
      refine sum_congr rfl fun j _ => ?_
      rw [sum_const, nsmul_eq_mul]
    rw [hL]
    have hUin : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun y => RelV D V b y z)).card : ℤ) :=
      sum_biUnion hpair
    have hUout : ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun x => RelV D V b z x)).card : ℤ) :=
      sum_biUnion hpair
    have hUconst : (U.card : ℤ) * ((U.card : ℤ) - 1) =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, ((U.card : ℤ) - 1) := by
      rw [← sum_biUnion hpair, sum_const, nsmul_eq_mul]
    rw [hUin, hUout, hUconst, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun z hz => hpoint j hj z hz
  linarith

/-! ### 2. Universal Antitone Abel Lower Bound & `r`-Independent `|L (k + 1)| ≥ 1` -/

private theorem sum_Icc_diff (P : ℕ → ℕ) (hP0 : P 0 = 0) :
    ∀ m, ∑ i ∈ Icc 1 m, ((P i : ℤ) - (P (i - 1) : ℤ)) = (P m : ℤ) := by
  intro m
  induction m with
  | zero => simp [hP0]
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    simp only [Nat.add_sub_cancel]; ring

/-- **Universal Antitone Abel Lower Bound:** replaces all specialized `c = 0 / c = 1` Abel sums
for ANY prefix floor `P` with `P 0 = 0` and ANY antitone layer weight `g` on `1..k`. -/
theorem abel_antitone_lower {L : ℕ → Finset ℕ} {P : ℕ → ℕ} {g : ℕ → ℤ} {k x : ℕ}
    (hk1 : 1 ≤ k) (hP0 : P 0 = 0)
    (hdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → P j ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = P k + x)
    (hanti : ∀ j, 1 ≤ j → j < k → g (j + 1) ≤ g j) :
    (∑ j ∈ Icc 1 k, (((P j : ℤ) - (P (j - 1) : ℤ)) * g j)) + (x : ℤ) * g k ≤
      ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * g j := by
  have hpair (m : ℕ) (hm : m ≤ k) : Set.PairwiseDisjoint (Icc 1 m : Set ℕ) L :=
    hdisj.subset (by intro a ha; exact mem_Icc.mpr ⟨(mem_Icc.mp ha).1, (mem_Icc.mp ha).2.trans hm⟩)
  have hPsum (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      (P j : ℤ) ≤ ∑ i ∈ Icc 1 j, ((L i).card : ℤ) := by
    have hc : ((Icc 1 j).biUnion L).card = ∑ i ∈ Icc 1 j, (L i).card := card_biUnion (hpair j hjk)
    have hle := hpref j hj1 hjk
    exact_mod_cast (hc ▸ hle)
  have hPk : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) = (P k : ℤ) + (x : ℤ) := by
    have hc : ((Icc 1 k).biUnion L).card = ∑ i ∈ Icc 1 k, (L i).card := card_biUnion (hpair k le_rfl)
    exact_mod_cast hc.symm.trans hUcard
  rw [abel_sum_Icc (fun i => ((L i).card : ℤ)) g k hk1,
      abel_sum_Icc (fun i => (P i : ℤ) - (P (i - 1) : ℤ)) g k hk1,
      sum_Icc_diff P hP0 k, hPk]
  have hmid : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((P i : ℤ) - (P (i - 1) : ℤ))) * (g j - g (j + 1)) ≤
      ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) * (g j - g (j + 1)) := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    rw [sum_Icc_diff P hP0 j]
    exact mul_le_mul_of_nonneg_right (hPsum j hj1 (by omega))
      (sub_nonneg.mpr (hanti j hj1 (by omega)))
  linarith

/-- **`r`-Independent Nonempty Next-Layer Lemma (`layer_next_pos_subdiag`):**
Works for ANY `r` (even `r = 2 * q`) using only `RelV` asymmetry on `U = puncture(u, k)`! -/
theorem layer_next_pos_subdiag {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ} {P : ℕ → ℕ}
    (free : QFree D V q) (hu : u ∈ V)
    (hk1 : 1 ≤ k) (h2k : 2 * (k + 1) ≤ q)
    (low : ∀ v ∈ V, P (k + 1) ≤ (puncture D V v (k + 1)).card)
    (prev : (puncture D V u (k + 1)).card = P (k + 1) + e)
    (he : e < r) (hPpos : 1 ≤ P (k + 1)) (hPr : r ≤ P (k + 1) + 1) :
    1 ≤ (bfs D V u (k + 1)).card := by
  classical
  by_contra h0
  have hN0 : (bfs D V u (k + 1)).card = 0 := by omega
  let U := puncture D V u k
  have hUcard : U.card = P (k + 1) + e := by
    have := puncture_next_card D V u k; dsimp only [U]; omega
  have hUV : U ⊆ V := puncture_sub hu
  have hclosed : ∀ v ∈ U, outN D V v ⊆ U := by
    intro v hv x hx
    have hx1 := puncture_step free hu (by omega) hv hx
    rw [puncture_succ] at hx1
    rcases mem_union.mp hx1 with h1 | h2
    · exact h1
    · exact absurd h2 (card_eq_zero.mp hN0 ▸ notMem_empty x)
  have hwalk_U : ∀ {m a b}, a ∈ U → Walk D V a b m → b ∈ U := by
    intro m a b ha w
    induction w with
    | refl => exact ha
    | step hv hab _ ih => exact ih (hclosed _ ha (mem_outN.mpr ⟨hv, hab⟩))
  have houtR : ∀ v ∈ U, P (k + 1) ≤ (U.filter (fun x => RelV D V (k + 1) v x)).card := by
    intro v hv
    have hsub : puncture D V v (k + 1) ⊆ U.filter (fun x => RelV D V (k + 1) v x) := by
      intro x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨hm1, hmk⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hxU : x ∈ U := hwalk_U hv hw
      have hne : v ≠ x := fun h => root_not_mem_puncture (h ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, hmk, hw⟩
    exact (low v (hUV hv)).trans (card_le_card hsub)
  have hpoint : ∀ z ∈ U,
      (U.filter (fun y => RelV D V (k + 1) y z)).card + 1 +
        (U.filter (fun x => RelV D V (k + 1) z x)).card ≤ U.card := by
    intro z hz
    let inR := U.filter (fun y => RelV D V (k + 1) y z)
    let outR := U.filter (fun x => RelV D V (k + 1) z x)
    have hdisj : Disjoint inR outR := by
      apply disjoint_left.mpr; intro w h1 h2
      exact relV_asymm free h2k (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsub : insert z (inR ∪ outR) ⊆ U := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hz
      · rcases mem_union.mp hx' with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [inR, outR, relV_irrefl]), card_union_of_disjoint hdisj] at hc
    dsimp only [inR, outR] at hc; omega
  have hsum_eq := sum_outR_eq_sum_inR (U := U) (RelV D V (k + 1))
  have hsum_le : ∑ z ∈ U, ((U.filter (fun y => RelV D V (k + 1) y z)).card + 1 +
      (U.filter (fun x => RelV D V (k + 1) z x)).card) ≤ ∑ _z ∈ U, U.card :=
    sum_le_sum hpoint
  have hsum_lo : U.card * P (k + 1) ≤ ∑ z ∈ U, (U.filter (fun x => RelV D V (k + 1) z x)).card := by
    calc U.card * P (k + 1) = ∑ _z ∈ U, P (k + 1) := (sum_const_nat fun _ _ => rfl).symm
      _ ≤ _ := sum_le_sum houtR
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (fun _ _ => rfl),
      sum_const_nat (fun _ _ => rfl), ← hsum_eq] at hsum_le
  rw [hsum_eq] at hsum_lo
  have hUpos : 0 < U.card := by omega
  have h2P : U.card * (2 * P (k + 1) + 1) ≤ U.card * U.card := by
    have : U.card * (2 * P (k + 1) + 1) = 2 * (U.card * P (k + 1)) + U.card * 1 := by ring
    omega
  have hcancel : 2 * P (k + 1) + 1 ≤ U.card := Nat.le_of_mul_le_mul_left h2P hUpos
  omega

/-- Universal low-depth step via `closed_shell_retained_budget_le_sq` + `above_diagonal_all`:
closes level `k + 2` whenever `U.card + billSubdiag ≤ q * d` for some `2 ≤ d ≤ min q r`. -/
theorem low_depth_subdiag_step {D : CH.Digraph} {V : Finset ℕ} {u q r k d loss : ℕ}
    (free : QFree D V q) (hq1 : 1 ≤ q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (dr : d ≤ r) (hkq : k + 2 ≤ q)
    (hNpos : 1 ≤ (bfs D V u (k + 1)).card)
    (nq : (bfs D V u (k + 1)).card ≤ q * q)
    (safe : ((bfs D V u (k + 1)).card - 1) / q ≤ loss)
    (hbud : (puncture D V u k).card + billSubdiag q r loss (bfs D V u (k + 1)).card d ≤ q * d) :
    r ≤ (bfs D V u (k + 2)).card + loss := by
  classical
  by_contra! short
  let U := puncture D V u k
  let N := bfs D V u (k + 1)
  let T := bfs D V u (k + 2)
  let h := max 1 (N.card + d - r)
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro w hwU hwN
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hwU
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) hwi hwN
  obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_le_sq (U := U) (N := N) (T := T)
    (d := d) (h := h) (loss := loss) free hq1 (bfs_sub hu _) hUN
    (fun v hv y hy => by
      have := puncture_step free hu (by omega) hv hy; rwa [puncture_succ] at this)
    (fun z hz y hy => by
      have z1 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ hz
      have := puncture_step free hu (by omega) z1 hy
      rwa [puncture_succ (k := k + 1), puncture_succ (k := k)] at this)
    (fun v hv => deg v (puncture_sub hu hv)) (fun z hz => deg z (bfs_sub hu _ hz))
    nq hdh (by dsimp only [h]; omega) safe (by omega) short
  have hUSV : U ∪ S ⊆ V := union_subset (puncture_sub hu) (sn.trans (bfs_sub hu _))
  have hne : (U ∪ S).Nonempty := (card_pos.mp (by dsimp only [h] at sc; omega : 0 < S.card)).mono subset_union_right
  have hdef := deficiency_bound_of_size (above_diagonal_all dq) (free.mono_set hUSV) hpos hne
  dsimp only [billSubdiag, h, U, N, T] at hbud hcost hdef ⊢
  omega

/-- Universal `j = 2` base floor for ANY `r ≤ 2 * q`: `|bfs(u, 2)| ≥ r - 1` (hence `|puncture(u, 2)| ≥ 2 * r - 1`)! -/
theorem bfs_layer2_ge_subdiag {D : CH.Digraph} {V : Finset ℕ} {u q r : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hr2q : r ≤ 2 * q) (hr1 : 1 ≤ r)
    (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r) :
    r - 1 ≤ (bfs D V u 2).card := by
  by_contra! hlt
  let L1 := bfs D V u 1
  have hL1_card : L1.card = r := by
    dsimp only [L1]; rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
  have hL1_ne : L1.Nonempty := card_pos.mp (by omega)
  have hdeg2 : ∀ v ∈ L1, 2 ≤ (outN D L1 v).card := by
    intro v hv
    have hv1 : v ∈ puncture D V u 1 := by
      rw [puncture_succ, puncture_zero, empty_union]; exact hv
    have hsub : outN D V v ⊆ outN D L1 v ∪ bfs D V u 2 := by
      intro x hx
      have hx2 := puncture_step free hu hq2 hv1 hx
      rw [puncture_succ, puncture_succ, puncture_zero, empty_union] at hx2
      rcases mem_union.mp hx2 with h1 | h2
      · exact mem_union_left _ (mem_outN.mpr ⟨h1, (mem_outN.mp hx).2⟩)
      · exact mem_union_right _ h2
    have hc := (reg v (bfs_sub hu 1 hv)).symm ▸ (card_le_card hsub).trans (card_union_le _ _)
    omega
  have hbig := above_diagonal_all hq2 D L1 hL1_ne hdeg2 (free.mono_set (bfs_sub hu 1))
  omega

/-! ### 3. Exact `P_alt` (`r = q + 1`) Abel Identity, Bill Shift & 1-Piece Symbolic Closure (`232 ≤ q`) -/

/-- Exact alternating collar floor `P_alt(q, s) = (q + 1) * s - s / 2` for `r = q + 1`. -/
def pAlt (q s : ℕ) : ℕ := (q + 1) * s - s / 2

theorem pAlt_zero (q : ℕ) : pAlt q 0 = 0 := by simp [pAlt]

theorem pAlt_one (q : ℕ) : pAlt q 1 = q + 1 := by simp [pAlt]

theorem pAlt_two (q : ℕ) : pAlt q 2 = 2 * q + 1 := by unfold pAlt; omega

theorem pAlt_mono (q : ℕ) : ∀ s, pAlt q s ≤ pAlt q (s + 1) := by
  intro s; unfold pAlt; rw [Nat.mul_succ]; omega

theorem pAlt_add_two (q s : ℕ) : pAlt q (s + 2) = pAlt q s + (2 * q + 1) := by
  unfold pAlt
  have h1 : (q + 1) * (s + 2) = (q + 1) * s + 2 * q + 2 := by ring
  have h2 : (s + 2) / 2 = s / 2 + 1 := by omega
  have h3 : s / 2 ≤ (q + 1) * s := by
    have : s / 2 ≤ s := Nat.div_le_self s 2
    have : s ≤ (q + 1) * s := Nat.le_mul_of_pos_left s (by omega)
    omega
  omega

theorem pAlt_even (q m : ℕ) : pAlt q (2 * m) = m * (2 * q + 1) := by
  unfold pAlt
  have h1 : (q + 1) * (2 * m) = m * (2 * q + 1) + m := by ring
  have h2 : 2 * m / 2 = m := by omega
  omega

theorem pAlt_odd (q m : ℕ) : pAlt q (2 * m + 1) = m * (2 * q + 1) + q + 1 := by
  unfold pAlt
  have h1 : (q + 1) * (2 * m + 1) = m * (2 * q + 1) + q + 1 + m := by ring
  have h2 : (2 * m + 1) / 2 = m := by omega
  omega

theorem pAlt_diff_even (q m : ℕ) : pAlt q (2 * m + 1) - pAlt q (2 * m) = q + 1 := by
  rw [pAlt_odd, pAlt_even]; omega

theorem pAlt_diff_odd (q m : ℕ) : pAlt q (2 * (m + 1)) - pAlt q (2 * m + 1) = q := by
  rw [pAlt_even, pAlt_odd]
  have : (m + 1) * (2 * q + 1) = m * (2 * q + 1) + 2 * q + 1 := by ring
  omega

theorem pAlt_diff_ge (q j : ℕ) (hj : 1 ≤ j) :
    (q : ℤ) ≤ (pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ) := by
  rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm1 : 1 ≤ m := by omega
    have h1 : j = 2 * ((m - 1) + 1) := by omega
    have h2 : j - 1 = 2 * (m - 1) + 1 := by omega
    rw [h2, h1, pAlt_even, pAlt_odd]
    have hmul : (m - 1 + 1) * (2 * q + 1) = (m - 1) * (2 * q + 1) + 2 * q + 1 := by ring
    push_cast [hmul]; linarith
  · have h1 : j = 2 * m + 1 := by omega
    have h2 : j - 1 = 2 * m := by omega
    rw [h2, h1, pAlt_odd, pAlt_even]
    push_cast; linarith

private theorem pAlt_conv_closed (q : ℕ) :
    ∀ m,
      2 * (∑ j ∈ Icc 1 (2 * m),
        ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (2 * m - j + 1) : ℤ)) =
        (m : ℤ) * ((m : ℤ) + 1) * (2 * (q : ℤ) + 1) ^ 2 - 2 * (m : ℤ) * (q : ℤ) ^ 2 ∧
      2 * (∑ j ∈ Icc 1 (2 * m + 1),
        ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (2 * m + 1 - j + 1) : ℤ)) =
        (m : ℤ) ^ 2 * (2 * (q : ℤ) + 1) ^ 2 + (m : ℤ) * (6 * (q : ℤ) ^ 2 + 8 * (q : ℤ) + 3) +
          2 * (q : ℤ) ^ 2 + 4 * (q : ℤ) + 2 := by
  intro m
  induction m with
  | zero =>
    constructor
    · simp
    · simp only [Nat.mul_zero, Nat.zero_add, Icc_self, sum_singleton, Nat.sub_self, pAlt_zero,
        pAlt_one]
      push_cast; ring
  | succ m ih =>
    obtain ⟨ihE, ihO⟩ := ih
    constructor
    · -- Even step: `2*(m+1) = 2*m + 2`
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
          sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1 + 1),
          sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1)]
      have hshift : ∑ j ∈ Icc 1 (2 * m),
          ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (2 * m + 1 + 1 - j + 1) : ℤ) =
          (∑ j ∈ Icc 1 (2 * m),
            ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (2 * m - j + 1) : ℤ)) +
          (2 * (q : ℤ) + 1) * (pAlt q (2 * m) : ℤ) := by
        rw [← sum_Icc_diff (pAlt q) (pAlt_zero q) (2 * m), mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjk := (mem_Icc.mp hj).2
        have heq : 2 * m + 1 + 1 - j + 1 = (2 * m - j + 1) + 2 := by omega
        rw [heq, pAlt_add_two]; push_cast; ring
      rw [hshift]
      have h1 : 2 * m + 1 + 1 - (2 * m + 1) + 1 = 2 := by omega
      have h2 : 2 * m + 1 + 1 - (2 * m + 1 + 1) + 1 = 1 := by omega
      have h3 : 2 * m + 1 - 1 = 2 * m := by omega
      have h4 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
      have h5 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h1, h2, h3, h4, h5, pAlt_two, pAlt_one, pAlt_even, pAlt_odd, pAlt_even]
      push_cast at ihE ⊢; linarith
    · -- Odd step: `2*(m+1) + 1 = (2*m + 1) + 2`
      rw [show 2 * (m + 1) + 1 = (2 * m + 1 + 1) + 1 by omega,
          sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1 + 1 + 1),
          sum_Icc_succ_top (by omega : 1 ≤ 2 * m + 1 + 1)]
      have hshift : ∑ j ∈ Icc 1 (2 * m + 1),
          ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (2 * m + 1 + 1 + 1 - j + 1) : ℤ) =
          (∑ j ∈ Icc 1 (2 * m + 1),
            ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (2 * m + 1 - j + 1) : ℤ)) +
          (2 * (q : ℤ) + 1) * (pAlt q (2 * m + 1) : ℤ) := by
        rw [← sum_Icc_diff (pAlt q) (pAlt_zero q) (2 * m + 1), mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        have hjk := (mem_Icc.mp hj).2
        have heq : 2 * m + 1 + 1 + 1 - j + 1 = (2 * m + 1 - j + 1) + 2 := by omega
        rw [heq, pAlt_add_two]; push_cast; ring
      rw [hshift]
      have h1 : 2 * m + 1 + 1 + 1 - (2 * m + 1 + 1) + 1 = 2 := by omega
      have h2 : 2 * m + 1 + 1 + 1 - (2 * m + 1 + 1 + 1) + 1 = 1 := by omega
      have h3 : 2 * m + 1 + 1 - 1 = 2 * m + 1 := by omega
      have h4 : 2 * m + 1 + 1 + 1 - 1 = 2 * (m + 1) := by omega
      have h5 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h1, h2, h3, h4, h5, pAlt_two, pAlt_one, pAlt_odd, pAlt_even, pAlt_odd]
      push_cast at ihO ⊢; linarith

/-- Exact `P_alt` Abel residual bound: `U*(U-1) - S_0` is strictly BELOW the diagonal RHS! -/
theorem pAlt_abel_rhs {q k e x nCard : ℕ}
    (hNx : nCard + x = (pAlt q (k + 1) - pAlt q k) + e) :
    let U : ℤ := (pAlt q k : ℤ) + (x : ℤ)
    let S0 : ℤ :=
      (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) *
        (2 * ((pAlt q (k - j + 1) : ℤ) - (nCard : ℤ)))) +
      (x : ℤ) * (2 * ((pAlt q 1 : ℤ) - (nCard : ℤ)))
    let slack : ℤ :=
      if k % 2 = 0 then 2 * ((k / 2 : ℕ) : ℤ) * ((e : ℤ) + q)
      else 2 * ((e : ℤ) * ((k / 2 : ℕ) : ℤ) + 2 * ((k / 2 : ℕ) : ℤ) * q + ((k / 2 : ℕ) : ℤ) + q + 1)
    U * (U - 1) - S0 =
      ((q + 1 : ℕ) : ℤ) * k * ((q : ℤ) + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((nCard : ℤ) - ((q + 1 : ℕ) : ℤ)) * x - slack := by
  intro U S0 slack
  have hS0_split : S0 =
      2 * (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (k - j + 1) : ℤ)) -
      2 * (pAlt q k : ℤ) * (nCard : ℤ) + 2 * (x : ℤ) * ((q : ℤ) + 1 - (nCard : ℤ)) := by
    dsimp only [S0]
    have h1 : ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) *
        (2 * ((pAlt q (k - j + 1) : ℤ) - (nCard : ℤ))) =
        2 * (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * (pAlt q (k - j + 1) : ℤ)) -
        2 * (nCard : ℤ) * (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ))) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [h1, sum_Icc_diff (pAlt q) (pAlt_zero q) k, pAlt_one]
    push_cast; ring
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hkeq : k = 2 * m := by omega
    have hdiv : k / 2 = m := by omega
    have hmod : k % 2 = 0 := by omega
    have hdiff : pAlt q (k + 1) - pAlt q k = q + 1 := by
      rw [hkeq, pAlt_odd, pAlt_even]; omega
    rw [hdiff] at hNx
    have hNxZ : (nCard : ℤ) = (q : ℤ) + 1 + (e : ℤ) - (x : ℤ) := by
      have : (nCard : ℤ) + (x : ℤ) = (q : ℤ) + 1 + (e : ℤ) := by exact_mod_cast hNx
      linarith only [this]
    have hconv := (pAlt_conv_closed q m).1
    dsimp only [U, slack]
    rw [hS0_split, ite_eq_left hmod, hdiv, hkeq, hconv, pAlt_even, hNxZ]
    push_cast; ring
  · have hkeq : k = 2 * m + 1 := by omega
    have hdiv : k / 2 = m := by omega
    have hmod : ¬ (k % 2 = 0) := by omega
    have hdiff : pAlt q (k + 1) - pAlt q k = q := by
      rw [show k + 1 = 2 * (m + 1) by omega, hkeq, pAlt_diff_odd]
    rw [hdiff] at hNx
    have hNxZ : (nCard : ℤ) = (q : ℤ) + (e : ℤ) - (x : ℤ) := by
      have : (nCard : ℤ) + (x : ℤ) = (q : ℤ) + (e : ℤ) := by exact_mod_cast hNx
      linarith only [this]
    have hconv := (pAlt_conv_closed q m).2
    dsimp only [U, slack]
    rw [hS0_split, ite_eq_right hmod, hdiv, hkeq, hconv, pAlt_odd, hNxZ]
    push_cast; ring

/-- Exact `billSubdiag` shift bound for `P_alt` (`r = q + 1`): ZERO `+1` penalty! -/
theorem billSubdiag_pAlt_le {q k d eLo e nCard x : ℕ}
    (d2 : 2 ≤ d) (dq : d ≤ q) (heLo : eLo ≤ e)
    (he : e < pAlt q (k + 2) - pAlt q (k + 1))
    (hNx : nCard + x = (pAlt q (k + 1) - pAlt q k) + e) (hn1 : 1 ≤ nCard) :
    let loss := e + ((q + 1) - (pAlt q (k + 2) - pAlt q (k + 1)))
    (billSubdiag q (q + 1) loss nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((max (d * d - eLo * eLo) (d + (q + 1)) : ℕ) : ℤ) := by
  intro loss
  have hmaxR : ((d + (q + 1) : ℕ) : ℤ) ≤ ((max (d * d - eLo * eLo) (d + (q + 1)) : ℕ) : ℤ) := by
    exact_mod_cast le_max_right (d * d - eLo * eLo) (d + (q + 1))
  have hmaxL : ((d * d - eLo * eLo : ℕ) : ℤ) ≤ ((max (d * d - eLo * eLo) (d + (q + 1)) : ℕ) : ℤ) := by
    exact_mod_cast le_max_left (d * d - eLo * eLo) (d + (q + 1))
  have heLo_sq : eLo * eLo ≤ e * e := Nat.mul_le_mul heLo heLo
  unfold billSubdiag; dsimp only
  set h := max 1 (nCard + d - (q + 1))
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · -- Even `k = 2*m`: `dP1 = q + 1`, `dP2 = q`, `loss = e + 1`, `N ≤ 2*q`
    have hdP1 : pAlt q (k + 1) - pAlt q k = q + 1 := by
      rw [show k = 2 * m by omega, pAlt_diff_even]
    have hdP2 : pAlt q (k + 2) - pAlt q (k + 1) = q := by
      rw [show k + 2 = 2 * (m + 1) by omega, show k + 1 = 2 * m + 1 by omega, pAlt_diff_odd]
    rw [hdP1] at hNx
    rw [hdP2] at he
    have hloss : loss = e + 1 := by dsimp only [loss]; rw [hdP2]; omega
    have hN2q : nCard ≤ 2 * q := by omega
    have hpeel_le : peelCap q nCard - peelCap q (nCard - h) ≤ nCard - q := by
      have := peelCap_le_of_le_two_q hN2q; omega
    rw [hloss]
    by_cases hhigh : d ≤ e + 2
    · have h0 : d - (e + 1 + 1) = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.add_zero]
      have h1 : ((h + (peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
          ((d + (q + 1) : ℕ) : ℤ) := by
        have : h + (peelCap q nCard - peelCap q (nCard - h)) ≤ h + (nCard - q) := by omega
        by_cases hsmall : nCard + d ≤ q + 1
        · have hh : h = 1 := by dsimp only [h]; omega
          have hnq : nCard - q = 0 := by omega
          omega
        · have hh : h = nCard + d - (q + 1) := by dsimp only [h]; omega
          omega
      linarith
    · have hed : e + 2 < d := by omega
      by_cases hsmall : nCard + d ≤ q + 1
      · have hh : h = 1 := by dsimp only [h]; omega
        have hnq : nCard - q = 0 := by omega
        have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
        rw [hpeel0, Nat.add_zero, hh, one_mul]
        have : 1 + (d - (e + 1 + 1)) + x ≤ d + (q + 1) + e := by omega
        omega
      · have hh : h = nCard + d - (q + 1) := by dsimp only [h]; omega
        have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) := by omega
        have hdeZ : ((d - (e + 1) : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hmul_eq : h + h * (d - (e + 1 + 1)) = h * (d - (e + 1)) := by
          have : 1 + (d - (e + 1 + 1)) = d - (e + 1) := by omega
          calc h + h * (d - (e + 1 + 1)) = h * (1 + (d - (e + 1 + 1))) := by ring
            _ = h * (d - (e + 1)) := by rw [this]
        have hsqZ : ((d * d - eLo * eLo : ℕ) : ℤ) = (d : ℤ) * d - (eLo : ℤ) * eLo := by
          have : eLo * eLo ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
          rw [Nat.cast_sub this]; push_cast; ring
        have hesqZ : (eLo : ℤ) * eLo ≤ (e : ℤ) * e := by exact_mod_cast heLo_sq
        have hprod : ((h * (d - (e + 1)) : ℕ) : ℤ) =
            ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ) - 1) := by
          rw [Nat.cast_mul, hhZ, hdeZ]
        have hpeel_shift : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
            (q : ℤ) + 1 := by omega
        by_cases hnq : nCard ≤ q
        · have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
          rw [hpeel0, Nat.add_zero, hmul_eq]
          have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 2) :=
            mul_nonneg (Nat.cast_nonneg x) (by omega)
          have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ) - 1) + (x : ℤ) - (e : ℤ) =
              (d : ℤ) * d - (e : ℤ) * e - (d : ℤ) - 2 * (e : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 2) := by ring
          linarith
        · have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ 1 := by omega
          rw [hmul_eq, Nat.cast_add]
          have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) :=
            mul_nonneg (Nat.cast_nonneg x) (by omega)
          have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ) - 1) =
              (d : ℤ) * d - (e : ℤ) * e - (d : ℤ) - (e : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) := by ring
          linarith
  · -- Odd `k = 2*m + 1`: `dP1 = q`, `dP2 = q + 1`, `loss = e`, `N ≤ 2*q`
    have hdP1 : pAlt q (k + 1) - pAlt q k = q := by
      rw [show k + 1 = 2 * (m + 1) by omega, show k = 2 * m + 1 by omega, pAlt_diff_odd]
    have hdP2 : pAlt q (k + 2) - pAlt q (k + 1) = q + 1 := by
      rw [show k + 2 = 2 * (m + 1) + 1 by omega, show k + 1 = 2 * (m + 1) by omega, pAlt_diff_even]
    rw [hdP1] at hNx
    rw [hdP2] at he
    have hloss : loss = e := by dsimp only [loss]; rw [hdP2]; omega
    have hN2q : nCard ≤ 2 * q := by omega
    have hpeel_le : peelCap q nCard - peelCap q (nCard - h) ≤ nCard - q := by
      have := peelCap_le_of_le_two_q hN2q; omega
    rw [hloss]
    by_cases hhigh : d ≤ e + 1
    · have h0 : d - (e + 1) = 0 := by omega
      rw [h0, Nat.mul_zero, Nat.add_zero]
      have h1 : ((h + (peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
          ((d + (q + 1) : ℕ) : ℤ) := by
        by_cases hsmall : nCard + d ≤ q + 1
        · have hh : h = 1 := by dsimp only [h]; omega
          have hnq : nCard - q = 0 := by omega
          omega
        · have hh : h = nCard + d - (q + 1) := by dsimp only [h]; omega
          omega
      linarith
    · have hed : e + 1 < d := by omega
      by_cases hsmall : nCard + d ≤ q + 1
      · have hh : h = 1 := by dsimp only [h]; omega
        have hnq : nCard - q = 0 := by omega
        have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
        rw [hpeel0, Nat.add_zero, hh, one_mul]
        have : 1 + (d - (e + 1)) + x ≤ d + (q + 1) + e := by omega
        omega
      · have hh : h = nCard + d - (q + 1) := by dsimp only [h]; omega
        have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) - 1 := by omega
        have hdeZ : ((d - e : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
        have hmul_eq : h + h * (d - (e + 1)) = h * (d - e) := by
          have : 1 + (d - (e + 1)) = d - e := by omega
          calc h + h * (d - (e + 1)) = h * (1 + (d - (e + 1))) := by ring
            _ = h * (d - e) := by rw [this]
        have hsqZ : ((d * d - eLo * eLo : ℕ) : ℤ) = (d : ℤ) * d - (eLo : ℤ) * eLo := by
          have : eLo * eLo ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
          rw [Nat.cast_sub this]; push_cast; ring
        have hesqZ : (eLo : ℤ) * eLo ≤ (e : ℤ) * e := by exact_mod_cast heLo_sq
        have hprod : ((h * (d - e) : ℕ) : ℤ) =
            ((d : ℤ) + (e : ℤ) - (x : ℤ) - 1) * ((d : ℤ) - (e : ℤ)) := by
          rw [Nat.cast_mul, hhZ, hdeZ]
        by_cases hnq : nCard ≤ q
        · have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
          rw [hpeel0, Nat.add_zero, hmul_eq]
          have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) :=
            mul_nonneg (Nat.cast_nonneg x) (by omega)
          have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ) - 1) * ((d : ℤ) - (e : ℤ)) + (x : ℤ) - (e : ℤ) =
              (d : ℤ) * d - (e : ℤ) * e - (d : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) := by ring
          linarith
        · have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ 0 := by omega
          rw [hmul_eq, Nat.cast_add]
          have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ)) :=
            mul_nonneg (Nat.cast_nonneg x) (by omega)
          have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ) - 1) * ((d : ℤ) - (e : ℤ)) =
              (d : ℤ) * d - (e : ℤ) * e - ((d : ℤ) - (e : ℤ)) - (x : ℤ) * ((d : ℤ) - (e : ℤ)) := by ring
          linarith

/-- Safety `(N.card - 1) / q ≤ loss` holds unconditionally for `P_alt` (`r = q + 1`)! -/
theorem pAlt_safe {q k e nCard x : ℕ} (hq1 : 1 ≤ q)
    (he : e < pAlt q (k + 2) - pAlt q (k + 1))
    (hNx : nCard + x = (pAlt q (k + 1) - pAlt q k) + e) :
    (nCard - 1) / q ≤ e + ((q + 1) - (pAlt q (k + 2) - pAlt q (k + 1))) := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdP1 : pAlt q (k + 1) - pAlt q k = q + 1 := by
      rw [show k = 2 * m by omega, pAlt_diff_even]
    have hdP2 : pAlt q (k + 2) - pAlt q (k + 1) = q := by
      rw [show k + 2 = 2 * (m + 1) by omega, show k + 1 = 2 * m + 1 by omega, pAlt_diff_odd]
    rw [hdP1] at hNx; rw [hdP2] at he ⊢
    have hlt : nCard - 1 < 2 * q := by omega
    have : (nCard - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    omega
  · have hdP1 : pAlt q (k + 1) - pAlt q k = q := by
      rw [show k + 1 = 2 * (m + 1) by omega, show k = 2 * m + 1 by omega, pAlt_diff_odd]
    have hdP2 : pAlt q (k + 2) - pAlt q (k + 1) = q + 1 := by
      rw [show k + 2 = 2 * (m + 1) + 1 by omega, show k + 1 = 2 * (m + 1) by omega, pAlt_diff_even]
    rw [hdP1] at hNx; rw [hdP2] at he ⊢
    by_cases he0 : e = 0
    · have : nCard - 1 < q := by omega
      rw [Nat.div_eq_of_lt this]; omega
    · have hlt : nCard - 1 < 2 * q := by omega
      have : (nCard - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      omega

private theorem pAlt_moments_ge_236 {q : ℕ} (hq236 : 236 ≤ q) :
    let d := q / 4 + 1
    2 * (q + 1) + 2 ≤ d * (q / 2 + 2 - d) ∧
    2 * (q + 1) + 2 + d + (q + 1) ≤ d * (q / 2 + 2) ∧
    16 * (16 * 15 * (q + 1)) + 2 * 16 * (q - q / 2 - 2) * (q + 1) +
        2 * (q - q / 2 - 2) * (q - q / 2 - 2) + 2 * 16 * (q - q / 2 - 2) * 2 <
      2 * 16 * 16 * (d * (q / 2 + 2 - d) - 1) ∧
    29 * 28 * (q + 1) + 2 * (q - q / 2 - 2) * (3 * q + 6) <
      2 * 29 * (d * (q / 2 + 2) - d - q - 2) := by
  intro d
  let v := q / 4 - 59
  have hcases : q = 4 * v + 236 ∨ q = 4 * v + 237 ∨ q = 4 * v + 238 ∨ q = 4 * v + 239 := by
    dsimp only [v]; omega
  rcases hcases with hq | hq | hq | hq
  all_goals
    have hd_eq : d = v + 60 := by dsimp only [d]; omega
    rw [hd_eq]
  · rw [show q / 2 + 2 = 2 * v + 120 by omega, show q - q / 2 - 2 = 2 * v + 116 by omega,
        show 2 * v + 120 - (v + 60) = v + 60 by omega, hq]
    have hsub1 : (v + 60) * (v + 60) - 1 = v * v + 120 * v + 3599 := by
      have : (v + 60) * (v + 60) = (v * v + 120 * v + 3599) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 120) - (v + 60) - (4 * v + 236) - 2 = 2 * v * v + 235 * v + 6902 := by
      have : (v + 60) * (2 * v + 120) = (2 * v * v + 235 * v + 6902) + (v + 60) + (4 * v + 236) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 120 by omega, show q - q / 2 - 2 = 2 * v + 117 by omega,
        show 2 * v + 120 - (v + 60) = v + 60 by omega, hq]
    have hsub1 : (v + 60) * (v + 60) - 1 = v * v + 120 * v + 3599 := by
      have : (v + 60) * (v + 60) = (v * v + 120 * v + 3599) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 120) - (v + 60) - (4 * v + 237) - 2 = 2 * v * v + 235 * v + 6901 := by
      have : (v + 60) * (2 * v + 120) = (2 * v * v + 235 * v + 6901) + (v + 60) + (4 * v + 237) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 121 by omega, show q - q / 2 - 2 = 2 * v + 117 by omega,
        show 2 * v + 121 - (v + 60) = v + 61 by omega, hq]
    have hsub1 : (v + 60) * (v + 61) - 1 = v * v + 121 * v + 3659 := by
      have : (v + 60) * (v + 61) = (v * v + 121 * v + 3659) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 121) - (v + 60) - (4 * v + 238) - 2 = 2 * v * v + 236 * v + 6960 := by
      have : (v + 60) * (2 * v + 121) = (2 * v * v + 236 * v + 6960) + (v + 60) + (4 * v + 238) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩
  · rw [show q / 2 + 2 = 2 * v + 121 by omega, show q - q / 2 - 2 = 2 * v + 118 by omega,
        show 2 * v + 121 - (v + 60) = v + 61 by omega, hq]
    have hsub1 : (v + 60) * (v + 61) - 1 = v * v + 121 * v + 3659 := by
      have : (v + 60) * (v + 61) = (v * v + 121 * v + 3659) + 1 := by ring
      omega
    have hsub2 : (v + 60) * (2 * v + 121) - (v + 60) - (4 * v + 239) - 2 = 2 * v * v + 236 * v + 6959 := by
      have : (v + 60) * (2 * v + 121) = (2 * v * v + 236 * v + 6959) + (v + 60) + (4 * v + 239) + 2 := by ring
      omega
    rw [hsub1, hsub2]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v]⟩

/-- Exact 1-piece `P_alt` symbolic step (`q ≥ 236`, `d = q / 4 + 1`, `t = 16`, `z = 29`):
proves `pAlt q (k + 2) ≤ |puncture(u, k + 2)|` for ALL `236 ≤ q` and ALL `k + 2 ≤ q - q / 2`! -/
theorem subdiag1_collar_step_ge_236 {D : CH.Digraph} {V : Finset ℕ} {u q k e : ℕ}
    (hq236 : 236 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1)
    (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → pAlt q j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = pAlt q (k + 1) + e) :
    pAlt q (k + 2) ≤ (puncture D V u (k + 2)).card := by
  classical
  have hnxt := puncture_next_card D V u (k + 1)
  rw [show k + 1 + 1 = k + 2 by omega] at hnxt
  by_contra! hfail
  let dP1 := pAlt q (k + 1) - pAlt q k
  let dP2 := pAlt q (k + 2) - pAlt q (k + 1)
  have hdP_cases : (dP1 = q + 1 ∧ dP2 = q) ∨ (dP1 = q ∧ dP2 = q + 1) := by
    dsimp only [dP1, dP2]; rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · left
      exact ⟨by rw [show k = 2 * m by omega, pAlt_diff_even],
             by rw [show k + 2 = 2 * (m + 1) by omega, show k + 1 = 2 * m + 1 by omega, pAlt_diff_odd]⟩
    · right
      exact ⟨by rw [show k + 1 = 2 * (m + 1) by omega, show k = 2 * m + 1 by omega, pAlt_diff_odd],
             by rw [show k + 2 = 2 * (m + 1) + 1 by omega, show k + 1 = 2 * (m + 1) by omega, pAlt_diff_even]⟩
  have hdP1_bd : q ≤ dP1 ∧ dP1 ≤ q + 1 := by omega
  have hdP2_bd : q ≤ dP2 ∧ dP2 ≤ q + 1 := by omega
  have he : e < dP2 := by dsimp only [dP2]; omega
  let loss := e + ((q + 1) - dP2)
  have hshort : (bfs D V u (k + 2)).card + loss < q + 1 := by dsimp only [loss, dP2]; omega
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - pAlt q k
  have hUcard : (puncture D V u k).card = pAlt q k + x := by dsimp only [x]; omega
  have hNcard : (bfs D V u (k + 1)).card + x = dP1 + e := by
    have := puncture_next_card D V u k; dsimp only [dP1]; omega
  have hP2_le : 2 * q + 1 ≤ pAlt q (k + 1) := by
    have := Nat.rec (motive := fun n => pAlt q 2 ≤ pAlt q (2 + n)) le_rfl
      (fun n ih => ih.trans (pAlt_mono q (2 + n))) (k - 1)
    rw [show 2 + (k - 1) = k + 1 by omega, pAlt_two] at this
    exact this
  have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
    layer_next_pos_subdiag (P := pAlt q) (r := q + 1) free hu hk1 (by omega)
      (fun v hv => low v hv (k + 1) (by omega)) prev (by omega) (by omega) (by omega)
  have hN2q : (bfs D V u (k + 1)).card ≤ 2 * q := by omega
  have hnq : (bfs D V u (k + 1)).card ≤ q * q := by nlinarith only [hN2q, hq236]
  have hsafe : ((bfs D V u (k + 1)).card - 1) / q ≤ loss :=
    pAlt_safe (by omega) he hNcard
  -- Low-depth shortcut: if `k < q / 4`, close directly with `d = q / 2`!
  by_cases hlowk : k < q / 4
  · set dL := q / 2
    have hshift := billSubdiag_pAlt_le (q := q) (k := k) (d := dL) (eLo := e) (e := e)
      (nCard := (bfs D V u (k + 1)).card) (x := x) (by dsimp only [dL]; omega)
      (by dsimp only [dL]; omega) le_rfl he hNcard hNpos
    have hbill_le : x + billSubdiag q (q + 1) loss (bfs D V u (k + 1)).card dL ≤ dL * dL := by
      have hdL_ge : 118 ≤ dL := by dsimp only [dL]; omega
      have hq_le : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
      have he_le : e ≤ q + 1 := by omega
      dsimp only [loss, dP2] at hshift ⊢
      have hZ : ((x + billSubdiag q (q + 1) (e + (q + 1 - (pAlt q (k + 2) - pAlt q (k + 1))))
          (bfs D V u (k + 1)).card dL : ℕ) : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by
        by_cases hm : dL + (q + 1) ≤ dL * dL - e * e
        · rw [max_eq_left hm] at hshift
          have hesq : e ≤ e * e := by
            rcases Nat.eq_zero_or_pos e with rfl | hpos
            · simp
            · exact Nat.le_mul_of_pos_left e hpos
          have hsub : e * e ≤ dL * dL := by
            by_contra hgt
            have : dL * dL - e * e = 0 := Nat.sub_eq_zero_of_le (by omega)
            omega
          have hcast : ((dL * dL - e * e : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by
            rw [Nat.cast_sub hsub]; have : (e : ℤ) ≤ ((e * e : ℕ) : ℤ) := by exact_mod_cast hesq
            linarith only [this]
          push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
        · rw [max_eq_right (by omega)] at hshift
          have hsmall : dL + (q + 1) + e ≤ dL * dL := by nlinarith only [hdL_ge, hq_le, he_le]
          have hcast : ((dL + (q + 1) : ℕ) : ℤ) + (e : ℤ) ≤ ((dL * dL : ℕ) : ℤ) := by exact_mod_cast hsmall
          push_cast at hshift hcast ⊢; linarith only [hshift, hcast]
      exact_mod_cast hZ
    have hpAlt_k : pAlt q k ≤ (q + 1) * (q / 4 - 1) := by
      have := Nat.rec (motive := fun n => pAlt q k ≤ pAlt q (k + n)) le_rfl
        (fun n ih => ih.trans (pAlt_mono q (k + n))) (q / 4 - 1 - k)
      rw [show k + (q / 4 - 1 - k) = q / 4 - 1 by omega] at this
      exact this.trans (Nat.sub_le _ _)
    have hbud : (puncture D V u k).card +
        billSubdiag q (q + 1) loss (bfs D V u (k + 1)).card dL ≤ q * dL := by
      rw [hUcard]
      have h1 : 4 * (q / 4) ≤ q := by omega
      have h2 : 2 * dL ≤ q := by dsimp only [dL]; omega
      have h3 : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
      have hq4 : 59 ≤ q / 4 := by omega
      have h4 : (q + 1) * (q / 4 - 1) + dL * dL ≤ q * dL := by
        have hsub : (q + 1) * (q / 4 - 1) + (q + 1) = (q + 1) * (q / 4) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
        nlinarith only [h1, h2, h3, hq4, hq236, hsub]
      omega
    have hok := low_depth_subdiag_step free (by omega) hu (fun v hv => (reg v hv).ge)
      (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) (by dsimp only [dL]; omega)
      (by omega) hNpos hnq hsafe hbud
    omega
  -- Deep regime: `q / 4 ≤ k ≤ q - q / 2 - 2`, use `d = q / 4 + 1`, `t = 16`, `z = 29`!
  set d := q / 4 + 1
  have hdk : d ≤ k + 1 := by dsimp only [d]; omega
  have hda : d < q - k := by dsimp only [d]; omega
  set N := bfs D V u (k + 1)
  have hrel := closed_layer_relV_sum_subdiag (L := bfs D V u) (q := q) (r := q + 1) (k := k)
    (b := k) (loss := loss) (P := pAlt q) (ds := [d]) free (by omega) hk1 hk1 le_rfl (by omega)
    (fun i _ _ => bfs_sub hu i) (fun i j _ _ _ _ hne => bfs_disj i j hne)
    (fun i hi1 hik v hv y hy => puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy)
    (fun v hv => (reg v hv).ge) (pAlt_mono q) (fun v hv s hs => low v hv s (by omega))
    hshort hNpos hnq hsafe (by intro d' hd'; rw [List.mem_singleton.mp hd']; dsimp only [d]; omega)
  have habel := abel_antitone_lower (L := bfs D V u) (P := pAlt q)
    (g := gSubdiag q (q + 1) k k N.card loss (pAlt q) [d]) (k := k) (x := x)
    hk1 (pAlt_zero q) (fun a _ b _ hne => bfs_disj a b hne)
    (fun j _ hjk => low u hu j (by omega)) hUcard
    (fun j _ hjk => gSubdiag_antitone_j (pAlt_mono q) (by omega) (by omega))
  -- Define baseline `2 * (P(k - j + 1) - N)` and surplus `f j := g j - 2 * (P(k - j + 1) - N)`
  let g := gSubdiag q (q + 1) k k N.card loss (pAlt q) [d]
  let f : ℕ → ℤ := fun j => g j - 2 * ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ))
  have hf_sum : (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
      ((q + 1 : ℕ) : ℤ) * k * ((q : ℤ) + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * x := by
    have hsplit : (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * g j) + (x : ℤ) * g k =
        ((∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
        ((∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) *
          (2 * ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ)))) +
          (x : ℤ) * (2 * ((pAlt q 1 : ℤ) - (N.card : ℤ)))) := by
      have h1 : ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * g j =
          (∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j) +
          ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) *
            (2 * ((pAlt q (k - j + 1) : ℤ) - (N.card : ℤ))) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => by dsimp only [f]; ring
      have h2 : g k = f k + 2 * ((pAlt q 1 : ℤ) - (N.card : ℤ)) := by
        dsimp only [f]; rw [Nat.sub_self, Nat.zero_add]; ring
      rw [h1, h2]; ring
    have hrhs := pAlt_abel_rhs (q := q) (k := k) (e := e) (x := x) (nCard := N.card) hNcard
    dsimp only at hrhs hrel
    have hUZ : (((Icc 1 k).biUnion (bfs D V u)).card : ℤ) = (pAlt q k : ℤ) + (x : ℤ) := by
      exact_mod_cast hUcard
    rw [hUZ] at hrel
    have hslack_nonneg : (0 : ℤ) ≤
        if k % 2 = 0 then 2 * ((k / 2 : ℕ) : ℤ) * ((e : ℤ) + q)
        else 2 * ((e : ℤ) * ((k / 2 : ℕ) : ℤ) + 2 * ((k / 2 : ℕ) : ℤ) * q + ((k / 2 : ℕ) : ℤ) + q + 1) := by
      split_ifs <;> positivity
    linarith only [hrel, habel, hsplit, hrhs, hslack_nonneg]
  -- Minorize `f j` by 1-piece ramp `lb(j) = max 0 (H - (q + 1) * (k - j))`!
  let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billSubdiag q (q + 1) loss N.card d : ℤ) +
      ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ))
  let lb : ℕ → ℤ := fun j => max 0 (H - ((q + 1 : ℕ) : ℤ) * ((k - j : ℕ) : ℤ))
  have hlb_le : ∀ j ∈ Icc 1 k, lb j ≤ f j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set t := k - j with ht
    have hdm_eq : deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j =
        dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) t - billSubdiag q (q + 1) loss N.card d := by
      simp [deltaMaxSubdiag, deltaSubdiag, ← ht]
    have hell_ge : ((pAlt q (t + 1) : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ) := by
      unfold ellSubdiag; rw [← ht]
      have h1 : ¬ k ≤ t := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · by_cases hle : N.card ≤ pAlt q (t + 1)
        · rw [Nat.cast_sub hle]
        · omega
      · have hstep : pAlt q (t + 1) ≤ pAlt q (t + 2) + loss + 1 - (q + 1) := by
          have hd : q ≤ pAlt q (t + 2) - pAlt q (t + 1) := by
            rcases Nat.even_or_odd (t + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
            · rw [show t + 2 = 2 * m + 1 by omega, show t + 1 = 2 * m by omega, pAlt_diff_even]; omega
            · rw [show t + 2 = 2 * (m + 1) by omega, show t + 1 = 2 * m + 1 by omega, pAlt_diff_odd]
          omega
        by_cases hle : N.card ≤ pAlt q (t + 2) + loss + 1 - (q + 1)
        · rw [Nat.cast_sub hle]; omega
        · omega
    have hf_expand : f j =
        (max (ellSubdiag (q + 1) k k N.card loss (pAlt q) j)
             (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j) : ℤ) +
        (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ) -
        2 * ((pAlt q (t + 1) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gSubdiag]; rw [← ht, Nat.cast_add, Nat.cast_max]
    dsimp only [lb]; rw [← ht, hf_expand]
    apply max_le
    · have : (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ) ≤
          max (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ)
              (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j : ℤ) := le_max_left _ _
      linarith only [hell_ge, this]
    · have h1 : (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j : ℤ) ≤
          max (ellSubdiag (q + 1) k k N.card loss (pAlt q) j : ℤ)
              (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j : ℤ) := le_max_right _ _
      have hF_dm : (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) t : ℤ) -
          (billSubdiag q (q + 1) loss N.card d : ℤ) ≤
          (deltaMaxSubdiag q (q + 1) k k N.card loss (pAlt q) [d] j : ℤ) := by
        rw [hdm_eq]
        by_cases hle : billSubdiag q (q + 1) loss N.card d ≤
            dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) t
        · rw [Nat.cast_sub hle]
        · omega
      have hlin := dpMonoSubdiag_ge_linear (q := q) (r := q + 1) (d := d) (a := q - k) (t := t)
        (P := pAlt q) (by dsimp only [d]; omega) (by omega) (by omega) (pAlt_zero q) (by rw [pAlt_one])
      have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤
          (dpMonoSubdiag q (q + 1) d (q - k) (pAlt q) t : ℤ) := by
        rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
      have hp_ub : (pAlt q (t + 1) : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * (t : ℤ) + ((q + 1 : ℕ) : ℤ) := by
        have : pAlt q (t + 1) ≤ (q + 1) * (t + 1) := Nat.sub_le _ _
        have hZ : (pAlt q (t + 1) : ℤ) ≤ ((q + 1) * (t + 1) : ℕ) := by exact_mod_cast this
        push_cast at hZ ⊢; linarith
      dsimp only [H]; linarith
  -- Lower bound `H` into two cases (`B + e^2` or `C`) from `billSubdiag_pAlt_le`!
  have hbill := billSubdiag_pAlt_le (q := q) (k := k) (d := d) (eLo := e) (e := e)
    (nCard := N.card) (x := x) (by dsimp only [d]; omega) (by dsimp only [d]; omega)
    le_rfl he hNcard hNpos
  have hNx_le : (N.card : ℤ) - ((q + 1 : ℕ) : ℤ) ≥ (e : ℤ) - (x : ℤ) - 1 := by
    have : (N.card : ℤ) + (x : ℤ) = (dP1 : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
    have : (q : ℤ) ≤ (dP1 : ℤ) := by exact_mod_cast hdP1_bd.1
    push_cast; linarith
  have hH_ge : ((d * (q - k) : ℕ) : ℤ) - ((max (d * d - e * e) (d + (q + 1)) : ℕ) : ℤ) - 1 ≤ H := by
    dsimp only [H, loss, dP2] at hbill ⊢; linarith
  -- Two cases for `H`: `B + e^2 ≤ H` or `C ≤ H`
  let a := q - k
  let B : ℤ := ((d * (a - d) : ℕ) : ℤ) - 1
  let C : ℤ := ((d * a : ℕ) : ℤ) - (d : ℤ) - (q : ℤ) - 2
  have hcasesH : B + (e : ℤ) ^ 2 ≤ H ∨ C ≤ H := by
    by_cases hm : d + (q + 1) ≤ d * d - e * e
    · left
      have hed : e < d := by
        by_contra hge
        have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
        omega
      rw [max_eq_left hm] at hH_ge
      have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
      have h1 : ((d * d - e * e : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e := by
        rw [Nat.cast_sub hsq, Nat.cast_mul, Nat.cast_mul]
      have h2 : ((d * (a - d) : ℕ) : ℤ) = ((d * a : ℕ) : ℤ) - (d : ℤ) * d := by
        have hda' : d ≤ a := by dsimp only [a]; omega
        rw [Nat.cast_mul, Nat.cast_sub hda', Nat.cast_mul]; ring
      dsimp only [B, a]; nlinarith only [hH_ge, h1, h2]
    · right
      rw [max_eq_right (by omega)] at hH_ge
      dsimp only [C, a]; push_cast at hH_ge ⊢; linarith only [hH_ge]
  -- Now compare `q * ∑ lb j + x * lb k` against RHS using `pAlt_moments_ge_236` (`t = 16, z = 29`)!
  obtain ⟨hB2, hC2, hp1, hp2⟩ := pAlt_moments_ge_236 hq236
  have hB2' : 2 * (q + 1) + 2 ≤ d * (q / 2 + 2 - d) := hB2
  have hC2' : 2 * (q + 1) + 2 + d + (q + 1) ≤ d * (q / 2 + 2) := hC2
  have ha_lo : q / 2 + 2 ≤ a := by dsimp only [a]; omega
  have hB_ge : ((d * (q / 2 + 2 - d) - 1 : ℕ) : ℤ) ≤ B := by
    have h1 : d * (q / 2 + 2 - d) ≤ d * (a - d) := Nat.mul_le_mul_left d (by omega)
    dsimp only [B]; omega
  have hC_ge : ((d * (q / 2 + 2) - d - q - 2 : ℕ) : ℤ) ≤ C := by
    have h1 : d * (q / 2 + 2) ≤ d * a := Nat.mul_le_mul_left d ha_lo
    dsimp only [C]; omega
  have hH_big : 2 * ((q + 1 : ℕ) : ℤ) ≤ H := by
    have hB2Z : 2 * ((q + 1 : ℕ) : ℤ) ≤ ((d * (q / 2 + 2 - d) - 1 : ℕ) : ℤ) := by omega
    have hC2Z : 2 * ((q + 1 : ℕ) : ℤ) ≤ ((d * (q / 2 + 2) - d - q - 2 : ℕ) : ℤ) := by omega
    rcases hcasesH with h | h
    · linarith only [h, hB_ge, hB2Z, sq_nonneg (e : ℤ)]
    · linarith only [h, hC_ge, hC2Z]
  -- Sum lower bound: `∑_{j=1}^k dP(j) * f(j) ≥ q * ∑_{j=1}^k lb(j)` and `f(k) ≥ H`!
  have hlb_nonneg : ∀ j ∈ Icc 1 k, (0 : ℤ) ≤ lb j := fun _ _ => le_max_left _ _
  have hS_le : (q : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤
      ∑ j ∈ Icc 1 k, ((pAlt q j : ℤ) - (pAlt q (j - 1) : ℤ)) * f j := by
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have h1 := pAlt_diff_ge q j (mem_Icc.mp hj).1
    have h2 := hlb_le j hj
    have h3 := hlb_nonneg j hj
    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    nlinarith only [h1, h2, h3, hq0]
  have hfk_ge : H ≤ f k := by
    have h1 := hlb_le k (mem_Icc.mpr ⟨hk1, le_rfl⟩)
    dsimp only [lb] at h1
    rw [Nat.sub_self, Nat.cast_zero, mul_zero, sub_zero, max_eq_right (by linarith only [hH_big])] at h1
    exact h1
  have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) * x ≤ (x : ℤ) * f k := by
    have hNx_ub : (x : ℤ) + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)) ≤ 2 * ((q + 1 : ℕ) : ℤ) := by
      have h1 : (N.card : ℤ) + (x : ℤ) ≤ (q : ℤ) + 1 + (e : ℤ) := by
        have h1a : (N.card : ℤ) + (x : ℤ) = (dP1 : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
        have h1b : (dP1 : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast hdP1_bd.2
        linarith only [h1a, h1b]
      have h2 : (N.card : ℤ) ≤ 2 * (q : ℤ) := by exact_mod_cast hN2q
      have h3 : (e : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast (show e ≤ q + 1 by omega)
      push_cast; linarith only [h1, h2, h3]
    have h4 : 0 ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 1 : ℕ) : ℤ)))) :=
      mul_nonneg (Nat.cast_nonneg x) (by linarith only [hfk_ge, hH_big, hNx_ub])
    linarith only [h4]
  -- Helper: `2 * t * H - t * (t - 1) * (q + 1) ≤ 2 * ∑_{j=1}^k lb(j)` for any `1 ≤ t ≤ k`!
  have htail_lb : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      2 * (t : ℤ) * H - (t : ℤ) * ((t : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) ≤ 2 * (∑ j ∈ Icc 1 k, lb j) := by
    intro t ht1 htk
    have h := last_layers_twoPiece (r := q + 1) (d := q + 1) (R := q + 1) (tcap := 0)
      (k := k) (t := t) (m1 := 1) H le_rfl le_rfl le_rfl ht1 htk (by omega)
    have hpen : (twoPiecePenalty (q + 1) (q + 1) t 1 : ℤ) =
        (t : ℤ) * ((t : ℤ) - 1) * ((q + 1 : ℕ) : ℤ) := by
      unfold twoPiecePenalty
      push_cast [Nat.cast_sub ht1]; ring
    have heq : ∑ j ∈ Icc 1 k, rampBoost H (q + 1) (q + 1) 0 k j = ∑ j ∈ Icc 1 k, lb j := by
      refine sum_congr rfl fun j _ => ?_
      dsimp only [rampBoost, lb]; simp
    rw [hpen, heq] at h; exact h
  have hS_upper : (q : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤ ((q + 1 : ℕ) : ℤ) * k * ((q : ℤ) + 2 * e) := by
    linarith only [hf_sum, hS_le, hx_end]
  have hk_hi : k ≤ q - q / 2 - 2 := by omega
  rcases hcasesH with hlow | hbig
  · have hlayers := htail_lb 16 (by decide) (by omega)
    norm_num at hlayers
    have hp1' : 16 * (16 * 15 * (q + 1)) + 2 * 16 * (q - q / 2 - 2) * (q + 1) +
        2 * (q - q / 2 - 2) * (q - q / 2 - 2) + 2 * 16 * (q - q / 2 - 2) * 2 <
        2 * 16 * 16 * (d * (q / 2 + 2 - d) - 1) := hp1
    have hp1Z : (16 : ℤ) * (16 * 15 * ((q + 1 : ℕ) : ℤ)) +
        2 * 16 * ((q - q / 2 - 2 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) +
        2 * ((q - q / 2 - 2 : ℕ) : ℤ) * ((q - q / 2 - 2 : ℕ) : ℤ) +
        2 * 16 * ((q - q / 2 - 2 : ℕ) : ℤ) * 2 <
        2 * 16 * 16 * (((d * (q / 2 + 2 - d) - 1 : ℕ) : ℤ)) := by exact_mod_cast hp1'
    have hkZ : (k : ℤ) ≤ ((q - q / 2 - 2 : ℕ) : ℤ) := by exact_mod_cast hk_hi
    have hsplit_rhs : ((q + 1 : ℕ) : ℤ) * ((q : ℤ) + 2 * e) ≤ (q : ℤ) * (((q + 1 : ℕ) : ℤ) + 2 * e + 2) := by
      have heq : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show e ≤ q by omega)
      push_cast; nlinarith only [heq]
    have hcancel_q : (∑ j ∈ Icc 1 k, lb j) ≤ (k : ℤ) * (((q + 1 : ℕ) : ℤ) + 2 * e + 2) := by
      have h1 : (q : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤ (q : ℤ) * ((k : ℤ) * (((q + 1 : ℕ) : ℤ) + 2 * e + 2)) := by
        have h2 := mul_le_mul_of_nonneg_left hsplit_rhs (Nat.cast_nonneg k)
        linarith only [hS_upper, h2]
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hsq : (0 : ℤ) ≤ 256 * (e : ℤ) ^ 2 - 32 * (k : ℤ) * (e : ℤ) + (k : ℤ) * (k : ℤ) := by
      have := sq_nonneg (16 * (e : ℤ) - (k : ℤ))
      linarith only [this]
    have hk_sq : (k : ℤ) * (k : ℤ) ≤ ((q - q / 2 - 2 : ℕ) : ℤ) * ((q - q / 2 - 2 : ℕ) : ℤ) :=
      mul_le_mul hkZ hkZ (Nat.cast_nonneg k) (Nat.cast_nonneg _)
    have hmul_k : (k : ℤ) * (((q + 1 : ℕ) : ℤ) + 2) ≤ ((q - q / 2 - 2 : ℕ) : ℤ) * (((q + 1 : ℕ) : ℤ) + 2) :=
      mul_le_mul_of_nonneg_right hkZ (by positivity)
    push_cast at hp1Z hmul_k hcancel_q
    linarith only [hlayers, hcancel_q, hlow, hB_ge, hp1Z, hsq, hk_sq, hmul_k]
  · have hlayers := htail_lb 29 (by decide) (by omega)
    norm_num at hlayers
    have hp2' : 29 * 28 * (q + 1) + 2 * (q - q / 2 - 2) * (3 * q + 6) <
        2 * 29 * (d * (q / 2 + 2) - d - q - 2) := hp2
    have hp2Z : (29 : ℤ) * 28 * ((q + 1 : ℕ) : ℤ) +
        2 * ((q - q / 2 - 2 : ℕ) : ℤ) * (3 * (q : ℤ) + 6) <
        2 * 29 * (((d * (q / 2 + 2) - d - q - 2 : ℕ) : ℤ)) := by exact_mod_cast hp2'
    have hkZ : (k : ℤ) ≤ ((q - q / 2 - 2 : ℕ) : ℤ) := by exact_mod_cast hk_hi
    have hsplit_rhs : ((q + 1 : ℕ) : ℤ) * ((q : ℤ) + 2 * e) ≤ (q : ℤ) * (3 * (q : ℤ) + 6) := by
      have heq : (e : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show e ≤ q by omega)
      have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      push_cast; nlinarith only [heq, hq0]
    have hcancel_q : (∑ j ∈ Icc 1 k, lb j) ≤ (k : ℤ) * (3 * (q : ℤ) + 6) := by
      have h1 : (q : ℤ) * (∑ j ∈ Icc 1 k, lb j) ≤ (q : ℤ) * ((k : ℤ) * (3 * (q : ℤ) + 6)) := by
        have h2 := mul_le_mul_of_nonneg_left hsplit_rhs (Nat.cast_nonneg k)
        linarith only [hS_upper, h2]
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hmul_k : (k : ℤ) * (3 * (q : ℤ) + 6) ≤ ((q - q / 2 - 2 : ℕ) : ℤ) * (3 * (q : ℤ) + 6) :=
      mul_le_mul_of_nonneg_right hkZ (by positivity)
    push_cast at hp2Z
    linarith only [hlayers, hcancel_q, hbig, hC_ge, hp2Z, hmul_k]

/-- **Theorem 1 Symbolic Tail (`236 ≤ q`):**
In EVERY `q`-free `(q + 1)`-out-regular digraph (`236 ≤ q`) of arbitrary order,
`|puncture(u, j)| ≥ (q + 1) * j - j / 2` for every `u ∈ V` and every `j ≤ q - q / 2`! -/
theorem subdiag1_collar_floor_ge_236 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (hq236 : 236 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 1) :
    ∀ j ≤ q - q / 2, ∀ u ∈ V, (q + 1) * j - j / 2 ≤ (puncture D V u j).card := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj u hu
    change pAlt q j ≤ (puncture D V u j).card
    by_cases hj2 : j ≤ 2
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp [pAlt_zero, puncture_zero]
      · rw [pAlt_one, puncture_card, Icc_self, sum_singleton,
            bfs_one_eq_outN free (by omega) hu, reg u hu]
      · have h1 : (bfs D V u 1).card = q + 1 := by
          rw [bfs_one_eq_outN free (by omega) hu, reg u hu]
        have h2 := bfs_layer2_ge_subdiag free (by omega) (by omega) (by omega) hu reg
        rw [pAlt_two, puncture_card, show Icc 1 2 = {1, 2} by decide,
            sum_pair (by decide : (1 : ℕ) ≠ 2)]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
      have low : ∀ v ∈ V, ∀ s, s < k + 2 → pAlt q s ≤ (puncture D V v s).card :=
        fun v hv s hs => ih s hs (by omega) v hv
      obtain ⟨e, prev⟩ := Nat.exists_eq_add_of_le (low u hu (k + 1) (by omega))
      exact subdiag1_collar_step_ge_236 hq236 free hu reg (by omega) hj low prev

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.closed_layer_relV_sum_subdiag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.closed_layer_relV_sum_subdiag
/-- info: 'LeanCH.Subdiagonal.subdiag1_collar_floor_ge_236' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.subdiag1_collar_floor_ge_236

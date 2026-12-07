import checkpoints.subdiagonal.MinFan2
import checkpoints.subdiagonal.LinearCollarRelV

/-!
# Root-Stratified `RelV` Layer Floor for the Second Subdiagonal `r = q + 2` (`q ≥ 395`)
(`checkpoints/subdiagonal/RootStratifiedQ2.lean`)

Ports `RootStratifiedAllQ.lean` cleanly to the second subdiagonal `r = q + 2` (`shift ∈ {0, 1, 2}`),
covering BOTH odd AND even `q ≥ 395` up to shifted radius `b₂ = q / 2 + 1`:

1. **`billQ2` / `gQ2` & Local `noMinFan2` `RelV` Engine (`closed_layer_relV_sum_noMinFan2`,
   `low_depth_noMinFan2_layer_step`):**
   Plugs `MinFan2.closed_shell_retained_budget_of_no_minFan2` (`loss = 0` greedy peeling cost
   `≤ q + 2`, `peelCap` for `loss ≥ 1`) into `CollarRelV`'s `RelV` double-counting engine.
2. **`layerFan2Count` & Exact Abel Residual (`rootStratQ2_abel_rhs`):**
   Tracks consecutive `HasMinFan2` drops `layerFan2Count D V q L s ≤ s - 1` for arbitrary
   `shift ∈ {0, 1, 2}` and sharp step weight `q + 1` on `Icc 2 k`.
3. **Separated `e = 0` vs `e ≥ 1` Bill Shift (`billQ2_rootStrat_e0_le`, `billQ2_rootStrat_epos_le`):**
   - At `e = 0`: zero `e`-debt penalty (`B₀ = d(q - k - d) - (q + 3)`).
   - At `1 ≤ e ≤ d - 2`: `|N| ≤ 2q`, so `peelCap(q, |N|) + x - e ≤ 2` cancels `q` completely
     (`B₁ = d(q - k - d) - 3 + e²`).
   - At `d ≤ e + 1`: `C = d(q - k) - d - 2q - 9`.
4. **Universal 1-Piece Symbolic Closure (`rootStratQ2_floor_ge_395`):**
   Uses `LinearCollarRelV.subdiag_lin_collar_floor_q2_ge_232` (`pLin (q + 2)`) as global `low`,
   `dL = q / 2` for `k < q / 4 - 1`, and the single universal triple `(d = q / 4 + 1, t = 24, z = 18)`
   for `q / 4 - 1 ≤ k ≤ q / 2 - 1` to prove for ALL `395 ≤ q`, ALL `shift ≤ 2`, and ALL
   `1 ≤ s ≤ q / 2 + 1`:
     `(q + 2) * s - shift - layerFan2Count D V q L s ≤ ((Icc 1 s).biUnion L).card`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Local `noMinFan2` `RelV` Engine (`r = q + 2`) -/

/-- Retained-budget bill for `r = q + 2` combining `loss = 0` greedy peeling (`≤ q + 2`) with
`peelCap` for `loss ≥ 1`. -/
def billQ2 (q loss nCard d : ℕ) : ℕ :=
  let h := max 1 (nCard + d - (q + 2))
  h + h * (d - (loss + 1)) +
    (if loss = 0 ∧ q < nCard then q + 2 else peelCap q nCard - peelCap q (nCard - h))

/-- Net DP reach gain `dpMonoSubdiag - billQ2` at layer `j ∈ 1..k` for degree `d`. -/
def deltaQ2 (q k b nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  dpMonoSubdiag q (q + 2) d (q - b) P (k - j) - billQ2 q loss nCard d

/-- Maximum net DP reach gain across a list of auxiliary degrees `ds`. -/
def deltaMaxQ2 (q k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaQ2 q k b nCard loss d P j)) 0

/-- Antitone per-layer weight `gQ2(j) = max(ell(j), deltaMaxQ2(j)) + ell(j)` in `ℤ`. -/
def gQ2 (q k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℤ :=
  ((max (ellSubdiag (q + 2) k b nCard loss P j) (deltaMaxQ2 q k b nCard loss P ds j) +
    ellSubdiag (q + 2) k b nCard loss P j : ℕ) : ℤ)

theorem deltaQ2_antitone_j {q k b nCard loss d j : ℕ} {P : ℕ → ℕ} (hj : j + 1 ≤ k) :
    deltaQ2 q k b nCard loss d P (j + 1) ≤ deltaQ2 q k b nCard loss d P j :=
  Nat.sub_le_sub_right (dpMonoSubdiag_mono_t q (q + 2) d (q - b) P (by omega)) _

theorem deltaMaxQ2_antitone_j {q k b nCard loss j : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hj : j + 1 ≤ k) :
    deltaMaxQ2 q k b nCard loss P ds (j + 1) ≤ deltaMaxQ2 q k b nCard loss P ds j := by
  unfold deltaMaxQ2
  suffices ∀ (a1 a2 : ℕ) (l : List ℕ), a1 ≤ a2 →
      l.foldl (fun acc d => max acc (deltaQ2 q k b nCard loss d P (j + 1))) a1 ≤
      l.foldl (fun acc d => max acc (deltaQ2 q k b nCard loss d P j)) a2 from
    this 0 0 ds le_rfl
  intro a1 a2 l
  induction l generalizing a1 a2 with
  | nil => intro h; exact h
  | cons d rest ih =>
    intro h
    simp only [List.foldl_cons]
    exact ih _ _ (max_le_max h (deltaQ2_antitone_j hj))

theorem gQ2_antitone_j {q k b nCard loss j : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ q + 2) (hj : j + 1 ≤ k) :
    gQ2 q k b nCard loss P ds (j + 1) ≤ gQ2 q k b nCard loss P ds j := by
  unfold gQ2
  have he := ellSubdiag_antitone_j (r := q + 2) (k := k) (b := b) (nCard := nCard) (loss := loss)
    hPmono hloss hj
  have hd := deltaMaxQ2_antitone_j (q := q) (k := k) (b := b) (nCard := nCard)
    (loss := loss) (P := P) (ds := ds) hj
  exact_mod_cast Nat.add_le_add (max_le_max he hd) he

private theorem walk_in_layers_q2 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ (m j x y : ℕ), 1 ≤ j → j + m ≤ k + 2 → x ∈ (Icc 1 j).biUnion L → Walk D V x y m →
      y ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) x y m) := by
  intro m
  induction m with
  | zero => intro j x y _ _ hx w; cases w; exact ⟨hx, fun _ => .refl _⟩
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

private theorem walk_into_US_q2 {D : CH.Digraph} {V U S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      | zero => cases w'; exact .step hy hxv (.refl _)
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

/-- **Master Local-`noMinFan2` `RelV` Theorem (`r = q + 2`):**
Requires ONLY `¬ HasMinFan2 D V q (L (k + 1)) (L (k + 2))`! -/
theorem closed_layer_relV_sum_noMinFan2 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 2 ≤ (outN D V v).card)
    (noMinFan2 : ¬ HasMinFan2 D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 2)
    (hNpos : 1 ≤ (L (k + 1)).card)
    (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + 2))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gQ2 q k b N.card loss P ds j ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
  classical
  intro U N
  let T := L (k + 2)
  have hUV : U ⊆ V := by
    intro x hx; obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro x hxU hxN
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T :=
    disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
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
  have houtR : ∀ j ∈ Icc 1 k, ∀ y ∈ L j,
      ellSubdiag (q + 2) k b N.card loss P j ≤ (U.filter (fun x => RelV D V b y x)).card := by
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
        have hmem := (walk_in_layers_q2 stepL m j y x hj1 (by omega) hy_in hw).1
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
          have hmem := (walk_in_layers_q2 stepL m j y x hj1 (by omega) hy_in hw).1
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
        rw [htb1] at hc1 hc2 hc3; omega
      · simp only [htb1, ↓reduceIte]
        have hsub : puncture D V y (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V b y x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_q2 stepL m j y x hj1 (by omega) hy_in hw).1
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
  have hinR_ell : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + ellSubdiag (q + 2) k b N.card loss P j ≤ U.card := by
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
  have hinR_d : ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaQ2 q k b N.card loss d P j ≤ U.card := by
    intro d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    let h := max 1 (N.card + d - (q + 2))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_of_no_minFan2
      (U := U) (N := N) (T := T) (d := d) (h := h) (loss := loss)
      free hq2 hNV hTV hUN hNT hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      noMinFan2 nq hdh (by dsimp only [h]; omega) (by omega) short hsafe_or
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billQ2 q loss N.card d := by
      dsimp only [billQ2, h] at hcost ⊢; omega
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
        have ⟨_, hwkU⟩ := walk_in_layers_q2 stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono (by
            intro u hu; obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩))
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ (by
            have hm' := (walk_in_layers_q2 stepL m j z w hj1 (by omega) hz_in hwk).1
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hm'
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hjump : t + 1 ≤ a → P (t + 1) + d - (q + 2) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hta
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers_q2 stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_q2 (L := L) (k := k) rfl stepL hj1 (by omega) hz_in hwUS hwk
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
    have hdp := dpMonoSubdiag_sound hFfree hez hFdeg hPmono (by omega : d ≤ q + 2)
      hpref hjump hd2 hdq (by dsimp only [a]; omega)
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
      rw [card_insert_of_notMem (by simp [inR, relV_irrefl])] at hc0; omega
    dsimp only [deltaQ2, a, t, inR, Pz] at hdp hcard hbase0 ⊢; omega
  have hinR_max : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaMaxQ2 q k b N.card loss P ds j ≤ U.card := by
    intro j hj z hz
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        (∀ d ∈ l, (U.filter (fun y => RelV D V b y z)).card + 1 +
          deltaQ2 q k b N.card loss d P j ≤ U.card) →
        (U.filter (fun y => RelV D V b y z)).card + 1 + acc ≤ U.card →
        (U.filter (fun y => RelV D V b y z)).card + 1 +
          l.foldl (fun a d => max a (deltaQ2 q k b N.card loss d P j)) acc ≤ U.card := by
      intro l; induction l with
      | nil => intro acc _ hacc; exact hacc
      | cons d rest ih =>
        intro acc hmem hacc
        simp only [List.foldl_cons]
        apply ih _ (fun d' hd' => hmem d' (List.mem_cons_of_mem d hd'))
        have hd := hmem d (List.mem_cons_self ..)
        by_cases hm : acc ≤ deltaQ2 q k b N.card loss d P j
        · rw [max_eq_right hm]; exact hd
        · rw [max_eq_left (by omega)]; exact hacc
    have h0 : (U.filter (fun y => RelV D V b y z)).card + 1 + 0 ≤ U.card := by
      have := hinR_ell j hj z hz; omega
    exact hfold ds 0 (fun d hd => hinR_d d hd j hj z hz) h0
  have hsum_out : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (ellSubdiag (q + 2) k b N.card loss P j : ℤ) ≤
      (∑ y ∈ U, ((U.filter (fun x => RelV D V b y x)).card : ℤ)) := by
    have hUdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun a ha c hc hne =>
      disj a c (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
        (mem_Icc.mp hc).1 (by have := (mem_Icc.mp hc).2; omega) hne
    rw [show (∑ y ∈ U, ((U.filter (fun x => RelV D V b y x)).card : ℤ)) =
        ∑ j ∈ Icc 1 k, ∑ y ∈ L j, ((U.filter (fun x => RelV D V b y x)).card : ℤ) from
      sum_biUnion hUdisj]
    refine sum_le_sum fun j hj => ?_
    have hpt : ∑ _y ∈ L j, (ellSubdiag (q + 2) k b N.card loss P j : ℤ) ≤
        ∑ y ∈ L j, ((U.filter (fun x => RelV D V b y x)).card : ℤ) :=
      sum_le_sum fun y hy => by exact_mod_cast houtR j hj y hy
    rwa [sum_const, nsmul_eq_mul] at hpt
  have hsum_in : (∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ)) +
      ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
        ((max (ellSubdiag (q + 2) k b N.card loss P j)
              (deltaMaxQ2 q k b N.card loss P ds j) : ℕ) : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
    have hUdisj : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun a ha c hc hne =>
      disj a c (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
        (mem_Icc.mp hc).1 (by have := (mem_Icc.mp hc).2; omega) hne
    have hsplit : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun y => RelV D V b y z)).card : ℤ) :=
      sum_biUnion hUdisj
    have hUcard_eq : (U.card : ℤ) = ∑ j ∈ Icc 1 k, ((L j).card : ℤ) := by
      exact_mod_cast card_biUnion hUdisj
    rw [hsplit, ← sum_add_distrib]
    have hstep : ∀ j ∈ Icc 1 k,
        (∑ z ∈ L j, ((U.filter (fun y => RelV D V b y z)).card : ℤ)) +
          ((L j).card : ℤ) *
            ((max (ellSubdiag (q + 2) k b N.card loss P j)
                  (deltaMaxQ2 q k b N.card loss P ds j) : ℕ) : ℤ) ≤
        ((L j).card : ℤ) * ((U.card : ℤ) - 1) := by
      intro j hj
      have h1 : ((L j).card : ℤ) *
            ((max (ellSubdiag (q + 2) k b N.card loss P j)
                  (deltaMaxQ2 q k b N.card loss P ds j) : ℕ) : ℤ) =
          ∑ _z ∈ L j, ((max (ellSubdiag (q + 2) k b N.card loss P j)
                            (deltaMaxQ2 q k b N.card loss P ds j) : ℕ) : ℤ) := by
        rw [sum_const, nsmul_eq_mul]
      have h2 : ((L j).card : ℤ) * ((U.card : ℤ) - 1) = ∑ _z ∈ L j, ((U.card : ℤ) - 1) := by
        rw [sum_const, nsmul_eq_mul]
      rw [h1, h2, ← sum_add_distrib]
      refine sum_le_sum fun z hz => ?_
      have hA := hinR_ell j hj z hz
      have hB := hinR_max j hj z hz
      have hM : (U.filter (fun y => RelV D V b y z)).card + 1 +
          max (ellSubdiag (q + 2) k b N.card loss P j)
              (deltaMaxQ2 q k b N.card loss P ds j) ≤ U.card := by
        by_cases hm : ellSubdiag (q + 2) k b N.card loss P j ≤
            deltaMaxQ2 q k b N.card loss P ds j
        · rw [max_eq_right hm]; exact hB
        · rw [max_eq_left (by omega)]; exact hA
      have hMZ : ((U.filter (fun y => RelV D V b y z)).card : ℤ) + 1 +
          ((max (ellSubdiag (q + 2) k b N.card loss P j)
                (deltaMaxQ2 q k b N.card loss P ds j) : ℕ) : ℤ) ≤ (U.card : ℤ) := by
        exact_mod_cast hM
      linarith
    calc _ ≤ ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((U.card : ℤ) - 1) := sum_le_sum hstep
      _ = (∑ j ∈ Icc 1 k, ((L j).card : ℤ)) * ((U.card : ℤ) - 1) := (sum_mul ..).symm
      _ = (U.card : ℤ) * ((U.card : ℤ) - 1) := by rw [← hUcard_eq]
  have hbal : (∑ y ∈ U, ((U.filter (fun x => RelV D V b y x)).card : ℤ)) =
      ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) := by
    exact_mod_cast sum_outR_eq_sum_inR (U := U) (fun y x => RelV D V b y x)
  have hg_split : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * gQ2 q k b N.card loss P ds j =
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
        ((max (ellSubdiag (q + 2) k b N.card loss P j)
              (deltaMaxQ2 q k b N.card loss P ds j) : ℕ) : ℤ)) +
      ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * (ellSubdiag (q + 2) k b N.card loss P j : ℤ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold gQ2; push_cast; ring
  linarith only [hsum_out, hsum_in, hbal, hg_split]

/-- Low-depth closed-layer kill at `r = q + 2` under local `¬ HasMinFan2 D V q (L (k + 1)) (L (k + 2))`. -/
theorem low_depth_noMinFan2_layer_step {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k loss dL : ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 2 ≤ (outN D V v).card)
    (noMinFan2 : ¬ HasMinFan2 D V q (L (k + 1)) (L (k + 2)))
    (hdL2 : 2 ≤ dL) (hdLq : dL ≤ q)
    (hNpos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card ≤ q + 2))
    (hbud : ((Icc 1 k).biUnion L).card + billQ2 q loss (L (k + 1)).card dL ≤ q * dL) :
    q + 2 ≤ (L (k + 2)).card + loss := by
  classical
  by_contra! hshort
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun x hx => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hxi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun x hxU hxN => by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hxU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hxi hxN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
  have hclosedU : ∀ v ∈ U, outN D V v ⊆ U ∪ N := fun v hv x hx => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hx)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩)
    · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
      exact mem_union_right _ (show x ∈ L (k + 1) from haeq ▸ hxa)
  have hclosedN : ∀ z ∈ N, outN D V z ⊆ U ∪ N ∪ T := fun z hz x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp (stepL (k + 1) (by omega) le_rfl z hz hx)
    by_cases hak : a ≤ k
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩))
    · by_cases hak1 : a = k + 1
      · exact mem_union_left _ (mem_union_right _ (show x ∈ L (k + 1) from hak1 ▸ hxa))
      · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
        exact mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa)
  let h := max 1 (N.card + dL - (q + 2))
  have hdh : h ≤ N.card := by dsimp only [h, N]; omega
  obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget_of_no_minFan2
    (U := U) (N := N) (T := T) (d := dL) (h := h) (loss := loss)
    free hq2 hNV hTV hUN hNT hclosedU hclosedN
    (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
    noMinFan2 nq hdh (by dsimp only [h]; omega) (by omega) hshort hsafe_or
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  obtain ⟨F, Uc, eMap, _, hFfree, hFdeg, hUcsz, _, heMem, _, _, _⟩ :=
    exists_deficiency_completion_proj (d := dL) (free.mono_set hUSV) hpos
  obtain ⟨s0, hs0⟩ := card_pos.mp (by dsimp only [h] at sc; omega : 0 < S.card)
  have hbig := above_diagonal_all (q := q) (r := dL) hdLq F Uc ⟨eMap s0, heMem s0 (mem_union_right _ hs0)⟩
    hFdeg hFfree
  dsimp only [billQ2, h, U, N] at hbud hcost hUcsz
  omega

/-! ### 2. `layerFan2Count`, Exact Abel Residual & Bill Shift Bounds -/

/-- Exact number of minimal `Δ = 2` fan transitions `(L i, L (i + 1))` among `i ∈ 1..s - 1`. -/
noncomputable def layerFan2Count (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) (s : ℕ) : ℕ := by
  classical exact ((Icc 1 (s - 1)).filter (fun i => HasMinFan2 D V q (L i) (L (i + 1)))).card

theorem layerFan2Count_zero (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) :
    layerFan2Count D V q L 0 = 0 := by classical simp [layerFan2Count]

theorem layerFan2Count_one (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) :
    layerFan2Count D V q L 1 = 0 := by classical simp [layerFan2Count]

theorem layerFan2Count_succ_of_fan (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) {s : ℕ}
    (hs1 : 1 ≤ s) (hf : HasMinFan2 D V q (L s) (L (s + 1))) :
    layerFan2Count D V q L (s + 1) = layerFan2Count D V q L s + 1 := by
  classical
  unfold layerFan2Count
  rw [Nat.add_sub_cancel]
  have heq : Icc 1 s = insert s (Icc 1 (s - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  have hnot : s ∉ Icc 1 (s - 1) := by simp only [mem_Icc]; omega
  rw [heq, filter_insert, ite_eq_left hf, card_insert_of_notMem (fun hm => hnot (mem_filter.mp hm).1)]

theorem layerFan2Count_succ_of_not_fan (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) {s : ℕ}
    (hs1 : 1 ≤ s) (hf : ¬ HasMinFan2 D V q (L s) (L (s + 1))) :
    layerFan2Count D V q L (s + 1) = layerFan2Count D V q L s := by
  classical
  unfold layerFan2Count
  rw [Nat.add_sub_cancel]
  have heq : Icc 1 s = insert s (Icc 1 (s - 1)) := by
    ext i; simp only [mem_Icc, mem_insert]; omega
  rw [heq, filter_insert, ite_eq_right hf]

theorem layerFan2Count_le_pred (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) (s : ℕ) :
    layerFan2Count D V q L s ≤ s - 1 := by
  classical
  unfold layerFan2Count
  exact (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)

theorem layerFan2Count_mono (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ)
    {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    layerFan2Count D V q L s₁ ≤ layerFan2Count D V q L s₂ := by
  classical
  unfold layerFan2Count
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right (by omega)))

theorem layerFan2Count_succ_le (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (L : ℕ → Finset ℕ) (s : ℕ) :
    layerFan2Count D V q L (s + 1) ≤ layerFan2Count D V q L s + 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [layerFan2Count_zero, layerFan2Count_one]; omega
  · by_cases hf : HasMinFan2 D V q (L s) (L (s + 1))
    · rw [layerFan2Count_succ_of_fan D V q L hs1 hf]
    · rw [layerFan2Count_succ_of_not_fan D V q L hs1 hf]; omega

private theorem sum_Icc_diff_q2 (f : ℕ → ℤ) (hf0 : f 0 = 0) :
    ∀ k, ∑ j ∈ Icc 1 k, (f j - f (j - 1)) = f k
  | 0 => by simp [hf0]
  | k + 1 => by
    rw [sum_Icc_succ_top (by omega), sum_Icc_diff_q2 f hf0 k, Nat.add_sub_cancel]; ring

private theorem p0_conv_closed_r (r k : ℕ) :
    2 * (∑ j ∈ Icc 1 k, r * (r * (k - j + 1))) = r * r * k * (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : ∑ j ∈ Icc 1 (k + 1), r * (r * (k + 1 - j + 1)) =
        (∑ j ∈ Icc 1 k, r * (r * (k - j + 1))) + r * (r * (k + 1)) := by
      rw [sum_Icc_succ_top (by omega)]
      have hshift : ∑ j ∈ Icc 1 k, r * (r * (k + 1 - j + 1)) =
          (∑ j ∈ Icc 1 k, r * (r * (k - j + 1))) + k * (r * r) := by
        have hpt : ∀ j ∈ Icc 1 k, r * (r * (k + 1 - j + 1)) = r * (r * (k - j + 1)) + r * r := by
          intro j hj
          have hjk := (mem_Icc.mp hj).2
          have : k + 1 - j + 1 = (k - j + 1) + 1 := by omega
          rw [this]; ring
        rw [sum_congr rfl hpt, sum_add_distrib, sum_const, Nat.card_Icc,
            show k + 1 - 1 = k by omega, smul_eq_mul]
      rw [hshift, Nat.sub_self, Nat.zero_add]; ring
    rw [hsplit, Nat.mul_add, ih]; ring

/-- Exact Abel residual monotonicity for `r = q + 2`, `shift ∈ {0, 1, 2}`, consecutive drops
`fc k ≤ k`, and `2 * k ≤ q`. -/
private theorem rootStratQ2_abel_rhs {q k e x nCard shift dTop : ℕ} {fc : ℕ → ℕ}
    (hq4 : 4 ≤ q) (hk1 : 1 ≤ k) (h2k : 2 * k ≤ q) (hshift : shift ≤ 2) (hdTop : dTop ≤ 1)
    (hfc0 : fc 0 = 0) (hfc_mono : ∀ j, j < k → fc j ≤ fc (j + 1) ∧ fc (j + 1) ≤ fc j + 1)
    (hfck : fc k ≤ k) (hNx : nCard + x = (q + 2 - dTop) + e) :
    let P : ℕ → ℕ := fun j => if j = 0 then 0 else (q + 2) * j - shift - fc j
    let U : ℤ := (P k : ℤ) + (x : ℤ)
    let S0 : ℤ :=
      (∑ j ∈ Icc 1 k, ((P j : ℤ) - (P (j - 1) : ℤ)) *
        (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) +
      (x : ℤ) * (2 * ((((q + 2 : ℕ) : ℤ)) - (nCard : ℤ)))
    U * (U - 1) - S0 ≤
      ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 1 + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - ((q + 2 : ℕ) : ℤ)) * (x : ℤ) := by
  intro P U S0
  have hfc_le : ∀ j ≤ k, fc j ≤ j := by
    intro j hjk; induction j with
    | zero => omega
    | succ j ih => have := (hfc_mono j (by omega)).2; have := ih (by omega); omega
  have hP_eq : ∀ j, 1 ≤ j → j ≤ k → (P j : ℤ) = ((q + 2 : ℕ) : ℤ) * (j : ℤ) - (shift : ℤ) - (fc j : ℤ) := by
    intro j hj1 hjk
    have hj0 : j ≠ 0 := by omega
    dsimp only [P]; rw [ite_eq_right hj0]
    have h1 : shift + fc j ≤ (q + 2) * j := by have := hfc_le j hjk; nlinarith only [hq4, hshift, hj1, this]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hP0 : (P 0 : ℤ) = 0 := by simp [P]
  let D : ℤ := (shift : ℤ) + (fc k : ℤ)
  have hU_eq : U = (((q + 2) * k + x : ℕ) : ℤ) - D := by
    dsimp only [U, D]; rw [hP_eq k hk1 le_rfl]; push_cast; ring
  let S0_P0 : ℤ :=
    (∑ j ∈ Icc 1 k, ((((q + 2) * j : ℕ) : ℤ) - (((q + 2) * (j - 1) : ℕ) : ℤ)) *
      (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) +
    (x : ℤ) * (2 * ((((q + 2 : ℕ) : ℤ)) - (nCard : ℤ)))
  have hS0_diff : S0_P0 - S0 ≤ 2 * D * (((q + 2 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) := by
    dsimp only [S0_P0, S0]
    have hsub : (∑ j ∈ Icc 1 k, ((((q + 2) * j : ℕ) : ℤ) - (((q + 2) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) -
        (∑ j ∈ Icc 1 k, ((P j : ℤ) - (P (j - 1) : ℤ)) *
          (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)))) =
        ∑ j ∈ Icc 1 k, (((((q + 2) * j : ℕ) : ℤ) - (P j : ℤ)) -
            ((((q + 2) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) *
          (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) := by
      rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ => by ring
    have hpt : ∀ j ∈ Icc 1 k,
        (((((q + 2) * j : ℕ) : ℤ) - (P j : ℤ)) -
          ((((q + 2) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) *
        (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) ≤
        (((((q + 2) * j : ℕ) : ℤ) - (P j : ℤ)) -
          ((((q + 2) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) *
        (2 * (((q + 2 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ))) := by
      intro j hj
      obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
      have hδ_nn : (0 : ℤ) ≤ ((((q + 2) * j : ℕ) : ℤ) - (P j : ℤ)) -
          ((((q + 2) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ)) := by
        rw [hP_eq j hj1 hjk]
        by_cases hj1eq : j = 1
        · subst hj1eq; rw [show 1 - 1 = 0 by rfl, hP0]; push_cast; linarith [Nat.zero_le (fc 1)]
        · rw [hP_eq (j - 1) (by omega) (by omega)]
          have hfm := (hfc_mono (j - 1) (by omega)).1
          rw [show j - 1 + 1 = j by omega] at hfm
          have hfmZ : (fc (j - 1) : ℤ) ≤ (fc j : ℤ) := by exact_mod_cast hfm
          push_cast; linarith
      have hle_k : 2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ)) ≤
          2 * (((q + 2 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) := by
        have hnat : (q + 2) * (k - j + 1) ≤ (q + 2) * k := Nat.mul_le_mul_left _ (by omega)
        have hZ : (((q + 2) * (k - j + 1) : ℕ) : ℤ) ≤ ((q + 2 : ℕ) : ℤ) * (k : ℤ) := by
          rw [← Nat.cast_mul]; exact_mod_cast hnat
        linarith only [hZ]
      exact mul_le_mul_of_nonneg_left hle_k hδ_nn
    have hsum_le := sum_le_sum hpt
    rw [← sum_mul] at hsum_le
    have htele : ∑ j ∈ Icc 1 k, (((((q + 2) * j : ℕ) : ℤ) - (P j : ℤ)) -
        ((((q + 2) * (j - 1) : ℕ) : ℤ) - (P (j - 1) : ℤ))) =
        ((((q + 2) * k : ℕ) : ℤ) - (P k : ℤ)) := by
      have h0 : (((q + 2) * 0 : ℕ) : ℤ) - (P 0 : ℤ) = 0 := by simp [P]
      exact sum_Icc_diff_q2 (fun j => (((q + 2) * j : ℕ) : ℤ) - (P j : ℤ)) h0 k
    have hDk_eq : (((q + 2) * k : ℕ) : ℤ) - (P k : ℤ) = D := by
      rw [hP_eq k hk1 le_rfl]; dsimp only [D]; push_cast; ring
    rw [htele, hDk_eq] at hsum_le
    linarith only [hsub, hsum_le]
  have hP0_rhs : (((q + 2) * k + x : ℕ) : ℤ) * ((((q + 2) * k + x : ℕ) : ℤ) - 1) - S0_P0 =
      ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 1 - 2 * (dTop : ℤ) + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((nCard : ℤ) - ((q + 2 : ℕ) : ℤ)) * (x : ℤ) := by
    have hdiff : ∀ j ∈ Icc 1 k,
        (((q + 2) * j : ℕ) : ℤ) - (((q + 2) * (j - 1) : ℕ) : ℤ) = ((q + 2 : ℕ) : ℤ) := by
      intro j hj
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hmul : (q + 2) * j = (q + 2) * (j - 1) + (q + 2) := by
        conv_lhs => rw [show j = (j - 1) + 1 by omega]
        ring
      rw [hmul, Nat.cast_add]; ring
    have hsum : ∑ j ∈ Icc 1 k, ((((q + 2) * j : ℕ) : ℤ) - (((q + 2) * (j - 1) : ℕ) : ℤ)) *
          (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) =
        2 * ((∑ j ∈ Icc 1 k, (q + 2) * ((q + 2) * (k - j + 1)) : ℕ) : ℤ) -
          2 * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * (nCard : ℤ) := by
      have h1 : ∑ j ∈ Icc 1 k, ((((q + 2) * j : ℕ) : ℤ) - (((q + 2) * (j - 1) : ℕ) : ℤ)) *
            (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))) =
          ∑ j ∈ Icc 1 k, (2 * (((q + 2) * ((q + 2) * (k - j + 1)) : ℕ) : ℤ) -
            2 * ((q + 2 : ℕ) : ℤ) * (nCard : ℤ)) :=
        sum_congr rfl fun j hj => by rw [hdiff j hj]; push_cast; ring
      rw [h1, sum_sub_distrib, ← mul_sum, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega,
          nsmul_eq_mul, Nat.cast_sum]; ring
    have hconvZ : (2 : ℤ) * ((∑ j ∈ Icc 1 k, (q + 2) * ((q + 2) * (k - j + 1)) : ℕ) : ℤ) =
        (((q + 2) * (q + 2) * k * (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast p0_conv_closed_r (q + 2) k
    have hNxZ : (nCard : ℤ) + (x : ℤ) + (dTop : ℤ) = (q : ℤ) + 2 + (e : ℤ) := by omega
    dsimp only [S0_P0]; rw [hsum, hconvZ]; push_cast
    linear_combination 2 * ((q : ℤ) + 2) * (k : ℤ) * hNxZ
  have hD_neg : D * (D + 1 - 2 * ((nCard : ℤ) + (x : ℤ))) ≤ 0 := by
    have hD_nn : (0 : ℤ) ≤ D := by dsimp only [D]; positivity
    have hD_le : D + 1 ≤ 2 * ((nCard : ℤ) + (x : ℤ)) := by
      have : shift + fc k + 1 ≤ 2 * (nCard + x) := by omega
      dsimp only [D]; exact_mod_cast this
    exact mul_nonpos_of_nonneg_of_nonpos hD_nn (by linarith)
  have hU_diff : U * (U - 1) - (((q + 2) * k + x : ℕ) : ℤ) * ((((q + 2) * k + x : ℕ) : ℤ) - 1) =
      -2 * D * ((q + 2 : ℕ) : ℤ) * (k : ℤ) - 2 * D * (x : ℤ) + D * (D + 1) := by
    rw [hU_eq]; push_cast; ring
  have hdTop_le : ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 1 - 2 * (dTop : ℤ) + 2 * (e : ℤ)) ≤
      ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 1 + 2 * (e : ℤ)) := by
    have hdZ : (0 : ℤ) ≤ (dTop : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hD_expand : -2 * D * ((q + 2 : ℕ) : ℤ) * (k : ℤ) - 2 * D * (x : ℤ) + D * (D + 1) +
      2 * D * (((q + 2 : ℕ) : ℤ) * (k : ℤ) - (nCard : ℤ)) =
      D * (D + 1 - 2 * ((nCard : ℤ) + (x : ℤ))) := by ring
  linarith only [hS0_diff, hP0_rhs, hD_neg, hU_diff, hdTop_le, hD_expand]

/-- Exact `billQ2` shift bound at `e = 0` (`peel ≤ q + 2`). -/
private theorem billQ2_rootStrat_e0_le {q d nCard x dTop : ℕ}
    (hd2 : 2 ≤ d) (hdTop : dTop ≤ 1)
    (hNx : nCard + x = q + 2 - dTop) :
    (billQ2 q 0 nCard d : ℤ) + (x : ℤ) ≤
      ((max (d * d + (q + 2)) (d + 2 * q + 8) : ℕ) : ℤ) := by
  unfold billQ2; dsimp only
  set h := max 1 (nCard + d - (q + 2))
  have hpeel_le : (if 0 = 0 ∧ q < nCard then q + 2 else peelCap q nCard - peelCap q (nCard - h)) ≤ q + 2 := by
    split_ifs with hqN
    · exact le_rfl
    · have hNq : nCard ≤ q := by omega
      have h0 : peelCap q nCard = 0 := by
        have := peelCap_le_of_le_two_q (q := q) (M := nCard) (by omega); omega
      omega
  have hmaxL : ((d * d + (q + 2) : ℕ) : ℤ) ≤ ((max (d * d + (q + 2)) (d + 2 * q + 8) : ℕ) : ℤ) := by
    exact_mod_cast le_max_left (d * d + (q + 2)) (d + 2 * q + 8)
  have hmaxR : ((d + 2 * q + 8 : ℕ) : ℤ) ≤ ((max (d * d + (q + 2)) (d + 2 * q + 8) : ℕ) : ℤ) := by
    exact_mod_cast le_max_right (d * d + (q + 2)) (d + 2 * q + 8)
  by_cases hsmall : nCard + d ≤ q + 2
  · have hh : h = 1 := by dsimp only [h]; omega
    rw [hh] at hpeel_le
    rw [hh, one_mul]
    have hnat : 1 + (d - (0 + 1)) +
        (if 0 = 0 ∧ q < nCard then q + 2 else peelCap q nCard - peelCap q (nCard - 1)) + x ≤
        d + 2 * q + 8 := by omega
    have hZ : (((1 + (d - (0 + 1)) +
        (if 0 = 0 ∧ q < nCard then q + 2 else peelCap q nCard - peelCap q (nCard - 1)) : ℕ) : ℤ) +
        (x : ℤ)) ≤ ((d + 2 * q + 8 : ℕ) : ℤ) := by exact_mod_cast hnat
    linarith only [hZ, hmaxR]
  · have hh : h = nCard + d - (q + 2) := by dsimp only [h]; omega
    have hhd : h + x + dTop = d := by omega
    have hmul : h + h * (d - (0 + 1)) = h * d := by
      have : 1 + (d - (0 + 1)) = d := by omega
      calc h + h * (d - (0 + 1)) = h * (1 + (d - (0 + 1))) := by ring
        _ = h * d := by rw [this]
    have hbound : h * d + x ≤ d * d := by
      have h1 : (h + x) * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      have h2 : x ≤ x * d := Nat.le_mul_of_pos_right x (by omega)
      nlinarith only [h1, h2]
    have hnat : h + h * (d - (0 + 1)) +
        (if 0 = 0 ∧ q < nCard then q + 2 else peelCap q nCard - peelCap q (nCard - h)) + x ≤
        d * d + (q + 2) := by omega
    have hZ : (((h + h * (d - (0 + 1)) +
        (if 0 = 0 ∧ q < nCard then q + 2 else peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) +
        (x : ℤ)) ≤ ((d * d + (q + 2) : ℕ) : ℤ) := by exact_mod_cast hnat
    linarith only [hZ, hmaxL]

/-- Exact `billQ2` shift bound at `1 ≤ e ≤ q + 1`:
for `e + 1 < d`, `|N| ≤ 2q` gives exact `peelCap + x - e ≤ 2`, canceling `q` completely! -/
private theorem billQ2_rootStrat_epos_le {q d e nCard x dTop : ℕ}
    (hq4 : 4 ≤ q) (hd2 : 2 ≤ d) (hdq : d ≤ q) (he1 : 1 ≤ e) (he : e ≤ q + 1) (hdTop : dTop ≤ 1)
    (hNx : nCard + x = (q + 2 - dTop) + e) (hNpos : 1 ≤ nCard) :
    (billQ2 q e nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((max (d * d - e * e + 2) (d + 2 * q + 8) : ℕ) : ℤ) := by
  unfold billQ2; dsimp only
  have hne0 : ¬ (e = 0 ∧ q < nCard) := fun h => by omega
  rw [ite_eq_right hne0]
  set h := max 1 (nCard + d - (q + 2))
  have hmaxL : ((d * d - e * e + 2 : ℕ) : ℤ) ≤ ((max (d * d - e * e + 2) (d + 2 * q + 8) : ℕ) : ℤ) := by
    exact_mod_cast le_max_left (d * d - e * e + 2) (d + 2 * q + 8)
  have hmaxR : ((d + 2 * q + 8 : ℕ) : ℤ) ≤ ((max (d * d - e * e + 2) (d + 2 * q + 8) : ℕ) : ℤ) := by
    exact_mod_cast le_max_right (d * d - e * e + 2) (d + 2 * q + 8)
  have hN_le : nCard ≤ 2 * q + 3 := by omega
  have hpeel_hi : peelCap q nCard - peelCap q (nCard - h) ≤ q + 6 := by
    have h4 := peelCap_le_of_le_four_q (q := q) (M := nCard) (by omega)
    omega
  by_cases hhigh : d ≤ e + 1
  · have h0 : d - (e + 1) = 0 := by omega
    rw [h0, Nat.mul_zero, Nat.add_zero]
    have h1 : ((h + (peelCap q nCard - peelCap q (nCard - h)) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤
        ((d + 2 * q + 8 : ℕ) : ℤ) := by
      by_cases hsmall : nCard + d ≤ q + 2
      · have hh : h = 1 := by dsimp only [h]; omega
        omega
      · have hh : h = nCard + d - (q + 2) := by dsimp only [h]; omega
        omega
    linarith only [h1, hmaxR]
  · have hed : e + 1 < d := by omega
    by_cases hsmall : nCard + d ≤ q + 2
    · have hh : h = 1 := by dsimp only [h]; omega
      rw [hh, one_mul]
      have h1 : ((1 + (d - (e + 1)) + (peelCap q nCard - peelCap q (nCard - 1)) : ℕ) : ℤ) +
          (x : ℤ) - (e : ℤ) ≤ ((d + 2 * q + 8 : ℕ) : ℤ) := by
        have hph : peelCap q nCard - peelCap q (nCard - 1) ≤ q + 6 := by rw [← hh]; exact hpeel_hi
        omega
      linarith only [h1, hmaxR]
    · have hh : h = nCard + d - (q + 2) := by dsimp only [h]; omega
      have hmul : h + h * (d - (e + 1)) = h * (d - e) := by
        have : 1 + (d - (e + 1)) = d - e := by omega
        calc h + h * (d - (e + 1)) = h * (1 + (d - (e + 1))) := by ring
          _ = h * (d - e) := by rw [this]
      rw [hmul]
      have hN2q : nCard ≤ 2 * q := by omega
      have hpeel2 := peelCap_le_of_le_two_q hN2q
      have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ) := by omega
      have hdeZ : ((d - e : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
      have hprod : ((h * (d - e) : ℕ) : ℤ) =
          ((d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) := by
        rw [Nat.cast_mul, hhZ, hdeZ]
      have hsqZ : ((d * d - e * e + 2 : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e + 2 := by
        have hsq : e * e ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
      by_cases hnq : nCard ≤ q
      · have hpeel0 : peelCap q nCard - peelCap q (nCard - h) = 0 := by omega
        rw [hpeel0, Nat.add_zero]
        have hxnon : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have hdnon : (0 : ℤ) ≤ (dTop : ℤ) * ((d : ℤ) - (e : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg dTop) (by omega)
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) +
            (x : ℤ) - (e : ℤ) =
            (d : ℤ) * d - (e : ℤ) * e - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) -
            (dTop : ℤ) * ((d : ℤ) - (e : ℤ)) - (e : ℤ) := by ring
        linarith only [hprod, hsqZ, hxnon, hdnon, hident, hmaxL,
          show (0 : ℤ) ≤ (e : ℤ) from Nat.cast_nonneg e]
      · have hpeelZ : ((peelCap q nCard - peelCap q (nCard - h) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ 2 := by
          have : peelCap q nCard - peelCap q (nCard - h) ≤ nCard - q := by omega
          omega
        rw [Nat.cast_add]
        have hxnon : (0 : ℤ) ≤ ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) :=
          mul_nonneg (by positivity) (by omega)
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ) - (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) =
            (d : ℤ) * d - (e : ℤ) * e - ((x : ℤ) + (dTop : ℤ)) * ((d : ℤ) - (e : ℤ)) := by ring
        linarith only [hprod, hsqZ, hpeelZ, hxnon, hident, hmaxL]

/-! ### 3. Parameterized 1-Piece Step & Symbolic Closure (`395 ≤ q`) -/

set_option maxHeartbeats 600000 in
/-- General 1-piece `(d, t, z)` Root-Stratified `RelV` step for `r = q + 2` using global
`low = pLin (q + 2)`, step weight `q + 1` on `Icc 2 k`, and separated `e = 0` vs `e ≥ 1` bills! -/
theorem rootStratQ2_step_of_params {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k shift d t z : ℕ}
    (hq4 : 4 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hk2 : 2 ≤ k) (h2k : 2 * k ≤ q - 2) (hshift : shift ≤ 2)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (low_pLin : ∀ v ∈ V, ∀ s, s ≤ k + 1 → pLin (q + 2) s ≤ (puncture D V v s).card)
    (hIH : ∀ s, 1 ≤ s → s ≤ k + 1 →
      (q + 2) * s - shift - layerFan2Count D V q L s ≤ ((Icc 1 s).biUnion L).card)
    (hL1ne : (L 1).Nonempty)
    (noMinFan2 : ¬ HasMinFan2 D V q (L (k + 1)) (L (k + 2)))
    (hd2 : 2 ≤ d) (hdq : d ≤ q) (hda : d < q - k) (hdk : d ≤ k + 2)
    (ht1 : 1 ≤ t) (htk : t ≤ k - 1) (hz1 : 1 ≤ z) (hzk : z ≤ k - 1)
    (hB0_ge2 : 2 * (q + 2) ≤ d * (q - k - d) - (q + 3))
    (hB1_ge2 : 2 * (q + 2) ≤ d * (q - k - d) - 3)
    (hC_ge2 : 2 * (q + 2) ≤ d * (q - k) - d - 2 * q - 9)
    (hp0 : (q + 1) * t * (t - 1) * (q + 2) + 2 * (q + 2) * k * (q + k) <
      2 * (q + 1) * t * (d * (q - k - d) - (q + 3)))
    (hp1 : (q + 1) * (q + 1) * t * t * (t - 1) * (q + 2) +
        2 * (q + 1) * t * (q + 2) * k * (q + k) + 2 * (q + 2) * (q + 2) * k * k <
      2 * (q + 1) * (q + 1) * t * t * (d * (q - k - d) - 3))
    (hp2 : (q + 1) * z * (z - 1) * (q + 2) + 2 * (q + 2) * k * (3 * q + k + 2) <
      2 * (q + 1) * z * (d * (q - k) - d - 2 * q - 9)) :
    (q + 2) * (k + 2) - shift - layerFan2Count D V q L (k + 2) ≤ ((Icc 1 (k + 2)).biUnion L).card := by
  classical
  set fc := layerFan2Count D V q L
  have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFan2Count_succ_of_not_fan D V q L (by omega) noMinFan2
  rw [hfc_k2]
  have hS_step : ∀ m, 1 ≤ m → m ≤ k + 1 →
      ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
    intro m hm1 hmk
    have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext i; simp only [mem_Icc, mem_insert]; omega
    have hdisj_m : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
      disjoint_right.mpr fun y hy hyN => by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
          (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
    rw [heq, biUnion_insert, card_union_of_disjoint hdisj_m]; omega
  by_contra! hfail
  have hfc_k1_le : fc (k + 1) ≤ k := layerFan2Count_le_pred D V q L (k + 1)
  have hfc_k_le : fc k ≤ k := (layerFan2Count_le_pred D V q L k).trans (by omega)
  have hfc_mono : ∀ j, j < k → fc j ≤ fc (j + 1) ∧ fc (j + 1) ≤ fc j + 1 := fun j _ =>
    ⟨layerFan2Count_mono D V q L (by omega), layerFan2Count_succ_le D V q L j⟩
  set dTop := if HasMinFan2 D V q (L k) (L (k + 1)) then 1 else 0
  have hdTop_le : dTop ≤ 1 := by dsimp only [dTop]; split_ifs <;> omega
  have hfc_top : fc (k + 1) = fc k + dTop := by
    dsimp only [dTop]
    by_cases hf : HasMinFan2 D V q (L k) (L (k + 1))
    · rw [ite_eq_left hf]; exact layerFan2Count_succ_of_fan D V q L (by omega) hf
    · rw [ite_eq_right hf, add_zero]; exact layerFan2Count_succ_of_not_fan D V q L (by omega) hf
  let P_root : ℕ → ℕ := fun j => if j = 0 then 0 else (q + 2) * j - shift - fc j
  have hIH_k1 := hIH (k + 1) (by omega) le_rfl
  have hIH_k := hIH k (by omega) (by omega)
  set e := ((Icc 1 (k + 1)).biUnion L).card - ((q + 2) * (k + 1) - shift - fc (k + 1))
  have hSk2_eq : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
    hS_step (k + 1) (by omega) le_rfl
  have hsub_le_k1 : shift + fc (k + 1) ≤ (q + 2) * (k + 1) := by
    nlinarith only [hq4, hshift, hfc_k1_le]
  have hsub_le_k : shift + fc k ≤ (q + 2) * k := by
    nlinarith only [hq4, hshift, hk2, hfc_k_le]
  have hmul_k1 : (q + 2) * (k + 2) = (q + 2) * (k + 1) + (q + 2) := by ring
  have hmul_k : (q + 2) * (k + 1) = (q + 2) * k + (q + 2) := by ring
  have hshort : (L (k + 2)).card + e < q + 2 := by omega
  have he : e ≤ q + 1 := by omega
  set U := (Icc 1 k).biUnion L
  set N := L (k + 1)
  have hPk_eq : P_root k = (q + 2) * k - shift - fc k := by dsimp only [P_root]; rw [ite_eq_right (by omega)]
  set x := U.card - P_root k
  have hUcard : U.card = P_root k + x := by dsimp only [x]; omega
  have hNcard : N.card + x = (q + 2 - dTop) + e := by
    have hstep_k : ((Icc 1 (k + 1)).biUnion L).card = U.card + N.card := hS_step k (by omega) (by omega)
    omega
  have hNpos : 1 ≤ N.card := by
    by_contra h0
    have hN0 : N = ∅ := card_eq_zero.mp (by omega)
    have hUV : U ⊆ V := fun v hv => by
      obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
    have hdeg_U : ∀ v ∈ U, q ≤ (outN D U v).card := by
      intro v hv
      have hsub : outN D V v ⊆ outN D U v := by
        intro y hy
        obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
        obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
        by_cases hak : a ≤ k
        · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩, (mem_outN.mp hy).2⟩
        · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
          have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
          rw [hN0] at hyN; exact absurd hyN (notMem_empty y)
      have := reg v (hUV hv); have := card_le_card hsub; omega
    have hUne : U.Nonempty := hL1ne.mono (subset_biUnion_of_mem L (mem_Icc.mpr ⟨le_rfl, by omega⟩))
    have hbig := above_diagonal_all (q := q) (r := q) le_rfl D U hUne hdeg_U (free.mono_set hUV)
    have hUle : U.card ≤ (q + 2) * (k + 1) + e := by have := hS_step k (by omega) (by omega); omega
    have hk2q : 2 * (k + 1) ≤ q := by omega
    have hq6 : 6 ≤ q := by omega
    nlinarith only [hbig, hUle, he, hk2q, hq6]
  have hN2q3 : N.card ≤ 2 * q + 3 := by omega
  have hnq : N.card ≤ q * q := by nlinarith only [hN2q3, hq4]
  have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card ≤ q + 2) := by
    by_cases he0 : e = 0
    · right; exact ⟨he0, by omega⟩
    · left
      by_cases he1 : e = 1
      · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
      · by_cases he2 : e = 2
        · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
        · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
  have hrel := closed_layer_relV_sum_noMinFan2 (L := L) (q := q) (k := k) (b := k) (loss := e)
    (P := pLin (q + 2)) (ds := [d]) free (by omega) (by omega) (by omega) le_rfl (by omega)
    sub disj stepL (fun v hv => (reg v hv).ge) noMinFan2 (pLin_mono (q + 2)) low_pLin hshort hNpos
    hnq hsafe_or (by intro d' hd'; rw [List.mem_singleton.mp hd']; exact ⟨hd2, hdq⟩)
  have habel := abel_antitone_lower (L := L) (P := P_root)
    (g := gQ2 q k k N.card e (pLin (q + 2)) [d]) (k := k) (x := x)
    (by omega) (by simp [P_root])
    (fun a ha b hb hne => disj a b (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne)
    (fun j hj1 hjk => by
      dsimp only [P_root]; rw [ite_eq_right (by omega)]; exact hIH j hj1 (by omega))
    hUcard (fun j _ hjk => gQ2_antitone_j (pLin_mono (q + 2)) (by omega) (by omega))
  let g := gQ2 q k k N.card e (pLin (q + 2)) [d]
  let f : ℕ → ℤ := fun j => g j - 2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))
  have hf_sum : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) + (x : ℤ) * f k ≤
      ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 1 + 2 * (e : ℤ)) +
        (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 2 : ℕ) : ℤ)) * (x : ℤ) := by
    have hsplit : (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * g j) + (x : ℤ) * g k =
        ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) + (x : ℤ) * f k) +
        ((∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
          (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ)))) +
          (x : ℤ) * (2 * ((((q + 2 : ℕ) : ℤ)) - (N.card : ℤ)))) := by
      have h1 : ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * g j =
          (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
          ∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) *
            (2 * ((((q + 2) * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))) := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => by dsimp only [f]; ring
      have h2 : g k = f k + 2 * ((((q + 2 : ℕ) : ℤ)) - (N.card : ℤ)) := by
        dsimp only [f]; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one]; ring
      rw [h1, h2]; ring
    have hrhs := rootStratQ2_abel_rhs hq4 (by omega) (by omega) hshift hdTop_le
      (layerFan2Count_zero D V q L) hfc_mono hfc_k_le hNcard
    dsimp only at hrhs hrel
    have hUZ : (U.card : ℤ) = (P_root k : ℤ) + (x : ℤ) := by exact_mod_cast hUcard
    rw [hUZ] at hrel
    linarith only [hrel, habel, hsplit, hrhs]
  -- Lower bound `lb j ≤ f j + 2 * (k - j)` using `pLin (q + 2)` and `dpMonoSubdiag_ge_linear`!
  let H : ℤ := ((d * (q - k) : ℕ) : ℤ) - (billQ2 q e N.card d : ℤ) +
      ((N.card : ℤ) - ((q + 2 : ℕ) : ℤ))
  let lb : ℕ → ℤ := fun j => max 0 (H - ((q + 2 : ℕ) : ℤ) * ((k - j : ℕ) : ℤ))
  have hpLin_eq : ∀ s, (pLin (q + 2) (s + 1) : ℤ) =
      (((q + 2) * (s + 1) : ℕ) : ℤ) - (s : ℤ) := by
    intro s; unfold pLin; simp only [Nat.succ_ne_zero, ↓reduceIte]; push_cast; ring
  have hlb_le : ∀ j ∈ Icc 1 k, lb j ≤ f j + 2 * ((k - j : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set s := k - j with hs
    have hdm_eq : deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] j =
        dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) s - billQ2 q e N.card d := by
      simp [deltaMaxQ2, deltaQ2, ← hs]
    have hell_ge : ((((q + 2) * (s + 1) : ℕ) : ℤ) - (s : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) j : ℤ) := by
      unfold ellSubdiag; rw [← hs]
      have h1 : ¬ k ≤ s := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · by_cases hle : N.card ≤ pLin (q + 2) (s + 1)
        · rw [Nat.cast_sub hle, hpLin_eq]
        · have hZ : (pLin (q + 2) (s + 1) : ℤ) ≤ (N.card : ℤ) := by exact_mod_cast (by omega : pLin (q + 2) (s + 1) ≤ N.card)
          rw [hpLin_eq] at hZ; omega
      · have hstep : pLin (q + 2) (s + 1) ≤ pLin (q + 2) (s + 2) + e + 1 - (q + 2) := by
          rw [pLin_succ (by omega : 1 ≤ s + 1)]; omega
        by_cases hle : N.card ≤ pLin (q + 2) (s + 2) + e + 1 - (q + 2)
        · rw [Nat.cast_sub hle]
          have hZ : (pLin (q + 2) (s + 1) : ℤ) ≤ ((pLin (q + 2) (s + 2) + e + 1 - (q + 2) : ℕ) : ℤ) := by
            exact_mod_cast hstep
          rw [hpLin_eq] at hZ; linarith only [hZ]
        · have hZ : (pLin (q + 2) (s + 1) : ℤ) ≤ (N.card : ℤ) := by
            exact_mod_cast (by omega : pLin (q + 2) (s + 1) ≤ N.card)
          rw [hpLin_eq] at hZ; omega
    have hf_expand : f j =
        (max (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) j)
             (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] j) : ℤ) +
        (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) j : ℤ) -
        2 * ((((q + 2) * (s + 1) : ℕ) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gQ2]; rw [← hs, Nat.cast_add, Nat.cast_max]
    dsimp only [lb]; rw [← hs, hf_expand]
    apply max_le
    · have : (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) j : ℤ) ≤
          max (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) j : ℤ)
              (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] j : ℤ) := le_max_left _ _
      linarith only [hell_ge, this]
    · have h1 : (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] j : ℤ) ≤
          max (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) j : ℤ)
              (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] j : ℤ) := le_max_right _ _
      have hF_dm : (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) s : ℤ) -
          (billQ2 q e N.card d : ℤ) ≤
          (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] j : ℤ) := by
        rw [hdm_eq]
        by_cases hle : billQ2 q e N.card d ≤ dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) s
        · rw [Nat.cast_sub hle]
        · omega
      have hlin := dpMonoSubdiag_ge_linear (q := q) (r := q + 2) (d := d) (a := q - k) (t := s)
        (P := pLin (q + 2)) hd2 (by omega) (by omega) (pLin_zero (q + 2)) (pLin_one (by omega)).le
      have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤ (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) s : ℤ) := by
        rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
      have hp_eq : (((q + 2) * (s + 1) : ℕ) : ℤ) =
          ((q + 2 : ℕ) : ℤ) * (s : ℤ) + ((q + 2 : ℕ) : ℤ) := by push_cast; ring
      have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
      dsimp only [H]; linarith only [hell_ge, h1, hF_dm, hlinZ, hp_eq, hs0]
  have hfk_ge : H ≤ f k := by
    have hdm_eq : deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] k =
        dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) 0 - billQ2 q e N.card d := by
      simp [deltaMaxQ2, deltaQ2]
    have hell_k : (((q + 2 : ℕ) : ℤ) - (N.card : ℤ)) ≤
        (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) k : ℤ) := by
      unfold ellSubdiag; rw [Nat.sub_self]
      have h1 : ¬ k ≤ 0 := by omega
      simp only [h1, ↓reduceIte]
      split_ifs
      · rw [pLin_one (by omega)]
        by_cases hle : N.card ≤ q + 2
        · rw [Nat.cast_sub hle]
        · omega
      · have hstep : q + 2 ≤ pLin (q + 2) 2 + e + 1 - (q + 2) := by rw [pLin_two (by omega)]; omega
        by_cases hle : N.card ≤ pLin (q + 2) 2 + e + 1 - (q + 2)
        · rw [Nat.cast_sub hle]; omega
        · omega
    have hF_dm : (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) 0 : ℤ) -
        (billQ2 q e N.card d : ℤ) ≤
        (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] k : ℤ) := by
      rw [hdm_eq]
      by_cases hle : billQ2 q e N.card d ≤ dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) 0
      · rw [Nat.cast_sub hle]
      · omega
    have hlin := dpMonoSubdiag_ge_linear (q := q) (r := q + 2) (d := d) (a := q - k) (t := 0)
      (P := pLin (q + 2)) hd2 (by omega) (by omega) (pLin_zero (q + 2)) (pLin_one (by omega)).le
    have hlinZ : ((d * (q - k) : ℕ) : ℤ) ≤ (dpMonoSubdiag q (q + 2) d (q - k) (pLin (q + 2)) 0 : ℤ) := by
      rw [Nat.mul_comm] at hlin; exact_mod_cast hlin
    have hmaxR : (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] k : ℤ) ≤
        max (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) k : ℤ)
            (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] k : ℤ) := le_max_right _ _
    have hf_k : f k =
        (max (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) k)
             (deltaMaxQ2 q k k N.card e (pLin (q + 2)) [d] k) : ℤ) +
        (ellSubdiag (q + 2) k k N.card e (pLin (q + 2)) k : ℤ) -
        2 * (((q + 2 : ℕ) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f, g, gQ2]; rw [Nat.sub_self, Nat.zero_add, Nat.mul_one, Nat.cast_add, Nat.cast_max]
    dsimp only [H]; linarith only [hf_k, hell_k, hF_dm, hlinZ, hmaxR]
  have hNxZ : (N.card : ℤ) - ((q + 2 : ℕ) : ℤ) = (e : ℤ) - (x : ℤ) - (dTop : ℤ) := by
    have : (N.card : ℤ) + (x : ℤ) + (dTop : ℤ) = ((q + 2 : ℕ) : ℤ) + (e : ℤ) := by
      exact_mod_cast (by omega : N.card + x + dTop = (q + 2) + e)
    linarith only [this]
  let B0nat := d * (q - k - d) - (q + 3)
  let B1nat := d * (q - k - d) - 3
  let Cnat := d * (q - k) - d - 2 * q - 9
  have hH_cases : (e = 0 ∧ (B0nat : ℤ) ≤ H) ∨ (1 ≤ e ∧ (B1nat : ℤ) + (e : ℤ) ^ 2 ≤ H) ∨ (Cnat : ℤ) ≤ H := by
    have hdZ : (dTop : ℤ) ≤ 1 := by exact_mod_cast hdTop_le
    have hda' : d ≤ q - k := by omega
    have h2 : ((d * (q - k - d) : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) * d := by
      rw [Nat.cast_mul, Nat.cast_sub hda', Nat.cast_mul]; ring
    have hCcast : (Cnat : ℤ) = ((d * (q - k) : ℕ) : ℤ) - (d : ℤ) - 2 * (q : ℤ) - 9 := by
      have hsub : Cnat + (d + 2 * q + 9) = d * (q - k) := by dsimp only [Cnat]; omega
      have hZ : (Cnat : ℤ) + ((d + 2 * q + 9 : ℕ) : ℤ) = ((d * (q - k) : ℕ) : ℤ) := by exact_mod_cast hsub
      push_cast at hZ ⊢; linarith only [hZ]
    rcases Nat.eq_zero_or_pos e with he0 | hepos
    · have hbill := billQ2_rootStrat_e0_le hd2 hdTop_le (by rw [he0, Nat.add_zero] at hNcard; exact hNcard)
      have hH_ge : ((d * (q - k) : ℕ) : ℤ) - ((max (d * d + (q + 2)) (d + 2 * q + 8) : ℕ) : ℤ) - 1 ≤ H := by
        dsimp only [H]; rw [he0] at hNxZ ⊢; rw [Nat.cast_zero] at hNxZ; linarith only [hbill, hNxZ, hdZ]
      by_cases hm : d + 2 * q + 8 ≤ d * d + (q + 2)
      · left; refine ⟨he0, ?_⟩
        rw [max_eq_left hm] at hH_ge
        have hB0cast : (B0nat : ℤ) = ((d * (q - k - d) : ℕ) : ℤ) - (q : ℤ) - 3 := by
          have hsub : B0nat + (q + 3) = d * (q - k - d) := by dsimp only [B0nat]; omega
          have hZ : (B0nat : ℤ) + ((q + 3 : ℕ) : ℤ) = ((d * (q - k - d) : ℕ) : ℤ) := by exact_mod_cast hsub
          push_cast at hZ ⊢; linarith only [hZ]
        push_cast at hH_ge h2 hB0cast; linarith only [hH_ge, h2, hB0cast]
      · right; right
        rw [max_eq_right (by omega)] at hH_ge
        push_cast at hH_ge hCcast; linarith only [hH_ge, hCcast]
    · have hbill := billQ2_rootStrat_epos_le hq4 hd2 hdq hepos he hdTop_le hNcard hNpos
      have hH_ge : ((d * (q - k) : ℕ) : ℤ) - ((max (d * d - e * e + 2) (d + 2 * q + 8) : ℕ) : ℤ) - 1 ≤ H := by
        dsimp only [H]; linarith only [hbill, hNxZ, hdZ]
      by_cases hm : d + 2 * q + 8 ≤ d * d - e * e + 2
      · right; left; refine ⟨hepos, ?_⟩
        have hed : e < d := by
          by_contra hge
          have : d * d - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
          omega
        rw [max_eq_left hm] at hH_ge
        have hsq : e * e ≤ d * d := Nat.mul_le_mul hed.le hed.le
        have h1 : ((d * d - e * e + 2 : ℕ) : ℤ) = (d : ℤ) * d - (e : ℤ) * e + 2 := by
          rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
        have hB1cast : (B1nat : ℤ) = ((d * (q - k - d) : ℕ) : ℤ) - 3 := by
          have hsub : B1nat + 3 = d * (q - k - d) := by dsimp only [B1nat]; omega
          have hZ : (B1nat : ℤ) + 3 = ((d * (q - k - d) : ℕ) : ℤ) := by exact_mod_cast hsub
          linarith only [hZ]
        nlinarith only [hH_ge, h1, h2, hB1cast]
      · right; right
        rw [max_eq_right (by omega)] at hH_ge
        push_cast at hH_ge hCcast; linarith only [hH_ge, hCcast]
  have hH_big : 2 * ((q + 2 : ℕ) : ℤ) ≤ H := by
    have hB0Z : 2 * ((q + 2 : ℕ) : ℤ) ≤ (B0nat : ℤ) := by exact_mod_cast hB0_ge2
    have hB1Z : 2 * ((q + 2 : ℕ) : ℤ) ≤ (B1nat : ℤ) := by exact_mod_cast hB1_ge2
    have hCZ : 2 * ((q + 2 : ℕ) : ℤ) ≤ (Cnat : ℤ) := by exact_mod_cast hC_ge2
    rcases hH_cases with ⟨_, h⟩ | ⟨_, h⟩ | h
    · linarith only [h, hB0Z]
    · linarith only [h, hB1Z, sq_nonneg (e : ℤ)]
    · linarith only [h, hCZ]
  -- Sharp step-weight bounds: `0 ≤ P_root 1 - P_root 0 ≤ q + 2`, and `q + 1 ≤ P_root j - P_root (j-1) ≤ q + 2` for `j ∈ Icc 2 k`!
  have hP_eq : ∀ m, 1 ≤ m → m ≤ k → (P_root m : ℤ) = ((q + 2 : ℕ) : ℤ) * (m : ℤ) - (shift : ℤ) - (fc m : ℤ) := by
    intro m hm1 hmk; dsimp only [P_root]; rw [ite_eq_right (by omega)]
    have hfc_m : fc m ≤ m := (layerFan2Count_le_pred D V q L m).trans (by omega)
    have h1 : shift + fc m ≤ (q + 2) * m := by nlinarith only [hq4, hshift, hm1, hfc_m]
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hstep1 : (0 : ℤ) ≤ (P_root 1 : ℤ) - (P_root 0 : ℤ) ∧
      (P_root 1 : ℤ) - (P_root 0 : ℤ) ≤ ((q + 2 : ℕ) : ℤ) := by
    rw [hP_eq 1 le_rfl (by omega)]
    simp only [P_root, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.cast_one, mul_one]
    have hfc1 : fc 1 = 0 := layerFan2Count_one D V q L
    rw [hfc1]; push_cast; omega
  have hstep2 : ∀ j ∈ Icc 2 k,
      ((q + 1 : ℕ) : ℤ) ≤ (P_root j : ℤ) - (P_root (j - 1) : ℤ) ∧
      (P_root j : ℤ) - (P_root (j - 1) : ℤ) ≤ ((q + 2 : ℕ) : ℤ) := by
    intro j hj
    obtain ⟨hj2, hjk⟩ := mem_Icc.mp hj
    rw [hP_eq j (by omega) hjk, hP_eq (j - 1) (by omega) (by omega)]
    have hm := hfc_mono (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at hm
    have h1 : (fc (j - 1) : ℤ) ≤ (fc j : ℤ) := by exact_mod_cast hm.1
    have h2 : (fc j : ℤ) ≤ (fc (j - 1) : ℤ) + 1 := by exact_mod_cast hm.2
    have hjZ : ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hjZ]; push_cast; constructor <;> linarith
  have hS_le : ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 2 k, lb j) ≤
      (∑ j ∈ Icc 1 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
      ((q + 2 : ℕ) : ℤ) * (∑ j ∈ Icc 1 k, (2 * ((k - j : ℕ) : ℤ))) := by
    have hIcc_split : Icc 1 k = insert 1 (Icc 2 k) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have h1not : (1 : ℕ) ∉ Icc 2 k := by simp only [mem_Icc]; omega
    rw [hIcc_split, sum_insert h1not, sum_insert h1not, mul_add, mul_sum, mul_sum]
    have h1term : (0 : ℤ) ≤ ((P_root 1 : ℤ) - (P_root 0 : ℤ)) * f 1 +
        ((q + 2 : ℕ) : ℤ) * (2 * ((k - 1 : ℕ) : ℤ)) := by
      have hlb1 : (0 : ℤ) ≤ f 1 + 2 * ((k - 1 : ℕ) : ℤ) :=
        (le_max_left _ _).trans (hlb_le 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩))
      have ha : (0 : ℤ) ≤ ((P_root 1 : ℤ) - (P_root 0 : ℤ)) * (f 1 + 2 * ((k - 1 : ℕ) : ℤ)) :=
        mul_nonneg hstep1.1 hlb1
      have hb : ((P_root 1 : ℤ) - (P_root 0 : ℤ)) * (2 * ((k - 1 : ℕ) : ℤ)) ≤
          ((q + 2 : ℕ) : ℤ) * (2 * ((k - 1 : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hstep1.2 (by positivity)
      linarith only [ha, hb]
    have hrest : ∑ j ∈ Icc 2 k, ((q + 1 : ℕ) : ℤ) * lb j ≤
        (∑ j ∈ Icc 2 k, ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * f j) +
        ∑ j ∈ Icc 2 k, ((q + 2 : ℕ) : ℤ) * (2 * ((k - j : ℕ) : ℤ)) := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      have hj1k : j ∈ Icc 1 k := mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, (mem_Icc.mp hj).2⟩
      have hlb_nn : (0 : ℤ) ≤ lb j := le_max_left _ _
      have ⟨hlo, hhi⟩ := hstep2 j hj
      have h1 : ((q + 1 : ℕ) : ℤ) * lb j ≤ ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * lb j :=
        mul_le_mul_of_nonneg_right hlo hlb_nn
      have h2 : ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * lb j ≤
          ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (f j + 2 * ((k - j : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_left (hlb_le j hj1k) (by linarith)
      have h3 : ((P_root j : ℤ) - (P_root (j - 1) : ℤ)) * (2 * ((k - j : ℕ) : ℤ)) ≤
          ((q + 2 : ℕ) : ℤ) * (2 * ((k - j : ℕ) : ℤ)) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      linarith only [h1, h2, h3]
    linarith only [h1term, hrest]
  have htri : ∑ j ∈ Icc 1 k, (2 * ((k - j : ℕ) : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
    have hnat : ∑ j ∈ Icc 1 k, (2 * (k - j)) = k * (k - 1) := by
      clear * -
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_Icc_succ_top (by omega)]
        have hshift : ∑ j ∈ Icc 1 k, (2 * (k + 1 - j)) = (∑ j ∈ Icc 1 k, (2 * (k - j))) + 2 * k := by
          have : ∑ j ∈ Icc 1 k, (2 * (k + 1 - j)) = ∑ j ∈ Icc 1 k, (2 * (k - j) + 2) :=
            sum_congr rfl fun j hj => by have := (mem_Icc.mp hj).2; omega
          rw [this, sum_add_distrib, sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, smul_eq_mul]; ring
        rw [hshift, Nat.sub_self, Nat.mul_zero, Nat.add_zero, ih]
        cases k with
        | zero => simp
        | succ k' =>
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel]; ring
    have hZ : ((∑ j ∈ Icc 1 k, (2 * (k - j)) : ℕ) : ℤ) = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast hnat
    push_cast [Nat.cast_sub (show 1 ≤ k by omega)] at hZ
    exact hZ
  have hx_end : (x : ℤ) * ((x : ℤ) - 1) + 2 * ((N.card : ℤ) - ((q + 2 : ℕ) : ℤ)) * (x : ℤ) ≤
      (x : ℤ) * f k := by
    have heZ : (e : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast he
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
    have hd0 : (0 : ℤ) ≤ (dTop : ℤ) := Nat.cast_nonneg dTop
    have h4 : (0 : ℤ) ≤ (x : ℤ) * (f k - ((x : ℤ) - 1 + 2 * ((N.card : ℤ) - ((q + 2 : ℕ) : ℤ)))) := by
      refine mul_nonneg hx0 ?_
      push_cast at hH_big hNxZ ⊢; linarith only [hfk_ge, hH_big, hNxZ, heZ, hx0, hd0]
    linarith only [h4]
  have hS_upper : 2 * ((q + 1 : ℕ) : ℤ) * (∑ j ∈ Icc 2 k, lb j) ≤
      2 * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + (k : ℤ) + 2 * (e : ℤ)) := by
    rw [htri] at hS_le
    have hcomb : ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + 1 + 2 * (e : ℤ)) +
        ((q + 2 : ℕ) : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) =
        ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + (k : ℤ) + 2 * (e : ℤ)) := by ring
    linarith only [hf_sum, hS_le, hx_end, hcomb]
  have htail_lb : ∀ m : ℕ, 1 ≤ m → m ≤ k - 1 →
      2 * (m : ℤ) * H - (m : ℤ) * ((m : ℤ) - 1) * ((q + 2 : ℕ) : ℤ) ≤
        2 * (∑ j ∈ Icc 2 k, lb j) := by
    intro m hm1 hmk
    have h := last_layers_twoPiece (r := q + 2) (d := q + 2) (R := q + 2) (tcap := 0)
      (k := k - 1) (t := m) (m1 := 1) H le_rfl le_rfl le_rfl hm1 hmk (by omega)
    have hpen : (twoPiecePenalty (q + 2) (q + 2) m 1 : ℤ) =
        (m : ℤ) * ((m : ℤ) - 1) * ((q + 2 : ℕ) : ℤ) := by
      unfold twoPiecePenalty; push_cast [Nat.cast_sub hm1]; ring
    have heq : ∑ j' ∈ Icc 1 (k - 1), rampBoost H (q + 2) (q + 2) 0 (k - 1) j' =
        ∑ j ∈ Icc 2 k, lb j := by
      refine sum_bij (fun j' _ => j' + 1)
        (fun j' hj' => mem_Icc.mpr ⟨by have := (mem_Icc.mp hj').1; omega, by have := (mem_Icc.mp hj').2; omega⟩)
        (fun a _ b _ hab => by omega)
        (fun j hj => ⟨j - 1, mem_Icc.mpr ⟨by have := (mem_Icc.mp hj).1; omega, by have := (mem_Icc.mp hj).2; omega⟩,
          by have := (mem_Icc.mp hj).1; omega⟩)
        (fun j' _ => ?_)
      dsimp only [rampBoost, lb]
      rw [show k - (j' + 1) = k - 1 - j' by omega]; simp
    rw [hpen, heq] at h; exact h
  rcases hH_cases with ⟨he0, hB0⟩ | ⟨_, hB1⟩ | hC
  · -- Case 0: `e = 0`, `B0nat ≤ H`!
    have hlayers := htail_lb t ht1 htk
    have hp0Z : ((q + 1 : ℕ) : ℤ) * (t : ℤ) * ((t : ℤ) - 1) * ((q + 2 : ℕ) : ℤ) +
        2 * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + (k : ℤ)) <
        2 * ((q + 1 : ℕ) : ℤ) * (t : ℤ) * (B0nat : ℤ) := by
      have hcast : (((q + 1) * t * (t - 1) * (q + 2) + 2 * (q + 2) * k * (q + k) : ℕ) : ℤ) <
          ((2 * (q + 1) * t * B0nat : ℕ) : ℤ) := Nat.cast_lt.mpr hp0
      push_cast [Nat.cast_sub ht1] at hcast ⊢; linarith only [hcast]
    have harea := mul_le_mul_of_nonneg_left hlayers (show (0 : ℤ) ≤ ((q + 1 : ℕ) : ℤ) by positivity)
    have hup := mul_le_mul_of_nonneg_left hB0 (show (0 : ℤ) ≤ 2 * ((q + 1 : ℕ) : ℤ) * (t : ℤ) by positivity)
    rw [he0, Nat.cast_zero, mul_zero, add_zero] at hS_upper
    linarith only [hS_upper, harea, hup, hp0Z]
  · -- Case 1: `1 ≤ e`, `B1nat + e^2 ≤ H`!
    have hlayers := htail_lb t ht1 htk
    have hp1Z : ((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) * (t : ℤ) * (t : ℤ) * ((t : ℤ) - 1) * ((q + 2 : ℕ) : ℤ) +
        2 * ((q + 1 : ℕ) : ℤ) * (t : ℤ) * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + (k : ℤ)) +
        2 * ((q + 2 : ℕ) : ℤ) * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * (k : ℤ) <
        2 * ((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) * (t : ℤ) * (t : ℤ) * (B1nat : ℤ) := by
      have hcast : (((q + 1) * (q + 1) * t * t * (t - 1) * (q + 2) +
          2 * (q + 1) * t * (q + 2) * k * (q + k) + 2 * (q + 2) * (q + 2) * k * k : ℕ) : ℤ) <
          ((2 * (q + 1) * (q + 1) * t * t * B1nat : ℕ) : ℤ) := Nat.cast_lt.mpr hp1
      push_cast [Nat.cast_sub ht1] at hcast ⊢; linarith only [hcast]
    have hdebt := mul_le_mul_of_nonneg_left hS_upper (show (0 : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * (t : ℤ) by positivity)
    have harea := mul_le_mul_of_nonneg_left hlayers
      (show (0 : ℤ) ≤ ((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) * (t : ℤ) by positivity)
    have hup := mul_le_mul_of_nonneg_left hB1
      (show (0 : ℤ) ≤ 2 * ((q + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) * (t : ℤ) * (t : ℤ) by positivity)
    have hsq : (0 : ℤ) ≤ 2 * (((q + 1 : ℕ) : ℤ) * (t : ℤ) * (e : ℤ) - ((q + 2 : ℕ) : ℤ) * (k : ℤ)) ^ 2 := by
      positivity
    linarith only [hdebt, harea, hup, hp1Z, hsq]
  · -- Case 2: `Cnat ≤ H` (`e ≤ q + 1`)!
    have hlayers := htail_lb z hz1 hzk
    have hp2Z : ((q + 1 : ℕ) : ℤ) * (z : ℤ) * ((z : ℤ) - 1) * ((q + 2 : ℕ) : ℤ) +
        2 * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * (3 * (q : ℤ) + (k : ℤ) + 2) <
        2 * ((q + 1 : ℕ) : ℤ) * (z : ℤ) * (Cnat : ℤ) := by
      have hcast : (((q + 1) * z * (z - 1) * (q + 2) + 2 * (q + 2) * k * (3 * q + k + 2) : ℕ) : ℤ) <
          ((2 * (q + 1) * z * Cnat : ℕ) : ℤ) := Nat.cast_lt.mpr hp2
      push_cast [Nat.cast_sub hz1] at hcast ⊢; linarith only [hcast]
    have harea := mul_le_mul_of_nonneg_left hlayers (show (0 : ℤ) ≤ ((q + 1 : ℕ) : ℤ) by positivity)
    have hup := mul_le_mul_of_nonneg_left hC (show (0 : ℤ) ≤ 2 * ((q + 1 : ℕ) : ℤ) * (z : ℤ) by positivity)
    have hecap : 2 * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * ((q : ℤ) + (k : ℤ) + 2 * (e : ℤ)) ≤
        2 * ((q + 2 : ℕ) : ℤ) * (k : ℤ) * (3 * (q : ℤ) + (k : ℤ) + 2) := by
      have heZ : (e : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast he
      exact mul_le_mul_of_nonneg_left (by linarith only [heZ]) (by positivity)
    linarith only [hS_upper, harea, hup, hecap, hp2Z]

/-- Exact 4-way residue certificate (`q = 4v + 395, 396, 397, 398`) for universal 1-piece
`(d = q / 4 + 1, t = 24, z = 18)` at `kmax = q / 2 - 1`! -/
private theorem rootStratQ2_moments_ge_395 {q : ℕ} (hq : 395 ≤ q) :
    let d := q / 4 + 1
    let kmax := q / 2 - 1
    2 * (q + 2) ≤ d * (q - kmax - d) - (q + 3) ∧
    2 * (q + 2) ≤ d * (q - kmax - d) - 3 ∧
    2 * (q + 2) ≤ d * (q - kmax) - d - 2 * q - 9 ∧
    (q + 1) * 24 * 23 * (q + 2) + 2 * (q + 2) * kmax * (q + kmax) <
      2 * (q + 1) * 24 * (d * (q - kmax - d) - (q + 3)) ∧
    (q + 1) * (q + 1) * 24 * 24 * 23 * (q + 2) +
        2 * (q + 1) * 24 * (q + 2) * kmax * (q + kmax) + 2 * (q + 2) * (q + 2) * kmax * kmax <
      2 * (q + 1) * (q + 1) * 24 * 24 * (d * (q - kmax - d) - 3) ∧
    (q + 1) * 18 * 17 * (q + 2) + 2 * (q + 2) * kmax * (3 * q + kmax + 2) <
      2 * (q + 1) * 18 * (d * (q - kmax) - d - 2 * q - 9) := by
  intro d kmax
  let v := (q - 395) / 4
  have hcases : q = 4 * v + 395 ∨ q = 4 * v + 396 ∨ q = 4 * v + 397 ∨ q = 4 * v + 398 := by
    dsimp only [v]; omega
  rcases hcases with hq' | hq' | hq' | hq'
  · have hd : d = v + 99 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 196 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 199 := by omega
    have hqkd : q - kmax - d = v + 100 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB0 : (v + 99) * (v + 100) - (4 * v + 395 + 3) = v * v + 195 * v + 9502 := by
      have : (v + 99) * (v + 100) = (v * v + 195 * v + 9502) + (4 * v + 395 + 3) := by ring
      omega
    have hB1 : (v + 99) * (v + 100) - 3 = v * v + 199 * v + 9897 := by
      have : (v + 99) * (v + 100) = (v * v + 199 * v + 9897) + 3 := by ring
      omega
    have hC : (v + 99) * (2 * v + 199) - (v + 99) - 2 * (4 * v + 395) - 9 = 2 * v * v + 388 * v + 18803 := by
      rw [show (v + 99) * (2 * v + 199) = (((2 * v * v + 388 * v + 18803) + 9) + 2 * (4 * v + 395)) + (v + 99) by ring]
      simp only [Nat.add_sub_cancel]
    rw [hB0, hB1, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      ?_, ?_, ?_⟩
    · have hid : 2 * (4 * v + 395 + 1) * 24 * (v * v + 195 * v + 9502) =
          (4 * v + 395 + 1) * 24 * 23 * (4 * v + 395 + 2) +
          2 * (4 * v + 395 + 2) * (2 * v + 196) * (4 * v + 395 + (2 * v + 196)) +
          (96 * v ^ 3 + 19224 * v ^ 2 + 981060 * v + 1859208) := by ring
      omega
    · have hid : 2 * (4 * v + 395 + 1) * (4 * v + 395 + 1) * 24 * 24 * (v * v + 199 * v + 9897) =
          (4 * v + 395 + 1) * (4 * v + 395 + 1) * 24 * 24 * 23 * (4 * v + 395 + 2) +
          2 * (4 * v + 395 + 1) * 24 * (4 * v + 395 + 2) * (2 * v + 196) * (4 * v + 395 + (2 * v + 196)) +
          2 * (4 * v + 395 + 2) * (4 * v + 395 + 2) * (2 * v + 196) * (2 * v + 196) +
          (9088 * v ^ 4 + 2781120 * v ^ 3 + 291295288 * v ^ 2 + 11175503712 * v + 76918050784) := by ring
      omega
    · have hid : 2 * (4 * v + 395 + 1) * 18 * (2 * v * v + 388 * v + 18803) =
          (4 * v + 395 + 1) * 18 * 17 * (4 * v + 395 + 2) +
          2 * (4 * v + 395 + 2) * (2 * v + 196) * (3 * (4 * v + 395) + (2 * v + 196) + 2) +
          (64 * v ^ 3 + 13176 * v ^ 2 + 724844 * v + 4720704) := by ring
      omega
  · have hd : d = v + 100 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 197 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 199 := by omega
    have hqkd : q - kmax - d = v + 99 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB0 : (v + 100) * (v + 99) - (4 * v + 396 + 3) = v * v + 195 * v + 9501 := by
      have : (v + 100) * (v + 99) = (v * v + 195 * v + 9501) + (4 * v + 396 + 3) := by ring
      omega
    have hB1 : (v + 100) * (v + 99) - 3 = v * v + 199 * v + 9897 := by
      have : (v + 100) * (v + 99) = (v * v + 199 * v + 9897) + 3 := by ring
      omega
    have hC : (v + 100) * (2 * v + 199) - (v + 100) - 2 * (4 * v + 396) - 9 = 2 * v * v + 390 * v + 18999 := by
      rw [show (v + 100) * (2 * v + 199) = (((2 * v * v + 390 * v + 18999) + 9) + 2 * (4 * v + 396)) + (v + 100) by ring]
      simp only [Nat.add_sub_cancel]
    rw [hB0, hB1, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      ?_, ?_, ?_⟩
    · have hid : 2 * (4 * v + 396 + 1) * 24 * (v * v + 195 * v + 9501) =
          (4 * v + 396 + 1) * 24 * 23 * (4 * v + 396 + 2) +
          2 * (4 * v + 396 + 2) * (2 * v + 197) * (4 * v + 396 + (2 * v + 197)) +
          (96 * v ^ 3 + 19168 * v ^ 2 + 965256 * v + 842228) := by ring
      omega
    · have hid : 2 * (4 * v + 396 + 1) * (4 * v + 396 + 1) * 24 * 24 * (v * v + 199 * v + 9897) =
          (4 * v + 396 + 1) * (4 * v + 396 + 1) * 24 * 24 * 23 * (4 * v + 396 + 2) +
          2 * (4 * v + 396 + 1) * 24 * (4 * v + 396 + 2) * (2 * v + 197) * (4 * v + 396 + (2 * v + 197)) +
          2 * (4 * v + 396 + 2) * (4 * v + 396 + 2) * (2 * v + 197) * (2 * v + 197) +
          (9088 * v ^ 4 + 2777856 * v ^ 3 + 289704256 * v ^ 2 + 10956160704 * v + 67629711640) := by ring
      omega
    · have hid : 2 * (4 * v + 396 + 1) * 18 * (2 * v * v + 390 * v + 18999) =
          (4 * v + 396 + 1) * 18 * 17 * (4 * v + 396 + 2) +
          2 * (4 * v + 396 + 2) * (2 * v + 197) * (3 * (4 * v + 396) + (2 * v + 197) + 2) +
          (64 * v ^ 3 + 13304 * v ^ 2 + 747272 * v + 5685628) := by ring
      omega
  · have hd : d = v + 100 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 197 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 200 := by omega
    have hqkd : q - kmax - d = v + 100 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB0 : (v + 100) * (v + 100) - (4 * v + 397 + 3) = v * v + 196 * v + 9600 := by
      have : (v + 100) * (v + 100) = (v * v + 196 * v + 9600) + (4 * v + 397 + 3) := by ring
      omega
    have hB1 : (v + 100) * (v + 100) - 3 = v * v + 200 * v + 9997 := by
      have : (v + 100) * (v + 100) = (v * v + 200 * v + 9997) + 3 := by ring
      omega
    have hC : (v + 100) * (2 * v + 200) - (v + 100) - 2 * (4 * v + 397) - 9 = 2 * v * v + 391 * v + 19097 := by
      rw [show (v + 100) * (2 * v + 200) = (((2 * v * v + 391 * v + 19097) + 9) + 2 * (4 * v + 397)) + (v + 100) by ring]
      simp only [Nat.add_sub_cancel]
    rw [hB0, hB1, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      ?_, ?_, ?_⟩
    · have hid : 2 * (4 * v + 397 + 1) * 24 * (v * v + 196 * v + 9600) =
          (4 * v + 397 + 1) * 24 * 23 * (4 * v + 397 + 2) +
          2 * (4 * v + 397 + 2) * (2 * v + 197) * (4 * v + 397 + (2 * v + 197)) +
          (96 * v ^ 3 + 19368 * v ^ 2 + 1000404 * v + 2359332) := by ring
      omega
    · have hid : 2 * (4 * v + 397 + 1) * (4 * v + 397 + 1) * 24 * 24 * (v * v + 200 * v + 9997) =
          (4 * v + 397 + 1) * (4 * v + 397 + 1) * 24 * 24 * 23 * (4 * v + 397 + 2) +
          2 * (4 * v + 397 + 1) * 24 * (4 * v + 397 + 2) * (2 * v + 197) * (4 * v + 397 + (2 * v + 197)) +
          2 * (4 * v + 397 + 2) * (4 * v + 397 + 2) * (2 * v + 197) * (2 * v + 197) +
          (9088 * v ^ 4 + 2799296 * v ^ 3 + 295485208 * v ^ 2 + 11469806376 * v + 82624595022) := by ring
      omega
    · have hid : 2 * (4 * v + 397 + 1) * 18 * (2 * v * v + 391 * v + 19097) =
          (4 * v + 397 + 1) * 18 * 17 * (4 * v + 397 + 2) +
          2 * (4 * v + 397 + 2) * (2 * v + 197) * (3 * (4 * v + 397) + (2 * v + 197) + 2) +
          (64 * v ^ 3 + 13416 * v ^ 2 + 766724 * v + 6512064) := by ring
      omega
  · have hd : d = v + 100 := by dsimp only [d]; omega
    have hk : kmax = 2 * v + 198 := by dsimp only [kmax]; omega
    have hqk : q - kmax = 2 * v + 200 := by omega
    have hqkd : q - kmax - d = v + 100 := by omega
    rw [hqkd, hqk, hd, hk, hq']
    have hB0 : (v + 100) * (v + 100) - (4 * v + 398 + 3) = v * v + 196 * v + 9599 := by
      have : (v + 100) * (v + 100) = (v * v + 196 * v + 9599) + (4 * v + 398 + 3) := by ring
      omega
    have hB1 : (v + 100) * (v + 100) - 3 = v * v + 200 * v + 9997 := by
      have : (v + 100) * (v + 100) = (v * v + 200 * v + 9997) + 3 := by ring
      omega
    have hC : (v + 100) * (2 * v + 200) - (v + 100) - 2 * (4 * v + 398) - 9 = 2 * v * v + 391 * v + 19095 := by
      rw [show (v + 100) * (2 * v + 200) = (((2 * v * v + 391 * v + 19095) + 9) + 2 * (4 * v + 398)) + (v + 100) by ring]
      simp only [Nat.add_sub_cancel]
    rw [hB0, hB1, hC]
    refine ⟨by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v], by nlinarith only [Nat.zero_le v],
      ?_, ?_, ?_⟩
    · have hid : 2 * (4 * v + 398 + 1) * 24 * (v * v + 196 * v + 9599) =
          (4 * v + 398 + 1) * 24 * 23 * (4 * v + 398 + 2) +
          2 * (4 * v + 398 + 2) * (2 * v + 198) * (4 * v + 398 + (2 * v + 198)) +
          (96 * v ^ 3 + 19312 * v ^ 2 + 984544 * v + 1334448) := by ring
      omega
    · have hid : 2 * (4 * v + 398 + 1) * (4 * v + 398 + 1) * 24 * 24 * (v * v + 200 * v + 9997) =
          (4 * v + 398 + 1) * (4 * v + 398 + 1) * 24 * 24 * 23 * (4 * v + 398 + 2) +
          2 * (4 * v + 398 + 1) * 24 * (4 * v + 398 + 2) * (2 * v + 198) * (4 * v + 398 + (2 * v + 198)) +
          2 * (4 * v + 398 + 2) * (4 * v + 398 + 2) * (2 * v + 198) * (2 * v + 198) +
          (9088 * v ^ 4 + 2796032 * v ^ 3 + 293889280 * v ^ 2 + 11248872192 * v + 73226415744) := by ring
      omega
    · have hid : 2 * (4 * v + 398 + 1) * 18 * (2 * v * v + 391 * v + 19095) =
          (4 * v + 398 + 1) * 18 * 17 * (4 * v + 398 + 2) +
          2 * (4 * v + 398 + 2) * (2 * v + 198) * (3 * (4 * v + 398) + (2 * v + 198) + 2) +
          (64 * v ^ 3 + 13256 * v ^ 2 + 731932 * v + 4633380) := by ring
      omega

set_option maxHeartbeats 600000 in
/-- **Root-Stratified Symbolic Layer Floor (`r = q + 2`, ALL `395 ≤ q`, ANY closed layer sequence
`L`, `shift ∈ {0, 1, 2}`):**
For every `1 ≤ s ≤ q / 2 + 1` (covering BOTH odd `b₂ = b + 1` AND even `b₂ = b + 1`!):
  `(q + 2) * s - shift - layerFan2Count D V q L s ≤ ((Icc 1 s).biUnion L).card`. -/
theorem rootStratQ2_floor_ge_395 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q shift : ℕ}
    (hq : 395 ≤ q) (free : QFree D V q)
    (reg : ∀ v ∈ V, (outN D V v).card = q + 2)
    (hshift : shift ≤ 2)
    (sub : ∀ i, 1 ≤ i → i ≤ q / 2 + 1 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ q / 2 + 1 → 1 ≤ j → j ≤ q / 2 + 1 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i < q / 2 + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (hL1 : q + 2 - shift ≤ (L 1).card)
    (hL12 : 2 * (q + 2) - shift - layerFan2Count D V q L 2 ≤ ((Icc 1 2).biUnion L).card) :
    ∀ s, 1 ≤ s → s ≤ q / 2 + 1 →
      (q + 2) * s - shift - layerFan2Count D V q L s ≤ ((Icc 1 s).biUnion L).card := by
  classical
  have hlow_pLin : ∀ v ∈ V, ∀ s, s ≤ q / 2 → pLin (q + 2) s ≤ (puncture D V v s).card := by
    intro v hv s hs
    rcases Nat.eq_zero_or_pos s with rfl | hs1
    · simp [pLin_zero]
    · have h := subdiag_lin_collar_floor_q2_ge_232 (by omega) free reg s hs1 (by omega) v hv
      unfold pLin; simp only [show s ≠ 0 by omega, ↓reduceIte, show q + 2 - 1 = q + 1 by omega]
      exact h
  have hL1ne : (L 1).Nonempty := card_pos.mp (by omega)
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro hs1 hsq
    by_cases hs2 : s ≤ 2
    · rcases (by omega : s = 1 ∨ s = 2) with rfl | rfl
      · rw [Icc_self, singleton_biUnion, Nat.mul_one, layerFan2Count_one, Nat.sub_zero]; exact hL1
      · rw [Nat.mul_comm (q + 2) 2]; exact hL12
    · obtain ⟨k, rfl⟩ : ∃ k, s = k + 2 := ⟨s - 2, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hIH : ∀ m, 1 ≤ m → m ≤ k + 1 →
          (q + 2) * m - shift - layerFan2Count D V q L m ≤ ((Icc 1 m).biUnion L).card :=
        fun m hm1 hmk => ih m (by omega) hm1 (by omega)
      have hS_step : ∀ m, 1 ≤ m → m ≤ k + 1 →
          ((Icc 1 (m + 1)).biUnion L).card = ((Icc 1 m).biUnion L).card + (L (m + 1)).card := by
        intro m hm1 hmk
        have heq : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext i; simp only [mem_Icc, mem_insert]; omega
        have hdisj_m : Disjoint (L (m + 1)) ((Icc 1 m).biUnion L) :=
          disjoint_right.mpr fun y hy hyN => by
            obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
            exact disjoint_left.mp (disj (m + 1) i (by omega) (by omega) (mem_Icc.mp hi).1
              (by have := (mem_Icc.mp hi).2; omega) (by have := (mem_Icc.mp hi).2; omega)) hyN hyi
        rw [heq, biUnion_insert, card_union_of_disjoint hdisj_m]; omega
      by_cases hfan : HasMinFan2 D V q (L (k + 1)) (L (k + 2))
      · -- Case A: `(L (k + 1), L (k + 2))` contains a minimal `Δ = 2` fan ⇒ `|L (k + 2)| = q + 1`, `fc` increments by `1`!
        have hfc : layerFan2Count D V q L (k + 2) = layerFan2Count D V q L (k + 1) + 1 :=
          layerFan2Count_succ_of_fan D V q L (s := k + 1) (by omega) hfan
        obtain ⟨_, _, hfan_is⟩ := hfan
        have hT := hfan_is.2.2.2.2.2.1
        have hprev := hIH (k + 1) (by omega) le_rfl
        have hstep : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
          hS_step (k + 1) (by omega) le_rfl
        have hmul : (q + 2) * (k + 2) = (q + 2) * (k + 1) + (q + 2) := by ring
        have hfc_le : layerFan2Count D V q L (k + 1) ≤ k := layerFan2Count_le_pred D V q L (k + 1)
        have hsub_le : shift + layerFan2Count D V q L (k + 1) ≤ (q + 2) * (k + 1) := by
          nlinarith only [hq, hshift, hfc_le]
        omega
      · -- Case B: `(L (k + 1), L (k + 2))` has NO minimal `Δ = 2` fan!
        by_cases hlowk : k < q / 4 - 1
        · -- Low-depth kill at `dL = q / 2`!
          set fc := layerFan2Count D V q L
          have hfc_k2 : fc (k + 2) = fc (k + 1) := layerFan2Count_succ_of_not_fan D V q L (by omega) hfan
          rw [hfc_k2]
          by_contra! hfail
          set dTop := if HasMinFan2 D V q (L k) (L (k + 1)) then 1 else 0
          have hdTop_le : dTop ≤ 1 := by dsimp only [dTop]; split_ifs <;> omega
          have hfc_top : fc (k + 1) = fc k + dTop := by
            dsimp only [dTop]
            by_cases hf : HasMinFan2 D V q (L k) (L (k + 1))
            · rw [ite_eq_left hf]; exact layerFan2Count_succ_of_fan D V q L hk1 hf
            · rw [ite_eq_right hf, add_zero]; exact layerFan2Count_succ_of_not_fan D V q L hk1 hf
          have hfc_k1_le : fc (k + 1) ≤ k := layerFan2Count_le_pred D V q L (k + 1)
          have hfc_k_le : fc k ≤ k := (layerFan2Count_le_pred D V q L k).trans (by omega)
          set U := (Icc 1 k).biUnion L
          set N := L (k + 1)
          have hIH_k1 := hIH (k + 1) (by omega) le_rfl
          have hIH_k : (q + 2) * k - shift - fc k ≤ U.card := hIH k hk1 (by omega)
          set e := ((Icc 1 (k + 1)).biUnion L).card - ((q + 2) * (k + 1) - shift - fc (k + 1))
          set x := U.card - ((q + 2) * k - shift - fc k)
          have hmul_k1 : (q + 2) * (k + 2) = (q + 2) * (k + 1) + (q + 2) := by ring
          have hmul_k : (q + 2) * (k + 1) = (q + 2) * k + (q + 2) := by ring
          have hsub_le_k1 : shift + fc (k + 1) ≤ (q + 2) * (k + 1) := by nlinarith only [hq, hshift, hfc_k1_le]
          have hsub_le_k : shift + fc k ≤ (q + 2) * k := by nlinarith only [hq, hshift, hk1, hfc_k_le]
          have hSk2 : ((Icc 1 (k + 2)).biUnion L).card = ((Icc 1 (k + 1)).biUnion L).card + (L (k + 2)).card :=
            hS_step (k + 1) (by omega) le_rfl
          have hSk1 : ((Icc 1 (k + 1)).biUnion L).card = U.card + N.card :=
            hS_step k hk1 (by omega)
          have he : e ≤ q + 1 := by omega
          have hshort : (L (k + 2)).card + e < q + 2 := by omega
          have hNcard : N.card + x = (q + 2 - dTop) + e := by omega
          have hNpos : 1 ≤ N.card := by
            by_contra h0
            have hN0 : N = ∅ := card_eq_zero.mp (by omega)
            have hUV : U ⊆ V := fun v hv => by
              obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
              exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
            have hdeg_U : ∀ v ∈ U, q ≤ (outN D U v).card := fun v hv => by
              have hsub : outN D V v ⊆ outN D U v := fun y hy => by
                obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
                obtain ⟨a, ha, hya⟩ := mem_biUnion.mp (stepL i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) v hvi hy)
                by_cases hak : a ≤ k
                · exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hya⟩, (mem_outN.mp hy).2⟩
                · have haeq : a = k + 1 := by have := (mem_Icc.mp hi).2; have := (mem_Icc.mp ha).2; omega
                  have hyN : y ∈ N := show y ∈ L (k + 1) from haeq ▸ hya
                  rw [hN0] at hyN; exact absurd hyN (notMem_empty y)
              have := reg v (hUV hv); have := card_le_card hsub; omega
            have hUne : U.Nonempty := hL1ne.mono (subset_biUnion_of_mem L (mem_Icc.mpr ⟨le_rfl, hk1⟩))
            have hbig := above_diagonal_all (q := q) (r := q) le_rfl D U hUne hdeg_U (free.mono_set hUV)
            have hUle : U.card ≤ (q + 2) * (k + 1) + e := by omega
            have hk2q : 2 * (k + 1) ≤ q := by omega
            nlinarith only [hbig, hUle, he, hk2q, hq]
          have hN2q3 : N.card ≤ 2 * q + 3 := by omega
          have hnq : N.card ≤ q * q := by nlinarith only [hN2q3, hq]
          have hsafe_or : (N.card - 1) / q ≤ e ∨ (e = 0 ∧ N.card ≤ q + 2) := by
            by_cases he0 : e = 0
            · right; exact ⟨he0, by omega⟩
            · left
              by_cases he1 : e = 1
              · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
              · by_cases he2 : e = 2
                · have : (N.card - 1) / q < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
                · have : (N.card - 1) / q < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega); omega
          set dL := q / 2
          have hdL_ge : 197 ≤ dL := by dsimp only [dL]; omega
          have hq_le : q ≤ 2 * dL + 1 := by dsimp only [dL]; omega
          have hbill_le : x + billQ2 q e N.card dL ≤ dL * dL + (q + 2) := by
            have hZ : ((x + billQ2 q e N.card dL : ℕ) : ℤ) ≤ ((dL * dL + (q + 2) : ℕ) : ℤ) := by
              rcases Nat.eq_zero_or_pos e with he0 | hepos
              · have hb0 := billQ2_rootStrat_e0_le (d := dL) (by omega) hdTop_le
                  (by rw [he0, Nat.add_zero] at hNcard; exact hNcard)
                have hmax_le : dL + 2 * q + 8 ≤ dL * dL + (q + 2) := by nlinarith only [hdL_ge, hq_le]
                rw [max_eq_left hmax_le] at hb0
                rw [he0]; push_cast at hb0 ⊢; linarith only [hb0]
              · have hb1 := billQ2_rootStrat_epos_le (d := dL) (by omega) (by omega) (by dsimp only [dL]; omega)
                  hepos he hdTop_le hNcard hNpos
                by_cases hm : dL + 2 * q + 8 ≤ dL * dL - e * e + 2
                · rw [max_eq_left hm] at hb1
                  by_cases hed : e ≤ dL
                  · have hsq : e * e ≤ dL * dL := Nat.mul_le_mul hed hed
                    have h1 : ((dL * dL - e * e + 2 : ℕ) : ℤ) = (dL : ℤ) * dL - (e : ℤ) * e + 2 := by
                      rw [Nat.cast_add, Nat.cast_sub hsq]; push_cast; ring
                    rw [h1] at hb1
                    have h2 : (e : ℤ) ≤ (e : ℤ) * e := by nlinarith only [Nat.zero_le e]
                    have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
                    push_cast; linarith only [hb1, h2, hq0]
                  · have : dL * dL - e * e = 0 := Nat.sub_eq_zero_of_le (Nat.mul_le_mul (by omega) (by omega))
                    omega
                · rw [max_eq_right (by omega)] at hb1
                  have heZ : (e : ℤ) ≤ (q : ℤ) + 1 := by exact_mod_cast he
                  have hqZ : (q : ℤ) ≤ 2 * (dL : ℤ) + 1 := by exact_mod_cast hq_le
                  have hdLZ : (197 : ℤ) ≤ (dL : ℤ) := by exact_mod_cast hdL_ge
                  push_cast at hb1 ⊢; nlinarith only [hb1, heZ, hqZ, hdLZ]
            exact_mod_cast hZ
          have hbud : U.card + billQ2 q e N.card dL ≤ q * dL := by
            have hk_le : k ≤ q / 4 - 2 := by omega
            have hU_le : U.card ≤ (q + 2) * (q / 4 - 2) + x := by
              have := Nat.mul_le_mul_left (q + 2) hk_le; omega
            have hq4_ok : (q + 2) * (q / 4 - 2) + (dL * dL + (q + 2)) ≤ q * dL := by
              dsimp only [dL]
              let v := (q - 395) / 4
              have hcases : q = 4 * v + 395 ∨ q = 4 * v + 396 ∨ q = 4 * v + 397 ∨ q = 4 * v + 398 := by
                dsimp only [v]; omega
              rcases hcases with hq' | hq' | hq' | hq'
              · rw [show q / 4 - 2 = v + 96 by omega, show q / 2 = 2 * v + 197 by omega, hq']
                rw [show (4 * v + 395) * (2 * v + 197) =
                    (4 * v + 395 + 2) * (v + 96) + ((2 * v + 197) * (2 * v + 197) + (4 * v + 395 + 2)) +
                    (5 * v + 497) by ring]
                exact Nat.le_add_right _ _
              · rw [show q / 4 - 2 = v + 97 by omega, show q / 2 = 2 * v + 198 by omega, hq']
                rw [show (4 * v + 396) * (2 * v + 198) =
                    (4 * v + 396 + 2) * (v + 97) + ((2 * v + 198) * (2 * v + 198) + (4 * v + 396 + 2)) +
                    (2 * v + 200) by ring]
                exact Nat.le_add_right _ _
              · rw [show q / 4 - 2 = v + 97 by omega, show q / 2 = 2 * v + 198 by omega, hq']
                rw [show (4 * v + 397) * (2 * v + 198) =
                    (4 * v + 397 + 2) * (v + 97) + ((2 * v + 198) * (2 * v + 198) + (4 * v + 397 + 2)) +
                    (3 * v + 300) by ring]
                exact Nat.le_add_right _ _
              · rw [show q / 4 - 2 = v + 97 by omega, show q / 2 = 2 * v + 199 by omega, hq']
                rw [show (4 * v + 398) * (2 * v + 199) =
                    (4 * v + 398 + 2) * (v + 97) + ((2 * v + 199) * (2 * v + 199) + (4 * v + 398 + 2)) +
                    (4 * v + 401) by ring]
                exact Nat.le_add_right _ _
            omega
          have hcontra := low_depth_noMinFan2_layer_step free (by omega) hk1
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
            (fun i hi1 hik => stepL i hi1 (by omega)) (fun v hv => (reg v hv).ge) hfan
            (by dsimp only [dL]; omega) (by dsimp only [dL]; omega) hNpos hnq hsafe_or hbud
          omega
        · -- High-depth `RelV` kill with `d = q / 4 + 1`, `t = 24`, `z = 18`!
          set d := q / 4 + 1
          set kmax := q / 2 - 1
          obtain ⟨hB0, hB1, hC, hm0, hm1, hm2⟩ := rootStratQ2_moments_ge_395 hq
          have hkm : k ≤ kmax := by dsimp only [kmax]; omega
          have hB0_k : d * (q - kmax - d) - (q + 3) ≤ d * (q - k - d) - (q + 3) :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_left d (by omega)) (q + 3)
          have hB1_k : d * (q - kmax - d) - 3 ≤ d * (q - k - d) - 3 :=
            Nat.sub_le_sub_right (Nat.mul_le_mul_left d (by omega)) 3
          have hC_k : d * (q - kmax) - d - 2 * q - 9 ≤ d * (q - k) - d - 2 * q - 9 :=
            Nat.sub_le_sub_right (Nat.sub_le_sub_right (Nat.sub_le_sub_right
              (Nat.mul_le_mul_left d (by omega)) d) (2 * q)) 9
          have hk_sum_le : k * (q + k) ≤ kmax * (q + kmax) := Nat.mul_le_mul hkm (by omega)
          have hp0_k : (q + 1) * 24 * 23 * (q + 2) + 2 * (q + 2) * k * (q + k) <
              2 * (q + 1) * 24 * (d * (q - k - d) - (q + 3)) := by
            have h1 : 2 * (q + 2) * k * (q + k) ≤ 2 * (q + 2) * kmax * (q + kmax) := by
              rw [mul_assoc (2 * (q + 2)), mul_assoc (2 * (q + 2))]
              exact Nat.mul_le_mul_left _ hk_sum_le
            have h2 := Nat.mul_le_mul_left (2 * (q + 1) * 24) hB0_k
            dsimp only [d, kmax] at h1 h2 ⊢; omega
          have hp1_k : (q + 1) * (q + 1) * 24 * 24 * 23 * (q + 2) +
              2 * (q + 1) * 24 * (q + 2) * k * (q + k) + 2 * (q + 2) * (q + 2) * k * k <
              2 * (q + 1) * (q + 1) * 24 * 24 * (d * (q - k - d) - 3) := by
            have h1 : 2 * (q + 1) * 24 * (q + 2) * k * (q + k) ≤
                2 * (q + 1) * 24 * (q + 2) * kmax * (q + kmax) := by
              rw [mul_assoc (2 * (q + 1) * 24 * (q + 2)), mul_assoc (2 * (q + 1) * 24 * (q + 2))]
              exact Nat.mul_le_mul_left _ hk_sum_le
            have h2 : 2 * (q + 2) * (q + 2) * k * k ≤ 2 * (q + 2) * (q + 2) * kmax * kmax := by
              have : k * k ≤ kmax * kmax := Nat.mul_le_mul hkm hkm
              rw [mul_assoc (2 * (q + 2) * (q + 2)), mul_assoc (2 * (q + 2) * (q + 2))]
              exact Nat.mul_le_mul_left _ this
            have h3 := Nat.mul_le_mul_left (2 * (q + 1) * (q + 1) * 24 * 24) hB1_k
            dsimp only [d, kmax] at h1 h2 h3 ⊢; omega
          have hp2_k : (q + 1) * 18 * 17 * (q + 2) + 2 * (q + 2) * k * (3 * q + k + 2) <
              2 * (q + 1) * 18 * (d * (q - k) - d - 2 * q - 9) := by
            have h1 : 2 * (q + 2) * k * (3 * q + k + 2) ≤ 2 * (q + 2) * kmax * (3 * q + kmax + 2) := by
              rw [mul_assoc (2 * (q + 2)), mul_assoc (2 * (q + 2))]
              exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hkm (by omega))
            have h2 := Nat.mul_le_mul_left (2 * (q + 1) * 18) hC_k
            dsimp only [d, kmax] at h1 h2 ⊢; omega
          exact rootStratQ2_step_of_params (d := d) (t := 24) (z := 18) (by omega) free reg
            (by omega) (by omega) hshift
            (fun i hi1 hik => sub i hi1 (by omega))
            (fun i j hi1 hik hj1 hjk hne => disj i j hi1 (by omega) hj1 (by omega) hne)
            (fun i hi1 hik => stepL i hi1 (by omega))
            (fun v hv s hs => hlow_pLin v hv s (by omega)) hIH hL1ne hfan
            (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega) (by dsimp only [d]; omega)
            (by decide) (by omega) (by decide) (by omega)
            (hB0.trans hB0_k) (hB1.trans hB1_k) (hC.trans hC_k) hp0_k hp1_k hp2_k

end LeanCH.Subdiagonal

/-- info: 'LeanCH.Subdiagonal.rootStratQ2_floor_ge_395' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Subdiagonal.rootStratQ2_floor_ge_395

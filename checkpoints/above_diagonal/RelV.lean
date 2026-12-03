import checkpoints.subdiagonal.RetainedJump

/-!
# Unified `RelV` + `t + 1` Free-Jump Budget Engine (`checkpoints/above_diagonal/RelV.lean`)

Proves the unified double-counting budget for the `V`-reach relation
`RelV D V b y x := y ≠ x ∧ ∃ m ≤ b, Walk D V y x m` on ANY pairwise-disjoint closed layer
sequence `L 1, …, L k` with outer shells `N = L (k + 1)` and `T = L (k + 2)`:

1. `closed_layer_relV_sum`: master `ℤ`-inequality combining:
   - the `+(loss + 1)` boost on `outR_V(y)` for all `t ≤ b - 2` (`t + 2 ≤ b`),
   - disjointness of `inR_V(z)`, `{z}`, and `outR_V(z)` (`2 * b ≤ q`),
   - disjointness of `inR_V(z).image eMap`, `{eMap z}`, and `puncture F Uc (eMap z) (q - b)` via
     `proj_walk` on the `d`-deficiency completion `(F, Uc)`,
   - the `t + 1` free jump `jumpGain = r + h - N.card` via `dpMonotoneT1_sound`,
   - and universal `fRelVZ(j + 1) ≤ fRelVZ(j) + 2 * r` step monotonicity (no runtime check!).
2. `rampV3_budget` / `rampV3_close`: exact `c = 0` Abel-summation corollary for `puncture D V u k`.
3. `utail_rampV3_budget` / `utail_rampV3_close`: exact `c = 1` Abel-summation corollary for the
   shaved suffix `U_tail` (`|L' 1| = r - 1`, `x = 0`).
4. `checkFastEBkRelV_sound`: `O(k)` pure-`ℕ` interval soundness theorem closing an entire range
   `e ∈ [eLo, eHi]` and all `N ≤ r + e` at `b = k` in one check.
-/

set_option linter.style.longLine false

namespace LeanCH.AboveDiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3

/-! ### 1. `RelV` Relation, Double Counting, and Helper Definitions -/

/-- Reachability inside the host `(D, V)` within at most `b` steps between distinct vertices. -/
def RelV (D : CH.Digraph) (V : Finset ℕ) (b y x : ℕ) : Prop :=
  y ≠ x ∧ ∃ m, m ≤ b ∧ Walk D V y x m

theorem relV_irrefl {D : CH.Digraph} {V : Finset ℕ} {b x : ℕ} : ¬ RelV D V b x x :=
  fun h => h.1 rfl

theorem relV_walk_pos {D : CH.Digraph} {V : Finset ℕ} {b y x : ℕ} (h : RelV D V b y x) :
    ∃ m, 1 ≤ m ∧ m ≤ b ∧ Walk D V y x m := by
  obtain ⟨hne, m, hmb, w⟩ := h
  cases m with
  | zero => cases w; exact (hne rfl).elim
  | succ m => exact ⟨m + 1, by omega, hmb, w⟩

theorem relV_asymm {D : CH.Digraph} {V : Finset ℕ} {q b y x : ℕ}
    (free : QFree D V q) (hb : 2 * b ≤ q) (h1 : RelV D V b y x) (h2 : RelV D V b x y) : False := by
  obtain ⟨m1, hm1, hm1b, w1⟩ := relV_walk_pos h1
  obtain ⟨m2, hm2, hm2b, w2⟩ := relV_walk_pos h2
  exact free y (m1 + m2) (by omega) (by omega) (w1.append w2)

theorem sum_outR_eq_sum_inR {U : Finset ℕ} (R : ℕ → ℕ → Prop) [DecidableRel R] :
    ∑ y ∈ U, (U.filter (fun x => R y x)).card = ∑ x ∈ U, (U.filter (fun y => R y x)).card := by
  have h1 (y : ℕ) : (U.filter (fun x => R y x)).card = ∑ x ∈ U, if R y x then 1 else 0 := by
    rw [card_filter]
  have h2 (x : ℕ) : (U.filter (fun y => R y x)).card = ∑ y ∈ U, if R y x then 1 else 0 := by
    rw [card_filter]
  calc ∑ y ∈ U, (U.filter (fun x => R y x)).card
      = ∑ y ∈ U, ∑ x ∈ U, if R y x then 1 else 0 := sum_congr rfl fun y _ => h1 y
    _ = ∑ x ∈ U, ∑ y ∈ U, if R y x then 1 else 0 := sum_comm
    _ = ∑ x ∈ U, (U.filter (fun y => R y x)).card := sum_congr rfl fun x _ => (h2 x).symm

/-- Deficiency completion bill `|Uc| - |U|` for retaining `h = max 1 (N + d - r)` vertices of `N`. -/
def billN (q r loss nCard d : ℕ) : ℕ :=
  let h := max 1 (nCard + d - r)
  h + h * (d - (loss + 1)) + (nCard - q)

/-- Exact `outR_V` lower bound at layer `j ∈ 1..k` (`t = k - j`). -/
def ellRelV (r k b nCard loss j : ℕ) : ℕ :=
  let t := k - j
  if b ≤ t then r * b
  else if t = b - 1 then r * (t + 1) - nCard
  else r * (t + 1) + loss + 1 - nCard

/-- Net DP reach gain `dpMonotoneT1 - billN` at layer `j ∈ 1..k` for degree `d`. -/
def deltaAtD (q r k b nCard loss d j : ℕ) : ℕ :=
  dpMonotoneT1 q r d (q - b) d (k - j) - billN q r loss nCard d

/-- Maximum net DP reach gain across a list of auxiliary degrees `ds`. -/
def deltaMaxList (q r k b nCard loss : ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaAtD q r k b nCard loss d j)) 0

/-- Exact `ℤ`-valued layer surplus `fRelVZ(j) = max(ell, deltaMax) + ell - 2 * ell_old`. -/
def fRelVZ (q r k b nCard loss : ℕ) (ds : List ℕ) (j : ℕ) : ℤ :=
  let ell := ellRelV r k b nCard loss j
  let dm := deltaMaxList q r k b nCard loss ds j
  ((max ell dm + ell : ℕ) : ℤ) - 2 * (((r * (k - j + 1) : ℕ) : ℤ) - (nCard : ℤ))

/-! ### 2. Monotonicity of `dpMonotoneT1`, `ellRelV`, `deltaMaxList`, and Universal `2r`-Step Bound -/

theorem dpMonotoneT1_mono_t (q r d a jg : ℕ) :
    ∀ {t1 t2 : ℕ}, t1 ≤ t2 → dpMonotoneT1 q r d a jg t1 ≤ dpMonotoneT1 q r d a jg t2 := by
  intro t1 t2 hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem ellRelV_antitone_j {r k b nCard loss j : ℕ} (hloss : loss + 1 ≤ r) (hj : j + 1 ≤ k) :
    ellRelV r k b nCard loss (j + 1) ≤ ellRelV r k b nCard loss j := by
  unfold ellRelV
  set t1 := k - (j + 1)
  set t2 := k - j
  have ht : t2 = t1 + 1 := by omega
  have hmul : r * (t1 + 1 + 1) = r * (t1 + 1) + r := by rw [Nat.mul_succ]
  rw [ht]; dsimp only
  split_ifs <;> try omega
  have : t1 + 1 = b := by omega
  rw [this]; omega

theorem deltaAtD_antitone_j {q r k b nCard loss d j : ℕ} (hj : j + 1 ≤ k) :
    deltaAtD q r k b nCard loss d (j + 1) ≤ deltaAtD q r k b nCard loss d j := by
  unfold deltaAtD
  exact Nat.sub_le_sub_right (dpMonotoneT1_mono_t q r d (q - b) _ (by omega)) _

theorem deltaMaxList_antitone_j {q r k b nCard loss : ℕ} {ds : List ℕ} {j : ℕ} (hj : j + 1 ≤ k) :
    deltaMaxList q r k b nCard loss ds (j + 1) ≤ deltaMaxList q r k b nCard loss ds j := by
  unfold deltaMaxList
  suffices ∀ (a1 a2 : ℕ) (l : List ℕ), a1 ≤ a2 →
      l.foldl (fun acc d => max acc (deltaAtD q r k b nCard loss d (j + 1))) a1 ≤
      l.foldl (fun acc d => max acc (deltaAtD q r k b nCard loss d j)) a2 from
    this 0 0 ds le_rfl
  intro a1 a2 l
  induction l generalizing a1 a2 with
  | nil => intro h; exact h
  | cons d rest ih =>
    intro h
    simp only [List.foldl_cons]
    exact ih _ _ (max_le_max h (deltaAtD_antitone_j hj))

/-- **Universal `2r`-step bound:** for ALL `1 ≤ b ≤ k`, ALL `ds`, ALL `nCard`, and `loss < r`,
`fRelVZ(j + 1) ≤ fRelVZ(j) + 2 * r` holds unconditionally! -/
theorem fRelVZ_step_le {q r k b nCard loss : ℕ} {ds : List ℕ} {j : ℕ}
    (hloss : loss + 1 ≤ r) (hj : j + 1 ≤ k) :
    fRelVZ q r k b nCard loss ds (j + 1) ≤ fRelVZ q r k b nCard loss ds j + 2 * (r : ℤ) := by
  unfold fRelVZ
  have he := ellRelV_antitone_j (r := r) (k := k) (b := b) (nCard := nCard) (loss := loss) hloss hj
  have hd := deltaMaxList_antitone_j (q := q) (r := r) (k := k) (b := b) (nCard := nCard)
    (loss := loss) (ds := ds) hj
  have hm : max (ellRelV r k b nCard loss (j + 1)) (deltaMaxList q r k b nCard loss ds (j + 1)) ≤
      max (ellRelV r k b nCard loss j) (deltaMaxList q r k b nCard loss ds j) :=
    max_le_max he hd
  have hmul : r * (k - j + 1) = r * (k - (j + 1) + 1) + r := by
    rw [show k - j + 1 = (k - (j + 1) + 1) + 1 by omega, Nat.mul_succ]
  have h1 : ((max (ellRelV r k b nCard loss (j + 1)) (deltaMaxList q r k b nCard loss ds (j + 1)) +
      ellRelV r k b nCard loss (j + 1) : ℕ) : ℤ) ≤
      ((max (ellRelV r k b nCard loss j) (deltaMaxList q r k b nCard loss ds j) +
      ellRelV r k b nCard loss j : ℕ) : ℤ) := by exact_mod_cast Nat.add_le_add hm he
  have h2 : ((r * (k - j + 1) : ℕ) : ℤ) = ((r * (k - (j + 1) + 1) : ℕ) : ℤ) + (r : ℤ) := by
    exact_mod_cast hmul
  linarith

/-! ### 3. Layer-Walk Containment & Master `closed_layer_relV_sum` Theorem -/

private theorem walk_in_layers {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
      have hv1 : b ∈ (Icc 1 (i + 1)).biUnion L := stepL i hi1 (by omega) x hxi (mem_outN.mpr ⟨hv, hxv⟩)
      have hv2 : b ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv1
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      obtain ⟨hy, hw'⟩ := ih (j + 1) b y (by omega) (by omega) hv2 w'
      have hidx : j + 1 + m = j + (m + 1) := by omega
      rw [hidx] at hy
      refine ⟨hy, fun hle => ?_⟩
      have hv_in : b ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hw'' := hw' (by omega)
      rw [hidx] at hw''
      exact .step hv_in hxv hw''

/-- Walk whose first `m - 1` steps stay in `U` and whose endpoint lies in `U ∪ S` stays entirely in `U ∪ S`. -/
private theorem walk_into_US {D : CH.Digraph} {V U S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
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
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        have hvU : b ∈ U := by
          rw [hU]
          obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv2
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
        exact .step (mem_union_left _ hvU) hxv (ih (j := j + 1) (by omega) (by omega) hv2 hy w')

/-- **Master `RelV` Layer Budget Theorem:** holds uniformly for BOTH `puncture D V u k` AND
the shaved suffix `U_tail`! -/
theorem closed_layer_relV_sum_of_auxiliary_degrees {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (known : RetainedDegrees q ds) :
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) ≤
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
  -- Step 1: Lower bound on `outR_V(y)` for every `y ∈ L j` (`1 ≤ j ≤ k`)
  have houtR : ∀ j ∈ Icc 1 k, ∀ y ∈ L j,
      ellRelV r k b N.card loss j ≤ (U.filter (fun x => RelV D V b y x)).card := by
    intro j hj y hy
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hyV : y ∈ V := sub j hj1 (by omega) hy
    have hy_in : y ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hy⟩
    unfold ellRelV
    set t := k - j
    by_cases hbt : b ≤ t
    · simp only [hbt, ↓reduceIte]
      have hsub : puncture D V y b ⊆ U.filter (fun x => RelV D V b y x) := by
        intro x hx
        obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
        obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
        have hw := bfs_depth m x hxm
        have hmem := (walk_in_layers stepL m j y x hj1 (by omega) hy_in hw).1
        have hxU : x ∈ U := by
          obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
          exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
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
          have hmem := (walk_in_layers stepL m j y x hj1 (by omega) hy_in hw).1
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
          have hmem := (walk_in_layers stepL m j y x hj1 (by omega) hy_in hw).1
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
        have hmul : r * (t + 2) = r * (t + 1) + r := by rw [Nat.mul_succ]
        dsimp only [T] at hc2 hc3 hc4; omega
  -- Step 2: Upper bound `inR(z) + 1 + outR(z) ≤ |U|` from `2 * b ≤ q`
  have hinR_ell : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + ellRelV r k b N.card loss j ≤ U.card := by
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
  -- Step 3: Upper bound `inR(z) + 1 + deltaAtD d j ≤ |U|` for every `d ∈ ds`
  have hinR_d : ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 + deltaAtD q r k b N.card loss d j ≤ U.card := by
    intro d hd
    obtain ⟨hd2, hdr, hdh⟩ := hds d hd
    let h := max 1 (N.card + d - r)
    obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget (U := U) (N := N) (T := T)
      (d := d) (h := h) (loss := loss) free (by omega) hNV hUN hclosedU hclosedN
      (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz))
      nq hdh (by dsimp only [h]; omega) safe (by omega) short
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billN q r loss N.card d := by
      dsimp only [billN, h] at hcost ⊢; omega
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
    let jg := d
    -- (a) `pref`: for `s ≤ min t a`, `r * s ≤ |puncture F Uc (eMap z) s|`
    have hpref : ∀ s ≤ min t a, r * s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨_, hwkU⟩ := walk_in_layers stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono (by
            intro u hu; obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩))
        have hwF : Walk F Uc (eMap z) (eMap w) m := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ (by
            have hm' := (walk_in_layers stepL m j z w hj1 (by omega) hz_in hwk).1
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hm'
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    -- (b) `hjump`: `t + 1 ≤ a → t * r + jg ≤ |puncture F Uc (eMap z) (t + 1)|`
    have hjump : t + 1 ≤ a → t * r + jg ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hta
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US (L := L) (k := k) rfl stepL hj1 (by omega) hz_in hwUS hwk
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
      have hmul : r * (t + 1) = t * r + r := by rw [Nat.mul_succ, Nat.mul_comm]
      have hge_d : d ≤ r + h - N.card := by dsimp only [h]; omega
      dsimp only [jg]; omega
    have hdp := dpMonotone_of_retained_jump hFfree hez hFdeg hpref hjump hd2 hdr.le
      (known d hd).1 (known d hd).2 (by dsimp only [a]; omega)
    -- (c) Disjointness of `inR.image eMap`, `{eMap z}`, and `puncture F Uc (eMap z) a` inside `Uc`
    let inR := U.filter (fun y => RelV D V b y z)
    let P := puncture F Uc (eMap z) a
    have hdisj_inP : Disjoint (inR.image eMap) P := by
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
    have hsub_Uc : insert (eMap z) (inR.image eMap ∪ P) ⊆ Uc := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hez
      · rcases mem_union.mp hx' with h1 | h2
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
          exact heMem w (mem_union_left _ (mem_filter.mp hw).1)
        · exact puncture_sub hez h2
    have hcard := card_le_card hsub_Uc
    rw [card_insert_of_notMem (by simp [P, hnotin_in, root_not_mem_puncture]),
      card_union_of_disjoint hdisj_inP, card_image_of_injective _ heInj] at hcard
    have hbase0 : inR.card + 1 ≤ U.card := by
      have hsub0 : insert z inR ⊆ U := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact hzU
        · exact (mem_filter.mp hx').1
      have hc0 := card_le_card hsub0
      rw [card_insert_of_notMem (by simp [inR, relV_irrefl])] at hc0
      omega
    dsimp only [deltaAtD, h, a, t, jg, inR, P] at hdp hcard hbase0 ⊢
    omega
  -- Step 4: Fold `hinR_d` across `ds` to get `inR(z) + 1 + deltaMaxList ≤ |U|`
  have hinR_max : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V b y z)).card + 1 +
        deltaMaxList q r k b N.card loss ds j ≤ U.card := by
    intro j hj z hz
    have hfold : ∀ (l : List ℕ) (acc : ℕ),
        (∀ d ∈ l, (U.filter (fun y => RelV D V b y z)).card + 1 +
          deltaAtD q r k b N.card loss d j ≤ U.card) →
        (U.filter (fun y => RelV D V b y z)).card + 1 + acc ≤ U.card →
        (U.filter (fun y => RelV D V b y z)).card + 1 +
          l.foldl (fun a d => max a (deltaAtD q r k b N.card loss d j)) acc ≤ U.card := by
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
  -- Step 5: Combine and sum over `U = (Icc 1 k).biUnion L`!
  have hpoint : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) +
      ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) - 1 + ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    intro j hj z hz
    have h1 := hinR_ell j hj z hz
    have h2 := hinR_max j hj z hz
    have h3 := houtR j hj z hz
    have hmax : (U.filter (fun y => RelV D V b y z)).card + 1 +
        max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) ≤ U.card := by omega
    zify at hmax h3 ⊢; linarith
  have hpair : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun a ha b' hb hne =>
    disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne
  have hsum_eq : (∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ)) =
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    exact_mod_cast (sum_outR_eq_sum_inR (U := U) (RelV D V b)).symm
  have hsum_le :
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
        ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
          ellRelV r k b N.card loss j : ℕ) : ℤ)) +
      ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) +
      ∑ z ∈ U, ((U.filter (fun x => RelV D V b z x)).card : ℤ) := by
    have hL : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
        ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
          ellRelV r k b N.card loss j : ℕ) : ℤ) =
        ∑ j ∈ Icc 1 k, ∑ _z ∈ L j,
          ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
            ellRelV r k b N.card loss j : ℕ) : ℤ) := by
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

theorem closed_layer_relV_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (rq : r ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    let U := (Icc 1 k).biUnion L
    let N := L (k + 1)
    ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
  apply closed_layer_relV_sum_of_auxiliary_degrees free hk1 hb1 hbk h2b sub disj stepL deg low short nq safe hds
  intro d hd
  have dr := (hds d hd).2.1
  exact ⟨dr.trans_le rq, fun m hm md => hInd m hm (md.trans_lt dr)⟩

/-! ### 4. Exact Abel-Summation Identities (`c = 0` Standard & `c = 1` Shaved Suffix) -/

/-- Exact Abel summation on `Icc 1 k` for arbitrary `a g : ℕ → ℤ` with prefix sums `P j = ∑_{i=1}^j a i`:
`∑_{j=1}^k a j * g j = P k * g k + ∑_{j=1}^{k-1} P j * (g j - g (j + 1))`. -/
theorem abel_sum_Icc (a g : ℕ → ℤ) :
    ∀ k, 1 ≤ k →
      ∑ j ∈ Icc 1 k, a j * g j =
        (∑ i ∈ Icc 1 k, a i) * g k +
        ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, a i) * (g j - g (j + 1)) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega)
    rw [show m + 1 - 1 = m by omega] at h1
    have hL : ∑ j ∈ Icc 1 (m + 1 + 1), a j * g j =
        (∑ j ∈ Icc 1 (m + 1), a j * g j) + a (m + 2) * g (m + 2) :=
      sum_Icc_succ_top (by omega) (fun j => a j * g j)
    have hA : ∑ i ∈ Icc 1 (m + 1 + 1), a i = (∑ i ∈ Icc 1 (m + 1), a i) + a (m + 2) :=
      sum_Icc_succ_top (by omega) a
    have hB : ∑ j ∈ Icc 1 (m + 1), (∑ i ∈ Icc 1 j, a i) * (g j - g (j + 1)) =
        (∑ j ∈ Icc 1 m, (∑ i ∈ Icc 1 j, a i) * (g j - g (j + 1))) +
        (∑ i ∈ Icc 1 (m + 1), a i) * (g (m + 1) - g (m + 2)) :=
      sum_Icc_succ_top (by omega) (fun j => (∑ i ∈ Icc 1 j, a i) * (g j - g (j + 1)))
    rw [show m + 1 + 1 - 1 = m + 1 by omega, hL, h1, hA, hB]
    ring

/-- Sum of `1..k-1` in `ℤ`: `2 * ∑ j ∈ Icc 1 (k - 1), (j : ℤ) = k * (k - 1)`. -/
theorem two_mul_sum_Icc_id (k : ℕ) (hk : 1 ≤ k) :
    2 * (∑ j ∈ Icc 1 (k - 1), (j : ℤ)) = (k : ℤ) * ((k : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega)
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    push_cast at h1 ⊢; linarith

/-- Telescoping sum on `Icc 1 (k - 1)`: `∑_{j=1}^{k-1} (g j - g (j + 1)) = g 1 - g k`. -/
private theorem sum_Icc_sub_succ (g : ℕ → ℤ) (k : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Icc 1 (k - 1), (g j - g (j + 1)) = g 1 - g k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih (by omega)
    simp only [Nat.add_sub_cancel] at h1 ⊢
    rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), h1]; ring

/-- **Corollary 1 (`rampV3_budget`, `c = 0`):** Exact Abel-summation inequality for any standard
layer prefix `L 1..L k` with `r * j ≤ ∑_{i=1}^j |L i|` and `|U| = r*k + x`, `|U| + |N| = r*(k+1) + e`. -/
theorem rampV3_budget_of_auxiliary_degrees {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b e x loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → r * j ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = r * k + x)
    (hNcard : (L (k + 1)).card + x = r + e)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (known : RetainedDegrees q ds) :
    let N := L (k + 1)
    let f := fRelVZ q r k b N.card loss ds
    let X : ℕ → ℕ := fun j => ((Icc 1 j).biUnion L).card - r * j
    (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k +
      ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) ≤
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((N.card : ℤ) - r) * x := by
  classical
  intro N f X
  have hmain := closed_layer_relV_sum_of_auxiliary_degrees free hk1 hb1 hbk h2b sub disj stepL deg low
    short nq safe hds known
  dsimp only at hmain
  let U := (Icc 1 k).biUnion L
  have hpair (m : ℕ) (hm : m ≤ k) : Set.PairwiseDisjoint (Icc 1 m : Set ℕ) L :=
    fun a ha b' hb hne => disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne
  have hP (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      ∑ i ∈ Icc 1 j, ((L i).card : ℤ) = (r : ℤ) * j + (X j : ℤ) := by
    have hc : ((Icc 1 j).biUnion L).card = ∑ i ∈ Icc 1 j, (L i).card := card_biUnion (hpair j hjk)
    have hle := hpref j hj1 hjk
    have heq : ∑ i ∈ Icc 1 j, (L i).card = r * j + X j := by dsimp only [X]; omega
    exact_mod_cast heq
  have hPk : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) = (r : ℤ) * k + (x : ℤ) := by
    have hc : U.card = ∑ i ∈ Icc 1 k, (L i).card := card_biUnion (hpair k le_rfl)
    exact_mod_cast hc.symm.trans hUcard
  -- Rewrite LHS of `hmain` using `fRelVZ`!
  have hf_eq : ∀ j ∈ Icc 1 k,
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) =
      f j + 2 * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) := by
    intro j hj
    have hjk := (mem_Icc.mp hj).2
    dsimp only [f, fRelVZ]
    have hcast : ((r * (k - j + 1) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - j + 1) := by
      push_cast [Nat.cast_sub hjk]; ring
    linarith
  have hsplit : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) =
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * f j) +
      2 * (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hf_eq j hj]; ring
  rw [hsplit] at hmain
  -- Apply Abel summation to BOTH sums!
  have hAbel1 := abel_sum_Icc (fun i => ((L i).card : ℤ)) f k hk1
  have hAbel2 := abel_sum_Icc (fun i => ((L i).card : ℤ))
    (fun j => (r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) k hk1
  -- Evaluate `hAbel1` with `hP` and `hPk`:
  have hSum1 : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * f j =
      (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k +
      ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (f j - f (j + 1)) := by
    rw [hAbel1, hPk]
    have hr_abel := abel_sum_Icc (fun _ => (r : ℤ)) f k hk1
    have hconst (m : ℕ) : ∑ _i ∈ Icc 1 m, (r : ℤ) = (r : ℤ) * m := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [hconst k] at hr_abel
    have h1 : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) * (f j - f (j + 1)) =
        (∑ j ∈ Icc 1 (k - 1), (r : ℤ) * j * (f j - f (j + 1))) +
        ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (f j - f (j + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hP j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)]; ring
    have h2 : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, (r : ℤ)) * (f j - f (j + 1)) =
        ∑ j ∈ Icc 1 (k - 1), (r : ℤ) * j * (f j - f (j + 1)) :=
      sum_congr rfl fun j _ => by rw [hconst j]
    have h3 : ∑ j ∈ Icc 1 k, (r : ℤ) * f j = (r : ℤ) * ∑ j ∈ Icc 1 k, f j := (mul_sum _ _ _).symm
    rw [h1]; rw [h2, h3] at hr_abel; linarith
  -- Evaluate `hAbel2` with `hP`, `hPk`, and `two_mul_sum_Icc_id`:
  have hSum2 : 2 * (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ))) =
      2 * ((r : ℤ) * k + x) * ((r : ℤ) - N.card) +
      (r : ℤ) * (r : ℤ) * k * ((k : ℤ) - 1) +
      2 * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (X j : ℤ)) := by
    rw [hAbel2, hPk]
    have hdiff : ∀ j ∈ Icc 1 (k - 1),
        ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) -
        ((r : ℤ) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) - (N.card : ℤ)) = (r : ℤ) := by
      intro j _; push_cast; ring
    have hmid : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) *
        (((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) -
          ((r : ℤ) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) - (N.card : ℤ))) =
        (r : ℤ) * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (j : ℤ)) +
        (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (X j : ℤ)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hdiff j hj, hP j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)]; ring
    rw [hmid]
    have hid := two_mul_sum_Icc_id k hk1
    have hstep1 : 2 * ((r : ℤ) * (r : ℤ) * ∑ j ∈ Icc 1 (k - 1), (j : ℤ)) =
        (r : ℤ) * (r : ℤ) * (k * ((k : ℤ) - 1)) := by
      rw [← hid]; ring
    linarith
  have hXsum : ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) =
      2 * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (X j : ℤ)) +
      ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (f j - f (j + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  have hUZ : (U.card : ℤ) = (r : ℤ) * k + (x : ℤ) := by exact_mod_cast hUcard
  have hNZ : (N.card : ℤ) + (x : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
  rw [hSum1, hSum2, hUZ] at hmain
  rw [hXsum]
  nlinarith

theorem rampV3_budget {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b e x loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (rq : r ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → r * j ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = r * k + x)
    (hNcard : (L (k + 1)).card + x = r + e)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    let N := L (k + 1)
    let f := fRelVZ q r k b N.card loss ds
    let X : ℕ → ℕ := fun j => ((Icc 1 j).biUnion L).card - r * j
    (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k +
      ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) ≤
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((N.card : ℤ) - r) * x := by
  apply rampV3_budget_of_auxiliary_degrees free hk1 hb1 hbk h2b sub disj stepL deg low hpref hUcard hNcard short nq safe hds
  intro d hd
  have dr := (hds d hd).2.1
  exact ⟨dr.trans_le rq, fun m hm md => hInd m hm (md.trans_lt dr)⟩

/-- Dropping the nonnegative `∑ X_j * fee_j` term from `rampV3_budget` using `fRelVZ_step_le`! -/
theorem rampV3_close_of_auxiliary_degrees {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b e x loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → r * j ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = r * k + x)
    (hNcard : (L (k + 1)).card + x = r + e)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (known : RetainedDegrees q ds) :
    let N := L (k + 1)
    let f := fRelVZ q r k b N.card loss ds
    (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k ≤
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((N.card : ℤ) - r) * x := by
  have hb := rampV3_budget_of_auxiliary_degrees free hk1 hb1 hbk h2b sub disj stepL deg low hpref hUcard hNcard
    short nq safe hds known
  dsimp only at hb ⊢
  have hnonneg : (0 : ℤ) ≤ ∑ j ∈ Icc 1 (k - 1),
      ((((Icc 1 j).biUnion L).card - r * j : ℕ) : ℤ) *
        (2 * (r : ℤ) + fRelVZ q r k b (L (k + 1)).card loss ds j -
          fRelVZ q r k b (L (k + 1)).card loss ds (j + 1)) := by
    refine sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) ?_
    have hstep := fRelVZ_step_le (q := q) (r := r) (k := k) (b := b)
      (nCard := (L (k + 1)).card) (loss := loss) (ds := ds) (j := j)
      (by omega) (by have := (mem_Icc.mp hj).2; omega)
    linarith
  linarith

theorem rampV3_close {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b e x loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (rq : r ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → r * j ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = r * k + x)
    (hNcard : (L (k + 1)).card + x = r + e)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    let N := L (k + 1)
    let f := fRelVZ q r k b N.card loss ds
    (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k ≤
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((N.card : ℤ) - r) * x := by
  apply rampV3_close_of_auxiliary_degrees free hk1 hb1 hbk h2b sub disj stepL deg low hpref hUcard hNcard short nq safe hds
  intro d hd
  have dr := (hds d hd).2.1
  exact ⟨dr.trans_le rq, fun m hm md => hInd m hm (md.trans_lt dr)⟩

/-- **Corollary 2 (`utail_rampV3_close`, `c = 1` Shaved Suffix):** Exact Abel-summation inequality
for the shaved suffix `U_tail = L' 1 ∪ … ∪ L' k'` (`|L' 1| = r - 1`, `|U_tail| = r * k' - 1`,
`|N| = r + e`, `x = 0`)! -/
theorem utail_rampV3_close {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q r k b e loss : ℕ} {ds : List ℕ}
    (free : QFree D V q) (hr1 : 1 ≤ r) (rq : r ≤ q) (hk1 : 1 ≤ k)
    (hb1 : 1 ≤ b) (hbk : b ≤ k) (h2b : 2 * b ≤ q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → r * s ≤ (puncture D V v s).card)
    (hpref : ∀ j, 1 ≤ j → j ≤ k → r * j - 1 ≤ ((Icc 1 j).biUnion L).card)
    (hUcard : ((Icc 1 k).biUnion L).card = r * k - 1)
    (hNcard : (L (k + 1)).card = r + e)
    (short : (L (k + 2)).card + loss < r)
    (nq : (L (k + 1)).card ≤ 2 * q)
    (safe : 1 ≤ loss ∨ (L (k + 1)).card ≤ q)
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d < r ∧ max 1 ((L (k + 1)).card + d - r) ≤ (L (k + 1)).card)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m) :
    let N := L (k + 1)
    let f := fRelVZ q r k b N.card loss ds
    (r : ℤ) * (∑ j ∈ Icc 1 k, f j) - f 1 ≤
      (r : ℤ) * k * ((r : ℤ) - 1) + 2 * (r : ℤ) * k * e - 2 * (r : ℤ) + 2 - 2 * e := by
  classical
  intro N f
  have hmain := closed_layer_relV_sum free rq hk1 hb1 hbk h2b sub disj stepL deg low
    short nq safe hds hInd
  dsimp only at hmain
  let U := (Icc 1 k).biUnion L
  let Y : ℕ → ℕ := fun j => ((Icc 1 j).biUnion L).card - (r * j - 1)
  have hpair (m : ℕ) (hm : m ≤ k) : Set.PairwiseDisjoint (Icc 1 m : Set ℕ) L :=
    fun a ha b' hb hne => disj a b' (mem_Icc.mp ha).1 (by have := (mem_Icc.mp ha).2; omega)
      (mem_Icc.mp hb).1 (by have := (mem_Icc.mp hb).2; omega) hne
  have hrj1 (j : ℕ) (hj1 : 1 ≤ j) : 1 ≤ r * j := Nat.mul_pos hr1 (by omega)
  have hP (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      ∑ i ∈ Icc 1 j, ((L i).card : ℤ) = (r : ℤ) * j - 1 + (Y j : ℤ) := by
    have hc : ((Icc 1 j).biUnion L).card = ∑ i ∈ Icc 1 j, (L i).card := card_biUnion (hpair j hjk)
    have hle := hpref j hj1 hjk
    have heq : ∑ i ∈ Icc 1 j, (L i).card + 1 = r * j + Y j := by
      have h1 := hrj1 j hj1; dsimp only [Y]; omega
    have hZ : (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) + 1 = (r : ℤ) * j + (Y j : ℤ) := by
      exact_mod_cast heq
    linarith
  have hPk : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) = (r : ℤ) * k - 1 := by
    have hc : ((Icc 1 k).biUnion L).card = ∑ i ∈ Icc 1 k, (L i).card := card_biUnion (hpair k le_rfl)
    have h1 := hrj1 k hk1
    have heq : ∑ i ∈ Icc 1 k, (L i).card + 1 = r * k := by omega
    have hZ : (∑ i ∈ Icc 1 k, ((L i).card : ℤ)) + 1 = (r : ℤ) * k := by exact_mod_cast heq
    linarith
  have hf_eq : ∀ j ∈ Icc 1 k,
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) =
      f j + 2 * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) := by
    intro j hj
    have hjk := (mem_Icc.mp hj).2
    dsimp only [f, fRelVZ]
    have hcast : ((r * (k - j + 1) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - j + 1) := by
      push_cast [Nat.cast_sub hjk]; ring
    linarith
  have hsplit : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) *
      ((max (ellRelV r k b N.card loss j) (deltaMaxList q r k b N.card loss ds j) +
        ellRelV r k b N.card loss j : ℕ) : ℤ) =
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * f j) +
      2 * (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ))) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hf_eq j hj]; ring
  rw [hsplit] at hmain
  have hAbel1 := abel_sum_Icc (fun i => ((L i).card : ℤ)) f k hk1
  have hAbel2 := abel_sum_Icc (fun i => ((L i).card : ℤ))
    (fun j => (r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) k hk1
  have htelesc : ∑ j ∈ Icc 1 (k - 1), (f j - f (j + 1)) = f 1 - f k :=
    sum_Icc_sub_succ f k hk1
  have hSum1 : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * f j =
      (r : ℤ) * (∑ j ∈ Icc 1 k, f j) - f 1 +
      ∑ j ∈ Icc 1 (k - 1), (Y j : ℤ) * (f j - f (j + 1)) := by
    rw [hAbel1, hPk]
    have hr_abel := abel_sum_Icc (fun _ => (r : ℤ)) f k hk1
    have hconst (m : ℕ) : ∑ _i ∈ Icc 1 m, (r : ℤ) = (r : ℤ) * m := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [hconst k] at hr_abel
    have h1 : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) * (f j - f (j + 1)) =
        (∑ j ∈ Icc 1 (k - 1), (r : ℤ) * j * (f j - f (j + 1))) -
        (∑ j ∈ Icc 1 (k - 1), (f j - f (j + 1))) +
        ∑ j ∈ Icc 1 (k - 1), (Y j : ℤ) * (f j - f (j + 1)) := by
      rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hP j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)]; ring
    have h2 : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, (r : ℤ)) * (f j - f (j + 1)) =
        ∑ j ∈ Icc 1 (k - 1), (r : ℤ) * j * (f j - f (j + 1)) :=
      sum_congr rfl fun j _ => by rw [hconst j]
    have h3 : ∑ j ∈ Icc 1 k, (r : ℤ) * f j = (r : ℤ) * ∑ j ∈ Icc 1 k, f j := (mul_sum _ _ _).symm
    rw [h1, htelesc]; rw [h2, h3] at hr_abel; linarith
  have hSum2 : 2 * (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ))) =
      2 * ((r : ℤ) * k - 1) * ((r : ℤ) - N.card) +
      (r : ℤ) * (r : ℤ) * k * ((k : ℤ) - 1) - 2 * (r : ℤ) * ((k : ℤ) - 1) +
      2 * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (Y j : ℤ)) := by
    rw [hAbel2, hPk]
    have hdiff : ∀ j ∈ Icc 1 (k - 1),
        ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) -
        ((r : ℤ) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) - (N.card : ℤ)) = (r : ℤ) := by
      intro j _; push_cast; ring
    have hconst1 : ∑ _j ∈ Icc 1 (k - 1), (r : ℤ) = (r : ℤ) * ((k : ℤ) - 1) := by
      rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : ((k - 1 + 1 - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
        rw [show k - 1 + 1 - 1 = k - 1 by omega]; exact Nat.cast_sub hk1
      rw [this]; ring
    have hmid : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) *
        (((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) -
          ((r : ℤ) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) - (N.card : ℤ))) =
        (r : ℤ) * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (j : ℤ)) -
        (r : ℤ) * ((k : ℤ) - 1) +
        (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (Y j : ℤ)) := by
      rw [← hconst1, mul_sum, mul_sum, sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hdiff j hj, hP j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)]; ring
    rw [hmid]
    have hid := two_mul_sum_Icc_id k hk1
    have hstep1 : 2 * ((r : ℤ) * (r : ℤ) * ∑ j ∈ Icc 1 (k - 1), (j : ℤ)) =
        (r : ℤ) * (r : ℤ) * (k * ((k : ℤ) - 1)) := by
      rw [← hid]; ring
    linarith
  have hYnonneg : (0 : ℤ) ≤ ∑ j ∈ Icc 1 (k - 1), (Y j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) := by
    refine sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) ?_
    have hstep := fRelVZ_step_le (q := q) (r := r) (k := k) (b := b)
      (nCard := N.card) (loss := loss) (ds := ds) (j := j)
      (by omega) (by have := (mem_Icc.mp hj).2; omega)
    linarith
  have hYsum : ∑ j ∈ Icc 1 (k - 1), (Y j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) =
      2 * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (Y j : ℤ)) +
      ∑ j ∈ Icc 1 (k - 1), (Y j : ℤ) * (f j - f (j + 1)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => by ring
  have hUZ : (U.card : ℤ) = (r : ℤ) * k - 1 := by
    have h1 := hrj1 k hk1
    have heq : U.card + 1 = r * k := by dsimp only [U]; omega
    have hZ : (U.card : ℤ) + 1 = (r : ℤ) * k := by exact_mod_cast heq
    linarith
  have hNZ : (N.card : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
  rw [hSum1, hSum2, hUZ] at hmain
  nlinarith

/-! ### 5. Fast `O(k)` Pure-`ℕ` Interval Checker (`checkFastEBkRelV`) at `b = k` -/

/-- Helper recursion for `fastESumRelV` summing `t = m - 1` down to `0`. -/
def fastESumRelVGo (q r k d billMax Llo : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, acc, last => (acc, last)
  | j + 1, acc, _ =>
    let Fval := dpMonotoneT1 q r d (q - k) d j
    let v := if j + 2 ≤ k then max (2 * Llo) (Fval + Llo - (billMax + r * j))
             else Fval - (billMax + r * j)
    fastESumRelVGo q r k d billMax Llo j (acc + v) v

/-- Pure-`ℕ` `O(k)` lower bound on `(∑_{j=1}^k fRelVZ(j), fRelVZ(k))` across `e ∈ [eLo, eHi]`
and all `1 ≤ N ≤ r + e` at `b = k`, using `jumpGain = d`. -/
def fastESumRelV (q r k d eLo allow : ℕ) : ℕ × ℕ :=
  fastESumRelVGo q r k d (max (d * d - eLo * eLo) (d + r)) (eLo + allow + 1) k 0 0

/-- Pure-`ℕ` interval test closing all `e ∈ [eLo, eHi]` and all `N` at `(q, r, k, allow)` using degree `d`. -/
def checkFastEBkRelV (q r k d eLo eHi allow : ℕ) : Bool :=
  let (s, last) := fastESumRelV q r k d eLo allow
  let M := 2 * eHi - (1 + last)
  decide (4 * r * (k * (r - 1 + 2 * eHi)) + M * M < 4 * r * s)

/-- Uniform upper bound `billN + x - e ≤ max (d^2 - eLo^2) (d + r)` in `ℤ`. -/
theorem bill_shift_le {q r d eLo e allow nCard x : ℕ}
    (dr : d < r) (rq : r ≤ q) (heLo : eLo ≤ e) (he : e < r)
    (hNx : nCard + x = r + e) (hn1 : 1 ≤ nCard) :
    (billN q r (e + allow) nCard d : ℤ) + (x : ℤ) - (e : ℤ) ≤
      ((max (d * d - eLo * eLo) (d + r) : ℕ) : ℤ) := by
  unfold billN; dsimp only
  set h := max 1 (nCard + d - r)
  set loss := e + allow
  have heLo_sq : eLo * eLo ≤ e * e := Nat.mul_le_mul heLo heLo
  have hmaxR : ((d + r : ℕ) : ℤ) ≤ ((max (d * d - eLo * eLo) (d + r) : ℕ) : ℤ) := by
    exact_mod_cast le_max_right (d * d - eLo * eLo) (d + r)
  have hmaxL : ((d * d - eLo * eLo : ℕ) : ℤ) ≤ ((max (d * d - eLo * eLo) (d + r) : ℕ) : ℤ) := by
    exact_mod_cast le_max_left (d * d - eLo * eLo) (d + r)
  by_cases hhigh : d ≤ loss + 1
  · have hsub0 : d - (loss + 1) = 0 := by omega
    rw [hsub0, Nat.mul_zero, Nat.add_zero]
    by_cases hnq : nCard ≤ q
    · have hnq0 : nCard - q = 0 := by omega
      rw [hnq0, Nat.add_zero]
      have h1 : (h : ℤ) + (x : ℤ) - (e : ℤ) ≤ ((d + r : ℕ) : ℤ) := by
        by_cases hsmall : nCard + d ≤ r
        · have hh : h = 1 := by dsimp only [h]; omega
          rw [hh]; omega
        · have hh : h = nCard + d - r := by dsimp only [h]; omega
          omega
      linarith
    · have hh : h = nCard + d - r := by dsimp only [h]; omega
      have h1 : ((h + (nCard - q) : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ ((d + r : ℕ) : ℤ) := by omega
      linarith
  · have hed : e + 1 < d := by omega
    have hmul_le : h + h * (d - (loss + 1)) ≤ h * (d - e) := by
      have : 1 + (d - (loss + 1)) ≤ d - e := by omega
      calc h + h * (d - (loss + 1)) = h * (1 + (d - (loss + 1))) := by ring
        _ ≤ h * (d - e) := Nat.mul_le_mul_left h this
    by_cases hsmall : nCard + d ≤ r
    · have hh : h = 1 := by dsimp only [h]; omega
      have hnq0 : nCard - q = 0 := by omega
      rw [hnq0, Nat.add_zero]
      have h1 : ((h + h * (d - (loss + 1)) : ℕ) : ℤ) ≤ ((d - e : ℕ) : ℤ) := by
        have := hmul_le; simp only [hh, one_mul] at this ⊢; exact_mod_cast this
      have h2 : ((d - e : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
      have h3 : (x : ℤ) - (e : ℤ) ≤ (r : ℤ) := by omega
      have h4 : ((d + r : ℕ) : ℤ) = (d : ℤ) + (r : ℤ) := Nat.cast_add d r
      have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
      linarith
    · have hh : h = nCard + d - r := by dsimp only [h]; omega
      have hhZ : (h : ℤ) = (d : ℤ) + (e : ℤ) - (x : ℤ) := by omega
      have hdeZ : ((d - e : ℕ) : ℤ) = (d : ℤ) - (e : ℤ) := Nat.cast_sub (by omega)
      have hprod : ((h * (d - e) : ℕ) : ℤ) = ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ)) := by
        push_cast [hhZ, hdeZ]; ring
      have hsqZ : ((d * d - eLo * eLo : ℕ) : ℤ) = (d : ℤ) * (d : ℤ) - (eLo : ℤ) * (eLo : ℤ) := by
        have : eLo * eLo ≤ d * d := Nat.mul_le_mul (by omega) (by omega)
        push_cast [Nat.cast_sub this]; ring
      have hesqZ : (eLo : ℤ) * (eLo : ℤ) ≤ (e : ℤ) * (e : ℤ) := by exact_mod_cast heLo_sq
      have hmulZ : ((h + h * (d - (loss + 1)) : ℕ) : ℤ) ≤ ((h * (d - e) : ℕ) : ℤ) := by
        exact_mod_cast hmul_le
      by_cases hnq : nCard ≤ q
      · have hnq0 : nCard - q = 0 := by omega
        rw [hnq0, Nat.add_zero]
        have hx1 : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ)) + (x : ℤ) - (e : ℤ) =
            (d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ) - 1) - (e : ℤ) := by ring
        linarith
      · have hnq_le : ((nCard - q : ℕ) : ℤ) + (x : ℤ) - (e : ℤ) ≤ 0 := by omega
        have hxde : (0 : ℤ) ≤ (x : ℤ) * ((d : ℤ) - (e : ℤ)) :=
          mul_nonneg (Nat.cast_nonneg x) (by omega)
        have hident : ((d : ℤ) + (e : ℤ) - (x : ℤ)) * ((d : ℤ) - (e : ℤ)) =
            (d : ℤ) * (d : ℤ) - (e : ℤ) * (e : ℤ) - (x : ℤ) * ((d : ℤ) - (e : ℤ)) := by ring
        rw [Nat.cast_add]; linarith

/-- Helper unpacking `fastESumRelVGo` as an explicit `range` sum + last term! -/
private theorem fastESumRelVGo_spec (q r k d billMax Llo : ℕ) :
    let term (t : ℕ) : ℕ :=
      let Fval := dpMonotoneT1 q r d (q - k) d t
      if t + 2 ≤ k then max (2 * Llo) (Fval + Llo - (billMax + r * t))
      else Fval - (billMax + r * t)
    ∀ (m acc last : ℕ),
      (fastESumRelVGo q r k d billMax Llo m acc last).1 =
        acc + ∑ t ∈ range m, term t ∧
      (1 ≤ m → (fastESumRelVGo q r k d billMax Llo m acc last).2 = term 0) := by
  intro term m
  induction m with
  | zero => intro acc last; simp [fastESumRelVGo]
  | succ m ih =>
    intro acc last
    unfold fastESumRelVGo
    obtain ⟨h1, h2⟩ := ih (acc + term m) (term m)
    refine ⟨?_, fun _ => ?_⟩
    · rw [h1, sum_range_succ]; omega
    · cases m with
      | zero => simp [fastESumRelVGo, term]
      | succ m' => exact h2 (by omega)

/-- `N.card = 0` is impossible for any `r`-regular `q`-free graph at `k + 2 ≤ q - q / 2`. -/
theorem layer_next_pos {D : CH.Digraph} {V : Finset ℕ} {u q r k e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (r2 : 2 ≤ r) (rq : r ≤ q) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hnext : (puncture D V u (k + 1)).card = r * (k + 1) + e) (he : e < r) :
    1 ≤ (bfs D V u (k + 1)).card := by
  by_contra h0
  have hN0 : (bfs D V u (k + 1)).card = 0 := by omega
  have hPne : (puncture D V u k).Nonempty := by
    have h1 : (puncture D V u 1).card ≤ (puncture D V u k).card := card_le_card (puncture_mono hk1)
    have hb1 : (puncture D V u 1).card = r := by
      rw [puncture_card, Icc_self, sum_singleton, bfs_one_eq_outN free (by omega) hu, reg u hu]
    exact card_pos.mp (by omega)
  have hdegU : ∀ v ∈ puncture D V u k, r - 1 ≤ (outN D (puncture D V u k) v).card := by
    intro v hv
    have hsub : outN D V v ⊆ outN D (puncture D V u k) v := by
      intro x hx
      have hx1 := puncture_step free hu (by omega) hv hx
      rw [puncture_succ] at hx1
      rcases mem_union.mp hx1 with h1 | h2
      · exact mem_outN.mpr ⟨h1, (mem_outN.mp hx).2⟩
      · exact absurd h2 (card_eq_zero.mp hN0 ▸ notMem_empty x)
    have := (reg v (puncture_sub hu hv)).symm ▸ card_le_card hsub
    omega
  have hbig := hInd (r - 1) (by omega) (by omega) D (puncture D V u k) hPne hdegU
    (free.mono_set (puncture_sub hu))
  have hcard : (puncture D V u k).card = r * (k + 1) + e := by
    have := puncture_next_card D V u k; omega
  -- `r * (k + 1) + e ≤ r * (q - q/2 - 1) + r - 1 = r * (q - q/2) - 1 < q * (r - 1)` for `r ≥ 2, q ≥ r`!
  have hbound : r * (k + 1) + e ≤ r * (q - q / 2) - 1 := by
    have hmul := Nat.mul_le_mul_left r (show k + 1 ≤ q - q / 2 - 1 by omega)
    have hsub : r * (q - q / 2 - 1) + r = r * (q - q / 2) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    omega
  have hqr : r * (q - q / 2) ≤ q * (r - 1) + 1 := by
    have h1 : 2 * (q - q / 2) ≤ q + 1 := by omega
    have h2 : 2 * (r * (q - q / 2)) ≤ r * (q + 1) := by
      calc 2 * (r * (q - q / 2)) = r * (2 * (q - q / 2)) := by ring
        _ ≤ r * (q + 1) := Nat.mul_le_mul_left r h1
    have h3 : q * (r - 1) + q = q * r := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    nlinarith
  omega

set_option maxHeartbeats 600000 in
/-- **Interval Soundness Theorem (`checkFastEBkRelV_sound`):**
If `checkFastEBkRelV q r k d eLo eHi allow = true`, then for EVERY `e ∈ [eLo, eHi]` and EVERY
`r`-regular `q`-free digraph satisfying the prefix floors below `k + 2`, the successor floor holds! -/
theorem checkFastEBkRelV_sound {D : CH.Digraph} {V : Finset ℕ} {u q r k d e eLo eHi allow : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (reg : ∀ v ∈ V, (outN D V v).card = r)
    (d2 : 2 ≤ d) (dr : d < r) (rq : r ≤ q) (hk1 : 1 ≤ k) (hkq : k + 2 ≤ q - q / 2)
    (heLo : eLo ≤ e) (heHi : e ≤ eHi)
    (low : ∀ v ∈ V, ∀ j, j < k + 2 → r * j ≤ (puncture D V v j).card)
    (prev : (puncture D V u (k + 1)).card = r * (k + 1) + e)
    (hInd : ∀ m, 1 ≤ m → m < r → CHdegAt q m)
    (hcheck : checkFastEBkRelV q r k d eLo eHi allow = true) :
    r ≤ (bfs D V u (k + 2)).card + (e + allow) := by
  classical
  by_contra! short
  have he : e < r := by omega
  have hNpos : 1 ≤ (bfs D V u (k + 1)).card :=
    layer_next_pos free hu reg (by omega) rq hk1 hkq hInd prev he
  have hPeq := puncture_next_card D V u k
  have hPge := low u hu k (by omega)
  let x := (puncture D V u k).card - r * k
  have hUcard : (puncture D V u k).card = r * k + x := by dsimp only [x]; omega
  have hNcard : (bfs D V u (k + 1)).card + x = r + e := by
    rw [Nat.mul_succ] at prev; omega
  have hnq : (bfs D V u (k + 1)).card ≤ 2 * q := by omega
  have hsafe : 1 ≤ e + allow ∨ (bfs D V u (k + 1)).card ≤ q := by
    by_cases h0 : e + allow = 0
    · right; omega
    · left; omega
  -- Apply `rampV3_close` with `b = k` and `ds = [d]` — wait: `deltaAtD` uses `jumpGain = r + h - N ≥ d`,
  -- so we prove the direct lower bound with `jumpGain = d` via `dpMonotoneT1_sound` inside a tiny
  -- specialization (since `dpMonotoneT1` with `jumpGain = d` is ALREADY valid whenever `d ≤ r + h - N`)!
  -- Wait: let's prove `fRelVZ_ge_fastTerm` directly from `closed_layer_relV_sum`? Even simpler:
  -- check if `dpMonotoneT1 q r d (q - k) d t` is used directly via `closed_layer_relV_sum`!
  -- Wait: `deltaAtD` in `closed_layer_relV_sum` uses `r + h - N`, NOT `d`!
  -- So prove the exact 3-line helper `dpMonotoneT1_d_le_inR` (replacing `hjump` by `d ≤ r + h - N`)!
  let L := bfs D V u
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hU_eq : U = puncture D V u k := rfl
  have hsub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V := fun i _ _ => bfs_sub hu i
  have hdisj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j) :=
    fun i j _ _ _ _ hne => bfs_disj i j hne
  have hstepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L := by
    intro i hi1 hik v hv y hy
    exact puncture_step (k := i) free hu (by omega)
      (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi1, le_rfl⟩, hv⟩) hy
  have hdeg : ∀ v ∈ V, r ≤ (outN D V v).card := fun v hv => (reg v hv).ge
  have hUV : U ⊆ V := puncture_sub hu
  have hNV : N ⊆ V := bfs_sub hu _
  have hUN : Disjoint U N := by
    apply disjoint_left.mpr; intro w hwU hwN
    obtain ⟨i, hi, hwi⟩ := mem_biUnion.mp hwU
    exact disjoint_left.mp (bfs_disj i (k + 1) (by have := (mem_Icc.mp hi).2; omega)) hwi hwN
  let h := max 1 (N.card + d - r)
  have hdh : h ≤ N.card := by dsimp only [h, N, L]; omega
  obtain ⟨S, sn, sc, hpos, hcost⟩ := closed_shell_retained_budget (U := U) (N := N) (T := T)
    (d := d) (h := h) (loss := e + allow) free (by omega) hNV hUN
    (fun v hv y hy => by
      have := puncture_step free hu (by omega) hv hy; rwa [puncture_succ] at this)
    (fun z hz y hy => by
      have z1 : z ∈ puncture D V u (k + 1) := by rw [puncture_succ]; exact mem_union_right _ hz
      have := puncture_step free hu (by omega) z1 hy
      rwa [puncture_succ (k := k + 1), puncture_succ (k := k)] at this)
    (fun v hv => hdeg v (hUV hv)) (fun z hz => hdeg z (hNV hz))
    hnq hdh (by dsimp only [h]; omega) hsafe (by omega) short
  have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
  obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
    exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
  have hUc_le : Uc.card ≤ U.card + billN q r (e + allow) N.card d := by
    dsimp only [billN, h] at hcost ⊢; omega
  have hpV : ∀ w ∈ Uc, pMap w ∈ V := fun w hw => hUSV (hpUS w hw)
  have hFarc_e : ∀ a b, F (eMap a) (eMap b) = D a b := fun a b => by rw [hFarc, hpe, hpe]
  -- Bound `outR(y)` and `inR(z)` for `b = k` with `jumpGain = d`!
  let billMax := max (d * d - eLo * eLo) (d + r)
  let Llo := eLo + allow + 1
  let term (t : ℕ) : ℕ :=
    let Fval := dpMonotoneT1 q r d (q - k) d t
    if t + 2 ≤ k then max (2 * Llo) (Fval + Llo - (billMax + r * t))
    else Fval - (billMax + r * t)
  have hbill := bill_shift_le (q := q) (r := r) (d := d) (eLo := eLo) (e := e) (allow := allow)
    (nCard := N.card) (x := x) dr rq heLo he hNcard hNpos
  -- Actual per-layer `dm_d(j) := dpMonotoneT1 q r d (q - k) d (k - j) - billN`
  let dm (j : ℕ) : ℕ := dpMonotoneT1 q r d (q - k) d (k - j) - billN q r (e + allow) N.card d
  let ell (j : ℕ) : ℕ := ellRelV r k k N.card (e + allow) j
  let f (j : ℕ) : ℤ :=
    ((max (ell j) (dm j) + ell j : ℕ) : ℤ) - 2 * (((r * (k - j + 1) : ℕ) : ℤ) - (N.card : ℤ))
  -- Prove `term (k - j) ≤ f j` for every `j ∈ Icc 1 k`!
  have hterm_le_f : ∀ j ∈ Icc 1 k, (term (k - j) : ℤ) ≤ f j := by
    intro j hj
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    set t := k - j with ht
    have hmul : r * (t + 1) = r * t + r := by rw [Nat.mul_succ]
    have hell_old : ((r * (t + 1) : ℕ) : ℤ) - (N.card : ℤ) = (r : ℤ) * t + (x : ℤ) - (e : ℤ) := by
      have : ((r * (t + 1) : ℕ) : ℤ) = (r : ℤ) * t + (r : ℤ) := by exact_mod_cast hmul
      have hNZ : (N.card : ℤ) + (x : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
      linarith
    have hF_dm : (dpMonotoneT1 q r d (q - k) d t : ℤ) - (billN q r (e + allow) N.card d : ℤ) ≤ (dm j : ℤ) := by
      dsimp only [dm]; rw [← ht]
      by_cases hle : billN q r (e + allow) N.card d ≤ dpMonotoneT1 q r d (q - k) d t
      · rw [Nat.cast_sub hle]
      · omega
    have hbillZ : (billN q r (e + allow) N.card d : ℤ) + (x : ℤ) - (e : ℤ) ≤ (billMax : ℤ) := hbill
    have hf_expand : f j = (max (ell j) (dm j) : ℤ) + (ell j : ℤ) -
        2 * (((r * (t + 1) : ℕ) : ℤ) - (N.card : ℤ)) := by
      dsimp only [f]; rw [← ht, Nat.cast_add, Nat.cast_max]
    by_cases ht2 : t + 2 ≤ k
    · -- `t ≤ k - 2`: `ell j = r * t + x + allow + 1 ≥ 1`, so `ell j - ell_old = e + allow + 1 ≥ Llo`!
      have hell_eq : ell j = r * (t + 1) + (e + allow) + 1 - N.card := by
        dsimp only [ell, ellRelV]; rw [← ht]
        have h1 : ¬ k ≤ t := by omega
        have h2 : t ≠ k - 1 := by omega
        simp only [h1, h2, ↓reduceIte]
      have hell_pos : N.card ≤ r * (t + 1) + (e + allow) + 1 := by omega
      have hellZ : (ell j : ℤ) = (r : ℤ) * t + (x : ℤ) + (allow : ℤ) + 1 := by
        rw [hell_eq]
        have hNZ : (N.card : ℤ) + (x : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
        have hcast : ((r * (t + 1) + (e + allow) + 1 - N.card : ℕ) : ℤ) =
            ((r * (t + 1) : ℕ) : ℤ) + (e : ℤ) + (allow : ℤ) + 1 - (N.card : ℤ) := by
          rw [Nat.cast_sub hell_pos]; push_cast; ring
        have : ((r * (t + 1) : ℕ) : ℤ) = (r : ℤ) * t + (r : ℤ) := by exact_mod_cast hmul
        linarith
      have hf_ge1 : (2 * Llo : ℤ) ≤ f j := by
        rw [hf_expand]
        have h1 : (ell j : ℤ) ≤ (max (ell j) (dm j) : ℤ) := by exact_mod_cast le_max_left _ _
        have h2 : (Llo : ℤ) ≤ (e : ℤ) + (allow : ℤ) + 1 := by dsimp only [Llo]; omega
        linarith
      have hf_ge2 : ((dpMonotoneT1 q r d (q - k) d t + Llo - (billMax + r * t) : ℕ) : ℤ) ≤ f j := by
        by_cases hsub0 : dpMonotoneT1 q r d (q - k) d t + Llo ≤ billMax + r * t
        · rw [Nat.sub_eq_zero_of_le hsub0, Nat.cast_zero]
          have : (0 : ℤ) ≤ (2 * Llo : ℤ) := Nat.cast_nonneg _
          linarith
        · rw [Nat.cast_sub (by omega), Nat.cast_add (dpMonotoneT1 q r d (q - k) d t) Llo,
            Nat.cast_add billMax (r * t), Nat.cast_mul r t, hf_expand]
          have h1 : (dm j : ℤ) ≤ (max (ell j) (dm j) : ℤ) := by exact_mod_cast le_max_right _ _
          have h2 : (Llo : ℤ) ≤ (e : ℤ) + (allow : ℤ) + 1 := by dsimp only [Llo]; omega
          linarith
      dsimp only [term]; simp only [ht2, ↓reduceIte]
      rw [Nat.cast_max]; exact max_le hf_ge1 hf_ge2
    · -- `t = k - 1`: `ell j = r * k - N.card ≥ ell_old`!
      have ht_eq : t = k - 1 := by omega
      have hell_eq : ell j = r * (t + 1) - N.card := by
        dsimp only [ell, ellRelV]; rw [← ht]
        have h1 : ¬ k ≤ t := by omega
        simp only [h1, ↓reduceIte]; rw [ht_eq]; simp only [↓reduceIte]
      have hell_ge : ((r * (t + 1) : ℕ) : ℤ) - (N.card : ℤ) ≤ (ell j : ℤ) := by
        rw [hell_eq]
        by_cases hle : N.card ≤ r * (t + 1)
        · rw [Nat.cast_sub hle]
        · omega
      dsimp only [term]; simp only [ht2, ↓reduceIte]
      by_cases hsub0 : dpMonotoneT1 q r d (q - k) d t ≤ billMax + r * t
      · rw [Nat.sub_eq_zero_of_le hsub0, Nat.cast_zero, hf_expand]
        have h1 : (ell j : ℤ) ≤ (max (ell j) (dm j) : ℤ) := by exact_mod_cast le_max_left _ _
        linarith
      · rw [Nat.cast_sub (by omega), Nat.cast_add billMax (r * t), Nat.cast_mul r t, hf_expand]
        have h1 : (dm j : ℤ) ≤ (max (ell j) (dm j) : ℤ) := by exact_mod_cast le_max_right _ _
        linarith
  -- Now prove the `ℤ` double-count inequality for `(ell, dm, f)` (same 20-line argument as `rampV3_close`!)
  -- First: `dm` is antitone in `j`, so `f (j + 1) ≤ f j + 2 * r`!
  have hf_step : ∀ j ∈ Icc 1 (k - 1), f (j + 1) ≤ f j + 2 * (r : ℤ) := by
    intro j hj
    have hjk : j + 1 ≤ k := by have := (mem_Icc.mp hj).2; omega
    have he' := ellRelV_antitone_j (r := r) (k := k) (b := k) (nCard := N.card)
      (loss := e + allow) (by omega) hjk
    have hd' : dm (j + 1) ≤ dm j :=
      Nat.sub_le_sub_right (dpMonotoneT1_mono_t q r d (q - k) d (by omega)) _
    have hm' : max (ell (j + 1)) (dm (j + 1)) ≤ max (ell j) (dm j) := max_le_max he' hd'
    have hmul : r * (k - j + 1) = r * (k - (j + 1) + 1) + r := by
      rw [show k - j + 1 = (k - (j + 1) + 1) + 1 by omega, Nat.mul_succ]
    have h1 : ((max (ell (j + 1)) (dm (j + 1)) + ell (j + 1) : ℕ) : ℤ) ≤
        ((max (ell j) (dm j) + ell j : ℕ) : ℤ) := by exact_mod_cast Nat.add_le_add hm' he'
    have h2 : ((r * (k - j + 1) : ℕ) : ℤ) = ((r * (k - (j + 1) + 1) : ℕ) : ℤ) + (r : ℤ) := by
      exact_mod_cast hmul
    dsimp only [f]; linarith
  -- Second: `inR(z) + 1 + dm j ≤ U.card` for `z ∈ L j` (using `jumpGain = d ≤ r + h - N.card`!)
  have hinR_dm : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V k y z)).card + 1 + dm j ≤ U.card := by
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    let a := q - k
    let t := k - j
    have hpref : ∀ s ≤ min t a, r * s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub' : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro w' hw'
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hw'
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hmem, hwkU⟩ := walk_in_layers hstepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono (by
            intro v hv; obtain ⟨c, hc, hvc⟩ := mem_biUnion.mp hv
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, hvc⟩))
        have hwF := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hw)
        have hball : eMap w ∈ ball F Uc (eMap z) s :=
          mem_ball.mpr ⟨heMem w (mem_union_left _ (by
            obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hmem
            exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, hwc⟩)), m, hms, hwF⟩
        rw [ball_eq_insert_puncture hez s, mem_insert] at hball
        exact hball.resolve_left hne
      have hc := card_le_card hsub'
      rw [card_image_of_injective _ heInj] at hc
      exact (low z (hUV hzU) s (by omega)).trans hc
    have hdegR : ∀ v ∈ puncture F Uc (eMap z) (min t a - 1), r ≤ (outN F Uc v).card := by
      intro v hv
      obtain ⟨m, hm, hvm⟩ := mem_biUnion.mp hv
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hwF := bfs_depth m v hvm
      have hwD : Walk D V z (pMap v) m := by
        have := proj_walk hpV hFarc hwF; rwa [hpe] at this
      have hpv_in := (walk_in_layers hstepL m j z (pMap v) hj1 (by omega) hz_in hwD).1
      have hsub' : (outN D V (pMap v)).image eMap ⊆ outN F Uc v := by
        intro y hy
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
        obtain ⟨c, hc, hpvc⟩ := mem_biUnion.mp hpv_in
        have hw_in := hstepL c (mem_Icc.mp hc).1 (by have := (mem_Icc.mp hc).2; omega) (pMap v) hpvc hw
        have hwU : w ∈ U := by
          obtain ⟨c', hc', hwc'⟩ := mem_biUnion.mp hw_in
          exact mem_biUnion.mpr ⟨c', mem_Icc.mpr ⟨(mem_Icc.mp hc').1,
            by have := (mem_Icc.mp hc').2; have := (mem_Icc.mp hc).2; omega⟩, hwc'⟩
        refine mem_outN.mpr ⟨heMem w (mem_union_left _ hwU), ?_⟩
        rw [hFarc, hpe]; exact (mem_outN.mp hw).2
      have hc := card_le_card hsub'
      rw [card_image_of_injective _ heInj] at hc
      exact (hdeg (pMap v) (hpV v (puncture_sub hez hv))).trans hc
    have hjump : t + 1 ≤ a → t * r + d ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro hta
      have hsub' : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro v hv
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
        obtain ⟨hwp, hwNS⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers hstepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US (L := L) (k := k) rfl hstepL hj1 (by omega) hz_in hwUS hwk
        have hwF := lift_walk heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) :=
          mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := card_le_card hsub'
      rw [card_image_of_injective _ heInj] at hc1
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_sdiff_add_card_eq_card sn
      have hlo := low z (hUV hzU) (t + 1) (by omega)
      have hmul : r * (t + 1) = t * r + r := by rw [Nat.mul_succ, Nat.mul_comm]
      dsimp only [h] at sc; omega
    have hdp := dpMonotoneT1_sound hFfree hez hFdeg hdegR hpref hjump
      (by omega) d2 dr rq hInd (by dsimp only [a]; omega)
    let inR := U.filter (fun y => RelV D V k y z)
    let P := puncture F Uc (eMap z) a
    have hdisj_inP : Disjoint (inR.image eMap) P := by
      apply disjoint_left.mpr; intro w' hw1 hw2
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hw1
      obtain ⟨m1, hm1, hm1b, wk1⟩ := relV_walk_pos (mem_filter.mp hw).2
      obtain ⟨m2, hm2, hwm2⟩ := mem_biUnion.mp hw2
      obtain ⟨hm21, hm2a⟩ := mem_Icc.mp hm2
      have wk2D : Walk D V z w m2 := by
        have := proj_walk hpV hFarc (bfs_depth m2 (eMap w) hwm2); rwa [hpe, hpe] at this
      exact free z (m2 + m1) (by omega) (by omega) (wk2D.append wk1)
    have hnotin_in : eMap z ∉ inR.image eMap := by
      intro hx'; obtain ⟨w, hw, hweq⟩ := mem_image.mp hx'
      exact relV_irrefl ((heInj hweq) ▸ (mem_filter.mp hw).2)
    have hsub_Uc : insert (eMap z) (inR.image eMap ∪ P) ⊆ Uc := by
      intro w' hw'
      rcases mem_insert.mp hw' with rfl | hw''
      · exact hez
      · rcases mem_union.mp hw'' with h1 | h2
        · obtain ⟨w, hw, rfl⟩ := mem_image.mp h1
          exact heMem w (mem_union_left _ (mem_filter.mp hw).1)
        · exact puncture_sub hez h2
    have hcard := card_le_card hsub_Uc
    rw [card_insert_of_notMem (by simp [P, hnotin_in, root_not_mem_puncture]),
      card_union_of_disjoint hdisj_inP, card_image_of_injective _ heInj] at hcard
    have hbase0 : inR.card + 1 ≤ U.card := by
      have hsub0 : insert z inR ⊆ U := by
        intro w' hw'; rcases mem_insert.mp hw' with rfl | hw''
        · exact hzU
        · exact (mem_filter.mp hw'').1
      have hc0 := card_le_card hsub0
      rw [card_insert_of_notMem (by simp [inR, relV_irrefl])] at hc0
      omega
    dsimp only [dm, a, t, inR, P] at hdp hcard hbase0 ⊢; omega
  -- Also reuse `closed_layer_relV_sum` with `ds = []`? No, we need `max (ell j) (dm j)` directly!
  -- Prove `∑ j ∈ Icc 1 k, |L j| * (max (ell j) (dm j) + ell j) ≤ |U| * (|U| - 1)` in 15 lines!
  have houtR : ∀ j ∈ Icc 1 k, ∀ y ∈ L j, ell j ≤ (U.filter (fun w => RelV D V k y w)).card := by
    intro j hj y hy
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hyV : y ∈ V := bfs_sub hu j hy
    have hy_in : y ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hy⟩
    dsimp only [ell, ellRelV]
    set t := k - j
    have hnot : ¬ k ≤ t := by omega
    simp only [hnot, ↓reduceIte]
    by_cases htb1 : t = k - 1
    · simp only [htb1, ↓reduceIte]
      have hsub' : puncture D V y (t + 1) \ N ⊆ U.filter (fun w => RelV D V k y w) := by
        intro w hw; obtain ⟨hwp, hwN⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hmem := (walk_in_layers hstepL m j y w hj1 (by omega) hy_in hwk).1
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hmem
          by_cases hck : c ≤ k
          · exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            exact (hwN (show w ∈ L (k + 1) from hceq ▸ hwc)).elim
        exact mem_filter.mpr ⟨hwU, fun heq => root_not_mem_puncture (heq ▸ hwp), m, by omega, hwk⟩
      have hc1 := low y hyV (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 1)) (t := N)
      have hc3 := card_le_card hsub'
      rw [htb1] at hc1 hc2 hc3; omega
    · simp only [htb1, ↓reduceIte]
      have hsub' : puncture D V y (t + 2) \ (N ∪ T) ⊆ U.filter (fun w => RelV D V k y w) := by
        intro w hw; obtain ⟨hwp, hwNT⟩ := mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmb⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hmem := (walk_in_layers hstepL m j y w hj1 (by omega) hy_in hwk).1
        have hwU : w ∈ U := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hmem
          by_cases hck : c ≤ k
          · exact mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩
          · by_cases hck1 : c = k + 1
            · exact (hwNT (mem_union_left _ (show w ∈ L (k + 1) from hck1 ▸ hwc))).elim
            · have hceq : c = k + 2 := by have := (mem_Icc.mp hc).2; omega
              exact (hwNT (mem_union_right _ (show w ∈ L (k + 2) from hceq ▸ hwc))).elim
        exact mem_filter.mpr ⟨hwU, fun heq => root_not_mem_puncture (heq ▸ hwp), m, by omega, hwk⟩
      have hc1 := low y hyV (t + 2) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V y (t + 2)) (t := N ∪ T)
      have hc3 := card_union_le N T
      have hc4 := card_le_card hsub'
      have hmul : r * (t + 2) = r * (t + 1) + r := by rw [Nat.mul_succ]
      dsimp only [T, L] at hc2 hc3 hc4; omega
  have h2k : 2 * k ≤ q := by omega
  have hinR_ell : ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      (U.filter (fun y => RelV D V k y z)).card + 1 + ell j ≤ U.card := by
    intro j hj z hz
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    let inR := U.filter (fun y => RelV D V k y z)
    let outR := U.filter (fun w => RelV D V k z w)
    have hdisj1 : Disjoint inR outR := disjoint_left.mpr fun w h1 h2 =>
      relV_asymm free h2k (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hsub' : insert z (inR ∪ outR) ⊆ U := by
      intro w hw; rcases mem_insert.mp hw with rfl | hw'
      · exact hzU
      · rcases mem_union.mp hw' with h1 | h2
        · exact (mem_filter.mp h1).1
        · exact (mem_filter.mp h2).1
    have hc := card_le_card hsub'
    rw [card_insert_of_notMem (by simp [inR, outR, relV_irrefl]), card_union_of_disjoint hdisj1] at hc
    have hlo := houtR j hj z hz; dsimp only [inR, outR] at hc; omega
  have hpair (m : ℕ) : Set.PairwiseDisjoint (Icc 1 m : Set ℕ) L :=
    fun a _ b' _ hne => bfs_disj a b' hne
  have hmain : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((max (ell j) (dm j) + ell j : ℕ) : ℤ) ≤
      (U.card : ℤ) * ((U.card : ℤ) - 1) := by
    have hsum_eq : (∑ z ∈ U, ((U.filter (fun y => RelV D V k y z)).card : ℤ)) =
        ∑ z ∈ U, ((U.filter (fun w => RelV D V k z w)).card : ℤ) := by
      exact_mod_cast (sum_outR_eq_sum_inR (U := U) (RelV D V k)).symm
    have hsum_le : (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((max (ell j) (dm j) + ell j : ℕ) : ℤ)) +
        ∑ z ∈ U, ((U.filter (fun y => RelV D V k y z)).card : ℤ) ≤
        (U.card : ℤ) * ((U.card : ℤ) - 1) +
        ∑ z ∈ U, ((U.filter (fun w => RelV D V k z w)).card : ℤ) := by
      have hL : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((max (ell j) (dm j) + ell j : ℕ) : ℤ) =
          ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, ((max (ell j) (dm j) + ell j : ℕ) : ℤ) :=
        sum_congr rfl fun j _ => by rw [sum_const, nsmul_eq_mul]
      rw [hL, show ∑ z ∈ U, ((U.filter (fun y => RelV D V k y z)).card : ℤ) =
            ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun y => RelV D V k y z)).card : ℤ) from sum_biUnion (hpair k),
          show ∑ z ∈ U, ((U.filter (fun w => RelV D V k z w)).card : ℤ) =
            ∑ j ∈ Icc 1 k, ∑ z ∈ L j, ((U.filter (fun w => RelV D V k z w)).card : ℤ) from sum_biUnion (hpair k),
          show (U.card : ℤ) * ((U.card : ℤ) - 1) =
            ∑ j ∈ Icc 1 k, ∑ _z ∈ L j, ((U.card : ℤ) - 1) by rw [← sum_biUnion (hpair k), sum_const, nsmul_eq_mul],
          ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun j hj => ?_
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun z hz => ?_
      have h1 := hinR_ell j hj z hz; have h2 := hinR_dm j hj z hz; have h3 := houtR j hj z hz
      have hmax : (U.filter (fun y => RelV D V k y z)).card + 1 + max (ell j) (dm j) ≤ U.card := by omega
      zify at hmax h3 ⊢; linarith
    linarith
  -- Apply Abel summation to `hmain` (identical algebra to `rampV3_budget`)!
  let X : ℕ → ℕ := fun j => ((Icc 1 j).biUnion L).card - r * j
  have hP (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
      ∑ i ∈ Icc 1 j, ((L i).card : ℤ) = (r : ℤ) * j + (X j : ℤ) := by
    have hc : ((Icc 1 j).biUnion L).card = ∑ i ∈ Icc 1 j, (L i).card := card_biUnion (hpair j)
    have hle : r * j ≤ ((Icc 1 j).biUnion L).card := low u hu j (by omega)
    have heq : ∑ i ∈ Icc 1 j, (L i).card = r * j + X j := by dsimp only [X]; omega
    exact_mod_cast heq
  have hPk : ∑ i ∈ Icc 1 k, ((L i).card : ℤ) = (r : ℤ) * k + (x : ℤ) := by
    have hc : U.card = ∑ i ∈ Icc 1 k, (L i).card := card_biUnion (hpair k)
    exact_mod_cast hc.symm.trans hUcard
  have hf_eq : ∀ j ∈ Icc 1 k,
      ((max (ell j) (dm j) + ell j : ℕ) : ℤ) =
      f j + 2 * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) := by
    intro j hj
    have hjk := (mem_Icc.mp hj).2
    dsimp only [f]
    have hcast : ((r * (k - j + 1) : ℕ) : ℤ) = (r : ℤ) * ((k : ℤ) - j + 1) := by
      push_cast [Nat.cast_sub hjk]; ring
    linarith
  have hsplit : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((max (ell j) (dm j) + ell j : ℕ) : ℤ) =
      (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * f j) +
      2 * (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ))) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by rw [hf_eq j hj]; ring
  rw [hsplit] at hmain
  have hAbel1 := abel_sum_Icc (fun i => ((L i).card : ℤ)) f k hk1
  have hAbel2 := abel_sum_Icc (fun i => ((L i).card : ℤ))
    (fun j => (r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) k hk1
  have hSum1 : ∑ j ∈ Icc 1 k, ((L j).card : ℤ) * f j =
      (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k +
      ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (f j - f (j + 1)) := by
    rw [hAbel1, hPk]
    have hr_abel := abel_sum_Icc (fun _ => (r : ℤ)) f k hk1
    have hconst (m : ℕ) : ∑ _i ∈ Icc 1 m, (r : ℤ) = (r : ℤ) * m := by
      rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
    rw [hconst k] at hr_abel
    have h1 : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) * (f j - f (j + 1)) =
        (∑ j ∈ Icc 1 (k - 1), (r : ℤ) * j * (f j - f (j + 1))) +
        ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (f j - f (j + 1)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hP j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)]; ring
    have h2 : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, (r : ℤ)) * (f j - f (j + 1)) =
        ∑ j ∈ Icc 1 (k - 1), (r : ℤ) * j * (f j - f (j + 1)) :=
      sum_congr rfl fun j _ => by rw [hconst j]
    have h3 : ∑ j ∈ Icc 1 k, (r : ℤ) * f j = (r : ℤ) * ∑ j ∈ Icc 1 k, f j := (mul_sum _ _ _).symm
    rw [h1]; rw [h2, h3] at hr_abel; linarith
  have hSum2 : 2 * (∑ j ∈ Icc 1 k, ((L j).card : ℤ) * ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ))) =
      2 * ((r : ℤ) * k + x) * ((r : ℤ) - N.card) +
      (r : ℤ) * (r : ℤ) * k * ((k : ℤ) - 1) +
      2 * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (X j : ℤ)) := by
    rw [hAbel2, hPk]
    have hdiff : ∀ j ∈ Icc 1 (k - 1),
        ((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) -
        ((r : ℤ) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) - (N.card : ℤ)) = (r : ℤ) := by
      intro j _; push_cast; ring
    have hmid : ∑ j ∈ Icc 1 (k - 1), (∑ i ∈ Icc 1 j, ((L i).card : ℤ)) *
        (((r : ℤ) * ((k : ℤ) - j + 1) - (N.card : ℤ)) -
          ((r : ℤ) * ((k : ℤ) - ((j + 1 : ℕ) : ℤ) + 1) - (N.card : ℤ))) =
        (r : ℤ) * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (j : ℤ)) +
        (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (X j : ℤ)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hdiff j hj, hP j (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega)]; ring
    rw [hmid]
    have hid := two_mul_sum_Icc_id k hk1
    have hstep1 : 2 * ((r : ℤ) * (r : ℤ) * ∑ j ∈ Icc 1 (k - 1), (j : ℤ)) =
        (r : ℤ) * (r : ℤ) * (k * ((k : ℤ) - 1)) := by rw [← hid]; ring
    linarith
  have hXnonneg : (0 : ℤ) ≤ ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) := by
    refine sum_nonneg fun j hj => mul_nonneg (Nat.cast_nonneg _) ?_
    have := hf_step j hj; linarith
  have hXsum : ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (2 * (r : ℤ) + f j - f (j + 1)) =
      2 * (r : ℤ) * (∑ j ∈ Icc 1 (k - 1), (X j : ℤ)) +
      ∑ j ∈ Icc 1 (k - 1), (X j : ℤ) * (f j - f (j + 1)) := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring
  have hUZ : (U.card : ℤ) = (r : ℤ) * k + (x : ℤ) := by exact_mod_cast hUcard
  have hNZ : (N.card : ℤ) + (x : ℤ) = (r : ℤ) + (e : ℤ) := by exact_mod_cast hNcard
  rw [hSum1, hSum2, hUZ] at hmain
  have hbudget : (r : ℤ) * (∑ j ∈ Icc 1 k, f j) + (x : ℤ) * f k ≤
      (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) +
        2 * ((e : ℤ) - x) * x := by
    have hdiff_id : 2 * ((r : ℤ) * k + x) * ((r : ℤ) - N.card) =
        2 * ((r : ℤ) * k + x) * ((x : ℤ) - e) := by rw [show (r : ℤ) - N.card = (x : ℤ) - e by linarith only [hNZ]]
    rw [hdiff_id] at hmain
    linarith only [hmain, hXnonneg, hXsum,
      show ((r : ℤ) * k + x) * ((r : ℤ) * k + x - 1) -
           (2 * ((r : ℤ) * k + x) * ((x : ℤ) - e) + (r : ℤ) * (r : ℤ) * k * ((k : ℤ) - 1)) =
           (r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) + 2 * ((e : ℤ) - x) * x by ring]
  -- Compare with `fastESumRelV` and finish via completing the square!
  obtain ⟨hs_eq, hlast_eq⟩ := fastESumRelVGo_spec q r k d billMax Llo k 0 0
  have hspec := of_decide_eq_true (by unfold checkFastEBkRelV at hcheck; exact hcheck)
  rw [hs_eq, hlast_eq hk1, Nat.zero_add] at hspec
  -- Reindex `∑ t ∈ range k, term t = ∑ j ∈ Icc 1 k, term (k - j)`
  have hsum_term : ((∑ t ∈ range k, term t : ℕ) : ℤ) ≤ ∑ j ∈ Icc 1 k, f j := by
    have hbij : ∑ t ∈ range k, term t = ∑ j ∈ Icc 1 k, term (k - j) := by
      refine sum_bij (fun t _ => k - t) (fun t ht => mem_Icc.mpr ⟨by have := mem_range.mp ht; omega, by omega⟩)
        (fun a ha b hb hab => by have := mem_range.mp ha; have := mem_range.mp hb; omega)
        (fun j hj => ⟨k - j, mem_range.mpr (by have := (mem_Icc.mp hj).1; have := (mem_Icc.mp hj).2; omega),
          by have := (mem_Icc.mp hj).2; omega⟩)
        (fun t ht => by congr 1; have := mem_range.mp ht; omega)
    rw [hbij, Nat.cast_sum]
    exact sum_le_sum fun j hj => hterm_le_f j hj
  have hlast_le : (term 0 : ℤ) ≤ f k := by
    have := hterm_le_f k (mem_Icc.mpr ⟨hk1, le_rfl⟩)
    rwa [Nat.sub_self] at this
  have hM_le : 2 * (e : ℤ) - 1 - f k ≤ ((2 * eHi - (1 + term 0) : ℕ) : ℤ) := by
    have heHiZ : (e : ℤ) ≤ (eHi : ℤ) := by exact_mod_cast heHi
    have h1 : 2 * (eHi : ℤ) - (1 + (term 0 : ℤ)) ≤ ((2 * eHi - (1 + term 0) : ℕ) : ℤ) := by
      by_cases hle : 1 + term 0 ≤ 2 * eHi
      · rw [Nat.cast_sub hle]; push_cast; linarith
      · omega
    linarith only [h1, heHiZ, hlast_le]
  have hquad : 4 * (((2 * (e : ℤ) - 1 - f k) * x) - (x : ℤ) * x) ≤
      (((2 * eHi - (1 + term 0) : ℕ) : ℤ)) ^ 2 := by
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
    have hmul1 : (2 * (e : ℤ) - 1 - f k) * (x : ℤ) ≤ ((2 * eHi - (1 + term 0) : ℕ) : ℤ) * (x : ℤ) :=
      mul_le_mul_of_nonneg_right hM_le hx0
    linarith only [hmul1, sq_nonneg (((2 * eHi - (1 + term 0) : ℕ) : ℤ) - 2 * (x : ℤ))]
  have hspecZ : 4 * (r : ℤ) * ((k : ℤ) * ((r : ℤ) - 1 + 2 * eHi)) +
      (((2 * eHi - (1 + term 0) : ℕ) : ℤ)) ^ 2 < 4 * (r : ℤ) * ((∑ t ∈ range k, term t : ℕ) : ℤ) := by
    have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Nat.cast_sub (by omega)
    have hspec' : ((4 * r * (k * (r - 1 + 2 * eHi)) +
        (2 * eHi - (1 + term 0)) * (2 * eHi - (1 + term 0)) : ℕ) : ℤ) <
        ((4 * r * ∑ t ∈ range k, term t : ℕ) : ℤ) := Nat.cast_lt.mpr hspec
    push_cast [h1] at hspec'
    rw [← Nat.cast_sum] at hspec'
    linarith only [hspec',
      show (((2 * eHi - (1 + term 0) : ℕ) : ℤ)) ^ 2 =
           ((2 * eHi - (1 + term 0) : ℕ) : ℤ) * ((2 * eHi - (1 + term 0) : ℕ) : ℤ) by ring]
  have heHiZ : (e : ℤ) ≤ (eHi : ℤ) := by exact_mod_cast heHi
  have hrZ : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
  have hkZ : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hrmul : 4 * (r : ℤ) * ((∑ t ∈ range k, term t : ℕ) : ℤ) ≤ 4 * (r : ℤ) * (∑ j ∈ Icc 1 k, f j) :=
    mul_le_mul_of_nonneg_left hsum_term (by linarith only [hrZ])
  have hke : (r : ℤ) * (k : ℤ) * (2 * (e : ℤ)) ≤ (r : ℤ) * (k : ℤ) * (2 * (eHi : ℤ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [heHiZ]) (mul_nonneg hrZ hkZ)
  linarith only [hbudget, hquad, hspecZ, hrmul, hke,
    show 4 * ((r : ℤ) * k * ((r : ℤ) - 1 + 2 * e) + (x : ℤ) * ((x : ℤ) - 1) + 2 * ((e : ℤ) - x) * x - (x : ℤ) * f k) =
         4 * (r : ℤ) * ((k : ℤ) * ((r : ℤ) - 1)) + 4 * ((r : ℤ) * (k : ℤ) * (2 * (e : ℤ))) +
         4 * (((2 * (e : ℤ) - 1 - f k) * x) - (x : ℤ) * x) by ring,
    show 4 * (r : ℤ) * ((k : ℤ) * ((r : ℤ) - 1 + 2 * eHi)) =
         4 * (r : ℤ) * ((k : ℤ) * ((r : ℤ) - 1)) + 4 * ((r : ℤ) * (k : ℤ) * (2 * (eHi : ℤ))) by ring]

/-- info: 'LeanCH.AboveDiagonal.rampV3_close_of_auxiliary_degrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rampV3_close_of_auxiliary_degrees

end LeanCH.AboveDiagonal

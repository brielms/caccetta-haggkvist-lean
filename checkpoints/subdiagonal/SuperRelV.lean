import checkpoints.subdiagonal.PeelSharp

/-!
# Symmetric Delta-Boosted `RelV` Engine (`SuperRelV`)
(`checkpoints/subdiagonal/SuperRelV.lean`)

Strengthens `CollarRelV` / `CompleteFanDichotomy` with **THREE simultaneous zero-cost
soundness upgrades**:

1. **Symmetric `RelV` Double Counting (ALL `1 ≤ b < q`, `a = q - b`):**
   Since `RelV D V b x z` and `RelV D V (q - b) z x` are disjoint for EVERY `1 ≤ b < q`
   (no `2 * b ≤ q` or `b ≤ k` restriction needed!), summing `(inR_b z).card + (outR_{q - b} z).card ≤ U.card - 1`
   and using `∑ inR_b = ∑ outR_b` gives:
   `∑ z ∈ U, ((outR_{q - b} z).card + (outR_b z).card) ≤ U.card * (U.card - 1)`.
2. **Projected Deficiency Completion Boost on BOTH Radii (`b` AND `q - b`!):**
   By `exists_deficiency_completion_proj`, every `F`-walk `e z →* e x` of length `1 ≤ m ≤ R`
   in `Uc` projects via `p : Uc → U ∪ S ⊆ V` to a valid `D`-walk `z →* x` in `V` of length `m`!
   Hence `outR_R(z) ≥ deltaSharp(R, j)` holds for **BOTH** `R = q - b` AND `R = b`!!
3. **Exact `ellTrue(R, j)` + `dpMonoSharp(R, N - h)` + `billSharp` (`peelSharp` + `e0`-save):**
   `outR_R(z) ≥ max (ellTrue r k R N loss P j) (deltaMaxSharp q r k R N loss P ds j)`
   for BOTH `R = q - b` and `R = b`, under local `¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2))`!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.Subdiagonal

open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.AboveDiagonal LeanCH.Results

/-! ### 1. Exact `ellTrue`, `dpMonoSharp`, `deltaSharp`, and `gSuper` Definitions -/

/-- Exact lower bound on `|puncture D V z R ∩ U|` for `z ∈ L j` (`t = k - j`), valid for ANY `R`. -/
def ellTrue (r k R nCard loss : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  let t := k - j
  if R ≤ t then P R
  else
    let v0 := P t
    let v1 := if t + 1 ≤ R then max v0 (P (t + 1) - nCard) else v0
    if t + 2 ≤ R then max v1 (P (t + 2) + loss + 1 - r - nCard) else v1

theorem ellTrue_antitone_j {r k R nCard loss : ℕ} {P : ℕ → ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    ellTrue r k R nCard loss P j₂ ≤ ellTrue r k R nCard loss P j₁ := by
  have hP_le : ∀ {a b}, a ≤ b → P a ≤ P b := fun hab => by
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hPmono _)
  unfold ellTrue
  set t₁ := k - j₁
  set t₂ := k - j₂
  have ht : t₂ ≤ t₁ := by dsimp only [t₁, t₂]; omega
  by_cases hR2 : R ≤ t₂
  · rw [ite_eq_left hR2, ite_eq_left (by omega : R ≤ t₁)]
  · rw [ite_eq_right hR2]
    by_cases hR1 : R ≤ t₁
    · rw [ite_eq_left hR1]
      dsimp only
      split_ifs with h2 h1 h1' <;>
        repeat (first | apply max_le | exact hP_le (by omega) |
          (have := hP_le (by omega : t₂ + 1 ≤ R); omega) |
          (have := hP_le (by omega : t₂ + 2 ≤ R); omega))
    · rw [ite_eq_right hR1]
      dsimp only
      have h0 : P t₂ ≤ P t₁ := hP_le ht
      have h1 : P (t₂ + 1) - nCard ≤ P (t₁ + 1) - nCard := Nat.sub_le_sub_right (hP_le (by omega)) _
      have h2 : P (t₂ + 2) + loss + 1 - r - nCard ≤ P (t₁ + 2) + loss + 1 - r - nCard :=
        Nat.sub_le_sub_right (Nat.sub_le_sub_right
          (Nat.add_le_add_right (Nat.add_le_add_right (hP_le (by omega)) loss) 1) r) nCard
      have h21 : t₂ + 2 ≤ t₁ + 1 → P (t₂ + 2) + loss + 1 - r - nCard ≤ P (t₁ + 1) - nCard := fun h => by
        have := hP_le h; omega
      split_ifs with c2a c2b c1a c1b c1c c1d <;> omega

/-- Raw DP puncture floor with exact retained jump `P (t + 1) - nMinusH` (sharper when `h = 1`). -/
def dpRawSharp (q d R nMinusH : ℕ) (P : ℕ → ℕ) (t : ℕ) : ℕ :=
  if R ≤ t then P R
  else
    let Mp := if 1 ≤ t then P (t - 1) else 0
    let Mc := P t
    let Mc1 := max (Mc + dpStep q d Mp Mc false) (max Mc (P (t + 1) - nMinusH))
    dpIter q d (R - (t + 1)) Mc Mc1 false

/-- Monotone envelope of `dpRawSharp` over prefix depths `0..t`. -/
def dpMonoSharp (q d R nMinusH : ℕ) (P : ℕ → ℕ) : ℕ → ℕ
  | 0 => dpRawSharp q d R nMinusH P 0
  | t + 1 => max (dpMonoSharp q d R nMinusH P t) (dpRawSharp q d R nMinusH P (t + 1))

theorem dpMonoSharp_mono_t (q d R nMinusH : ℕ) (P : ℕ → ℕ) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → dpMonoSharp q d R nMinusH P t₁ ≤ dpMonoSharp q d R nMinusH P t₂ := by
  intro t₁ t₂ hle
  induction hle with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_max_left _ _)

theorem dpRawSharp_sound {F : CH.Digraph} {U : Finset ℕ} {z q d R nMinusH t : ℕ} {P : ℕ → ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (pref : ∀ s ≤ min t R, P s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ R → P (t + 1) - nMinusH ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (Rq : R ≤ q) :
    dpRawSharp q d R nMinusH P t ≤ (puncture F U z R).card := by
  unfold dpRawSharp
  split
  next atPrefix => exact pref R (by omega)
  next after =>
    have prev : P t ≤ (puncture F U z t).card := pref t (by omega)
    have hprev_m1 : 1 ≤ t → (if 1 ≤ t then P (t - 1) else 0) ≤ (puncture F U z (t - 1)).card := by
      intro ht1; rw [ite_eq_left ht1]; exact pref (t - 1) (by omega)
    have hle_m1 : (if 1 ≤ t then P (t - 1) else 0) ≤ P t := by
      split_ifs with ht1
      · have := hPmono (t - 1); rwa [show t - 1 + 1 = t by omega] at this
      · exact Nat.zero_le _
    have hstep := dpStep_sound_le_q free hz deg d2 dq (by omega) hprev_m1 prev hle_m1
    have hmono1 : P t ≤ (puncture F U z (t + 1)).card :=
      prev.trans (card_le_card (puncture_mono (Nat.le_succ t)))
    have hcurr1 : max (P t + dpStep q d (if 1 ≤ t then P (t - 1) else 0) (P t) false)
        (max (P t) (P (t + 1) - nMinusH)) ≤ (puncture F U z (t + 1)).card :=
      max_le hstep (max_le hmono1 (jump (by omega)))
    have iter := dpIter_sound_le_q free hz deg d2 dq (R - (t + 1)) (t + 1) (P t)
      (max (P t + dpStep q d (if 1 ≤ t then P (t - 1) else 0) (P t) false)
        (max (P t) (P (t + 1) - nMinusH)))
      (by omega) (fun _ => by simpa only [Nat.add_sub_cancel] using prev)
      hcurr1 (le_trans (le_max_left _ _) (le_max_right _ _))
    rwa [show t + 1 + (R - (t + 1)) = R by omega] at iter

theorem dpMonoSharp_sound {F : CH.Digraph} {U : Finset ℕ} {z q d R nMinusH t : ℕ} {P : ℕ → ℕ}
    (free : QFree F U q) (hz : z ∈ U) (deg : ∀ x ∈ U, d ≤ (outN F U x).card)
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (pref : ∀ s ≤ min t R, P s ≤ (puncture F U z s).card)
    (jump : t + 1 ≤ R → P (t + 1) - nMinusH ≤ (puncture F U z (t + 1)).card)
    (d2 : 2 ≤ d) (dq : d ≤ q) (Rq : R ≤ q) :
    dpMonoSharp q d R nMinusH P t ≤ (puncture F U z R).card := by
  induction t with
  | zero => exact dpRawSharp_sound free hz deg hPmono pref jump d2 dq Rq
  | succ t ih =>
    apply max_le
    · apply ih (fun s hs => pref s (by omega))
      intro fit
      exact (Nat.sub_le _ _).trans (pref (t + 1) (by omega))
    · exact dpRawSharp_sound free hz deg hPmono pref jump d2 dq Rq

/-- Sharp `d`-deficiency reach lower bound at radius `R` for `z ∈ L j`. -/
def deltaSharp (q r k R nCard loss d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  let h := max 1 (nCard + d - r)
  dpMonoSharp q d R (nCard - h) P (k - j) - billSharp q r loss nCard d

/-- Maximum of `deltaSharp` over a list `ds` of degrees `d`. -/
def deltaMaxSharp (q r k R nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  ds.foldl (fun acc d => max acc (deltaSharp q r k R nCard loss d P j)) 0

/-- Symmetric delta-boosted pair-reach lower bound `gSuper` on BOTH radii `q - b` and `b`! -/
def gSuper (q r k b nCard loss : ℕ) (P : ℕ → ℕ) (ds : List ℕ) (j : ℕ) : ℕ :=
  max (ellTrue r k (q - b) nCard loss P j) (deltaMaxSharp q r k (q - b) nCard loss P ds j) +
    max (ellTrue r k b nCard loss P j) (deltaMaxSharp q r k b nCard loss P ds j)

theorem deltaMaxSharp_le_of_all {q r k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ} {j m : ℕ}
    (h : ∀ d ∈ ds, deltaSharp q r k R nCard loss d P j ≤ m) :
    deltaMaxSharp q r k R nCard loss P ds j ≤ m := by
  unfold deltaMaxSharp
  suffices ∀ (acc : ℕ), acc ≤ m →
      ds.foldl (fun a d => max a (deltaSharp q r k R nCard loss d P j)) acc ≤ m from
    this 0 (Nat.zero_le m)
  induction ds with
  | nil => intro acc ha; exact ha
  | cons d rest ih =>
    intro acc ha
    exact ih (fun d' hd' => h d' (List.mem_cons_of_mem d hd')) _ (max_le ha (h d List.mem_cons_self))

theorem deltaMaxSharp_antitone_j {q r k R nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    deltaMaxSharp q r k R nCard loss P ds j₂ ≤ deltaMaxSharp q r k R nCard loss P ds j₁ := by
  unfold deltaMaxSharp
  suffices ∀ (a₁ a₂ : ℕ), a₂ ≤ a₁ →
      ds.foldl (fun acc d => max acc (deltaSharp q r k R nCard loss d P j₂)) a₂ ≤
      ds.foldl (fun acc d => max acc (deltaSharp q r k R nCard loss d P j₁)) a₁ from
    this 0 0 le_rfl
  induction ds with
  | nil => intro _ _ ha; exact ha
  | cons d rest ih =>
    intro a₁ a₂ ha
    apply ih
    apply max_le_max ha
    unfold deltaSharp
    exact Nat.sub_le_sub_right (dpMonoSharp_mono_t _ _ _ _ _ (by omega)) _

theorem gSuper_antitone_j {q r k b nCard loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (hPmono : ∀ s, P s ≤ P (s + 1)) (hloss : loss + 1 ≤ r)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
    gSuper q r k b nCard loss P ds j₂ ≤ gSuper q r k b nCard loss P ds j₁ := by
  unfold gSuper
  exact Nat.add_le_add
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxSharp_antitone_j hle))
    (max_le_max (ellTrue_antitone_j hPmono hloss hle) (deltaMaxSharp_antitone_j hle))

/-! ### 2. Walk Projection & Layer Helpers -/

private theorem walk_in_layers_sr {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ m j y x, 1 ≤ j → j + m ≤ k + 2 →
      y ∈ (Icc 1 j).biUnion L → Walk D V y x m →
      x ∈ (Icc 1 (j + m)).biUnion L ∧
        (j + m ≤ k + 1 → Walk D ((Icc 1 (j + m)).biUnion L) y x m)
  | 0, j, y, _, _, _, hy, .refl _ => ⟨by simpa using hy, fun _ => .refl y⟩
  | m + 1, j, y, x, hj1, hjm, hy, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have ⟨hx, hw⟩ := walk_in_layers_sr stepL m (j + 1) v x (by omega) (by omega) hv_in w
      refine ⟨by rwa [show j + 1 + m = j + (m + 1) by omega] at hx, fun hle => ?_⟩
      have hw' : Walk D ((Icc 1 (j + (m + 1))).biUnion L) v x m := by
        have hw1 := hw (by omega)
        rwa [show j + 1 + m = j + (m + 1) by omega] at hw1
      have hv_sub : v ∈ (Icc 1 (j + (m + 1))).biUnion L := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      exact .step hv_sub hvy hw'

private theorem walk_into_US_sr {D : CH.Digraph} {V S : Finset ℕ} {L : ℕ → Finset ℕ} {k : ℕ}
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L) :
    ∀ {m j y x}, 1 ≤ j → j + m ≤ k + 1 →
      y ∈ (Icc 1 j).biUnion L → x ∈ (Icc 1 k).biUnion L ∪ S →
      Walk D V y x m → Walk D ((Icc 1 k).biUnion L ∪ S) y x m
  | 0, _, y, _, _, _, _, _, .refl _ => .refl y
  | 1, _, _, _, _, _, _, hx, .step _ hvy (.refl _) => .step hx hvy (.refl _)
  | m + 2, j, y, x, hj1, hjm, hy, hx, .step (b := v) hv hvy w => by
      have hv_in : v ∈ (Icc 1 (j + 1)).biUnion L := by
        obtain ⟨i, hi, hyi⟩ := mem_biUnion.mp hy
        obtain ⟨hi1, hij⟩ := mem_Icc.mp hi
        have hstep := stepL i hi1 (by omega) y hyi (mem_outN.mpr ⟨hv, hvy⟩)
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hstep
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hva⟩
      have hvU : v ∈ (Icc 1 k).biUnion L ∪ S := by
        obtain ⟨a, ha, hva⟩ := mem_biUnion.mp hv_in
        exact mem_union_left _ (mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1,
          by have := (mem_Icc.mp ha).2; omega⟩, hva⟩)
      exact .step hvU hvy (walk_into_US_sr stepL (by omega) (by omega) hv_in hx w)

private theorem lift_walk_sr {D F : CH.Digraph} {U Uc : Finset ℕ} {e : ℕ → ℕ}
    (he : ∀ v ∈ U, e v ∈ Uc) (harc : ∀ a b, F (e a) (e b) = D a b) :
    ∀ {u v m}, Walk D U u v m → Walk F Uc (e u) (e v) m
  | _, _, _, .refl u => .refl (e u)
  | _, _, _, .step hv huv w => .step (he _ hv) (by rw [harc]; exact huv) (lift_walk_sr he harc w)

private theorem proj_walk_sr {D F : CH.Digraph} {Uc V : Finset ℕ} {p : ℕ → ℕ}
    (hp : ∀ x ∈ Uc, p x ∈ V) (harc : ∀ x y, F x y = D (p x) (p y)) :
    ∀ {u v m}, Walk F Uc u v m → Walk D V (p u) (p v) m
  | _, _, _, .refl u => .refl (p u)
  | _, _, _, .step hv huv w => .step (hp _ hv) (by rw [← harc]; exact huv) (proj_walk_sr hp harc w)

/-! ### 3. Master Symmetric Delta-Boosted `RelV` Sum Theorem (`closed_layer_super_relV_sum`) -/

/-- **Master Symmetric Delta-Boosted `RelV` Theorem (`r = q + 1`, `2 ≤ q`):**
For ANY `1 ≤ b < q` (NO `2 * b ≤ q` or `b ≤ k` restriction!) and local `¬ IsCompleteFan D V q (L (k+1)) (L (k+2))`,
`∑ j ∈ Icc 1 k, (L j).card * gSuper q (q + 1) k b (L (k + 1)).card loss P ds j ≤ U.card * (U.card - 1)`! -/
theorem closed_layer_super_relV_sum {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ}
    {q k b loss : ℕ} {P : ℕ → ℕ} {ds : List ℕ}
    (free : QFree D V q) (hq2 : 2 ≤ q) (hk1 : 1 ≤ k) (hb1 : 1 ≤ b) (hbq : b < q)
    (sub : ∀ i, 1 ≤ i → i ≤ k + 2 → L i ⊆ V)
    (disj : ∀ i j, 1 ≤ i → i ≤ k + 2 → 1 ≤ j → j ≤ k + 2 → i ≠ j → Disjoint (L i) (L j))
    (stepL : ∀ i, 1 ≤ i → i ≤ k + 1 → ∀ v ∈ L i, outN D V v ⊆ (Icc 1 (i + 1)).biUnion L)
    (deg : ∀ v ∈ V, q + 1 ≤ (outN D V v).card)
    (noPairFan : ¬ IsCompleteFan D V q (L (k + 1)) (L (k + 2)))
    (hPmono : ∀ s, P s ≤ P (s + 1))
    (low : ∀ v ∈ V, ∀ s, s ≤ k + 1 → P s ≤ (puncture D V v s).card)
    (short : (L (k + 2)).card + loss < q + 1)
    (npos : 1 ≤ (L (k + 1)).card) (nq : (L (k + 1)).card ≤ q * q)
    (hsafe_or : ((L (k + 1)).card - 1) / q ≤ loss ∨ (loss = 0 ∧ (L (k + 1)).card = q + 1))
    (hds : ∀ d ∈ ds, 2 ≤ d ∧ d ≤ q) :
    ∑ j ∈ Icc 1 k, (L j).card * gSuper q (q + 1) k b (L (k + 1)).card loss P ds j ≤
      ((Icc 1 k).biUnion L).card * (((Icc 1 k).biUnion L).card - 1) := by
  classical
  let U := (Icc 1 k).biUnion L
  let N := L (k + 1)
  let T := L (k + 2)
  have hUV : U ⊆ V := fun v hv => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    exact sub i (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega) hvi
  have hNV : N ⊆ V := sub (k + 1) (by omega) (by omega)
  have hTV : T ⊆ V := sub (k + 2) (by omega) le_rfl
  have hUN : Disjoint U N := disjoint_left.mpr fun v hvU hvN => by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hvU
    exact disjoint_left.mp (disj i (k + 1) (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (by omega) (by omega) (by have := (mem_Icc.mp hi).2; omega)) hvi hvN
  have hNT : Disjoint N T := disj (k + 1) (k + 2) (by omega) (by omega) (by omega) le_rfl (by omega)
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
  -- Universal radius-`R` `ellTrue` lower bound on `outR_R(z)` for ANY `1 ≤ R < q`!
  have houtR_ell : ∀ R, 1 ≤ R → R < q → ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      ellTrue (q + 1) k R N.card loss P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzV : z ∈ V := sub j hj1 (by omega) hz
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hsub_pure : ∀ s, s ≤ min R t → puncture D V z s ⊆ U.filter (fun x => RelV D V R z x) := by
      intro s hs x hx
      obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hx
      obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
      have hw := bfs_depth m x hxm
      have hmem := (walk_in_layers_sr stepL m j z x hj1 (by omega) hz_in hw).1
      have hxU : x ∈ U := by
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
        exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, by have := (mem_Icc.mp ha).2; omega⟩, hxa⟩
      have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hx)
      exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
    unfold ellTrue; dsimp only
    by_cases hRt : R ≤ t
    · rw [ite_eq_left hRt]
      exact (low z hzV R (by omega)).trans (card_le_card (hsub_pure R (by omega)))
    · rw [ite_eq_right hRt]
      have hv0 : P t ≤ (U.filter (fun x => RelV D V R z x)).card :=
        (low z hzV t (by omega)).trans (card_le_card (hsub_pure t (by omega)))
      have hv1 : t + 1 ≤ R → P (t + 1) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h1
        have hsub : puncture D V z (t + 1) \ N ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxN⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_sr stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · have haeq : a = k + 1 := by have := (mem_Icc.mp ha).2; omega
              exact (hxN (show x ∈ L (k + 1) from haeq ▸ hxa)).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low z hzV (t + 1) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N)
        have hc3 := card_le_card hsub
        omega
      have hv2 : t + 2 ≤ R → P (t + 2) + loss + 1 - (q + 1) - N.card ≤ (U.filter (fun x => RelV D V R z x)).card := by
        intro h2
        have hsub : puncture D V z (t + 2) \ (N ∪ T) ⊆ U.filter (fun x => RelV D V R z x) := by
          intro x hx
          obtain ⟨hxp, hxNT⟩ := Finset.mem_sdiff.mp hx
          obtain ⟨m, hm, hxm⟩ := mem_biUnion.mp hxp
          obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
          have hw := bfs_depth m x hxm
          have hmem := (walk_in_layers_sr stepL m j z x hj1 (by omega) hz_in hw).1
          have hxU : x ∈ U := by
            obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hmem
            by_cases hak : a ≤ k
            · exact mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨(mem_Icc.mp ha).1, hak⟩, hxa⟩
            · by_cases hak1 : a = k + 1
              · exact (hxNT (mem_union_left _ (show x ∈ L (k + 1) from hak1 ▸ hxa))).elim
              · have haeq : a = k + 2 := by have := (mem_Icc.mp ha).2; omega
                exact (hxNT (mem_union_right _ (show x ∈ L (k + 2) from haeq ▸ hxa))).elim
          have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hxp)
          exact mem_filter.mpr ⟨hxU, hne, m, by omega, hw⟩
        have hc1 := low z hzV (t + 2) (by omega)
        have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 2)) (t := N ∪ T)
        have hc3 := card_union_le N T
        have hc4 := card_le_card hsub
        dsimp only [N, T] at hc2 hc3 hc4 ⊢; omega
      split_ifs with c1 c2 c3
      · exact max_le (max_le hv0 (hv1 c2)) (hv2 c1)
      · exact max_le hv0 (hv2 c1)
      · exact max_le hv0 (hv1 c3)
      · exact hv0
  -- Universal radius-`R` `deltaSharp` lower bound on `outR_R(z)` via projected deficiency completion!
  have houtR_delta : ∀ R, 1 ≤ R → R < q → ∀ d ∈ ds, ∀ j ∈ Icc 1 k, ∀ z ∈ L j,
      deltaSharp q (q + 1) k R N.card loss d P j ≤ (U.filter (fun x => RelV D V R z x)).card := by
    intro R hR1 hRq d hd
    obtain ⟨hd2, hdq⟩ := hds d hd
    let h := max 1 (N.card + d - (q + 1))
    have hdh : h ≤ N.card := by dsimp only [h, N]; omega
    obtain ⟨S, sn, sc, hpos, hcost⟩ :=
      closed_shell_retained_budget_sharp (U := U) (N := N) (T := T)
        (d := d) (h := h) (loss := loss) free hq2 hNV hTV hUN hNT hclosedU hclosedN
        (fun v hv => deg v (hUV hv)) (fun z hz => deg z (hNV hz)) noPairFan
        nq (le_max_left _ _) hdh (by dsimp only [h]; omega) (by omega) short hsafe_or
    have hUSV : U ∪ S ⊆ V := union_subset hUV (sn.trans hNV)
    obtain ⟨F, Uc, eMap, pMap, hFfree, hFdeg, hUcsz, heInj, heMem, hpe, hpUS, hFarc⟩ :=
      exists_deficiency_completion_proj (d := d) (free.mono_set hUSV) hpos
    have hUc_le : Uc.card ≤ U.card + billSharp q (q + 1) loss N.card d := by
      dsimp only [billSharp, h] at hcost ⊢; omega
    have hpV : ∀ x ∈ Uc, pMap x ∈ V := fun x hx => hUSV (hpUS x hx)
    have hFarc_e : ∀ u v, F (eMap u) (eMap v) = D u v := fun u v => by rw [hFarc, hpe, hpe]
    have hNS_card : (N \ S).card = N.card - h := by
      have := card_sdiff_add_card_eq_card sn; omega
    intro j hj z hz
    obtain ⟨hj1, hjk⟩ := mem_Icc.mp hj
    have hzU : z ∈ U := mem_biUnion.mpr ⟨j, hj, hz⟩
    have hez : eMap z ∈ Uc := heMem z (mem_union_left _ hzU)
    have hz_in : z ∈ (Icc 1 j).biUnion L := mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj1, le_rfl⟩, hz⟩
    set t := k - j
    have hpref : ∀ s ≤ min t R, P s ≤ (puncture F Uc (eMap z) s).card := by
      intro s hs
      have hsub : (puncture D V z s).image eMap ⊆ puncture F Uc (eMap z) s := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hms⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have ⟨hw_in, hwkU⟩ := walk_in_layers_sr stepL m j z w hj1 (by omega) hz_in hwk
        have hwkUS : Walk D (U ∪ S) z w m :=
          (hwkU (by omega)).mono fun u hu => by
            obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hu
            exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1,
              by have := (mem_Icc.mp hc).2; omega⟩, huc⟩)
        have hwF := lift_walk_sr heMem hFarc_e hwkUS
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
    have hjump : t + 1 ≤ R → P (t + 1) - (N.card - h) ≤ (puncture F Uc (eMap z) (t + 1)).card := by
      intro _
      have hsub : (puncture D V z (t + 1) \ (N \ S)).image eMap ⊆ puncture F Uc (eMap z) (t + 1) := by
        intro x hx
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
        obtain ⟨hwp, hwNS⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hwp
        obtain ⟨hm1, hmt⟩ := mem_Icc.mp hm
        have hwk := bfs_depth m w hwm
        have hw_in := (walk_in_layers_sr stepL m j z w hj1 (by omega) hz_in hwk).1
        have hwUS : w ∈ U ∪ S := by
          obtain ⟨c, hc, hwc⟩ := mem_biUnion.mp hw_in
          by_cases hck : c ≤ k
          · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_Icc.mpr ⟨(mem_Icc.mp hc).1, hck⟩, hwc⟩)
          · have hceq : c = k + 1 := by have := (mem_Icc.mp hc).2; omega
            have hwN : w ∈ N := show w ∈ L (k + 1) from hceq ▸ hwc
            by_cases hwS : w ∈ S
            · exact mem_union_right _ hwS
            · exact (hwNS (Finset.mem_sdiff.mpr ⟨hwN, hwS⟩)).elim
        have hwkUS := walk_into_US_sr stepL hj1 (by omega) hz_in hwUS hwk
        have hwF := lift_walk_sr heMem hFarc_e hwkUS
        have hne : eMap w ≠ eMap z := fun h => root_not_mem_puncture ((heInj h) ▸ hwp)
        have hball : eMap w ∈ ball F Uc (eMap z) (t + 1) := mem_ball.mpr ⟨heMem w hwUS, m, hmt, hwF⟩
        rw [ball_eq_insert_puncture hez (t + 1), mem_insert] at hball
        exact hball.resolve_left hne
      have hc1 := low z (hUV hzU) (t + 1) (by omega)
      have hc2 := card_le_card_sdiff_add_card (s := puncture D V z (t + 1)) (t := N \ S)
      have hc3 := card_le_card hsub
      rw [card_image_of_injective _ heInj] at hc3
      omega
    have hdp := dpMonoSharp_sound hFfree hez hFdeg hPmono hpref hjump hd2 hdq (by omega)
    -- Project every `eMap x ∈ puncture F Uc (eMap z) R` (`x ∈ U`) to `RelV D V R z x`!
    let A := U.filter (fun x => RelV D V R z x)
    have hsub_Uc : puncture F Uc (eMap z) R ⊆ A.image eMap ∪ (Uc \ U.image eMap) := by
      intro w hw
      have hwUc : w ∈ Uc := puncture_sub hez hw
      by_cases hwU : w ∈ U.image eMap
      · obtain ⟨x, hxU, rfl⟩ := mem_image.mp hwU
        have hne : z ≠ x := fun heq => root_not_mem_puncture (heq ▸ hw)
        obtain ⟨m, hm, hwm⟩ := mem_biUnion.mp hw
        obtain ⟨hm1, hmR⟩ := mem_Icc.mp hm
        have hwkF := bfs_depth m (eMap x) hwm
        have hwkD := proj_walk_sr hpV hFarc hwkF
        rw [hpe z, hpe x] at hwkD
        exact mem_union_left _ (mem_image.mpr ⟨x, mem_filter.mpr ⟨hxU, hne, m, hmR, hwkD⟩, rfl⟩)
      · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwUc, hwU⟩)
    have heU_sub : U.image eMap ⊆ Uc := fun w hw => by
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp hw; exact heMem x (mem_union_left _ hxU)
    have hc_part := card_sdiff_add_card_eq_card heU_sub
    rw [card_image_of_injective _ heInj] at hc_part
    have hc_sub := (card_le_card hsub_Uc).trans (card_union_le _ _)
    rw [card_image_of_injective _ heInj] at hc_sub
    unfold deltaSharp; dsimp only [h, A, t] at hc_sub hUc_le hdp ⊢
    omega
  -- Symmetric double counting on `U` for `(b, q - b)`!
  set a := q - b
  have ha1 : 1 ≤ a := by dsimp only [a]; omega
  have haq : a < q := by dsimp only [a]; omega
  have hpt_pair : ∀ z ∈ U,
      (U.filter (fun y => RelV D V b y z)).card + (U.filter (fun x => RelV D V a z x)).card + 1 ≤ U.card := by
    intro z hzU
    let inB := U.filter (fun y => RelV D V b y z)
    let outA := U.filter (fun x => RelV D V a z x)
    have hdisj : Disjoint inB outA := disjoint_left.mpr fun w h1 h2 => by
      obtain ⟨h1ne, m1, hm1b, wk1⟩ := (mem_filter.mp h1).2
      obtain ⟨h2ne, m2, hm2a, wk2⟩ := (mem_filter.mp h2).2
      have hm1 : 1 ≤ m1 := by cases wk1 with | refl => exact (h1ne rfl).elim | step _ _ _ => omega
      have hm2 : 1 ≤ m2 := by cases wk2 with | refl => exact (h2ne rfl).elim | step _ _ _ => omega
      exact free w (m1 + m2) (by omega) (by dsimp only [a] at hm2a; omega) (wk1.append wk2)
    have hnotin1 : z ∉ inB := fun h => relV_irrefl (mem_filter.mp h).2
    have hnotin2 : z ∉ outA := fun h => relV_irrefl (mem_filter.mp h).2
    have hsub : insert z (inB ∪ outA) ⊆ U :=
      insert_subset hzU (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hnotin1, hnotin2]), card_union_of_disjoint hdisj] at hc
    dsimp only [inB, outA] at hc; omega
  have hsum_in_out : ∑ z ∈ U, (U.filter (fun y => RelV D V b y z)).card =
      ∑ z ∈ U, (U.filter (fun x => RelV D V b z x)).card := by
    simp_rw [card_filter]
    exact sum_comm
  have hsum_upper : ∑ z ∈ U, ((U.filter (fun x => RelV D V a z x)).card +
        (U.filter (fun x => RelV D V b z x)).card) ≤ U.card * (U.card - 1) := by
    have hsum_le : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card +
          (U.filter (fun x => RelV D V a z x)).card) + U.card ≤ U.card * U.card := by
      have h1 : ∑ z ∈ U, ((U.filter (fun y => RelV D V b y z)).card +
            (U.filter (fun x => RelV D V a z x)).card + 1) ≤ ∑ _z ∈ U, U.card :=
        sum_le_sum fun z hz => hpt_pair z hz
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_const, smul_eq_mul] at h1
      exact h1
    rw [sum_add_distrib, hsum_in_out] at hsum_le
    rw [sum_add_distrib]
    have hmul : U.card * U.card = U.card * (U.card - 1) + U.card := by
      rcases Nat.eq_zero_or_pos U.card with h0 | hpos
      · simp [h0]
      · conv_lhs => rw [show U.card = (U.card - 1) + 1 by omega]
        rw [Nat.mul_add, Nat.mul_one, Nat.sub_add_cancel hpos]
    omega
  have hdisjU : Set.PairwiseDisjoint (Icc 1 k : Set ℕ) L := fun i hi j hj hne =>
    disj i j (mem_Icc.mp hi).1 (by have := (mem_Icc.mp hi).2; omega)
      (mem_Icc.mp hj).1 (by have := (mem_Icc.mp hj).2; omega) hne
  have hsum_lower : ∑ j ∈ Icc 1 k, (L j).card * gSuper q (q + 1) k b N.card loss P ds j ≤
      ∑ z ∈ U, ((U.filter (fun x => RelV D V a z x)).card +
        (U.filter (fun x => RelV D V b z x)).card) := by
    change _ ≤ ∑ z ∈ (Icc 1 k).biUnion L, _
    rw [sum_biUnion hdisjU]
    refine sum_le_sum fun j hj => ?_
    calc (L j).card * gSuper q (q + 1) k b N.card loss P ds j
        = ∑ _z ∈ L j, gSuper q (q + 1) k b N.card loss P ds j := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ z ∈ L j, ((U.filter (fun x => RelV D V a z x)).card +
            (U.filter (fun x => RelV D V b z x)).card) := by
          refine sum_le_sum fun z hz => ?_
          unfold gSuper
          have ha_ell := houtR_ell a ha1 haq j hj z hz
          have ha_del := deltaMaxSharp_le_of_all fun d hd => houtR_delta a ha1 haq d hd j hj z hz
          have hb_ell := houtR_ell b hb1 hbq j hj z hz
          have hb_del := deltaMaxSharp_le_of_all fun d hd => houtR_delta b hb1 hbq d hd j hj z hz
          dsimp only [a] at ha_ell ha_del
          exact Nat.add_le_add (max_le ha_ell ha_del) (max_le hb_ell hb_del)
  exact hsum_lower.trans hsum_upper

end LeanCH.Subdiagonal

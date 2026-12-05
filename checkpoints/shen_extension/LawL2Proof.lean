import checkpoints.shen_extension.LawL2
import checkpoints.shen_extension.LawA

/-!
# L2 at `(r, q) = (9, 4)`: the lone heads

Setting: `QFree D V 4`, every out-degree `9`, a root `u` with heads `X = outN u` and second layer
`Y = layer 2 u` of `8` labels, every head with second layer `≤ 9`.

A head is *lone* when it has exactly one head in `X` (then it heads all of `Y`). Under the
**no-return** condition `NoRet` (no arc from `Y` back to `X`):

* `kset_le_one`: every head `x` has at most one head of `u` at distance exactly two
  (`K x = layer 2 x ∩ X`): a row `b` of `B = outN x ∩ Y` with at most one head in `B` (it exists:
  `order_deg`, `|B| ≤ 8`) has eight heads in `layer 2 x \ X`.
* `lone_head_lone`: the `X`-head of a lone head is lone; `lone_exists` (the rigid host
  `host_two_out` on the nine heads); so the lone heads keep minimum out-degree one and number
  at least five (`order_one`).
* `not_five`: not exactly five lone heads (the sink argument in `Y`).
* `headLaw_of_noRet`: L2. With `m ≥ 6` lone heads, each reaching at most two other heads within
  two steps, the restricted ledger on the lone heads gives `≥ m (m - 5) ≥ 6` ordered gaps.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.LawL2Proof
open Finset BRq2 BRq3 FifthStripAll RigidHost LoopCollar
open DotTwoPassShellTransport (layer layer_subset)
open ShapeClimbRoot (mem_layer)
open ReachLedger (gap mem_gap)
open ThinSuppliers (lone mem_lone lone_subset lone_near)
open ThirtySix (headGaps HeadLaw LawA)

variable {D : CH.Digraph} {V : Finset ℕ}

/-! ### Short cycles -/

theorem cyc3 (free : QFree D V 4) {a b c : ℕ} (hb : b ∈ V) (hc : c ∈ V) (ha : a ∈ V)
    (ab : D a b = true) (bc : D b c = true) (ca : D c a = true) : False :=
  free a 3 (by norm_num) (by norm_num) (.step hb ab (.step hc bc (.step ha ca (.refl a))))

theorem cyc4 (free : QFree D V 4) {a b c d : ℕ} (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (ha : a ∈ V) (ab : D a b = true) (bc : D b c = true) (cd : D c d = true) (da : D d a = true) :
    False :=
  free a 4 (by norm_num) (by norm_num)
    (.step hb ab (.step hc bc (.step hd cd (.step ha da (.refl a)))))

theorem cyc2 (free : QFree D V 4) {a b : ℕ} (ha : a ∈ V) (hb : b ∈ V)
    (ab : D a b = true) (ba : D b a = true) : False :=
  digonfree free (by norm_num) ha hb ab ba

theorem noloop (free : QFree D V 4) {a : ℕ} (ha : a ∈ V) (aa : D a a = true) : False :=
  loopfree free (by norm_num) ha aa

/-- A label two steps from `x`, not `x` and not a head of `x`, is in the second layer. -/
theorem in_layer2 {x w m : ℕ} (xV : x ∈ V) (mV : m ∈ V) (wV : w ∈ V) (xm : D x m = true)
    (mw : D m w = true) (wx : w ≠ x) (wo : w ∉ outN D V x) : w ∈ layer D V 2 x := by
  have m1 : m ∈ ball D V x 1 := mem_ball_one_of_out (mem_outN.mpr ⟨mV, xm⟩)
  refine mem_layer.mpr ⟨ball_step m1 wV mw, fun h => ?_⟩
  rcases (mem_ball_one xV).mp h with e | e
  · exact wx e
  · exact wo e

/-- The two-ball is the label, its heads and its second layer. -/
theorem ball2_sub {x : ℕ} (xV : x ∈ V) :
    ball D V x 2 ⊆ insert x (outN D V x ∪ layer D V 2 x) := by
  intro w hw
  by_cases h1 : w ∈ ball D V x 1
  · rcases (mem_ball_one xV).mp h1 with e | e
    · exact e ▸ mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ e)
  · exact mem_insert_of_mem (mem_union_right _ (mem_layer.mpr ⟨hw, h1⟩))


/-! ### The sink argument in the second layer -/

theorem four_cover {B : Finset ℕ} (hB : B.card ≤ 4) {a b c d : ℕ} (ha : a ∈ B) (hb : b ∈ B)
    (hc : c ∈ B) (hd : d ∈ B) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (cd : c ≠ d) : ∀ x ∈ B, x = a ∨ x = b ∨ x = c ∨ x = d := by
  intro x hx
  by_contra h
  push Not at h
  obtain ⟨xa, xb, xc, xd⟩ := h
  have m1 : b ∈ B.erase a := mem_erase.mpr ⟨Ne.symm ab, hb⟩
  have m2 : c ∈ (B.erase a).erase b := mem_erase.mpr ⟨Ne.symm bc, mem_erase.mpr ⟨Ne.symm ac, hc⟩⟩
  have m3 : d ∈ ((B.erase a).erase b).erase c :=
    mem_erase.mpr ⟨Ne.symm cd, mem_erase.mpr ⟨Ne.symm bd, mem_erase.mpr ⟨Ne.symm ad, hd⟩⟩⟩
  have mx : x ∈ (((B.erase a).erase b).erase c).erase d :=
    mem_erase.mpr ⟨xd, mem_erase.mpr ⟨xc, mem_erase.mpr ⟨xb, mem_erase.mpr ⟨xa, hx⟩⟩⟩⟩
  have := card_pos.mpr ⟨x, mx⟩
  rw [card_erase_of_mem m3, card_erase_of_mem m2, card_erase_of_mem m1, card_erase_of_mem ha] at this
  omega

theorem pick {x : ℕ} {S : Finset ℕ} (h : 1 ≤ (outN D V x ∩ S).card) : ∃ v ∈ S, v ∈ V ∧ D x v = true := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (outN D V x ∩ S).card by omega)
  obtain ⟨vo, vS⟩ := mem_inter.mp hv
  exact ⟨v, vS, (mem_outN.mp vo).1, (mem_outN.mp vo).2⟩

theorem inter_le_one {x a : ℕ} {S : Finset ℕ} (h : ∀ v ∈ S, D x v = true → v = a) :
    (outN D V x ∩ S).card ≤ 1 := by
  refine card_le_one.mpr (fun v hv w hw => ?_)
  rw [h v (mem_inter.mp hv).2 (mem_outN.mp (mem_inter.mp hv).1).2,
    h w (mem_inter.mp hw).2 (mem_outN.mp (mem_inter.mp hw).1).2]

theorem inter_zero {x : ℕ} {S : Finset ℕ} (h : ∀ v ∈ S, ¬ D x v = true) :
    (outN D V x ∩ S).card = 0 :=
  card_eq_zero.mpr (eq_empty_of_forall_notMem (fun v hv =>
    h v (mem_inter.mp hv).2 (mem_outN.mp (mem_inter.mp hv).1).2))

/-- A label missing `o` and pointing to at least three labels of `O` (`|O| = 4`) points to all of
`O` but `o`. -/
theorem full_but {x o : ℕ} {O : Finset ℕ} (Oc : O.card = 4) (oO : o ∈ O) (xo : ¬ D x o = true)
    (three : 3 ≤ (outN D V x ∩ O).card) : ∀ w ∈ O.erase o, D x w = true := by
  have sub : outN D V x ∩ O ⊆ O.erase o := fun w hw =>
    mem_erase.mpr ⟨fun e => xo (e ▸ (mem_outN.mp (mem_inter.mp hw).1).2), (mem_inter.mp hw).2⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_erase_of_mem oO]; omega)
  intro w hw
  rw [← eq] at hw
  exact (mem_outN.mp (mem_inter.mp hw).1).2

/-- **The sink argument.** Two disjoint-free sets `B`, `O` of four labels: every row of `B` has
at least four heads in `B ∪ O`, every row of `O` at least one. Impossible in a `4`-free digraph. -/
theorem chain (free : QFree D V 4) {B O : Finset ℕ} (_BV : B ⊆ V) (OV : O ⊆ V)
    (Bc : B.card = 4) (Oc : O.card = 4)
    (hB : ∀ b ∈ B, 4 ≤ (outN D V b ∩ B).card + (outN D V b ∩ O).card)
    (hO : ∀ y ∈ O, 1 ≤ (outN D V y ∩ B).card + (outN D V y ∩ O).card) : False := by
  classical
  obtain ⟨o, oO, osink⟩ := exists_sink (free.mono_set OV) (card_pos.mp (by omega)) (by omega)
  have oV := OV oO
  have noO : (outN D V o ∩ O).card = 0 := inter_zero (fun v hv => osink v hv)
  -- rows of `B` missing `o` have a head in `B`
  have missO : ∀ b, ¬ D b o = true → (outN D V b ∩ O).card ≤ 3 := by
    intro b bo
    have sub : outN D V b ∩ O ⊆ O.erase o := fun w hw =>
      mem_erase.mpr ⟨fun e => bo (e ▸ (mem_outN.mp (mem_inter.mp hw).1).2), (mem_inter.mp hw).2⟩
    have := card_le_card sub
    rw [card_erase_of_mem oO] at this
    omega
  obtain ⟨v0, v0B, v0V, ov0⟩ := pick (D := D) (V := V) (x := o) (S := B)
    (by have := hO o oO; have := noO; omega)
  have v0o : ¬ D v0 o = true := fun h => cyc2 free oV v0V ov0 h
  obtain ⟨v1, v1B, v1V, v01⟩ := pick (D := D) (V := V) (x := v0) (S := B)
    (by have := hB v0 v0B; have := missO v0 v0o; omega)
  have v1o : ¬ D v1 o = true := fun h => cyc3 free v0V v1V oV ov0 v01 h
  obtain ⟨v2, v2B, v2V, v12⟩ := pick (D := D) (V := V) (x := v1) (S := B)
    (by have := hB v1 v1B; have := missO v1 v1o; omega)
  have v2o : ¬ D v2 o = true := fun h => cyc4 free v0V v1V v2V oV ov0 v01 v12 h
  obtain ⟨v3, v3B, v3V, v23⟩ := pick (D := D) (V := V) (x := v2) (S := B)
    (by have := hB v2 v2B; have := missO v2 v2o; omega)
  have n01 : v0 ≠ v1 := fun e => by rw [e] at v01; exact noloop free v1V v01
  have n12 : v1 ≠ v2 := fun e => by rw [e] at v12; exact noloop free v2V v12
  have n23 : v2 ≠ v3 := fun e => by rw [e] at v23; exact noloop free v3V v23
  have n02 : v0 ≠ v2 := fun e => cyc2 free v0V v1V v01 (by rw [e]; exact v12)
  have n13 : v1 ≠ v3 := fun e => cyc2 free v1V v2V v12 (by rw [e]; exact v23)
  have n03 : v0 ≠ v3 := fun e => cyc3 free v1V v2V v0V v01 v12 (by rw [e]; exact v23)
  have cov := four_cover (B := B) (by omega) v0B v1B v2B v3B n01 n02 n03 n12 n13 n23
  -- `v3` has no head in `B`, so it heads all of `O`
  have v3B0 : (outN D V v3 ∩ B).card = 0 := by
    refine inter_zero (fun x hx h => ?_)
    rcases cov x hx with rfl | rfl | rfl | rfl
    · exact cyc4 free v1V v2V v3V v0V v01 v12 v23 h
    · exact cyc3 free v2V v3V v1V v12 v23 h
    · exact cyc2 free v2V v3V v23 h
    · exact noloop free v3V h
  have v3all : O ⊆ outN D V v3 := by
    have := hB v3 v3B
    have eq := eq_of_subset_of_card_le (inter_subset_right : outN D V v3 ∩ O ⊆ O) (by omega)
    intro w hw
    rw [← eq] at hw
    exact (mem_inter.mp hw).1
  have v3o : D v3 o = true := (mem_outN.mp (v3all oO)).2
  -- `v0`, `v1`, `v2` have one head in `B` each, so they head all of `O` but `o`
  have v0B1 : (outN D V v0 ∩ B).card ≤ 1 := by
    refine inter_le_one (a := v1) (fun x hx h => ?_)
    rcases cov x hx with rfl | rfl | rfl | rfl
    · exact (noloop free v0V h).elim
    · rfl
    · exact (cyc4 free v0V v2V v3V oV ov0 h v23 v3o).elim
    · exact (cyc3 free v0V v3V oV ov0 h v3o).elim
  have v1B1 : (outN D V v1 ∩ B).card ≤ 1 := by
    refine inter_le_one (a := v2) (fun x hx h => ?_)
    rcases cov x hx with rfl | rfl | rfl | rfl
    · exact (cyc2 free v0V v1V v01 h).elim
    · exact (noloop free v1V h).elim
    · rfl
    · exact (cyc4 free v0V v1V v3V oV ov0 v01 h v3o).elim
  have v2B1 : (outN D V v2 ∩ B).card ≤ 1 := by
    refine inter_le_one (a := v3) (fun x hx h => ?_)
    rcases cov x hx with rfl | rfl | rfl | rfl
    · exact (cyc3 free v1V v2V v0V v01 v12 h).elim
    · exact (cyc2 free v1V v2V v12 h).elim
    · exact (noloop free v2V h).elim
    · rfl
  have v0all := full_but (D := D) (V := V) Oc oO v0o (by have := hB v0 v0B; omega)
  have v1all := full_but (D := D) (V := V) Oc oO v1o (by have := hB v1 v1B; omega)
  have v2all := full_but (D := D) (V := V) Oc oO v2o (by have := hB v2 v2B; omega)
  -- the rows of `O` other than `o` are trapped in `O \ {o}`
  set O' := O.erase o with hO'
  have O'V : O' ⊆ V := (erase_subset _ _).trans OV
  have deg : ∀ w ∈ O', 1 ≤ (outN D O' w).card := by
    intro w hw
    have wO := (mem_erase.mp hw).2
    have wV := OV wO
    have wB : (outN D V w ∩ B).card = 0 := by
      refine inter_zero (fun x hx h => ?_)
      rcases cov x hx with rfl | rfl | rfl | rfl
      · exact cyc2 free wV v0V h (v0all w hw)
      · exact cyc2 free wV v1V h (v1all w hw)
      · exact cyc2 free wV v2V h (v2all w hw)
      · exact cyc2 free wV v3V h (mem_outN.mp (v3all wO)).2
    have wo : ¬ D w o = true := fun h => cyc3 free wV oV v0V (v0all w hw) h ov0
    have sub : outN D V w ∩ O ⊆ outN D O' w := by
      intro v hv
      obtain ⟨vo, vO⟩ := mem_inter.mp hv
      have wv := (mem_outN.mp vo).2
      exact mem_outN.mpr ⟨mem_erase.mpr ⟨fun e => wo (e ▸ wv), vO⟩, wv⟩
    have := hO w wO
    have := card_le_card sub
    omega
  have := DipCost.order_one 4 D O' (free.mono_set O'V) deg
    (card_pos.mp (by rw [hO', card_erase_of_mem oO]; omega))
  rw [hO', card_erase_of_mem oO] at this
  omega

/-! ### The root -/

section root
variable {u : ℕ}

/-- No arc from the second layer back to the heads. -/
def NoRet (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) : Prop :=
  ∀ y ∈ layer D V 2 u, ∀ x ∈ outN D V u, ¬ D y x = true

/-- Heads of `u` at distance exactly two from `x`. -/
noncomputable def kset (D : CH.Digraph) (V : Finset ℕ) (u x : ℕ) : Finset ℕ :=
  layer D V 2 x ∩ outN D V u

theorem mem_kset {x w : ℕ} : w ∈ kset D V u x ↔ w ∈ layer D V 2 x ∧ w ∈ outN D V u := mem_inter

variable (free : QFree D V 4) (reg : ∀ v ∈ V, (outN D V v).card = 9) (hu : u ∈ V)
  (thin : (layer D V 2 u).card + 1 = 9)

omit free in
include hu in
theorem disjXY : Disjoint (outN D V u) (layer D V 2 u) := LawA.out_layer_disj hu

include free hu in
theorem keepX {x : ℕ} (hx : x ∈ outN D V u) : outN D V x ⊆ outN D V u ∪ layer D V 2 u :=
  head_keep free (by norm_num) hu x hx

include free hu in
/-- A head of a label of `Y` is not `u`. -/
theorem y_not_root {y w : ℕ} (hy : y ∈ layer D V 2 u) (hw : w ∈ outN D V y) : w ≠ u := by
  rintro rfl
  exact no_back_arc free hu (mem_layer.mp hy).1 (by norm_num) (mem_outN.mp hw).2

include free hu in
/-- **The key bound.** `x ∈ X`, `b` a head of `x` in `Y`, `O ⊆ Y` inside the second layer of
`x`: `|K x| + |O| + |outN b \ Y| ≤ w x`. -/
theorem key {x b : ℕ} (noret : NoRet D V u) (hx : x ∈ outN D V u) (hb : b ∈ outN D V x)
    (bY : b ∈ layer D V 2 u) {O : Finset ℕ} (OY : O ⊆ layer D V 2 u) (OL : O ⊆ layer D V 2 x) :
    (kset D V u x).card + O.card + (outN D V b \ layer D V 2 u).card ≤ (layer D V 2 x).card := by
  classical
  have xV : x ∈ V := outN_subset hx
  have bV : b ∈ V := outN_subset hb
  have dXY := disjXY (D := D) hu
  have sub3 : outN D V b \ layer D V 2 u ⊆ layer D V 2 x := by
    intro w hw
    obtain ⟨wo, wY⟩ := mem_sdiff.mp hw
    obtain ⟨wV, bw⟩ := mem_outN.mp wo
    have wX : w ∉ outN D V u := fun h => noret b bY w h bw
    refine in_layer2 xV bV wV (mem_outN.mp hb).2 bw (fun e => wX (e ▸ hx)) (fun h => ?_)
    rcases mem_union.mp (keepX free hu hx h) with h' | h'
    · exact wX h'
    · exact wY h'
  have d1 : Disjoint (kset D V u x) O := by
    refine disjoint_left.mpr (fun w h1 h2 => disjoint_left.mp dXY (mem_inter.mp h1).2 (OY h2))
  have d2 : Disjoint (kset D V u x ∪ O) (outN D V b \ layer D V 2 u) := by
    refine disjoint_left.mpr (fun w h1 h2 => ?_)
    obtain ⟨wo, wY⟩ := mem_sdiff.mp h2
    rcases mem_union.mp h1 with h | h
    · exact noret b bY w (mem_inter.mp h).2 (mem_outN.mp wo).2
    · exact wY (OY h)
  have sub : (kset D V u x ∪ O) ∪ (outN D V b \ layer D V 2 u) ⊆ layer D V 2 x :=
    union_subset (union_subset inter_subset_left OL) sub3
  have := card_le_card sub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  exact this

include free hu reg in
/-- `Y`-form of the key bound, at second layer `≤ 9`. -/
theorem key_y {x b : ℕ} (noret : NoRet D V u) (hx : x ∈ outN D V u) (cap : (layer D V 2 x).card ≤ 9)
    (hb : b ∈ outN D V x) (bY : b ∈ layer D V 2 u) {O : Finset ℕ} (OY : O ⊆ layer D V 2 u)
    (OL : O ⊆ layer D V 2 x) :
    (kset D V u x).card + O.card ≤ (outN D V b ∩ layer D V 2 u).card := by
  have k := key free hu noret hx hb bY OY OL
  have s := card_sdiff_add_card_inter (outN D V b) (layer D V 2 u)
  rw [reg b (outN_subset hb)] at s
  omega

include free hu reg thin in
/-- **At most one head of `u` at distance two.** -/
theorem kset_le_one {x : ℕ} (noret : NoRet D V u) (hx : x ∈ outN D V u)
    (cap : (layer D V 2 x).card ≤ 9) : (kset D V u x).card ≤ 1 := by
  classical
  set X := outN D V u with hX
  set B := outN D V x ∩ (layer D V 2 u) with hB
  have xV : x ∈ V := outN_subset hx
  have BV : B ⊆ V := fun v hv => outN_subset (mem_inter.mp hv).1
  -- `B` is nonempty
  have Bne : B.Nonempty := by
    have cover : outN D V x ⊆ (X.erase x) ∪ B := by
      intro w hw
      rcases mem_union.mp (keepX free hu hx hw) with h | h
      · exact mem_union_left _ (mem_erase.mpr ⟨fun e => noloop free xV (e ▸ (mem_outN.mp hw).2), h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hw, h⟩)
    have c := (card_le_card cover).trans (card_union_le _ _)
    rw [reg x xV, card_erase_of_mem hx, reg u hu] at c
    exact card_pos.mp (by omega)
  -- a row of `B` with at most one head in `B`
  obtain ⟨b, hbB, few⟩ : ∃ b ∈ B, (outN D B b).card ≤ 1 := by
    by_contra h
    push Not at h
    have := FatShort.order_deg (free.mono_set BV) (by norm_num) 2 le_rfl
      (fun v hv => by have := h v hv; omega) Bne
    have : B.card ≤ (layer D V 2 u).card := card_le_card inter_subset_right
    omega
  obtain ⟨hb, bY⟩ := mem_inter.mp hbB
  set O := (outN D V b ∩ (layer D V 2 u)) \ outN D V x with hO
  have OY : O ⊆ (layer D V 2 u) := fun w hw => (mem_inter.mp (mem_sdiff.mp hw).1).2
  have OL : O ⊆ layer D V 2 x := by
    intro w hw
    obtain ⟨wi, wo⟩ := mem_sdiff.mp hw
    obtain ⟨wb, wY⟩ := mem_inter.mp wi
    obtain ⟨wV, bw⟩ := mem_outN.mp wb
    refine in_layer2 xV (outN_subset hb) wV (mem_outN.mp hb).2 bw (fun e => ?_) wo
    exact disjoint_left.mp (disjXY (D := D) hu) (e ▸ hx) wY
  have k := key_y free reg hu noret hx cap hb bY OY OL
  have cover : outN D V b ∩ (layer D V 2 u) ⊆ O ∪ outN D B b := by
    intro w hw
    by_cases wo : w ∈ outN D V x
    · exact mem_union_right _ (mem_outN.mpr ⟨mem_inter.mpr ⟨wo, (mem_inter.mp hw).2⟩,
        (mem_outN.mp (mem_inter.mp hw).1).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, wo⟩)
  have c := (card_le_card cover).trans (card_union_le _ _)
  omega


/-! ### Lone heads -/

include free in
/-- A head of the `X`-head of a lone head is at distance two. -/
theorem head_head_kset {l l1 k : ℕ} (hl : l ∈ lone D (outN D V u)) (h1 : l1 ∈ outN D (outN D V u) l)
    (hk : k ∈ outN D (outN D V u) l1) : k ∈ kset D V u l := by
  classical
  obtain ⟨lX, lone1⟩ := mem_lone.mp hl
  obtain ⟨l1X, ll1⟩ := mem_outN.mp h1
  obtain ⟨kX, l1k⟩ := mem_outN.mp hk
  have XV : outN D V u ⊆ V := outN_subset
  refine mem_kset.mpr ⟨in_layer2 (XV lX) (XV l1X) (XV kX) ll1 l1k (fun e => ?_) (fun ko => ?_), kX⟩
  · exact cyc2 free (XV lX) (XV l1X) ll1 (e ▸ l1k)
  · have kin : k ∈ outN D (outN D V u) l := mem_outN.mpr ⟨kX, (mem_outN.mp ko).2⟩
    have := card_le_one.mp lone1 k kin l1 h1
    subst this
    exact noloop free (XV kX) l1k

include free reg hu thin in
/-- **The `X`-head of a lone head is lone.** -/
theorem lone_head_lone {l l1 : ℕ} (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9)
    (hl : l ∈ lone D (outN D V u)) (h1 : l1 ∈ outN D (outN D V u) l) : l1 ∈ lone D (outN D V u) := by
  have sub : outN D (outN D V u) l1 ⊆ kset D V u l := fun k hk => head_head_kset free hl h1 hk
  have lX := (mem_lone.mp hl).1
  have := (card_le_card sub).trans (kset_le_one free reg hu thin noret lX (caps l lX))
  exact mem_lone.mpr ⟨(mem_outN.mp h1).1, this⟩

include free reg hu thin in
theorem x_heads : ∀ x ∈ outN D V u, 1 ≤ (outN D (outN D V u) x).card :=
  ThinSuppliers.x_heads_r free (by norm_num) reg hu thin

include free reg hu thin in
/-- **A lone head exists** (otherwise the heads form a rigid degree-two host). -/
theorem lone_exists (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9) :
    (lone D (outN D V u)).Nonempty := by
  classical
  set X := outN D V u with hX
  have XV : X ⊆ V := outN_subset
  by_contra none
  rw [not_nonempty_iff_eq_empty] at none
  have deg : ∀ x ∈ X, 2 ≤ (outN D X x).card := by
    intro x hx
    by_contra h
    have : x ∈ lone D X := mem_lone.mpr ⟨hx, by omega⟩
    rw [none] at this
    simp at this
  have two := HostTwo.host_two_out (free.mono_set XV) (by norm_num) (by rw [hX, reg u hu]) deg
  obtain ⟨x, hx⟩ : X.Nonempty := card_pos.mp (by rw [hX, reg u hu]; omega)
  have xV := XV hx
  have sub : ∀ h ∈ outN D X x, outN D X h ⊆ (outN D X x ∪ kset D V u x).erase h := by
    intro h hh k hk
    obtain ⟨hX', xh⟩ := mem_outN.mp hh
    obtain ⟨kX, hk'⟩ := mem_outN.mp hk
    refine mem_erase.mpr ⟨fun e => noloop free (XV kX) (e ▸ hk'), ?_⟩
    by_cases ko : D x k = true
    · exact mem_union_left _ (mem_outN.mpr ⟨kX, ko⟩)
    · refine mem_union_right _ (mem_kset.mpr ⟨in_layer2 xV (XV hX') (XV kX) xh hk' (fun e => ?_)
        (fun h' => ko (mem_outN.mp h').2), kX⟩)
      subst e
      exact cyc2 free xV (XV hX') xh hk'
  obtain ⟨h1, h2, ne, eq⟩ := card_eq_two.mp (two x hx)
  have m1 : h1 ∈ outN D X x := by rw [eq]; simp
  have m2 : h2 ∈ outN D X x := by rw [eq]; simp
  have K1 := kset_le_one free reg hu thin noret hx (caps x hx)
  have S3 : (outN D X x ∪ kset D V u x).card ≤ 3 := by
    have := card_union_le (outN D X x) (kset D V u x)
    rw [two x hx] at this
    omega
  have arc : ∀ a b, a ∈ outN D X x → b ∈ outN D X x → a ≠ b → D a b = true := by
    intro a b ha hb ab
    by_contra no
    have s' : outN D X a ⊆ ((outN D X x ∪ kset D V u x).erase a).erase b := by
      intro k hk
      refine mem_erase.mpr ⟨fun e => no (e ▸ (mem_outN.mp hk).2), sub a ha hk⟩
    have c := card_le_card s'
    rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ab, mem_union_left _ hb⟩),
      card_erase_of_mem (mem_union_left _ ha), two a (mem_outN.mp ha).1] at c
    omega
  exact cyc2 free (XV (mem_outN.mp m1).1) (XV (mem_outN.mp m2).1) (arc h1 h2 m1 m2 ne)
    (arc h2 h1 m2 m1 (Ne.symm ne))

include free reg hu thin in
/-- At least five lone heads: they keep minimum out-degree one. -/
theorem five_lone (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9) :
    5 ≤ (lone D (outN D V u)).card := by
  have LV : lone D (outN D V u) ⊆ V := lone_subset.trans outN_subset
  refine DipCost.order_one 4 D _ (free.mono_set LV) (fun l hl => ?_) (lone_exists free reg hu thin noret caps)
  obtain ⟨l1, h1⟩ := card_pos.mp (show 0 < (outN D (outN D V u) l).card by
    have := x_heads free reg hu thin l (mem_lone.mp hl).1; omega)
  exact card_pos.mpr ⟨l1, mem_outN.mpr ⟨lone_head_lone free reg hu thin noret caps hl h1,
    (mem_outN.mp h1).2⟩⟩

include free reg hu thin in
/-- A lone head reaches at most two other heads within two steps. -/
theorem lone_ball (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9)
    {l : ℕ} (hl : l ∈ lone D (outN D V u)) : (ball D V l 2 ∩ outN D V u).card ≤ 3 := by
  classical
  obtain ⟨lX, one⟩ := mem_lone.mp hl
  have lV : l ∈ V := outN_subset lX
  have sub : ball D V l 2 ∩ outN D V u ⊆ insert l (outN D (outN D V u) l ∪ kset D V u l) := by
    intro w hw
    obtain ⟨wb, wX⟩ := mem_inter.mp hw
    rcases mem_insert.mp (ball2_sub lV wb) with e | h
    · exact e ▸ mem_insert_self _ _
    · rcases mem_union.mp h with h | h
      · exact mem_insert_of_mem (mem_union_left _ (mem_outN.mpr ⟨wX, (mem_outN.mp h).2⟩))
      · exact mem_insert_of_mem (mem_union_right _ (mem_kset.mpr ⟨h, wX⟩))
  have c := (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (card_union_le _ _)))
  have := kset_le_one free reg hu thin noret lX (caps l lX)
  omega

include free in
/-- **The ledger on the lone heads.** With `m ≥ 6` lone heads each reaching at most two other
heads within two steps, there are at least `6` ordered gap pairs among the heads. -/
theorem gaps_of_lone (six : 6 ≤ (lone D (outN D V u)).card)
    (ball3 : ∀ l ∈ lone D (outN D V u), (ball D V l 2 ∩ outN D V u).card ≤ 3) :
    6 ≤ headGaps D V u := by
  classical
  set L := lone D (outN D V u) with hL
  have LX : L ⊆ outN D V u := lone_subset
  have LV : L ⊆ V := LX.trans outN_subset
  have led := LawL2.local_ledger (i := 2) (j := 2) free (by norm_num) LV
  have bL : ∑ x ∈ L, (ball D V x 2 ∩ L).card ≤ ∑ _x ∈ L, 3 :=
    sum_le_sum (fun x hx => (card_le_card (inter_subset_inter_left LX)).trans (ball3 x hx))
  rw [sum_const, smul_eq_mul] at bL
  have gL : ∑ x ∈ L, (gap D V 2 2 x ∩ L).card ≤ headGaps D V u := by
    unfold headGaps
    calc ∑ x ∈ L, (gap D V 2 2 x ∩ L).card ≤ ∑ x ∈ L, (gap D V 2 2 x ∩ outN D V u).card :=
          sum_le_sum (fun x _ => card_le_card (inter_subset_inter_left LX))
      _ ≤ ∑ x ∈ outN D V u, (gap D V 2 2 x ∩ outN D V u).card := sum_le_sum_of_subset LX
  have m6 : 6 * L.card + 6 ≤ L.card * (L.card + 1) := by nlinarith
  omega


include free reg hu thin in
/-- A lone head heads all of `Y`. -/
theorem lone_full_Y {c : ℕ} (hc : c ∈ lone D (outN D V u)) : layer D V 2 u ⊆ outN D V c :=
  ThinSuppliers.complete_full (r := 9) free (by norm_num) reg hu thin hc

include free reg hu thin in
/-- Every row of `Y` has a head in `Y`. -/
theorem y_head_y (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9)
    {y : ℕ} (hy : y ∈ layer D V 2 u) : 1 ≤ (outN D V y ∩ layer D V 2 u).card := by
  obtain ⟨c, hc⟩ := lone_exists free reg hu thin noret caps
  have cX := (mem_lone.mp hc).1
  obtain ⟨c1, h1⟩ := card_pos.mp (show 0 < (outN D (outN D V u) c).card by
    have := x_heads free reg hu thin c cX; omega)
  have c1L := lone_head_lone free reg hu thin noret caps hc h1
  obtain ⟨c2, h2⟩ := card_pos.mp (show 0 < (outN D (outN D V u) c1).card by
    have := x_heads free reg hu thin c1 (mem_lone.mp c1L).1; omega)
  have kpos : 1 ≤ (kset D V u c).card := card_pos.mpr ⟨c2, head_head_kset free hc h1 h2⟩
  have k := key_y free reg hu noret cX (caps c cX) (lone_full_Y free reg hu thin hc hy) hy
    (O := ∅) (empty_subset _) (empty_subset _)
  rw [card_empty] at k
  omega

include free reg hu thin in
/-- **Not exactly five lone heads.** -/
theorem not_five (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9) :
    (lone D (outN D V u)).card ≠ 5 := by
  classical
  intro h5
  set X := outN D V u with hX
  set Y := layer D V 2 u with hY
  set L := lone D X with hL
  have XV : X ⊆ V := outN_subset
  have YV : Y ⊆ V := layer_subset
  have LX : L ⊆ X := lone_subset
  set N := X \ L with hN
  have Nc : N.card = 4 := by
    rw [hN, card_sdiff_of_subset LX, h5, hX, reg u hu]
  have NV : N ⊆ V := (sdiff_subset).trans XV
  obtain ⟨n, nN, nsink⟩ := exists_sink (free.mono_set NV) (card_pos.mp (by omega)) (by omega)
  obtain ⟨nX, nL⟩ := mem_sdiff.mp nN
  have nV := XV nX
  have SL : outN D X n ⊆ L := by
    intro k hk
    obtain ⟨kX, nk⟩ := mem_outN.mp hk
    by_contra kL
    exact nsink k (mem_sdiff.mpr ⟨kX, kL⟩) nk
  have a2 : 2 ≤ (outN D X n).card := by
    by_contra h
    exact nL (mem_lone.mpr ⟨nX, by omega⟩)
  have a5 : (outN D X n).card ≤ 5 := (card_le_card SL).trans h5.le
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < (outN D X n).card by omega)
  have cL := SL hc
  have cV := XV (mem_outN.mp hc).1
  have nc := (mem_outN.mp hc).2
  have dXY := disjXY (D := D) hu
  set B := outN D V n ∩ Y with hB
  set O := Y \ outN D V n with hO
  have BV : B ⊆ V := fun v hv => YV (mem_inter.mp hv).2
  have OV : O ⊆ V := fun v hv => YV (mem_sdiff.mp hv).1
  have OY : O ⊆ Y := sdiff_subset
  have OL : O ⊆ layer D V 2 n := by
    intro w hw
    obtain ⟨wY, wo⟩ := mem_sdiff.mp hw
    exact in_layer2 nV cV (YV wY) nc (mem_outN.mp (lone_full_Y free reg hu thin cL wY)).2
      (fun e => disjoint_left.mp dXY (e ▸ nX) wY) wo
  -- sizes: `|outN n| = a + |B|`, `|Y| = |B| + |O|`
  have split : (outN D X n).card + B.card = 9 := by
    have e : outN D V n = outN D X n ∪ B := by
      ext w
      simp only [mem_union, mem_outN, mem_inter, hB]
      constructor
      · intro h
        rcases mem_union.mp (keepX free hu nX (mem_outN.mpr h)) with h' | h'
        · exact Or.inl ⟨h', h.2⟩
        · exact Or.inr ⟨h, h'⟩
      · rintro (h | h)
        · exact ⟨XV h.1, h.2⟩
        · exact h.1
    have d : Disjoint (outN D X n) B := disjoint_left.mpr (fun w h1 h2 =>
      disjoint_left.mp dXY (mem_outN.mp h1).1 (mem_inter.mp h2).2)
    rw [← card_union_of_disjoint d, ← e, reg n nV]
  have ysplit : O.card + B.card = 8 := by
    have := card_sdiff_add_card_inter Y (outN D V n)
    rw [inter_comm] at this
    rw [hO, hB, this]
    omega
  -- the key bound on the rows of `B`
  have hBrow : ∀ b ∈ B, (kset D V u n).card + O.card ≤ (outN D V b ∩ Y).card := fun b hb =>
    key_y free reg hu noret nX (caps n nX) (mem_inter.mp hb).1 (mem_inter.mp hb).2 OY OL
  have yB : ∀ b, outN D V b ∩ Y ⊆ outN D V b ∩ B ∪ outN D V b ∩ O := by
    intro b w hw
    obtain ⟨wo, wY⟩ := mem_inter.mp hw
    by_cases h : w ∈ outN D V n
    · exact mem_union_left _ (mem_inter.mpr ⟨wo, mem_inter.mpr ⟨h, wY⟩⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨wo, mem_sdiff.mpr ⟨wY, h⟩⟩)
  have ysum : ∀ b, (outN D V b ∩ Y).card ≤ (outN D V b ∩ B).card + (outN D V b ∩ O).card :=
    fun b => (card_le_card (yB b)).trans (card_union_le _ _)
  have oY1 : ∀ o ∈ O, 1 ≤ (outN D V o ∩ B).card + (outN D V o ∩ O).card := fun o ho =>
    (y_head_y free reg hu thin noret caps (OY ho)).trans (ysum o)
  have outB : ∀ b, outN D V b ∩ B = outN D B b := by
    intro b
    ext w
    simp only [mem_inter, mem_outN]
    exact ⟨fun ⟨⟨_, h⟩, m⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨⟨BV m, h⟩, m⟩⟩
  have outO : ∀ b, outN D V b ∩ O = outN D O b := by
    intro b
    ext w
    simp only [mem_inter, mem_outN]
    exact ⟨fun ⟨⟨_, h⟩, m⟩ => ⟨m, h⟩, fun ⟨m, h⟩ => ⟨⟨OV m, h⟩, m⟩⟩
  by_cases kn : (kset D V u n).Nonempty
  · -- the heads of `n` are not all lone heads: `B` keeps minimum out-degree one
    have k1 : 1 ≤ (kset D V u n).card := card_pos.mpr kn
    have degB : ∀ b ∈ B, 1 ≤ (outN D B b).card := by
      intro b hb
      have := hBrow b hb
      have := ysum b
      have := card_le_card (inter_subset_right : outN D V b ∩ O ⊆ O)
      rw [← outB b]
      omega
    have fullB : ∀ c' ∈ lone D B, O ⊆ outN D V c' := by
      intro c' hc'
      obtain ⟨c'B, one⟩ := mem_lone.mp hc'
      have := hBrow c' c'B
      have := ysum c'
      rw [outB c'] at this
      have eq := eq_of_subset_of_card_le (inter_subset_right : outN D V c' ∩ O ⊆ O) (by omega)
      intro w hw
      rw [← eq] at hw
      exact (mem_inter.mp hw).1
    have degO : ∀ o ∈ O, 1 ≤ (outN D O o).card := by
      intro o ho
      have oV := OV ho
      have noB : (outN D V o ∩ B).card = 0 := by
        refine inter_zero (fun v vB ov => ?_)
        obtain ⟨c', cb, cl⟩ := lone_near (free.mono_set BV) (by norm_num) degB (by omega) vB
        obtain ⟨-, j, hj, walk⟩ := mem_ball.mp cb
        have c'o : D c' o = true := (mem_outN.mp (fullB c' cl ho)).2
        exact free o (j + 1 + 1) (by omega) (by omega)
          ((Walk.step (BV vB) ov (walk.mono BV)).snoc oV c'o)
      have := oY1 o ho
      rw [← outO o]
      omega
    have := DipCost.order_one 4 D O (free.mono_set OV) degO (card_pos.mp (by omega))
    omega
  · -- `n` heads all five lone heads
    rw [not_nonempty_iff_eq_empty] at kn
    have SeqL : outN D X n = L := by
      by_contra ne
      have closed : ∃ s ∈ outN D X n, ∃ s1 ∈ outN D X s, s1 ∉ outN D X n := by
        by_contra h
        push Not at h
        have SV : outN D X n ⊆ V := outN_subset.trans XV
        have degS : ∀ s ∈ outN D X n, 1 ≤ (outN D (outN D X n) s).card := by
          intro s hs
          have head : 0 < (outN D X s).card := x_heads free reg hu thin s (mem_outN.mp hs).1
          obtain ⟨s1, h1⟩ := card_pos.mp head
          exact card_pos.mpr ⟨s1, mem_outN.mpr ⟨h s hs s1 h1, (mem_outN.mp h1).2⟩⟩
        have := DipCost.order_one 4 D _ (free.mono_set SV) degS ⟨c, hc⟩
        exact ne (eq_of_subset_of_card_le SL (by omega))
      obtain ⟨s, hs, s1, h1, out⟩ := closed
      have s1L := lone_head_lone free reg hu thin noret caps (SL hs) h1
      have sV := XV (mem_outN.mp hs).1
      have s1X := (mem_outN.mp h1).1
      have : s1 ∈ kset D V u n := mem_kset.mpr ⟨in_layer2 nV sV (XV s1X) (mem_outN.mp hs).2
        (mem_outN.mp h1).2 (fun e => nL (e ▸ s1L))
        (fun h => out (mem_outN.mpr ⟨s1X, (mem_outN.mp h).2⟩)), s1X⟩
      rw [kn] at this
      simp at this
    have a5' : (outN D X n).card = 5 := by rw [SeqL, h5]
    refine chain free BV OV (by omega) (by omega) (fun b hb => ?_) oY1
    have := hBrow b hb
    have := ysum b
    rw [kn, card_empty] at *
    omega

include free reg hu thin in
/-- **L2 at a root, given no return arcs.** -/
theorem headGaps_of_noRet (noret : NoRet D V u) (caps : ∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9) :
    6 ≤ headGaps D V u := by
  have f := five_lone free reg hu thin noret caps
  have n5 := not_five free reg hu thin noret caps
  exact gaps_of_lone free (by omega) (fun l hl => lone_ball free reg hu thin noret caps hl)

end root

/-- **L2 from the no-return law.** -/
theorem headLaw_of_noRet (free : QFree D V 4) (reg : ∀ v ∈ V, (outN D V v).card = 9)
    (noret : ∀ u ∈ V, (layer D V 2 u).card + 1 = 9 → (∀ x ∈ outN D V u, (layer D V 2 x).card ≤ 9) →
      NoRet D V u) :
    HeadLaw D V 9 0 4 := by
  intro u hu thin caps _ gaps
  have := headGaps_of_noRet free reg hu thin (noret u hu thin caps) caps
  omega

#print axioms chain
#print axioms not_five
#print axioms headLaw_of_noRet

end LeanCH.BR.LawL2Proof

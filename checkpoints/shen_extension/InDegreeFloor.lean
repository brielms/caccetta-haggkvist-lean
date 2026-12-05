import checkpoints.shen_extension.RigidHost

/-!
# In-degree from the outer floor

Generic in `q, s` and in the order `|V|`.

* `inN_disjoint_ball`: in a `q`-free digraph the in-neighbours of `v` lie outside `ball v (q-1)`.
* `OuterFloor D V q s`: every `(q-1)`-ball misses at most `s` labels.
* `indeg_eq_of_outer`: `q`-free, out-degree `≥ s`, `OuterFloor` ⟹ every in- and out-degree is `s`.
  (Covers the host `|V| = q s`, floor `s (q-1)`, and the extremal order `q s + 1`, floor `s (q-1) + 1`.)
* `fifth_top_false_of_outer`: the even fifth-strip top order closes under `OuterFloor`
  (through `parity_close_of_indegree`).
* `outer_of_regular_tight`: conversely, in-degree `≥ s` plus `Tight` (every `(q-1)`-in-ball misses at
  most `s` labels) gives `OuterFloor` with equality.
* `reroute_option`, `reroute_indeg`: a vertex that is not `Tight` has a reroute target; the reroute keeps
  the host and lowers one in-degree.
* `all_regular_iff_all_outer`: on a fixed label set, "every exact host is in-regular" is equivalent to
  "every exact host satisfies `OuterFloor`".
* Instance: the directed `(q+1)`-cycle (`cyc`) is `q`-free, out-degree `1`, satisfies `OuterFloor`,
  hence is in-regular (`cyc_indeg`).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.InDegreeFloor
open Finset BRq2 BRq3 FifthStripAll RigidHost

/-- In-neighbourhood. -/
def inN (D : CH.Digraph) (V : Finset ℕ) (v : ℕ) : Finset ℕ := V.filter (fun w => D w v = true)

/-- Every `(q-1)`-ball misses at most `s` labels. -/
def OuterFloor (D : CH.Digraph) (V : Finset ℕ) (q s : ℕ) : Prop :=
  ∀ v ∈ V, V.card ≤ (ball D V v (q-1)).card + s

/-- Every `(q-1)`-in-ball misses at most `s` labels (no reroute target besides the heads). -/
def Tight (D : CH.Digraph) (V : Finset ℕ) (q s : ℕ) : Prop :=
  ∀ x ∈ V, V.card ≤ (reverseBall D V x (q-1)).card + s

section
variable {D : CH.Digraph} {V : Finset ℕ} {q s : ℕ}

theorem inN_disjoint_ball (free : QFree D V q) (hq : 1 ≤ q) {v : ℕ} (hv : v ∈ V) :
    Disjoint (inN D V v) (ball D V v (q-1)) := by
  rw [disjoint_left]
  intro w hw hb
  exact no_back_arc free hv hb (by omega) (mem_filter.mp hw).2

theorem indeg_add_ball_le (free : QFree D V q) (hq : 1 ≤ q) {v : ℕ} (hv : v ∈ V) :
    (inN D V v).card + (ball D V v (q-1)).card ≤ V.card := by
  rw [← card_union_of_disjoint (inN_disjoint_ball free hq hv)]
  exact card_le_card (union_subset (filter_subset _ _) ball_subset)

theorem indeg_le_of_outer (free : QFree D V q) (hq : 1 ≤ q) (F : OuterFloor D V q s) :
    ∀ v ∈ V, (inN D V v).card ≤ s := by
  intro v hv
  have := indeg_add_ball_le free hq hv
  have := F v hv
  omega

theorem sum_out_eq_sum_inN (D : CH.Digraph) (V : Finset ℕ) :
    ∑ v ∈ V, (outN D V v).card = ∑ v ∈ V, (inN D V v).card :=
  Compose.ThinRigid.sum_out_eq_sum_in D V

/-- Out-degree `≥ s` and in-degree `≤ s` everywhere force all degrees to be exactly `s`. -/
theorem degrees_eq (degree : ∀ v ∈ V, s ≤ (outN D V v).card)
    (inle : ∀ v ∈ V, (inN D V v).card ≤ s) :
    ∀ v ∈ V, (inN D V v).card = s ∧ (outN D V v).card = s := by
  have e := sum_out_eq_sum_inN D V
  have h1 := sum_le_sum degree
  have h2 := sum_le_sum inle
  have hin := (sum_eq_sum_iff_of_le inle).mp (by omega)
  have hout := (sum_eq_sum_iff_of_le degree).mp (by omega)
  exact fun v hv => ⟨hin v hv, (hout v hv).symm⟩

/-- **In-regularity from the outer floor.** -/
theorem indeg_eq_of_outer (free : QFree D V q) (hq : 1 ≤ q)
    (degree : ∀ v ∈ V, s ≤ (outN D V v).card) (F : OuterFloor D V q s) :
    ∀ v ∈ V, (inN D V v).card = s ∧ (outN D V v).card = s :=
  degrees_eq degree (indeg_le_of_outer free hq F)

/-- Exact out-degree `s` and in-degree `≥ s` force in-degree `= s`. -/
theorem indeg_eq_of_ge (exact : ∀ v ∈ V, (outN D V v).card = s)
    (inge : ∀ v ∈ V, s ≤ (inN D V v).card) : ∀ v ∈ V, (inN D V v).card = s := by
  have e := sum_out_eq_sum_inN D V
  have h1 := sum_le_sum inge
  have h0 : ∑ v ∈ V, (outN D V v).card = ∑ _v ∈ V, s := sum_congr rfl exact
  have hin := (sum_eq_sum_iff_of_le inge).mp (by omega)
  exact fun v hv => (hin v hv).symm

/-- **Converse.** In-degree `≥ s` and `Tight` give `OuterFloor`, with equality. -/
theorem outer_of_regular_tight (free : QFree D V q) (hq : 1 ≤ q)
    (inge : ∀ v ∈ V, s ≤ (inN D V v).card) (T : Tight D V q s) :
    ∀ v ∈ V, (ball D V v (q-1)).card + s = V.card := by
  have up : ∀ v ∈ V, (ball D V v (q-1)).card + s ≤ V.card := fun v hv => by
    have := indeg_add_ball_le free hq hv; have := inge v hv; omega
  have e := sum_reverseBall_eq_sum_ball D V (q-1)
  have hT := sum_le_sum T
  have hU := sum_le_sum up
  rw [sum_add_distrib] at hT hU
  exact (sum_eq_sum_iff_of_le up).mp (by rw [sum_add_distrib]; omega)

/-! ### Rerouting -/

/-- A vertex that is not tight has a reroute target. -/
theorem reroute_option (free : QFree D V q) (hq : 1 ≤ q) {x : ℕ} (_hx : x ∈ V)
    (deg : (outN D V x).card = s) (loose : (reverseBall D V x (q-1)).card + s < V.card) :
    ∃ t ∈ V, D x t = false ∧ x ∉ ball D V t (q-1) := by
  have sub : outN D V x ⊆ V \ reverseBall D V x (q-1) := by
    intro t ht
    obtain ⟨htV, hxt⟩ := mem_outN.mp ht
    refine mem_sdiff.mpr ⟨htV, fun hr => ?_⟩
    exact no_back_arc free htV (mem_filter.mp hr).2 (by omega) hxt
  have c : (outN D V x).card < (V \ reverseBall D V x (q-1)).card := by
    rw [card_sdiff_of_subset (show reverseBall D V x (q-1) ⊆ V from filter_subset _ _)]; omega
  obtain ⟨t, ht, hto⟩ := exists_of_ssubset (ssubset_of_subset_of_ne sub (fun h => by rw [h] at c; omega))
  obtain ⟨htV, htr⟩ := mem_sdiff.mp ht
  refine ⟨t, htV, ?_, fun hb => htr (mem_filter.mpr ⟨htV, hb⟩)⟩
  by_contra h
  exact hto (mem_outN.mpr ⟨htV, by simpa using h⟩)

/-- The reroute `x → y` ↦ `x → t` removes `x` from the in-neighbours of `y`. -/
theorem reroute_inN {x y t : ℕ} (hxt : D x t = false) (hy : y ∈ outN D V x) :
    inN (swap D x y t) V y = (inN D V y).erase x := by
  have yt : y ≠ t := by rintro rfl; rw [(mem_outN.mp hy).2] at hxt; exact absurd hxt (by simp)
  ext w
  simp only [inN, swap, mem_filter, mem_erase]
  by_cases h : w = x
  · subst h; simp [yt]
  · simp [h]

theorem reroute_indeg {x y t : ℕ} (hx : x ∈ V) (hxt : D x t = false) (hy : y ∈ outN D V x) :
    (inN (swap D x y t) V y).card + 1 = (inN D V y).card := by
  have mem : x ∈ inN D V y := mem_filter.mpr ⟨hx, (mem_outN.mp hy).2⟩
  rw [reroute_inN hxt hy, card_erase_of_mem mem]
  have : 0 < (inN D V y).card := card_pos.mpr ⟨x, mem⟩
  omega

end

/-- An exact host on `V`: `q`-free, every out-degree exactly `s`. -/
def ExactHost (D : CH.Digraph) (V : Finset ℕ) (q s : ℕ) : Prop :=
  QFree D V q ∧ ∀ v ∈ V, (outN D V v).card = s

/-- **Rerouting keeps an exact host** and lowers the in-degree of the old head. -/
theorem reroute_host {D : CH.Digraph} {V : Finset ℕ} {q s x y t : ℕ} (H : ExactHost D V q s)
    (hx : x ∈ V) (ht : t ∈ V) (hxt : D x t = false) (hy : y ∈ outN D V x)
    (far : x ∉ ball D V t (q-1)) :
    ExactHost (swap D x y t) V q s ∧ (inN (swap D x y t) V y).card + 1 = (inN D V y).card := by
  refine ⟨⟨swap_free hx H.1 far, fun v hv => ?_⟩, reroute_indeg hx hxt hy⟩
  by_cases e : v = x
  · subst e; rw [swap_card ht hxt hy]; exact H.2 v hv
  · rw [outN_swap_other e]; exact H.2 v hv

/-- **If every exact host on `V` is in-regular, every exact host is tight.** -/
theorem tight_of_all_regular {V : Finset ℕ} {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s)
    (all : ∀ E, ExactHost E V q s → ∀ v ∈ V, s ≤ (inN E V v).card)
    {D : CH.Digraph} (H : ExactHost D V q s) : Tight D V q s := by
  intro x hx
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht, hxt, far⟩ := reroute_option H.1 hq hx (H.2 x hx) hlt
  obtain ⟨y, hy⟩ : (outN D V x).Nonempty := card_pos.mp (by rw [H.2 x hx]; omega)
  obtain ⟨H', e⟩ := reroute_host H hx ht hxt hy far
  have hyV := (mem_outN.mp hy).1
  have d := indeg_eq_of_ge H.2 (all D H) y hyV
  have d' := all _ H' y hyV
  omega

/-- **Equivalence on a fixed label set.** Every exact host is in-regular iff every exact host
satisfies the outer floor. -/
theorem all_regular_iff_all_outer {V : Finset ℕ} {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) :
    (∀ E, ExactHost E V q s → ∀ v ∈ V, s ≤ (inN E V v).card) ↔
      (∀ E, ExactHost E V q s → OuterFloor E V q s) := by
  constructor
  · intro all E H v hv
    have := outer_of_regular_tight H.1 hq (all E H) (tight_of_all_regular hq hs all H) v hv
    omega
  · intro all E H v hv
    exact (indeg_eq_of_outer H.1 hq (fun w hw => (H.2 w hw).ge) (all E H) v hv).1.ge

/-! ### The even fifth-strip top order under the outer floor -/

/-- **Corollary.** `a = 2 m + 1`, `m ≥ 2`: a `(2a+7)`-free host of order `(2a+7)(a+7)` and out-degree
`≥ a+7` whose `(2a+6)`-balls each miss at most `a+7` labels does not exist. -/
theorem fifth_top_false_of_outer {a m : ℕ} (hm : a = 2*m+1) (m2 : 2 ≤ m)
    {D : CH.Digraph} {V : Finset ℕ} (free : QFree D V (2*a+7))
    (degree : ∀ v ∈ V, a+7 ≤ (outN D V v).card) (ne : V.Nonempty)
    (size : V.card = (2*a+7)*(a+7)) (F : OuterFloor D V (2*a+7) (a+7)) : False :=
  FifthStripAllParity.parity_close_of_indegree hm m2 free degree
    (fun v hv => (indeg_eq_of_outer free (by omega) degree F v hv).1.ge) ne size

/-- The same for a rigid host. -/
theorem rigid_false_of_outer {a m : ℕ} (hm : a = 2*m+1) (m2 : 2 ≤ m)
    {D : CH.Digraph} {V : Finset ℕ} (R : Rigid D V (2*a+7) (a+7) (a+3)) (ne : V.Nonempty)
    (F : OuterFloor D V (2*a+7) (a+7)) : False :=
  fifth_top_false_of_outer hm m2 R.free R.degree ne R.size F

/-! ### Instance: the directed `(q+1)`-cycle -/

/-- The directed cycle on `0, …, q`. -/
def cyc (q : ℕ) : CH.Digraph := fun a b => decide (b = (a+1) % (q+1))

theorem cyc_walk_mod {q a b ℓ : ℕ} {V : Finset ℕ} (w : Walk (cyc q) V a b ℓ) :
    (a + ℓ) % (q+1) = b % (q+1) := by
  induction w with
  | refl a => simp
  | @step a c b k _ hac _ ih =>
    have hc : c = (a+1) % (q+1) := by simpa [cyc] using hac
    rw [← ih, hc, Nat.mod_add_mod, show a + (k+1) = a + 1 + k by omega]

theorem cyc_free (q : ℕ) : QFree (cyc q) (range (q+1)) q := by
  intro a ℓ h1 h2 w
  have e := cyc_walk_mod w
  have : (q+1) ∣ ℓ := by
    have m : a + ℓ ≡ a + 0 [MOD q+1] := by unfold Nat.ModEq; rw [Nat.add_zero]; exact e
    exact (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_left_cancel' a m)
  have := Nat.le_of_dvd (by omega) this
  omega

theorem cyc_walk {q v : ℕ} (hv : v ∈ range (q+1)) (j : ℕ) :
    Walk (cyc q) (range (q+1)) v ((v + j) % (q+1)) j := by
  induction j with
  | zero =>
    rw [show (v + 0) % (q+1) = v from by simp [Nat.mod_eq_of_lt (mem_range.mp hv)]]; exact .refl v
  | succ j ih =>
    have e : ((v + j) % (q+1) + 1) % (q+1) = (v + (j+1)) % (q+1) := by
      rw [Nat.mod_add_mod]; ring_nf
    rw [← e]
    exact ih.snoc (mem_range.mpr (Nat.mod_lt _ (by omega))) (by simp [cyc])

theorem cyc_ball_card {q v : ℕ} (hv : v ∈ range (q+1)) :
    q ≤ (ball (cyc q) (range (q+1)) v (q-1)).card := by
  have sub : (range q).image (fun j => (v + j) % (q+1)) ⊆ ball (cyc q) (range (q+1)) v (q-1) := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact mem_ball.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), j,
      by have := mem_range.mp hj; omega, cyc_walk hv j⟩
  have inj : Set.InjOn (fun j => (v + j) % (q+1)) (range q : Set ℕ) := by
    intro j hj j' hj' e
    have hj := mem_range.mp hj; have hj' := mem_range.mp hj'
    have m := Nat.ModEq.add_left_cancel' v (show v + j ≡ v + j' [MOD q+1] from e)
    unfold Nat.ModEq at m
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m
  have := card_le_card sub
  rw [card_image_of_injOn inj, card_range] at this
  exact this

/-- **Instance of `OuterFloor`** (with `s = 1`, order `q + 1`). -/
theorem cyc_outer (q : ℕ) : OuterFloor (cyc q) (range (q+1)) q 1 := by
  intro v hv
  have := cyc_ball_card hv
  rw [card_range]; omega

theorem cyc_degree (q : ℕ) : ∀ v ∈ range (q+1), 1 ≤ (outN (cyc q) (range (q+1)) v).card := by
  intro v _
  exact card_pos.mpr ⟨(v+1) % (q+1), mem_outN.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), by simp [cyc]⟩⟩

/-- **End to end on the instance:** the `(q+1)`-cycle is in-regular via `indeg_eq_of_outer`. -/
theorem cyc_indeg {q : ℕ} (hq : 1 ≤ q) :
    ∀ v ∈ range (q+1), (inN (cyc q) (range (q+1)) v).card = 1 :=
  fun v hv => (indeg_eq_of_outer (cyc_free q) hq (cyc_degree q) (cyc_outer q) v hv).1

#print axioms inN_disjoint_ball
#print axioms indeg_eq_of_outer
#print axioms indeg_eq_of_ge
#print axioms outer_of_regular_tight
#print axioms reroute_option
#print axioms reroute_host
#print axioms tight_of_all_regular
#print axioms all_regular_iff_all_outer
#print axioms fifth_top_false_of_outer
#print axioms rigid_false_of_outer
#print axioms cyc_free
#print axioms cyc_outer
#print axioms cyc_indeg

end LeanCH.BR.InDegreeFloor

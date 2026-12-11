import checkpoints.direct_capstone.DirectCH.ExteriorOrder
import checkpoints.direct_capstone.DirectCH.InverseCuts

/-! # Strict exterior counts when every vertex branches

Saturation of the closed-region count forces a path visiting every
exterior vertex in the region. Its vertices have a common successor
on the original cycle, contradicting the position of an initial seed.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace CycleExterior

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D] {q : ℕ}

omit [DecidableEq V] in
private lemma other_target (branch : ∀ u, 2 ≤ (outN D u).card) (u y : V) :
    ∃ z, D u z ∧ z ≠ y := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp (branch u)
  by_cases h : a = y
  · exact ⟨b, mem_outN.mp hb, fun e => ne (h.trans e.symm)⟩
  exact ⟨a, mem_outN.mp ha, h⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma part {p : ℕ → V} {n : ℕ} (step : ∀ i < n, D (p i) (p (i + 1)))
    {i j : ℕ} (le : i ≤ j) (hi : j ≤ n) : hasWalk D (j - i) (p i) (p j) := by
  cases n with
  | zero =>
    rw [show j = i by omega, Nat.sub_self]
    rfl
  | succ n => exact segment step le hi

omit [Fintype V] [DecidableRel D] in
private lemma fills_region (hf : IsQFree D q) {B : Finset V} {d : ℕ} (size : B.card = d)
    (small : d ≤ q) (p : ℕ → V) (step : ∀ i < d, D (p i) (p (i + 1)))
    (mem : ∀ i < d, p (i + 1) ∈ B) :
    ∀ u ∈ B, ∃ i, 1 ≤ i ∧ i ≤ d ∧ u = p i := by
  let h := fun j => p (j + 1)
  have sub : (range d).image h ⊆ B := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    exact mem _ (mem_range.mp hj)
  have inj : Set.InjOn h (range d) := by
    intro i hi j hj eq
    have := mem_range.mp hi
    have := mem_range.mp hj
    change p (i + 1) = p (j + 1) at eq
    rcases lt_trichotomy i j with lt | same | gt
    · have w := part step (i := i + 1) (j := j + 1) (by omega) (by omega)
      rw [eq] at w
      exact (hf _ (by omega) (by omega) _ w).elim
    · exact same
    have w := part step (i := j + 1) (j := i + 1) (by omega) (by omega)
    rw [eq] at w
    exact (hf _ (by omega) (by omega) _ w).elim
  have eq : B = (range d).image h := Eq.symm
    (eq_of_subset_of_card_le sub (by rw [size, card_image_of_injOn inj, card_range]))
  intro u hu
  rw [eq] at hu
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
  exact ⟨j + 1, by omega, mem_range.mp hj, rfl⟩

/-- A maximal exit that saturates both distance bounds must be used by
every vertex of the region. No internal chord can skip a path vertex. -/
private lemma common_exit (hf : IsQFree D q) (branch : ∀ u, 2 ≤ (outN D u).card)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {i : ℕ} (hi : i ≤ q) (top : ∀ u ∈ B, ∀ j ≤ q, D u (f (j + 1)) → j ≤ i)
    {d : ℕ} (size : B.card = d) (small : d ≤ q) (tight : i + d = q + 1)
    (p : ℕ → V) (p0 : p 0 = f i) (ps : ∀ j < d, D (p j) (p (j + 1)))
    (pm : ∀ j < d, p (j + 1) ∈ B)
    {r : ℕ} (low : r < i) (exit : D (p d) (f (r + 1))) :
    ∀ u ∈ B, D u (f (i + 1)) := by
  have full := fills_region hf size small p ps pm
  intro u hu
  obtain ⟨a, ha, ad, eq⟩ := full u hu
  subst u
  have start : hasWalk D a (f i) (p a) := by
    have h := part ps (Nat.zero_le a) ad
    rwa [Nat.sub_zero, p0] at h
  obtain ⟨v, e, ne⟩ := other_target branch (p a) (if a < d then p (a + 1) else f 1)
  have outside : v ∉ T := by
    intro vt
    obtain ⟨b, hb, bd, vb⟩ := full v (cl _ hu _ vt (Or.inl e))
    subst v
    by_cases earlier : b ≤ a
    · have w := part ps earlier ad
      exact hf (a - b + 1) (by omega) (by omega) _ ⟨_, e, w⟩
    have diff : b ≠ a + 1 := by
      rw [ite_eq_left (by omega : a < d)] at ne
      exact fun h => ne (congrArg p h)
    have route := hasWalk_append start (show hasWalk D (d - b + 1) (p a) (p d)
      from ⟨_, e, part ps bd le_rfl⟩)
    have w := hasWalk_append route (show hasWalk D 1 _ _ from ⟨_, exit, rfl⟩)
    exact low.not_ge ((exit_bounds hf step wrap hi (by omega) w).2 (by omega))
  obtain ⟨j, hj, rfl⟩ := cover v outside
  have upper := top _ hu j hj e
  have ji : j = i := by
    by_contra bad
    have w := hasWalk_append start (show hasWalk D 1 _ _ from ⟨_, e, rfl⟩)
    by_cases early : a < d
    · have := (exit_bounds hf step wrap hi hj w).2 (by omega)
      omega
    rw [ite_eq_right early] at ne
    have nz : j ≠ 0 := by intro h; subst j; exact ne rfl
    have back := segment step (i := j + 1) (j := i) (by omega) (by omega)
    exact hf _ (by omega) (by omega) _ (hasWalk_append w back)
  rwa [ji] at e

/-- The closed-region lower bound is strict when the initial seeds
and the initial offset together use fewer than q positions. -/
theorem strict_region_count (hf : IsQFree D q)
    (sep : ∀ x y, x ≠ y → ∃ z, D x z ∧ ¬ D y z)
    (branch : ∀ u, 2 ≤ (outN D u).card)
    (f : ℕ → V) (step : ∀ i < q + 1, D (f i) (f (i + 1))) (wrap : f (q + 1) = f 0)
    (T : Finset V) (off : ∀ i ≤ q, f i ∉ T)
    (cover : ∀ x, x ∉ T → ∃ j ≤ q, x = f (j + 1))
    (B : Finset V) (hbt : B ⊆ T)
    (cl : ∀ x ∈ B, ∀ y ∈ T, jump D q f x y → y ∈ B)
    {a : ℕ} (ha : a ≤ q) (S : Finset V) (hs : S ⊆ B) (hn : S.Nonempty)
    (hr : ∀ u ∈ S, D (f a) u) (lo : a + S.card < q) :
    q + S.card < a + 2 * B.card := by
  classical
  by_contra! small
  have bq : B.card ≤ q := by omega
  obtain ⟨U, sub, size, _, bound, _⟩ := many_seeds hf sep f step wrap T off cover B
    hbt bq cl ha S hs hn hr
  have eq : U = B := eq_of_subset_of_card_le sub (by omega)
  subst U
  obtain ⟨seed, hm⟩ := hn
  obtain ⟨z, hz, _, sink⟩ := reachable_sink hf (f a) B bq ⟨_, hs hm, hr _ hm⟩
  obtain ⟨y, zy, _⟩ := other_target branch z z
  have ny : y ∉ T := fun h => sink y (cl z hz y h (Or.inl zy)) zy
  obtain ⟨j, hj, rfl⟩ := cover y ny
  let J := (range (q + 1)).filter (fun j => ∃ u ∈ B, D u (f (j + 1)))
  have jm : j ∈ J := mem_filter.mpr ⟨mem_range.mpr (by omega), z, hz, zy⟩
  obtain ⟨i, hi, largest⟩ := exists_max_image J id ⟨_, jm⟩
  obtain ⟨hiq, u, hu, edge⟩ := mem_filter.mp hi
  have iq := Nat.le_of_lt_succ (mem_range.mp hiq)
  have top (v : V) (hv : v ∈ B) (k : ℕ) (hk : k ≤ q) (e : D v (f (k + 1))) : k ≤ i :=
    largest k (mem_filter.mpr ⟨mem_range.mpr (by omega), v, hv, e⟩)
  have up := bound u hu i iq edge
  obtain ⟨v, iv, diff⟩ := other_target branch (f i) (f (i + 1))
  have vt : v ∈ T := by
    by_contra nt
    obtain ⟨k, hk, e⟩ := cover v nt
    have w : hasWalk D (0 + 1) (f i) (f (k + 1)) := ⟨_, iv, e⟩
    obtain ⟨le, ge⟩ := exit_bounds hf step wrap iq hk w
    exact diff (e.trans (congrArg f (by omega)))
  have vb := cl u hu v vt (Or.inr ⟨i, iq, edge, iv⟩)
  let E := fun x y => D x y ∧ y ∈ B
  have free : IsQFree E q := isQFree_mono (fun _ _ e => e.1) hf
  obtain ⟨t, ht, ⟨d, hd, w⟩, stop⟩ := reachable_sink free (f i) B bq ⟨_, vb, iv, vb⟩
  obtain ⟨r, tr, nr⟩ := other_target branch t (f (i + 1))
  have rt : r ∉ T := fun h => stop r (cl t ht r h (Or.inl tr))
    ⟨tr, cl t ht r h (Or.inl tr)⟩
  obtain ⟨k, hk, rfl⟩ := cover r rt
  have ki := top t ht k hk tr
  have ne : k ≠ i := fun eq => nr (congrArg f (congrArg Nat.succ eq))
  have wd : hasWalk D d (f i) t := hasWalk_mono (fun _ _ e => e.1) w
  have walk := hasWalk_append wd (show hasWalk D 1 _ _ from ⟨_, tr, rfl⟩)
  have := (exit_bounds hf step wrap iq hk walk).2
  have exact_d : d = B.card := by omega
  have tight : i + d = q + 1 := by omega
  obtain ⟨p, p0, pe, ps⟩ := sequence_of_walk w
  have all := common_exit hf branch f step wrap T cover B cl iq top exact_d.symm (by omega)
    tight p p0 (fun _ h => (ps _ h).1) (fun _ h => (ps _ h).2) (by omega : k < i) (by rwa [pe])
  have via : hasWalk D (1 + 1) (f a) (f (i + 1)) := ⟨_, hr seed hm, _, all seed (hs hm), rfl⟩
  have := (exit_bounds hf step wrap ha iq via).1
  omega

end CycleExterior
namespace UnitLoads

variable {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {a b : V → ℝ} {q : ℕ}

namespace Exchange

/-- Number of selected rows that use the specified vertex. -/
def count (D : V → V → Prop) [DecidableRel D] (f : I → V) (v : V) : ℕ :=
  (univ.filter fun i => D (f i) v).card

/-- Total excess price on X. A vertex not used by any selected row
contributes minus its price. -/
def surplus (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (f : I → V) (X : Finset V) : ℝ :=
  ∑ v ∈ X, ((count D f v : ℝ) - 1) * a v

/-- The cost to row u of removing a unit at v and sending one unit
to g i for each selected row f i using v. On a shortest cycle, f and
g are its tails and heads, and this is the exterior Schur complement. -/
def residual (D : V → V → Prop) [DecidableRel D] (f g : I → V) (u v : V) : ℝ :=
  adjMat D u v - ((univ.filter fun i => D (f i) v ∧ D u (g i)).card : ℝ)

/-- A direct edge without a compensating contact through the selected
pairs. These are precisely the strictly positive residual entries. -/
def unpaired (D : V → V → Prop) (f g : I → V) (u v : V) : Prop :=
  D u v ∧ ∀ i, D (f i) v → ¬ D u (g i)

omit [Fintype V] [DecidableEq V] in
lemma residual_pos {f g : I → V} {u v : V} :
    0 < residual D f g u v ↔ unpaired D f g u v := by
  classical
  let S := univ.filter fun i => D (f i) v ∧ D u (g i)
  change 0 < adjMat D u v - (S.card : ℝ) ↔ _
  constructor
  · intro h
    have e : D u v := by
      by_contra ne
      rw [show adjMat D u v = 0 by simp [adjMat, ne]] at h
      linarith [Nat.cast_nonneg (α := ℝ) S.card]
    refine ⟨e, fun i hi he => ?_⟩
    have pos : 1 ≤ S.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi, he⟩⟩
    rw [show adjMat D u v = 1 by simp [adjMat, e]] at h
    linarith [show (1 : ℝ) ≤ S.card by exact_mod_cast pos]
  rintro ⟨e, none⟩
  have emp : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi =>
    none i (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2)
  simp [emp, adjMat, e]

/-- Price received from a deleted set. -/
def credit (D : V → V → Prop) [DecidableRel D] (a : V → ℝ) (f g : I → V)
    (X : Finset V) (u : V) : ℝ :=
  ∑ v ∈ X, ∑ i, if g i = u then if D (f i) v then a v else 0 else 0

omit [Fintype V] in
lemma credit_sum (a : V → ℝ) (D : V → V → Prop) [DecidableRel D] (f g : I → V)
    (X R : Finset V) :
    ∑ u ∈ R, credit D a f g X u =
      ∑ v ∈ X, ((univ.filter fun i => D (f i) v ∧ g i ∈ R).card : ℝ) * a v := by
  unfold credit
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]
  split_ifs <;> simp_all

lemma credit_total (a : V → ℝ) (D : V → V → Prop) [DecidableRel D] (f g : I → V)
    (X : Finset V) :
    ∑ u, credit D a f g X u = (∑ v ∈ X, a v) + surplus D a f X := by
  rw [credit_sum]
  unfold surplus count
  rw [← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [mem_univ, and_true]
  ring

lemma loss (a : V → ℝ) (D : V → V → Prop) [DecidableRel D]
    (f g : I → V) (X : Finset V) (u : V) :
    (∑ v ∈ outN D u, if v ∈ X then a v else 0) - (∑ v ∈ outN D u, credit D a f g X v) =
      ∑ v ∈ X, residual D f g u v * a v := by
  have base : (∑ v ∈ outN D u, if v ∈ X then a v else 0) =
      ∑ v ∈ X, adjMat D u v * a v := by
    rw [← sum_filter, filter_mem_eq_inter, inter_comm, ← filter_mem_eq_inter, sum_filter]
    simp [mem_outN, adjMat, ite_mul]
  rw [base, credit_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  simp only [residual, mem_outN, sub_mul]

end Exchange

namespace First
open Exchange

/-- A nonempty deletion with no positive remaining row deficit must
cost strictly more than the total slack. Different deleted vertices
may compensate one another in the same row. -/
theorem exchange_bound [Nonempty I] (F : First D q a)
    (f g : I → V) (X : Finset V) (ne : X.Nonempty) (kept : ∀ i, g i ∉ X)
    (safe : ∀ u ∉ X, ∑ v ∈ X, residual D f g u v * a v ≤ 0) :
    (q : ℝ) - ∑ v, a v < surplus D a f X := by
  classical
  let w := fun y => a y - (if y ∈ X then a y else 0) + credit D a f g X y
  have nn (u : V) : 0 ≤ credit D a f g X u := sum_nonneg fun v _ =>
    sum_nonneg fun i _ => by split_ifs <;> first | exact (F.pos v).le | exact le_rfl
  have zero (u : V) (hu : u ∈ X) : w u = 0 := by
    have miss (i : I) : g i ≠ u := fun e => kept i (e.symm ▸ hu)
    simp [w, hu, credit, miss]
  have wn (u : V) : 0 ≤ w u := by
    by_cases h : u ∈ X
    · exact (zero u h).ge
    simpa [w, h] using add_nonneg (F.pos u).le (nn u)
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  have pos : 0 < w (g i) := by
    simpa [w, kept i] using add_pos_of_pos_of_nonneg (F.pos (g i)) (nn (g i))
  obtain ⟨z, hz⟩ := ne
  have rows (u : V) (hu : 0 < w u) : 1 ≤ ∑ y ∈ outN D u, w y := by
    have hx : u ∉ X := fun h => hu.ne' (zero u h)
    have bound := safe u hx
    rw [← loss] at bound
    unfold w
    rw [sum_add_distrib, sum_sub_distrib]
    linarith only [F.fits.2 u, bound]
  have mass := F.positive_part_mass w zero_lt_one ⟨_, pos⟩ ⟨_, (zero z hz).le⟩ rows
  have sum : ∑ j, max (w j) 0 = ∑ j, w j :=
    sum_congr rfl fun j _ => max_eq_left (wn j)
  rw [sum, mul_one] at mass
  unfold w at mass
  rw [sum_add_distrib, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    credit_total] at mass
  linarith

/-- A cheap deletion needs a genuine uncompensated arc from outside. -/
theorem exchange_arc [Nonempty I] (F : First D q a)
    (f g : I → V) (X : Finset V) (ne : X.Nonempty) (kept : ∀ i, g i ∉ X)
    (cheap : surplus D a f X ≤ (q : ℝ) - ∑ v, a v) :
    ∃ u ∉ X, ∃ v ∈ X, unpaired D f g u v := by
  by_contra! none
  apply cheap.not_gt
  apply F.exchange_bound f g X ne kept
  intro u hu
  exact sum_nonpos fun v hv => mul_nonpos_of_nonpos_of_nonneg
    (le_of_not_gt fun h => none u hu v hv (residual_pos.mp h)) (F.pos v).le

end First
end UnitLoads

namespace UnitLoads
namespace Exchange

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q : ℕ} {f : Fin (q + 1) → V}

/-- Vertices off the selected shortest cycle. -/
def exterior (f : Fin (q + 1) → V) : Finset V := (univ.image f)ᶜ

lemma mem_exterior {v : V} : v ∈ exterior f ↔ ∀ i, f i ≠ v := by
  simp [exterior]

/-- Direct exterior arcs not paired with a jump across a cycle edge. -/
def openArc (D : V → V → Prop) (f : Fin (q + 1) → V) (u v : V) : Prop :=
  unpaired D f (fun i => f (i + 1)) u v

omit [DecidableRel D] in
lemma open_exterior (cycle : CycleContacts.Ring D f) {u v : V} (e : openArc D f u v) :
    u ∈ exterior f ∧ v ∈ exterior f := by
  constructor
  · apply mem_exterior.mpr
    intro i hi
    subst u
    exact e.2 i e.1 (cycle i)
  apply mem_exterior.mpr
  intro i hi
  subst v
  exact e.2 (i - 1) (by simpa using cycle (i - 1)) (by simpa using e.1)

omit [Fintype V] [DecidableEq V] in
lemma count_on_cycle (hq : 3 ≤ q) (hf : IsQFree D q) (cycle : CycleContacts.Ring D f)
    (j : Fin (q + 1)) : count D f (f j) = 1 := by
  unfold count
  apply card_eq_one.mpr
  refine ⟨j - 1, ?_⟩
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro e
    exact cycle.chordless hq hf (j := j - 1) (by simpa using e)
  rintro rfl
  simpa using cycle (j - 1)

omit [DecidableEq V] in
lemma sum_contacts (D : V → V → Prop) [DecidableRel D] (a : V → ℝ)
    (f : Fin (q + 1) → V) :
    (∑ v, (count D f v : ℝ) * a v) = ∑ i, ∑ v ∈ outN D (f i), a v := by
  simp only [outN, sum_filter, count, card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul]
  exact sum_comm

lemma surplus_split (D : V → V → Prop) [DecidableRel D] (a : V → ℝ)
    (f : Fin (q + 1) → V) {X : Finset V} (sub : X ⊆ exterior f) :
    surplus D a f (exterior f \ X) + surplus D a f X = surplus D a f (exterior f) :=
  sum_sdiff sub

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma reversed_ring (cycle : CycleContacts.Ring D f) :
    CycleContacts.Ring (revAdj D) (fun i => f (-i)) := by
  intro i
  change D (f (-(i + 1))) (f (-i))
  simpa only [show -(i + 1) + 1 = -i by abel] using cycle (-(i + 1))

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma reverse_walk {x y : V} {n : ℕ}
    (w : hasWalk (openArc (revAdj D) (fun i => f (-i))) n x y) :
    hasWalk (openArc D f) n y x := by
  induction n generalizing x with
  | zero => exact (show x = y from w).symm
  | succ n ih =>
    obtain ⟨v, ev, path⟩ := w
    refine hasWalk_append (ih path) (show hasWalk (openArc D f) 1 v x from ⟨x, ?_, rfl⟩)
    refine ⟨ev.1, fun i e1 e2 => ?_⟩
    apply ev.2 (-(i + 1))
    · change D v (f (- -(i + 1)))
      simpa using e2
    change D (f (-(-(i + 1) + 1))) x
    rwa [show -(-(i + 1) + 1) = i by abel]

end Exchange

namespace First
open Exchange

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {q : ℕ} {a : V → ℝ} (F : First D q a) {f : Fin (q + 1) → V}
include F

/-- Every nonempty part of the exterior with no unpaired arc
entering it carries strictly more contact surplus than q - W. -/
theorem exterior_lower {X : Finset V} (sub : X ⊆ exterior f) (ne : X.Nonempty)
    (closed : ∀ u v, openArc D f u v → v ∈ X → u ∈ X) :
    (q : ℝ) - ∑ v, a v < surplus D a f X := by
  by_contra! cheap
  obtain ⟨u, hu, v, hv, e⟩ := F.exchange_arc f (fun i => f (i + 1)) X ne
    (fun i hi => mem_exterior.mp (sub hi) (i + 1) rfl) cheap
  exact hu (closed u v e hv)

/-- The unpaired ancestors of every exterior vertex include a vertex
receiving at least two contacts from the original cycle. -/
theorem exterior_ancestor (cycle : CycleContacts.Ring D f)
    {x : V} (hx : x ∈ exterior f) :
    ∃ u ∈ exterior f, 2 ≤ count D f u ∧ ∃ n, hasWalk (openArc D f) n u x := by
  classical
  let X := (exterior f).filter fun u => ∃ n, hasWalk (openArc D f) n u x
  have ne : X.Nonempty := ⟨x, mem_filter.mpr ⟨hx, 0, rfl⟩⟩
  have closed (u v : V) (e : openArc D f u v) (hv : v ∈ X) : u ∈ X := by
    obtain ⟨_, n, w⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(open_exterior cycle e).1, n + 1, v, e, w⟩
  have pos := F.exterior_lower (filter_subset _ _) ne closed
  by_contra! none
  have bad : surplus D a f X ≤ 0 := by
    refine sum_nonpos fun u hu => mul_nonpos_of_nonpos_of_nonneg ?_ (F.pos u).le
    obtain ⟨he, n, w⟩ := mem_filter.mp hu
    have le : count D f u ≤ 1 := by
      by_contra! big
      exact none u he big n w
    exact sub_nonpos.mpr (by exact_mod_cast le)
  exact pos.not_ge (bad.trans (sub_nonneg.mpr F.fits.1))

end First

namespace Tight
open Exchange

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} {a b : V → ℝ}
    (T : Tight D q a b) {f : Fin (q + 1) → V}
include T

/-- On the whole exterior the surplus is exactly g - W, hence at
least one. Every cycle column itself contributes zero. -/
theorem exterior_total (cycle : CycleContacts.Ring D f) :
    surplus D a f (exterior f) = (q : ℝ) + 1 - ∑ v, a v := by
  have eq : surplus D a f (exterior f) = surplus D a f univ := by
    refine sum_subset (subset_univ _) fun v _ hv => ?_
    have vm : v ∈ univ.image f := notMem_compl.mp hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp vm
    simp [count_on_cycle T.right.cutoff T.right.free cycle]
  rw [eq]
  unfold surplus
  simp_rw [sub_mul, one_mul]
  rw [sum_sub_distrib, sum_contacts]
  simp [T.row]

/-- Every proper part closed under unpaired arcs has surplus strictly
below one. In particular a set carrying a full unit cannot be closed. -/
theorem exterior_upper (cycle : CycleContacts.Ring D f) {X : Finset V}
    (sub : X ⊂ exterior f) (closed : ∀ u v, openArc D f u v → u ∈ X → v ∈ X) :
    surplus D a f X < 1 := by
  have ne : (exterior f \ X).Nonempty := sdiff_nonempty.mpr sub.2
  have lower := T.right.exterior_lower sdiff_subset ne
    (fun u v e hv => mem_sdiff.mpr ⟨(open_exterior cycle e).1, fun h =>
      (mem_sdiff.mp hv).2 (closed u v e h)⟩)
  linarith only [lower, surplus_split D a f sub.1, T.exterior_total cycle]

omit [Nonempty V] in
/-- Every exterior vertex lies on an unpaired walk from a vertex
receiving at least two cycle contacts to one sending at least two. -/
theorem exterior_through (cycle : CycleContacts.Ring D f) {x : V} (hx : x ∈ exterior f) :
    ∃ u ∈ exterior f, ∃ v ∈ exterior f, 2 ≤ count D f u ∧
      2 ≤ count (revAdj D) (fun i => f (-i)) v ∧
      (∃ n, hasWalk (openArc D f) n u x) ∧ (∃ m, hasWalk (openArc D f) m x v) := by
  obtain ⟨u, hu, high, left⟩ := T.right.exterior_ancestor cycle hx
  have rev : x ∈ exterior (fun i => f (-i)) :=
    mem_exterior.mpr fun i => mem_exterior.mp hx _
  obtain ⟨v, hv, size, n, path⟩ := T.left.exterior_ancestor (reversed_ring cycle) rev
  have vm : v ∈ exterior f := mem_exterior.mpr (fun i => by
    simpa using mem_exterior.mp hv (-i))
  exact ⟨u, hu, v, vm, high, size, left, n, reverse_walk path⟩

end Tight
end UnitLoads

namespace UnitLoads.Tight
open Exchange

variable {V I : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ} {a b : V → ℝ}
    (T : Tight D q a b) {f : Fin (q + 1) → V}
include T

/-- Sum the strict cost bounds over a partition whose parts have no
incoming unpaired arcs. If there are n parts, the total slack q - W
is strictly less than 1/(n - 1) when n > 1. -/
theorem exterior_partition [Fintype I] [Nonempty I]
    (cycle : CycleContacts.Ring D f) (X : I → Finset V)
    (cover : univ.biUnion X = exterior f)
    (disj : ∀ i j, i ≠ j → Disjoint (X i) (X j))
    (ne : ∀ i, (X i).Nonempty)
    (closed : ∀ i u v, openArc D f u v → v ∈ X i → u ∈ X i) :
    ((Fintype.card I : ℝ) - 1) * ((q : ℝ) - ∑ v, a v) < 1 := by
  have sub (i : I) : X i ⊆ exterior f := by
    rw [← cover]
    exact fun v hv => mem_biUnion.mpr ⟨i, mem_univ _, hv⟩
  have total : ∑ i, surplus D a f (X i) = (q : ℝ) + 1 - ∑ v, a v := by
    rw [← T.exterior_total cycle, ← cover]
    unfold surplus
    exact (sum_biUnion (fun i _ j _ h => disj i j h)).symm
  have strict := sum_lt_sum_of_nonempty univ_nonempty (fun i _ =>
    T.right.exterior_lower (sub i) (ne i) (closed i))
  rw [total, sum_const, card_univ, nsmul_eq_mul] at strict
  linarith

omit T [Fintype V] [Nonempty V] [DecidableEq V] [DecidableRel D] in
private lemma two_steps (hq : 3 ≤ q) (hf : IsQFree D q)
    (cycle : CycleContacts.Ring D f) {i j : Fin (q + 1)} {u : V}
    (e : D (f i) u) (h : D u (f (j + 1))) : j = i ∨ j = i + 1 := by
  by_cases eq : j = i
  · exact Or.inl eq
  have back := cycle.advance hq eq
  have le : q < (i - j).val - 1 + 1 + 1 := by
    by_contra! small
    exact hf _ (by omega) small _ ⟨_, e, _, h, back⟩
  right
  have hi := CycleContacts.next_val hq i
  rw [CycleContacts.dist] at le
  apply Fin.ext
  split_ifs at le hi <;> omega

/-- In any nonempty exterior region closed under direct edges and
jumps, some direct edge inside the region has strictly positive Schur
entry. Thus no closed diagonal block of this jump graph is everywhere
nonpositive. -/
theorem positive_in_region (cycle : CycleContacts.Ring D f) (U : Finset V)
    (sub : U ⊆ exterior f) (ne : U.Nonempty)
    (closed : ∀ u ∈ U, ∀ v ∈ exterior f,
      (D u v ∨ ∃ i, D u (f (i + 1)) ∧ D (f i) v) → v ∈ U) :
    ∃ u ∈ U, ∃ v ∈ U, 0 < residual D f (fun i => f (i + 1)) u v := by
  classical
  by_contra! no
  have hq := T.right.cutoff
  have hf := T.right.free
  have covered (u : V) (hu : u ∈ U) (v : V) (e : D u v) :
      ∃ i, D u (f (i + 1)) ∧ D (f i) v := by
    by_contra! bad
    have arc : openArc D f u v := ⟨e, fun i h h' => bad i h' h⟩
    have hv := closed u hu v (open_exterior cycle arc).2 (Or.inl e)
    exact (no u hu v hv).not_gt (residual_pos.mpr arc)
  have outgoing (u : V) (hu : u ∈ U) : ∃ i, D u (f (i + 1)) := by
    obtain ⟨v, hv⟩ := card_pos.mp (by have := T.right.branch u; omega : 0 < (outN D u).card)
    obtain ⟨i, e, _⟩ := covered u hu v (mem_outN.mp hv)
    exact ⟨i, e⟩
  have double (u : V) (hu : u ∈ U) (i : Fin (q + 1)) (iu : D (f i) u) :
      D u (f (i + 1)) ∧ D u (f (i + 1 + 1)) := by
    have other (j : Fin (q + 1)) : ∃ k, D u (f (k + 1)) ∧ k ≠ j := by
      have diff : u ≠ f j := (mem_exterior.mp (sub hu) j).symm
      obtain ⟨v, uv, miss⟩ := T.separate_out u (f j) diff
      obtain ⟨k, e, h⟩ := covered u hu v uv
      exact ⟨k, e, fun eq => miss (eq ▸ h)⟩
    obtain ⟨j, ej, nj⟩ := other (i + 1)
    obtain ⟨k, ek, nk⟩ := other i
    have ji := (two_steps hq hf cycle iu ej).resolve_right nj
    have ki := (two_steps hq hf cycle iu ek).resolve_left nk
    exact ⟨ji ▸ ej, ki ▸ ek⟩
  let active (i : Fin (q + 1)) := ∃ u ∈ U, D u (f (i + 1))
  have advance (i : Fin (q + 1)) (hi : active i) : active (i + 1) := by
    obtain ⟨u, hu, e⟩ := hi
    obtain ⟨v, iv, diff⟩ := T.separate_out (f i) u (mem_exterior.mp (sub hu) i)
    have ext : v ∈ exterior f := by
      apply mem_exterior.mpr
      intro j eq
      have h : D (f i) (f (j - 1 + 1)) := by rw [sub_add_cancel, eq]; exact iv
      have ij := cycle.chordless hq hf h
      exact diff (by rwa [ij, sub_add_cancel, eq] at e)
    have hv := closed _ hu v ext (Or.inr ⟨i, e, iv⟩)
    exact ⟨v, hv, (double v hv i iv).2⟩
  obtain ⟨x, hx⟩ := ne
  obtain ⟨r, xr⟩ := outgoing x hx
  have full (i : Fin (q + 1)) : active i := by
    have shift (n : ℕ) (a : Fin (q + 1)) (eq : a.val = n) : active (r + a) := by
      induction n generalizing a with
      | zero =>
        have hz : a = 0 := Fin.ext eq
        rw [hz, add_zero]
        exact ⟨x, hx, xr⟩
      | succ n ih =>
        let j : Fin (q + 1) := ⟨n, by omega⟩
        have hj : j.val = n := rfl
        have step : a = j + 1 := by
          apply Fin.ext
          rw [CycleContacts.next_val hq j]
          split <;> omega
        rw [step, ← add_assoc]
        exact advance _ (ih j hj)
    have h := shift _ (i - r) rfl
    simpa using h
  obtain ⟨v, hv, size, _⟩ := T.right.exterior_ancestor cycle (sub hx)
  obtain ⟨i, hi, j, hj, ij⟩ := one_lt_card.mp size
  have iv := (mem_filter.mp hi).2
  have jv := (mem_filter.mp hj).2
  obtain ⟨u, hu, e⟩ := full i
  have vm := closed u hu v hv (Or.inr ⟨i, e, iv⟩)
  have e1 := (double v vm i iv).1
  have e2 := (double v vm i iv).2
  have h1 := (two_steps hq hf cycle jv e1).resolve_left ij
  have h2 := two_steps hq hf cycle jv e2
  have hv1 := CycleContacts.next_val hq j
  have hv2 := CycleContacts.next_val hq i
  rcases h2 with h | h <;> split_ifs at hv1 hv2 <;> omega

end UnitLoads.Tight

end

end LeanCH.DirectCapstone

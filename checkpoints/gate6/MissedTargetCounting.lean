import checkpoints.fisher_ssnc.GrowthBalls

/-! Local capacities for vertices that miss a fixed target through radius three. -/

namespace LeanCH.Fisher.Growth.MissedTargets

open OAI.SeymourSecondNeighborhood
open scoped BigOperators
open scoped Classical
noncomputable section

variable {V : Type*}

/-- Successors of a vertex inside a specified set. -/
def outOn (A : V → V → Prop) (X : Finset V) (x : V) : Finset V := X.filter (A x)

/-- Predecessors of a vertex inside a specified set. -/
def inOn (A : V → V → Prop) (X : Finset V) (x : V) : Finset V := X.filter (fun y => A y x)

private theorem sum_out_eq_in (A : V → V → Prop) (X : Finset V) :
    ∑ x ∈ X, (outOn A X x).card = ∑ x ∈ X, (inOn A X x).card := by
  simp only [outOn, inOn, Finset.card_filter]
  exact Finset.sum_comm

private theorem incident [DecidableEq V] {A : V → V → Prop} (ori : IsOriented A)
    {X : Finset V} {x : V} (hx : x ∈ X) :
    outOn A X x ∪ inOn A X x ⊆ X.erase x ∧
      (outOn A X x ∪ inOn A X x).card = (outOn A X x).card + (inOn A X x).card ∧
      (outOn A X x).card + (inOn A X x).card + 1 ≤ X.card := by
  have sub : outOn A X x ∪ inOn A X x ⊆ X.erase x := by
    intro y hy
    rcases Finset.mem_union.mp hy with ho | hi
    · obtain ⟨hyX, arc⟩ := Finset.mem_filter.mp ho
      exact Finset.mem_erase.mpr ⟨fun eq => ori.loopless x (eq ▸ arc), hyX⟩
    · obtain ⟨hyX, arc⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_erase.mpr ⟨fun eq => ori.loopless x (eq ▸ arc), hyX⟩
  have disj : Disjoint (outOn A X x) (inOn A X x) :=
    Finset.disjoint_left.mpr fun _ ho hi =>
      ori.asymmetric (Finset.mem_filter.mp ho).2 (Finset.mem_filter.mp hi).2
  have count := Finset.card_union_of_disjoint disj
  have size := Finset.card_le_card sub
  have erase := Finset.card_erase_add_one hx
  exact ⟨sub, count, by omega⟩

/-- At the extremal oriented-graph size every induced row and column is
regular and every distinct pair is joined by an arc. -/
theorem regular_tournament_of_card_le {A : V → V → Prop} (ori : IsOriented A)
    {X : Finset V} {δ : ℕ} (row : ∀ x ∈ X, δ ≤ (outOn A X x).card)
    (cap : X.card ≤ 2 * δ + 1) :
    (∀ x ∈ X, (outOn A X x).card = δ ∧ (inOn A X x).card = δ) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → A x y ∨ A y x := by
  classical
  have leRows : ∀ x ∈ X, (inOn A X x).card ≤ (outOn A X x).card := by
    intro x hx
    have := (incident ori hx).2.2
    have := row x hx
    omega
  have reg : ∀ x ∈ X, (outOn A X x).card = δ ∧ (inOn A X x).card = δ := by
    intro x hx
    have eq : (inOn A X x).card = (outOn A X x).card := by
      by_contra h
      have lt := Finset.sum_lt_sum leRows ⟨x, hx, lt_of_le_of_ne (leRows x hx) h⟩
      exact (Nat.ne_of_lt lt) (sum_out_eq_in A X).symm
    have := (incident ori hx).2.2
    have := row x hx
    omega
  refine ⟨reg, fun x hx y hy ne => ?_⟩
  obtain ⟨sub, count, _⟩ := incident ori hx
  have erase := Finset.card_erase_add_one hx
  obtain ⟨ho, hi⟩ := reg x hx
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  have mem : y ∈ outOn A X x ∪ inOn A X x := eq ▸ Finset.mem_erase.mpr ⟨ne.symm, hy⟩
  rcases Finset.mem_union.mp mem with forward | back
  · exact Or.inl ((Finset.mem_filter.mp forward).2)
  · exact Or.inr ((Finset.mem_filter.mp back).2)

private theorem tournament_sink {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {X : Finset V}
    (live : X.Nonempty) (tour : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → A x y ∨ A y x) :
    ∃ x ∈ X, outOn A X x = ∅ := by
  classical
  obtain ⟨x, hx, smallest⟩ := X.exists_min_image (fun u => (outOn A X u).card) live
  refine ⟨x,hx,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro y hy
  obtain ⟨hyX, xy⟩ := Finset.mem_filter.mp hy
  have sub : insert y (outOn A X y) ⊆ outOn A X x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hy
    obtain ⟨hzX, yz⟩ := Finset.mem_filter.mp hz
    have xz : x ≠ z := by rintro rfl; exact ori.asymmetric xy yz
    rcases tour x hx z hzX xz with xz | zx
    · exact Finset.mem_filter.mpr ⟨hzX,xz⟩
    · exact (tri x y z xy yz zx).elim
  have no : y ∉ outOn A X y := fun h => ori.loopless y (Finset.mem_filter.mp h).2
  have size := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem no] at size
  have := smallest y hyX
  omega

/-- A nonempty triangle-free oriented graph with positive internal minimum
outdegree δ has at least 2δ+2 vertices. -/
theorem positive_minimum_card {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {X : Finset V} (live : X.Nonempty)
    {δ : ℕ} (pos : 0 < δ) (row : ∀ x ∈ X, δ ≤ (outOn A X x).card) :
    2 * δ + 2 ≤ X.card := by
  by_contra! under
  obtain ⟨_, tour⟩ := regular_tournament_of_card_le ori row (by omega)
  obtain ⟨x,hx,sink⟩ := tournament_sink ori tri live tour
  have := row x hx
  simp [sink] at this
  omega

variable [Fintype V] [DecidableEq V]

/-- The oriented two-step holes ending at p. -/
def incomingHoles (A : V → V → Prop) (p : V) : Finset V :=
  Finset.univ.filter fun x => x ≠ p ∧ ¬ A p x ∧ p ∉ ball A 1 (image A {x})

/-- Degree-d vertices distinct from p that miss p in all three positive layers. -/
def missed (A : V → V → Prop) (d : ℕ) (p : V) : Finset V :=
  Finset.univ.filter fun x => x ≠ p ∧ (image A {x}).card = d ∧ p ∉ ball A 2 (image A {x})

private theorem allowed_of_no_two {A : V → V → Prop} {p x : V} (ne : x ≠ p)
    (miss : p ∉ ball A 1 (image A {x})) : x ∈ image A {p} ∪ incomingHoles A p := by
  by_cases arc : A p x
  · exact Finset.mem_union_left _ (mem_image.mpr ⟨p, by simp, arc⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne, arc, miss⟩)

private theorem missed_rows {A : V → V → Prop} {d : ℕ} {p x : V}
    (hx : x ∈ missed A d p) :
    x ∈ image A {p} ∪ incomingHoles A p ∧
      image A {x} ⊆ image A {p} ∪ incomingHoles A p := by
  obtain ⟨_, ne, _, miss⟩ := Finset.mem_filter.mp hx
  refine ⟨allowed_of_no_two ne (fun h => miss (ball_step A 1 _ h)), ?_⟩
  intro y hy
  have step : image A {y} ⊆ image A (image A {x}) :=
    image_mono A (Finset.singleton_subset_iff.mpr hy)
  apply allowed_of_no_two
  · rintro rfl
    exact miss (start_mem A 2 _ hy)
  · intro hit
    apply miss
    rw [ball_split A 1]
    exact Finset.mem_union_right _ (ball_mono (fun _ _ h => h) step 1 hit)

/-- All degree-d rows missing p and their own successors fit inside p's
out-neighborhood together with its incoming two-step holes. If its excess
outdegree plus the number of holes is at least two, each additional unit
beyond the first pays for at most two missed rows. -/
theorem missed_target_capacity {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) (p : V) {d s : ℕ}
    (degree : (image A {p}).card = d + s)
    (cost : 2 ≤ s + (incomingHoles A p).card) :
    (missed A d p).card + 2 ≤ 2 * (s + (incomingHoles A p).card) := by
  classical
  let X := missed A d p
  let W := image A {p} ∪ incomingHoles A p
  let a := s + (incomingHoles A p).card
  change X.card + 2 ≤ 2 * a
  have ca : 2 ≤ a := cost
  have sub : X ⊆ W := fun _ hx => (missed_rows hx).1
  have cw : W.card ≤ d + a := by
    have := Finset.card_union_le (image A {p}) (incomingHoles A p)
    dsimp [W,a]
    omega
  by_cases easy : X.card ≤ a
  · omega
  have pos : 0 < X.card - a := by omega
  have live : X.Nonempty := Finset.card_pos.mp (by omega)
  have row : ∀ x ∈ X, X.card - a ≤ (outOn A X x).card := by
    intro x hx
    have within := (missed_rows hx).2
    have de : (image A {x}).card = d := (Finset.mem_filter.mp hx).2.2.1
    have covered : image A {x} ⊆ (W \ X) ∪ outOn A X x := by
      intro z hz
      by_cases hzX : z ∈ X
      · apply Finset.mem_union_right
        exact Finset.mem_filter.mpr ⟨hzX, by simpa using hz⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨within hz, hzX⟩)
    have upper := (Finset.card_le_card covered).trans (Finset.card_union_le _ _)
    have gap := Finset.card_sdiff_add_card_eq_card sub
    omega
  have := positive_minimum_card ori tri live pos row
  omega

/-- Vertices with the specified outdegree. -/
def low (A : V → V → Prop) (d : ℕ) : Finset V :=
  Finset.univ.filter fun x => (image A {x}).card = d

/-- Targets of degree d+1 with no two-step holes ending there. -/
def clean (A : V → V → Prop) (d : ℕ) : Finset V :=
  Finset.univ.filter fun p => (image A {p}).card = d + 1 ∧ incomingHoles A p = ∅

private theorem closed_row {A : V → V → Prop} (ori : IsOriented A) {d : ℕ} {p x : V}
    (hx : x ∈ missed A d p)
    (small : (image A {p} ∪ incomingHoles A p).card ≤ d + 1) :
    image A {p} ∪ incomingHoles A p = insert x (image A {x}) := by
  have row : (image A {x}).card = d := (Finset.mem_filter.mp hx).2.2.1
  have no : x ∉ image A {x} := by simpa using ori.loopless x
  obtain ⟨inside,sub⟩ := missed_rows hx
  apply Eq.symm
  exact Finset.eq_of_subset_of_card_le (Finset.insert_subset inside sub) (by
    rw [Finset.card_insert_of_notMem no, row]
    exact small)

private theorem twin_hole {A : V → V → Prop} (ori : IsOriented A) {p q : V} (ne : p ≠ q)
    (twins : image A {p} = image A {q}) : p ∈ incomingHoles A q := by
  have qp : ¬ A q p := by
    intro arc
    have hp : p ∈ image A {q} := by simpa using arc
    rw [← twins] at hp
    exact ori.loopless p (by simpa using hp)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne, qp, ?_⟩
  intro h
  change q ∈ image A {p} ∪ image A (image A {p}) at h
  rcases Finset.mem_union.mp h with direct | two
  · rw [twins] at direct
    exact ori.loopless q (by simpa using direct)
  obtain ⟨z,hz,zq⟩ := mem_image.mp two
  rw [twins] at hz
  exact ori.asymmetric (by simpa using hz : A q z) zq

private theorem clean_partner_row {A : V → V → Prop} (ori : IsOriented A) {d : ℕ} {p x : V}
    (hp : p ∈ clean A d) (hx : x ∈ missed A d p) : image A {p} = insert x (image A {x}) := by
  obtain ⟨_,deg,holes⟩ := Finset.mem_filter.mp hp
  simpa only [holes, Finset.union_empty] using
    closed_row ori hx (by rw [holes, Finset.union_empty, deg])

private theorem clean_disjoint {A : V → V → Prop} (ori : IsOriented A) (d : ℕ) :
    (clean A d : Set V).PairwiseDisjoint (missed A d) := by
  intro p hp q hq ne
  apply Finset.disjoint_left.mpr
  intro x xp xq
  have eq := (clean_partner_row ori hp xp).trans (clean_partner_row ori hq xq).symm
  have hole := twin_hole ori ne eq
  rw [(Finset.mem_filter.mp hq).2.2] at hole
  exact Finset.notMem_empty _ hole

private theorem clean_union_subset (A : V → V → Prop) (d : ℕ) :
    (clean A d).biUnion (missed A d) ⊆ low A d := by
  intro x hx
  obtain ⟨p,_,xp⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp xp).2.2.1⟩

/-- Each degree-d vertex misses at most one clean target. The sets of rows
missing distinct clean targets are disjoint. -/
theorem clean_miss_sum_le {A : V → V → Prop} (ori : IsOriented A) (d : ℕ) :
    ∑ p ∈ clean A d, (missed A d p).card ≤ (low A d).card := by
  rw [← Finset.card_biUnion (clean_disjoint ori d)]
  exact Finset.card_le_card (clean_union_subset A d)

private theorem small_target {A : V → V → Prop} (ori : IsOriented A) {p : V} {d : ℕ}
    (small : (image A {p} ∪ incomingHoles A p).card ≤ d + 1) : (missed A d p).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have all := (closed_row ori hx small).symm.trans (closed_row ori hy small)
  have xy : x ∈ insert y (image A {y}) := all ▸ Finset.mem_insert_self x _
  have yx : y ∈ insert x (image A {x}) := all.symm ▸ Finset.mem_insert_self y _
  have arc : A x y := by simpa [Ne.symm ne] using yx
  exact ori.asymmetric arc (by simpa [ne] using xy)

/-- The budget paid by ordinary targets consists of two contributions per
incoming hole and per unit of outdegree above d+1. -/
def charge (A : V → V → Prop) (d : ℕ) (p : V) : ℕ :=
  2 * ((incomingHoles A p).card + ((image A {p}).card - (d+1)))

private theorem ordinary_capacity {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {p : V} {d : ℕ}
    (min : d ≤ (image A {p}).card) (regular : p ∉ clean A d) :
    (missed A d p).card ≤ charge A d p ∧
      ((image A {p}).card = d → (incomingHoles A p).Nonempty →
        (missed A d p).card < charge A d p) := by
  let s := (image A {p}).card - d
  let t := (incomingHoles A p).card
  have deg : (image A {p}).card = d+s := by dsimp [s]; omega
  have cw := Finset.card_union_le (image A {p}) (incomingHoles A p)
  change (image A {p} ∪ incomingHoles A p).card ≤ (image A {p}).card + t at cw
  by_cases big : 2 ≤ s+t
  · have bound := missed_target_capacity ori tri p deg big
    change (missed A d p).card + 2 ≤ 2 * (s+t) at bound
    dsimp only [charge]
    change (missed A d p).card ≤ 2 * (t+_) ∧ _
    constructor
    · omega
    · intro eq _
      change (missed A d p).card < 2 * (t+_)
      omega
  have cap := small_target (d:=d) ori (by omega : (image A {p} ∪ incomingHoles A p).card ≤ d+1)
  by_cases ht : 0<t
  · dsimp only [charge]
    constructor
    · change _ ≤ 2*(t+_); omega
    · intro _ _
      change _ < 2*(t+_); omega
  have holes : incomingHoles A p = ∅ := Finset.card_eq_zero.mp (by change t=0; omega)
  have sz : s=0 := by
    by_contra nz
    exact regular (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,holes⟩)
  have empty : missed A d p = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have eq := closed_row ori hx (by omega : (image A {p} ∪ incomingHoles A p).card ≤ d+1)
    have ed := congrArg Finset.card eq
    have no : x ∉ image A {x} := by simpa using ori.loopless x
    have xd : (image A {x}).card = d := (Finset.mem_filter.mp hx).2.2.1
    rw [holes,Finset.union_empty,Finset.card_insert_of_notMem no,xd] at ed
    omega
  simp [empty, holes]

/-- First global form of the bound, with exact indegree-hole charges. -/
theorem total_misses_le_charge {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card) :
    ∑ p, (missed A d p).card ≤ (low A d).card + ∑ p, charge A d p := by
  let C := clean A d
  have split := Finset.sum_sdiff (Finset.subset_univ C) (f:=fun p => (missed A d p).card)
  have base := clean_miss_sum_le ori d
  have outside : ∑ p ∈ Finset.univ \ C, (missed A d p).card ≤ ∑ p ∈ Finset.univ \ C, charge A d p :=
    Finset.sum_le_sum fun p hp => (ordinary_capacity ori tri (min p) (Finset.mem_sdiff.mp hp).2).1
  have extend : ∑ p ∈ Finset.univ \ C, charge A d p ≤ ∑ p, charge A d p :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => Nat.zero_le _)
  change (∑ p ∈ C, (missed A d p).card) ≤ _ at base
  omega

private def twoSources (A : V → V → Prop) (p : V) : Finset V :=
  Finset.univ.filter fun x => p ∈ ball A 1 (image A {x})

private theorem misses_two_of_arc {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {p x : V} (px : A p x) :
    p ∉ ball A 1 (image A {x}) := by
  intro h
  change p ∈ image A {x} ∪ image A (image A {x}) at h
  rcases Finset.mem_union.mp h with direct | two
  · exact ori.asymmetric px (by simpa using direct)
  obtain ⟨z,hz,zp⟩ := mem_image.mp two
  exact tri p x z px (by simpa using hz) zp

private theorem two_source_partition {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) (p : V) :
    (incomingHoles A p).card + (image A {p}).card + (twoSources A p).card + 1 =
      Fintype.card V := by
  classical
  let O := image A {p}
  let T := twoSources A p
  let H := incomingHoles A p
  have dis : Disjoint H O := Finset.disjoint_left.mpr fun x hx ho =>
    (Finset.mem_filter.mp hx).2.2.1 (by simpa [O] using ho)
  have dis' : Disjoint (H ∪ O) T := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    have hit : p ∈ ball A 1 (image A {x}) := (Finset.mem_filter.mp ht).2
    rcases Finset.mem_union.mp hx with hh | ho
    · exact (Finset.mem_filter.mp hh).2.2.2 hit
    · exact misses_two_of_arc ori tri (by simpa [O] using ho : A p x) hit
  have partition : (H ∪ O) ∪ T = Finset.univ.erase p := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    constructor
    · intro hx eq
      subst x
      rcases Finset.mem_union.mp hx with h | ht
      · rcases Finset.mem_union.mp h with hh | ho
        · exact (Finset.mem_filter.mp hh).2.1 rfl
        · exact ori.loopless p (by simpa [O] using ho)
      have hit : p ∈ ball A 1 (image A {p}) := (Finset.mem_filter.mp ht).2
      change p ∈ image A {p} ∪ image A (image A {p}) at hit
      rcases Finset.mem_union.mp hit with direct | two
      · exact ori.loopless p (by simpa using direct)
      obtain ⟨z,hz,zp⟩ := mem_image.mp two
      exact ori.asymmetric (by simpa using hz : A p z) zp
    · intro ne
      by_cases hit : p ∈ ball A 1 (image A {x})
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩)
      have good := allowed_of_no_two ne hit
      apply Finset.mem_union_left
      simpa only [H,O,Finset.union_comm] using good
  have count := Finset.card_erase_add_one (Finset.mem_univ p)
  rw [← partition,Finset.card_union_of_disjoint dis',Finset.card_union_of_disjoint dis] at count
  exact count

private theorem sum_two_sources (A : V → V → Prop) :
    ∑ p, (twoSources A p).card = ∑ x, (ball A 1 (image A {x})).card := by
  simp only [twoSources, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.card_filter]
  simp

private theorem charge_identity {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card) :
    (∑ p, charge A d p) + 2 * (∑ x, (ball A 1 (image A {x})).card) +
      2 * (Fintype.card V * (d+2)) =
      2 * (Fintype.card V * Fintype.card V) + 2 * (low A d).card := by
  classical
  let n := Fintype.card V
  let e := fun p => (image A {p}).card - (d+1)
  have hx : ∀ p, (image A {p}).card + (if (image A {p}).card = d then 1 else 0) =
      d+1+e p := by
    intro p
    have := min p
    dsimp [e]
    split <;> omega
  have rd := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => hx p)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Finset.card_filter] at rd
  change (∑ p, (image A {p}).card) + (low A d).card = n*d + n*1 + ∑ p, e p at rd
  have part := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => two_source_partition ori tri p)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    sum_two_sources] at part
  have chargeSum : ∑ p, charge A d p =
      2 * ((∑ p, (incomingHoles A p).card) + ∑ p, e p) := by
    simp only [charge,e,Finset.mul_sum,Finset.sum_add_distrib,Nat.mul_add]
  change (∑ p, (incomingHoles A p).card) + (∑ p, (image A {p}).card) +
    (∑ p, (ball A 1 (image A {p})).card) + n = n*n at part
  change _ + _ + 2*(n*(d+2)) = 2*(n*n)+_
  rw [chargeSum]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_two] at *
  omega

/-- The unrestricted averaged bound, in integer-cleared form. Here the
first sum counts missed low-row incidences, and the second counts positive
radius-two endpoints. -/
theorem averaged_missed_target_bound {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card) :
    (∑ p, (missed A d p).card) + 2 * (∑ x, (ball A 1 (image A {x})).card) +
      2 * (Fintype.card V * (d+2)) ≤
      2 * (Fintype.card V * Fintype.card V) + 3 * (low A d).card := by
  have bound := total_misses_le_charge ori tri min
  have total := charge_identity ori tri min
  omega

private theorem tight_charge_data {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card)
    (tight : ∑ p, (missed A d p).card = (low A d).card + ∑ p, charge A d p) :
    (∑ p ∈ clean A d, (missed A d p).card) = (low A d).card ∧
    (∀ x ∈ low A d, ∃ p ∈ clean A d, x ∈ missed A d p) ∧
    (∀ p ∉ clean A d, (missed A d p).card = charge A d p) ∧
    (∀ x ∈ low A d, incomingHoles A x = ∅) := by
  classical
  let C := clean A d
  let T := Finset.univ \ C
  let k := fun p => (missed A d p).card
  have split : (∑ p ∈ T, k p) + ∑ p ∈ C, k p = ∑ p, k p :=
    Finset.sum_sdiff (Finset.subset_univ C)
  have cleanZero : (∑ p ∈ C, charge A d p) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨_,degree,holes⟩ := Finset.mem_filter.mp hp
    rw [charge,degree,holes]
    simp
  have chargeSplit := Finset.sum_sdiff (Finset.subset_univ C) (f := charge A d)
  change (∑ p ∈ T, charge A d p) + ∑ p ∈ C, charge A d p = ∑ p, charge A d p at chargeSplit
  have termwise : ∀ p ∈ T, k p ≤ charge A d p :=
    fun p hp => (ordinary_capacity ori tri (min p) (Finset.mem_sdiff.mp hp).2).1
  have ordinary := Finset.sum_le_sum termwise
  have cleanBound : (∑ p ∈ C, k p) ≤ (low A d).card := clean_miss_sum_le ori d
  change (∑ p, k p) = _ at tight
  have cleanEq : (∑ p ∈ C, k p) = (low A d).card := by omega
  have sumEq : (∑ p ∈ T, k p) = ∑ p ∈ T, charge A d p := by omega
  have allEq : ∀ p ∉ C, k p = charge A d p := by
    intro p hp
    have hpT : p ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hp⟩
    by_contra ne
    have strict := Finset.sum_lt_sum termwise ⟨p,hpT,lt_of_le_of_ne (termwise p hpT) ne⟩
    exact (Nat.ne_of_lt strict) sumEq
  refine ⟨cleanEq,?_,allEq,?_⟩
  · have unionEq := Finset.eq_of_subset_of_card_le (clean_union_subset A d) (by
      rw [Finset.card_biUnion (clean_disjoint ori d)]
      exact cleanEq.ge)
    intro x hx
    exact Finset.mem_biUnion.mp (unionEq ▸ hx)
  · intro x hx
    have lowDeg : (image A {x}).card = d := (Finset.mem_filter.mp hx).2
    have notClean : x ∉ C := by
      intro hc
      have high := (Finset.mem_filter.mp hc).2.1
      omega
    by_contra ne
    have hne : (incomingHoles A x).Nonempty := Finset.nonempty_iff_ne_empty.mpr ne
    have strict := (ordinary_capacity ori tri (min x) notClean).2 lowDeg hne
    exact (Nat.ne_of_lt strict) (allEq x notClean)

private theorem arc_to_partner {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} {x y p : V}
    (lowx : x ∈ low A d) (zero : incomingHoles A x = ∅) (xy : A x y)
    (hp : p ∈ clean A d) (partner : y ∈ missed A d p) : A x p := by
  have row := clean_partner_row ori hp partner
  have xp : x ≠ p := by
    intro eq
    have hx := (Finset.mem_filter.mp lowx).2
    have hd := (Finset.mem_filter.mp hp).2.1
    rw [eq] at hx
    omega
  by_contra absent
  have hole : p ∈ incomingHoles A x := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm xp,absent,?_⟩
    intro hit
    change x ∈ image A {p} ∪ image A (image A {p}) at hit
    rcases Finset.mem_union.mp hit with direct | two
    · rw [row] at direct
      rcases Finset.mem_insert.mp direct with eq | yx
      · subst y
        exact ori.loopless x xy
      · exact ori.asymmetric xy (by simpa using yx)
    obtain ⟨z,zO,zx⟩ := mem_image.mp two
    rw [row] at zO
    rcases Finset.mem_insert.mp zO with rfl | yz
    · exact ori.asymmetric xy zx
    · exact tri x y z xy (by simpa using yz) zx
  rw [zero] at hole
  exact Finset.notMem_empty _ hole

private theorem ordinary_empty_of_tight {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card)
    (partners : ∀ x ∈ low A d, ∃ p ∈ clean A d, x ∈ missed A d p)
    (noHole : ∀ x ∈ low A d, incomingHoles A x = ∅) {p : V}
    (tight : (missed A d p).card = charge A d p) : missed A d p = ∅ := by
  classical
  let X := missed A d p
  let W := image A {p} ∪ incomingHoles A p
  let l := (incomingHoles A p).card + ((image A {p}).card - (d+1))
  change X.card = 2*l at tight
  by_contra ne
  have live : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr ne
  have pos : 0<l := by have := Finset.card_pos.mpr live; omega
  have high : d+1 ≤ (image A {p}).card := by
    by_contra! small
    have eq : (image A {p}).card = d := by have := min p; omega
    have empty := noHole p (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq⟩)
    dsimp only [l] at pos
    rw [empty,eq] at pos
    simp at pos
  have cw : W.card ≤ d+l+1 := by
    have count := Finset.card_union_le (image A {p}) (incomingHoles A p)
    dsimp only [W,l]
    omega
  have xw : X ⊆ W := fun _ hx => (missed_rows hx).1
  have gap := Finset.card_sdiff_add_card_eq_card xw
  have xLow : ∀ x ∈ X, x ∈ low A d := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.2.1⟩
  let N := X.filter fun y => ∃ x ∈ X, A x y
  have nSub : N ⊆ X := Finset.filter_subset _ _
  have inner : ∀ y ∈ N, l ≤ (outOn A N y).card := by
    intro y hy
    obtain ⟨hyX,x,hx,xy⟩ := Finset.mem_filter.mp hy
    obtain ⟨r,hr,yr⟩ := partners y (xLow y hyX)
    have xr := arc_to_partner ori tri (xLow x hx) (noHole x (xLow x hx)) xy hr yr
    have rW : r ∈ W := (missed_rows hx).2 (by simpa using xr)
    have rX : r ∉ X := by
      intro h
      have rd := (Finset.mem_filter.mp (xLow r h)).2
      have rd' := (Finset.mem_filter.mp hr).2.1
      omega
    have ry : A r y := by
      have mem : y ∈ image A {r} := (clean_partner_row ori hr yr).symm ▸ Finset.mem_insert_self y _
      simpa using mem
    have covered : image A {y} ⊆ ((W \ X).erase r) ∪ outOn A N y := by
      intro z hz
      have yz : A y z := by simpa using hz
      by_cases zX : z ∈ X
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨zX,y,hyX,yz⟩,yz⟩)
      · apply Finset.mem_union_left
        exact Finset.mem_erase.mpr ⟨fun eq => ori.asymmetric ry (eq ▸ yz),
          Finset.mem_sdiff.mpr ⟨(missed_rows hyX).2 hz,zX⟩⟩
    have upper := (Finset.card_le_card covered).trans (Finset.card_union_le _ _)
    have erase := Finset.card_erase_add_one (Finset.mem_sdiff.mpr ⟨rW,rX⟩)
    have row : (image A {y}).card = d := (Finset.mem_filter.mp (xLow y hyX)).2
    omega
  have empty : N = ∅ := by
    by_contra ne
    have size := positive_minimum_card ori tri (Finset.nonempty_iff_ne_empty.mpr ne) pos inner
    have sub := Finset.card_le_card nSub
    omega
  have outside : ∀ x ∈ X, image A {x} ⊆ W \ X := by
    intro x hx y hy
    refine Finset.mem_sdiff.mpr ⟨(missed_rows hx).2 hy,?_⟩
    intro hyX
    have mem : y ∈ N := Finset.mem_filter.mpr ⟨hyX,x,hx,by simpa using hy⟩
    rw [empty] at mem
    exact Finset.notMem_empty _ mem
  obtain ⟨x,hx⟩ := live
  have cr := Finset.card_le_card (outside x hx)
  have xd : (image A {x}).card = d := (Finset.mem_filter.mp (xLow x hx)).2
  have wsize : (W \ X).card = d := by omega
  have lOne : l=1 := by omega
  have distinct : 1 < X.card := by omega
  obtain ⟨u,hu,v,hv,diff⟩ := Finset.one_lt_card.mp distinct
  have eqRow : ∀ y ∈ X, image A {y} = W \ X := by
    intro y hy
    exact Finset.eq_of_subset_of_card_le (outside y hy) (by
      rw [(Finset.mem_filter.mp (xLow y hy)).2,wsize])
  have hole := twin_hole ori diff ((eqRow u hu).trans (eqRow v hv).symm)
  rw [noHole v (xLow v hv)] at hole
  exact Finset.notMem_empty _ hole

/-- Equality in the averaged target budget forces exactly one incidence per
minimum-degree row on average. Every such row has a clean partner. -/
theorem averaged_missed_target_equality {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card)
    (eq : (∑ p, (missed A d p).card) + 2 * (∑ x, (ball A 1 (image A {x})).card) +
      2 * (Fintype.card V * (d + 2)) =
      2 * (Fintype.card V * Fintype.card V) + 3 * (low A d).card) :
    (∑ p, (missed A d p).card) = (low A d).card := by
  have ident := charge_identity ori tri min
  have tight : (∑ p, (missed A d p).card) = (low A d).card + ∑ p, charge A d p := by omega
  obtain ⟨cleanEq,partners,tightRows,noHole⟩ := tight_charge_data ori tri min tight
  have empty : (∑ p ∈ Finset.univ \ clean A d, (missed A d p).card) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [ordinary_empty_of_tight ori tri min partners noHole (tightRows p (Finset.mem_sdiff.mp hp).2)]
    rfl
  have split := Finset.sum_sdiff (Finset.subset_univ (clean A d)) (f:=fun p => (missed A d p).card)
  omega

/-- The global inequality is strict as soon as there are more missed
incidences than minimum-degree vertices. -/
theorem averaged_missed_target_strict {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card)
    (many : (low A d).card < ∑ p, (missed A d p).card) :
    (∑ p, (missed A d p).card) + 2 * (∑ x, (ball A 1 (image A {x})).card) +
      2 * (Fintype.card V * (d+2)) <
      2 * (Fintype.card V * Fintype.card V) + 3 * (low A d).card := by
  exact lt_of_le_of_ne (averaged_missed_target_bound ori tri min)
    fun eq => (Nat.ne_of_lt many) (averaged_missed_target_equality ori tri min eq).symm

/-- If the mean positive two-ball has size at least n−d−2, the mean number
of targets missed by minimum-degree rows is strictly less than three. -/
theorem low_misses_lt_three_of_two_ball {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card)
    (live : (low A d).Nonempty)
    (near : Fintype.card V * Fintype.card V ≤ (∑ x, (ball A 1 (image A {x})).card) +
      Fintype.card V * (d + 2)) :
    (∑ p, (missed A d p).card) < 3 * (low A d).card := by
  by_contra! tooMany
  have pos := Finset.card_pos.mpr live
  have many : (low A d).card < ∑ p, (missed A d p).card := by omega
  have strict := averaged_missed_target_strict ori tri min many
  omega

/-- Double counting the incidence matrix by source expresses total misses
as the sum of individual three-ball complements over the degree-d rows. -/
theorem total_misses_eq_row_sum (A : V → V → Prop) (d : ℕ) :
    (∑ p, (missed A d p).card) =
      ∑ x ∈ low A d, (Finset.univ \ insert x (ball A 2 (image A {x}))).card := by
  classical
  simp only [missed,Finset.card_filter]
  rw [Finset.sum_comm]
  unfold low
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : (image A {x}).card = d
  · rw [ite_eq_left hx, ← Finset.card_filter]
    congr 1
    ext p
    simp [-image_singleton,hx,ne_comm]
  · simp [-image_singleton,hx]

/-- The strict singleton inequality on minimum-degree rows at an order at
least 3d+1 gives at least three missed targets per such row. -/
theorem low_misses_of_strict_three_ball {A : V → V → Prop} {d : ℕ}
    (size : 3 * d + 1 ≤ Fintype.card V)
    (strict : ∀ x ∈ low A d, (ball A 2 (image A {x})).card + 3 ≤ 3 * d) :
    3*(low A d).card ≤ ∑ p, (missed A d p).card := by
  rw [total_misses_eq_row_sum]
  calc
    3 * (low A d).card = ∑ _x ∈ low A d, 3 := by simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x hx
      have ballCap := strict x hx
      have ins := Finset.card_insert_le x (ball A 2 (image A {x}))
      have comp := Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (insert x (ball A 2 (image A {x}))))
      rw [Finset.card_univ] at comp
      omega

/-- A strict three-ball deficit at every minimum-degree vertex forces a
strict deficit in the global two-ball average. -/
theorem singleton_two_ball_sum_lt {A : V → V → Prop} (ori : IsOriented A)
    (tri : ∀ u v w, A u v → A v w → ¬ A w u) {d : ℕ} (min : ∀ p, d ≤ (image A {p}).card)
    (live : (low A d).Nonempty) (size : 3 * d + 1 ≤ Fintype.card V)
    (strict : ∀ x ∈ low A d, (ball A 2 (image A {x})).card + 3 ≤ 3 * d) :
    (∑ x, (ball A 1 (image A {x})).card) + Fintype.card V*(d+2) <
      Fintype.card V * Fintype.card V := by
  by_contra! near
  have few := low_misses_lt_three_of_two_ball ori tri min live near
  exact (Nat.not_le_of_lt few) (low_misses_of_strict_three_ball size strict)

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.singleton_two_ball_sum_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms singleton_two_ball_sum_lt

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.averaged_missed_target_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averaged_missed_target_equality

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.averaged_missed_target_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averaged_missed_target_strict

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.low_misses_lt_three_of_two_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms low_misses_lt_three_of_two_ball

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.averaged_missed_target_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms averaged_missed_target_bound

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.regular_tournament_of_card_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms regular_tournament_of_card_le

/-- info: 'LeanCH.Fisher.Growth.MissedTargets.missed_target_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missed_target_capacity

end
end LeanCH.Fisher.Growth.MissedTargets

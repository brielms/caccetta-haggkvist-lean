import LeanCH.DATG.CircularNerveAndDoubleCoverMatroid
import LeanCH.DATG.PositiveIntertwinersAndMovableDiag

/-! # Triple covers, rigidity at minimum order and reciprocal diagonals -/

open Finset

namespace DATG.Capstone

/-! ## Pointwise growth by contraction into the first layer

Only rows strictly before the deadline need degree three. This local formulation
allows an integral cover to be lifted without completing any boundary rows.
The balls `relBall` and `kOutBall` count endpoints of positive walks only.
-/

namespace TripleGrowth

open scoped Classical

variable {V : Type*} {R : V → V → Prop} {k q : ℕ} {r : V}

private lemma lastEdge {t : ℕ} {x y : V} (h : HasWalkRel R (t+1) x y) :
    ∃ z, HasWalkRel R t x z ∧ R z y := by
  induction t generalizing x with
  | zero =>
    obtain ⟨z, e, hz⟩ := h
    change z = y at hz
    exact ⟨x, rfl, hz ▸ e⟩
  | succ t ih =>
    obtain ⟨z, e, hw⟩ := h
    obtain ⟨w, hw', e'⟩ := ih hw
    exact ⟨w, ⟨z, e, hw'⟩, e'⟩

private lemma sourceOfThree (hf : NoCycleLeRel R q) (hq : 3 ≤ q)
    {A : Finset V} (hA : A.card = 3) : ∃ a ∈ A, ∀ b ∈ A, ¬ R b a := by
  by_contra! hn
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y, hy, ey⟩ := hn x hx
  obtain ⟨z, hz, ez⟩ := hn y hy
  obtain ⟨u, hu, eu⟩ := hn z hz
  have h : 3 < A.card := by
    refine three_lt_card_iff.mpr ⟨u, z, y, x, hu, hz, hy, hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun e => hf ⟨1, le_rfl, by omega, u, z, eu, e.symm⟩
    · exact fun e => hf ⟨2, by omega, by omega, u, z, eu, y, ez, e.symm⟩
    · exact fun e => hf ⟨3, by omega, hq, u, z, eu, y, ez, x, ey, e.symm⟩
    · exact fun e => hf ⟨1, le_rfl, by omega, z, y, ez, e.symm⟩
    · exact fun e => hf ⟨2, by omega, by omega, z, y, ez, x, ey, e.symm⟩
    · exact fun e => hf ⟨1, le_rfl, by omega, y, x, ey, e.symm⟩
  omega

variable [Fintype V]

private noncomputable def row (R : V → V → Prop) (x : V) := univ.filter (R x)

private lemma memRow {x y : V} : y ∈ row R x ↔ R x y := by
  simp [row]

private def Floor (R : V → V → Prop) (k : ℕ) (r : V) : Prop :=
  ∀ x, (∃ i < k, HasWalkRel R i r x) → 3 ≤ (row R x).card

private lemma firstMem {x : V} (hx : R r x) (hk : 1 ≤ k) :
    x ∈ relBall R k r :=
  mem_relBall.mpr ⟨1, le_rfl, hk, x, hx, rfl⟩

private lemma smallerBall {d : ℕ} (hd : d ≤ k) :
    relBall R d r ⊆ relBall R k r := by
  intro x hx
  obtain ⟨t, hp, ht, hw⟩ := mem_relBall.mp hx
  exact mem_relBall.mpr ⟨t, hp, ht.trans hd, hw⟩

private lemma predMiss {x y : V} (hf : NoCycleLeRel R q) (hk : k < q) (e : R x y) :
    x ∉ relBall R k y := by
  intro hx
  obtain ⟨t, hp, ht, hw⟩ := mem_relBall.mp hx
  exact hf ⟨t+1, by omega, by omega, x, y, e, hw⟩

/-- Except for itself, a first-layer vertex misses at most one label. -/
private lemma oneMiss (hf : NoCycleLeRel R q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hsmall : (relBall R k r).card < 3*k) {x : V} (hx : R r x)
    (hg : 3*(k-1) ≤ (relBall R (k-1) x).card) :
    ∀ {b c}, b ∈ relBall R k r → c ∈ relBall R k r →
      b ≠ x → c ≠ x → b ∉ relBall R (k-1) x → c ∉ relBall R (k-1) x → b = c := by
  let B := relBall R k r
  let T := relBall R (k-1) x
  have sub : T ⊆ B.erase x := by
    intro z hz
    obtain ⟨t, hp, ht, hw⟩ := mem_relBall.mp hz
    exact mem_erase.mpr ⟨fun e => hf ⟨t, hp, by omega, x, e ▸ hw⟩,
      mem_relBall.mpr ⟨t+1, by omega, by omega, x, hx, hw⟩⟩
  have hc : (B.erase x \ T).card ≤ 1 := by
    rw [card_sdiff_of_subset sub, card_erase_of_mem (show x ∈ B from firstMem hx (by omega))]
    unfold B T
    omega
  intro b c hb hc' hbx hcx mb mc
  exact card_le_one_iff.mp hc (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbx, hb⟩, mb⟩)
    (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hcx, hc'⟩, mc⟩)

private lemma predUnique (hf : NoCycleLeRel R q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hsmall : (relBall R k r).card < 3*k) {x : V} (hx : R r x)
    (hg : 3*(k-1) ≤ (relBall R (k-1) x).card) {b c : V}
    (hb : b ∈ relBall R (k-1) r) (hc : c ∈ relBall R (k-1) r)
    (eb : R b x) (ec : R c x) : b = c := by
  apply oneMiss hf hk hkq hsmall hx hg (smallerBall (by omega) hb) (smallerBall (by omega) hc)
  · exact fun e => hf ⟨1, le_rfl, by omega, b, x, eb, e.symm⟩
  · exact fun e => hf ⟨1, le_rfl, by omega, c, x, ec, e.symm⟩
  · exact predMiss hf (by omega) eb
  · exact predMiss hf (by omega) ec

/-- Every first-layer vertex must have a predecessor in the interior.
If a has no predecessor, each of b and c misses a. Then b reaches c, and
the penultimate vertex is a second miss for c. -/
private lemma hasPred (hf : NoCycleLeRel R q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hsmall : (relBall R k r).card < 3*k) {A : Finset V}
    (hA : A.card = 3) (hrow : ∀ x ∈ A, R r x)
    (hg : ∀ x ∈ A, 3*(k-1) ≤ (relBall R (k-1) x).card)
    {a : V} (ha : a ∈ A) : ∃ p ∈ relBall R (k-1) r, R p a := by
  by_contra! hn
  obtain ⟨b, c, hb', hc', hbc⟩ := one_lt_card_iff.mp
    (show 1 < (A.erase a).card by have := card_erase_of_mem ha; omega)
  obtain ⟨hba, hb⟩ := mem_erase.mp hb'
  obtain ⟨hca, hc⟩ := mem_erase.mp hc'
  have miss (x : V) (hx : x ∈ A) : a ∉ relBall R (k-1) x := by
    intro hm
    obtain ⟨t, hp, ht, hw⟩ := mem_relBall.mp hm
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨z, hz, ez⟩ := lastEdge hw
      exact hn z (mem_relBall.mpr ⟨t+1, by omega, ht, x, hrow x hx, hz⟩) ez
  have haB := firstMem (hrow a ha) (show 1 ≤ k by omega)
  have hreach : c ∈ relBall R (k-1) b := by
    by_contra h
    exact hca (oneMiss hf hk hkq hsmall (hrow b hb) (hg b hb)
      (firstMem (hrow c hc) (by omega)) haB hbc.symm hba.symm h (miss b hb))
  obtain ⟨t, hp, ht, hw⟩ := mem_relBall.mp hreach
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨z, hz, ez⟩ := lastEdge hw
    have hzB : z ∈ relBall R k r :=
      mem_relBall.mpr ⟨t+1, by omega, by omega, b, hrow b hb, hz⟩
    have hza : z = a := oneMiss hf hk hkq hsmall (hrow c hc) (hg c hc)
      hzB haB (fun e => hf ⟨1, le_rfl, by omega, z, c, ez, e.symm⟩) hca.symm
      (predMiss hf (by omega) ez) (miss c hc)
    subst z
    by_cases ht' : t = 0
    · subst t; exact hba hz
    · exact miss b hb (mem_relBall.mpr ⟨t, by omega, by omega, hz⟩)

/-- Redirect the old incoming arcs of p into a. All vertices outside the
interior reset to the chosen three first-layer vertices. -/
private def contract (R : V → V → Prop) (k : ℕ) (r : V) (A : Finset V) (p a x y : V) : Prop :=
  (x ∈ relBall R (k-1) r ∧ ((R x y ∧ y ≠ p) ∨ (R x p ∧ y = a))) ∨
  (x ∉ relBall R (k-1) r ∧ y ∈ A)

variable {A : Finset V} {p a : V}

private lemma contractInside (hk : 2 ≤ k) (hr : ∀ x ∈ A, R r x) (ha : a ∈ A)
    (hpA : p ∉ A) {x y : V} (e : contract R k r A p a x y) :
    y ∈ (relBall R k r).erase p := by
  have inside {z : V} (hz : z ∈ A) : z ∈ (relBall R k r).erase p :=
    mem_erase.mpr ⟨fun h => hpA (h ▸ hz), firstMem (hr z hz) (by omega)⟩
  rcases e with ⟨hx, ⟨ex, hy⟩ | ⟨_, rfl⟩⟩ | ⟨_, hy⟩
  · obtain ⟨t, ht, hle, hw⟩ := mem_relBall.mp hx
    exact mem_erase.mpr ⟨hy, mem_relBall.mpr
      ⟨t+1, by omega, by omega, hw.trans (show HasWalkRel R 1 x y from ⟨y, ex, rfl⟩)⟩⟩
  · exact inside ha
  · exact inside hy

private lemma contractFloor (hf : NoCycleLeRel R q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hsmall : (relBall R k r).card < 3*k) (hd : Floor R k r)
    (hA : A.card = 3) (ha : R r a) (hg : 3*(k-1) ≤ (relBall R (k-1) a).card)
    (hp : p ∈ relBall R (k-1) r) (ep : R p a) (x : V) :
    3 ≤ (row (contract R k r A p a) x).card := by
  by_cases hx : x ∈ relBall R (k-1) r
  · obtain ⟨t, _, ht, hw⟩ := mem_relBall.mp hx
    have sep (e : R x p) : ¬ R x a := by
      intro ex
      have hxp := predUnique hf hk hkq hsmall ha hg hx hp ex ep
      exact hf ⟨1, le_rfl, by omega, x, p, e, hxp.symm⟩
    apply (hd x ⟨t, by omega, hw⟩).trans
    apply card_le_card_of_injOn (fun y => if y = p then a else y)
    · intro y hy
      apply memRow.mpr
      change contract R k r A p a x (if y = p then a else y)
      by_cases ey : y = p
      · subst y
        exact Or.inl ⟨hx, Or.inr ⟨memRow.mp hy, ite_eq_left rfl⟩⟩
      · rw [ite_eq_right ey]
        exact Or.inl ⟨hx, Or.inl ⟨memRow.mp hy, ey⟩⟩
    · intro y hy z hz h
      change (if y = p then a else y) = (if z = p then a else z) at h
      have ey := memRow.mp hy
      have ez := memRow.mp hz
      by_cases yp : y = p <;> by_cases zp : z = p
      · exact yp.trans zp.symm
      · rw [ite_eq_left yp, ite_eq_right zp] at h
        exact False.elim (sep (yp ▸ ey) (h.symm ▸ ez))
      · rw [ite_eq_right yp, ite_eq_left zp] at h
        exact False.elim (sep (zp ▸ ez) (h ▸ ey))
      · rwa [ite_eq_right yp, ite_eq_right zp] at h
  · exact hA.ge.trans (card_le_card (fun y hy => memRow.mpr (Or.inr ⟨hx, hy⟩)))

/-- A short walk from the first layer stays in the interior. After its last
redirect, the suffix is an old walk from a. -/
private lemma contractReach (hk : 2 ≤ k) (hr : ∀ x ∈ A, R r x) (ha : a ∈ A)
    {x y : V} (hx : x ∈ A) {t : ℕ} (ht : t ≤ k-2)
    (hw : HasWalkRel (contract R k r A p a) t x y) :
    y ∈ relBall R (k-1) r ∧ ∃ j ≤ t, HasWalkRel R j x y ∨ HasWalkRel R j a y := by
  induction t generalizing y with
  | zero =>
    change x = y at hw
    subst y
    exact ⟨firstMem (hr x hx) (by omega), 0, le_rfl, Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨z, hz, ez⟩ := lastEdge hw
    obtain ⟨hzF, j, hj, hjw⟩ := ih (by omega) hz
    rcases ez with ⟨_, ⟨e, _⟩ | ⟨_, hya⟩⟩ | ⟨hn, _⟩
    · have step : HasWalkRel R 1 z y := ⟨y, e, rfl⟩
      rcases hjw with h | h
      · exact ⟨mem_relBall.mpr ⟨j+1+1, by omega, by omega, x, hr x hx, h.trans step⟩,
          j+1, by omega, Or.inl (h.trans step)⟩
      · exact ⟨mem_relBall.mpr ⟨j+1+1, by omega, by omega, a, hr a ha, h.trans step⟩,
          j+1, by omega, Or.inr (h.trans step)⟩
    · subst y
      exact ⟨firstMem (hr a ha) (by omega), 0, by omega, Or.inr rfl⟩
    · exact False.elim (hn hzF)

/-- A reset cannot lie on a short cycle. A redirect on one would lift to
an old return costing at most one step more. -/
private lemma contractFree (hf : NoCycleLeRel R q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hr : ∀ x ∈ A, R r x) (ha : a ∈ A) (ep : R p a) :
    NoCycleLeRel (contract R k r A p a) (k-1) := by
  let T := contract R k r A p a
  have old {x y : V} {j : ℕ} (hj : j ≤ k-2) (e : T x y) (back : HasWalkRel T j y x) :
      R x y := by
    rcases e with ⟨_, ⟨e, _⟩ | ⟨e, hya⟩⟩ | ⟨hn, hy⟩
    · exact e
    · subst y
      obtain ⟨_, d, hd, h⟩ := contractReach hk hr ha ha hj back
      exact False.elim (hf ⟨d+1+1, by omega, by omega, x, p, e, a, ep, h.elim id id⟩)
    · exact False.elim (hn (contractReach hk hr ha hy hj back).1)
  have lift {t d : ℕ} {x y : V} (h : HasWalkRel T t x y)
      (back : HasWalkRel T d y x) (ht : t+d ≤ k-1) : HasWalkRel R t x y := by
    induction t generalizing d x with
    | zero => exact h
    | succ t ih =>
      obtain ⟨z, e, hw⟩ := h
      have step : HasWalkRel T 1 x z := ⟨z, e, rfl⟩
      exact ⟨z, old (by omega) e (hw.trans back), ih hw (back.trans step) (by omega)⟩
  rintro ⟨t, hp, ht, x, hw⟩
  exact hf ⟨t, hp, by omega, x, lift hw (show HasWalkRel T 0 x x from rfl) (by omega)⟩

private noncomputable def parents (R : V → V → Prop) (S : Finset V) (x : V) :=
  S.filter fun v => R v x

/-- At order at most 3d+4, the radius-d estimates force regularity.
Every vertex other than the center missed by the ball is a predecessor. -/
private lemma saturation {T : V → V → Prop} {S : Finset V} {d : ℕ}
    (hf : NoCycleLeRel T (d+1)) (hS : S.card ≤ 3*d+4)
    (hclosed : ∀ x y, T x y → y ∈ S)
    (hd : ∀ x, 3 ≤ (row T x).card)
    (hg : ∀ x, 3*d ≤ (relBall T d x).card) :
    ∀ x ∈ S, (parents T S x).card = 3 ∧
      ∀ y ∈ S, y ≠ x → y ∉ relBall T d x → T y x := by
  let M (x : V) := (S.erase x) \ relBall T d x
  have sub (x : V) : parents T S x ⊆ M x := by
    intro y hy
    obtain ⟨hyS, ey⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_erase.mpr
      ⟨fun e => hf ⟨1, le_rfl, by omega, y, x, ey, e.symm⟩, hyS⟩,
      predMiss hf (by omega) ey⟩
  have cap (x : V) (hx : x ∈ S) : (M x).card ≤ 3 := by
    have inc : relBall T d x ⊆ S.erase x := by
      intro y hy
      obtain ⟨i, hp, hi, hw⟩ := mem_relBall.mp hy
      apply mem_erase.mpr
      refine ⟨fun e => hf ⟨i, hp, by omega, x, e ▸ hw⟩, ?_⟩
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨z, _, e⟩ := lastEdge hw
        exact hclosed z y e
    unfold M
    rw [card_sdiff_of_subset inc, card_erase_of_mem hx]
    have := hg x
    omega
  have upper (x : V) (hx : x ∈ S) : (parents T S x).card ≤ 3 :=
    (card_le_card (sub x)).trans (cap x hx)
  have lo (x : V) : 3 ≤ (S.filter (T x)).card :=
    (hd x).trans (card_le_card fun y hy =>
      mem_filter.mpr ⟨hclosed x y (memRow.mp hy), memRow.mp hy⟩)
  have total : (∑ x ∈ S, (parents T S x).card) = ∑ _x ∈ S, 3 := by
    apply le_antisymm (sum_le_sum upper)
    calc
      _ ≤ ∑ x ∈ S, (S.filter (T x)).card := sum_le_sum fun x _ => lo x
      _ = _ := by simp only [parents, card_filter]; exact sum_comm
  intro x hx
  have eq := (sum_eq_sum_iff_of_le upper).mp total x hx
  have all := eq_of_subset_of_card_le (sub x) ((cap x hx).trans eq.ge)
  refine ⟨eq, fun y hy hne hm => ?_⟩
  have hyM : y ∈ M x := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, hy⟩, hm⟩
  rw [← all] at hyM
  exact (mem_filter.mp hyM).2

private lemma contractImpossible (hf : NoCycleLeRel R q) (hk : 2 ≤ k) (hkq : k ≤ q)
    (hsmall : (relBall R k r).card < 3*k)
    (hA : A.card = 3) (hr : ∀ x ∈ A, R r x) (ha : a ∈ A)
    (hp : p ∈ relBall R (k-1) r) (hpA : p ∉ A) (ep : R p a)
    (hg : ∀ x ∈ A, 3*(k-1) ≤ (relBall R (k-1) x).card)
    (hd : ∀ x, 3 ≤ (row (contract R k r A p a) x).card)
    (hg' : ∀ x, 3*(k-2) ≤ (relBall (contract R k r A p a) (k-2) x).card) :
    False := by
  let T := contract R k r A p a
  let S := (relBall R k r).erase p
  let F := relBall R (k-1) r
  have hS : S.card ≤ 3*(k-2)+4 := by
    unfold S
    rw [card_erase_of_mem (smallerBall (show k-1 ≤ k by omega) hp)]
    omega
  have free : NoCycleLeRel T (k-2+1) := by
    rw [show k-2+1 = k-1 by omega]
    exact contractFree hf hk hkq hr ha ep
  have sat := saturation free hS (fun _ _ e => contractInside hk hr ha hpA e) hd hg'
  have last (x y : V) (hx : x ∉ F) (e : T x y) : y ∈ A :=
    Or.elim e (fun h => False.elim (hx h.1)) (fun h => h.2)
  have thin : (S \ F).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxS, hxF⟩ := mem_sdiff.mp hx
    obtain ⟨hyS, hyF⟩ := mem_sdiff.mp hy
    by_contra hne
    have miss : y ∉ relBall T (k-2) x := by
      intro hm
      obtain ⟨i, hi, hle, hw⟩ := mem_relBall.mp hm
      cases i with
      | zero => omega
      | succ i =>
        obtain ⟨z, e, hw⟩ := hw
        exact hyF (contractReach hk hr ha (last x z hxF e) (by omega) hw).1
    exact hxF (firstMem (hr x (last y x hyF ((sat x hxS).2 y hyS (Ne.symm hne) miss))) (by omega))
  obtain ⟨b, hb'⟩ := card_pos.mp
    (show 0 < (A.erase a).card by have := card_erase_of_mem ha; omega)
  obtain ⟨hba, hb⟩ := mem_erase.mp hb'
  have hbS : b ∈ S := mem_erase.mpr
    ⟨fun e => hpA (e ▸ hb), firstMem (hr b hb) (by omega)⟩
  have old : (parents R F b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxF, ex⟩ := mem_filter.mp hx
    obtain ⟨hyF, ey⟩ := mem_filter.mp hy
    exact predUnique hf hk hkq hsmall (hr b hb) (hg b hb) hxF hyF ex ey
  have sub : parents T S b ⊆ parents R F b ∪ (S \ F) := by
    intro x hx
    obtain ⟨hxS, ex⟩ := mem_filter.mp hx
    rcases ex with ⟨hxF, ⟨e, _⟩ | ⟨_, e⟩⟩ | ⟨hxF, _⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hxF, e⟩)
    · exact False.elim (hba e)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hxS, hxF⟩)
  have low := (card_le_card sub).trans (card_union_le _ _)
  have high := (sat b hbS).1
  omega

private lemma growth : ∀ k q (R : V → V → Prop) (r : V), k ≤ q →
    (2 ≤ k → 3 ≤ q) → NoCycleLeRel R q → Floor R k r →
    3*k ≤ (relBall R k r).card := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro q R r hkq h3 hf hd
    by_cases hz : k = 0
    · subst k; simp
    have three := hd r ⟨0, by omega, rfl⟩
    by_cases ho : k = 1
    · subst k
      rw [mul_one]
      exact three.trans (card_le_card fun _ hy => firstMem (memRow.mp hy) le_rfl)
    have hk : 2 ≤ k := by omega
    by_contra! hsmall
    obtain ⟨A, hsub, hA⟩ := le_card_iff_exists_subset_card.mp three
    have hr (x : V) (hx : x ∈ A) := memRow.mp (hsub hx)
    have hg (x : V) (hx : x ∈ A) : 3*(k-1) ≤ (relBall R (k-1) x).card := by
      apply ih (k-1) (by omega) q R x (by omega) (fun _ => h3 hk) hf
      rintro y ⟨i, hi, hw⟩
      exact hd y ⟨i+1, by omega, x, hr x hx, hw⟩
    obtain ⟨a, ha, src⟩ := sourceOfThree hf (h3 hk) hA
    obtain ⟨p, hp, ep⟩ := hasPred hf hk hkq hsmall hA hr hg ha
    have hpA : p ∉ A := fun h => src p h ep
    have hd' := contractFloor hf hk hkq hsmall hd hA (hr a ha) (hg a ha) hp ep
    apply contractImpossible hf hk hkq hsmall hA hr ha hp hpA ep hg hd'
    intro x
    exact ih (k-2) (by omega) (k-1) _ x (by omega) (fun _ => by omega)
      (contractFree hf hk hkq hr ha ep) (fun y _ => hd' y)

end TripleGrowth

section TripleCovers

variable {n q k : ℕ} {D : OrientedDigraph n}

/-- Pillar 22, Theorem 2.2. The positive ball omits the root by girth. -/
theorem deltaOutGe3_pointwise_kBall_ge_three_k (hq : 3 ≤ q) (hkq : k ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (hd : ∀ x, 3 ≤ (D.outNbrs x).card) (r : Fin n) :
    3*k ≤ (D.kOutBall k r).card := by
  let R := fun x y => D.adj x y = true
  have floor : TripleGrowth.Floor R k r := by
    intro x _
    exact (hd x).trans (card_le_card fun _ hy =>
      TripleGrowth.memRow.mpr (mem_filter.mp hy).2)
  apply (TripleGrowth.growth k q R r hkq (fun _ => hq)
    ((NoCycleLeRel_adj_iff D).mpr hf) floor).trans
  apply card_le_card
  intro y hy
  obtain ⟨i, hi, hle, hw⟩ := mem_relBall.mp hy
  exact mem_filter.mpr ⟨mem_univ _, (D.cumBall_eq_true_iff _ _ _).mpr
    ⟨i, hi, hle, (HasWalkRel_adj_iff D i r y).mp hw⟩⟩

/-- The labels of the priced copies need not be distinct. -/
theorem rootedTrace_tau_three_copies {A : Type*} [Fintype A] (hq : 3 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n) (t : A → Fin n)
    (h : ∀ x ∈ rootedTraceCenters q D r,
      3 ≤ (univ.filter fun z : A => D.adj x (t z) = true).card) :
    3*q ≤ Fintype.card A := by
  classical
  let L : Option A → Fin n := fun o => o.elim r t
  let T : Option A → Option A → Prop := fun x y =>
    ∃ z : A, y = some z ∧ D.adj (L x) (t z) = true
  have proj (j : ℕ) (x y : Option A) (hw : HasWalkRel T j x y) :
      D.hasWalk j (L x) (L y) := by
    induction j generalizing x with
    | zero => exact congrArg L hw
    | succ j ih =>
      obtain ⟨u, ⟨z, rfl, e⟩, hw⟩ := hw
      exact ⟨t z, e, ih _ hw⟩
  have free : NoCycleLeRel T q :=
    fun ⟨j, hp, hj, x, hw⟩ => hf ⟨j, hp, hj, L x, proj j x x hw⟩
  have floor : TripleGrowth.Floor T q none := by
    rintro x ⟨j, hj, hw⟩
    apply (h (L x) (mem_rootedTraceCenters.mpr ⟨j, hj, proj j none x hw⟩)).trans
    apply card_le_card_of_injOn (@some A)
    · intro z hz
      exact TripleGrowth.memRow.mpr ⟨z, rfl, (mem_filter.mp hz).2⟩
    · exact fun _ _ _ _ he => Option.some.inj he
  apply (TripleGrowth.growth q q T none le_rfl (fun _ => hq) free floor).trans
  have sub : relBall T q none ⊆ univ.image (@some A) := by
    intro y hy
    obtain ⟨j, hp, _, hw⟩ := mem_relBall.mp hy
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨_, _, z, hz, _⟩ := TripleGrowth.lastEdge hw
      exact mem_image.mpr ⟨z, mem_univ _, hz.symm⟩
  exact (card_le_card sub).trans (card_image_le.trans card_univ.le)

/-- Integral demand three on the rooted incoming traces, in multiplicity form. -/
theorem rootedTrace_tau_three (hq : 3 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (a : Fin n → ℕ)
    (h : ∀ x ∈ rootedTraceCenters q D r, 3 ≤ ∑ y ∈ D.outNbrs x, a y) :
    3*q ≤ ∑ y, a y := by
  let A := Σ y, Fin (a y)
  have hc : Fintype.card A = ∑ y, a y := by simp [A, Fintype.card_sigma]
  rw [← hc]
  apply rootedTrace_tau_three_copies hq hf r (fun z : A => z.1)
  intro x hx
  have cnt : (univ.filter fun z : A => D.adj x z.1 = true).card =
      ∑ y ∈ D.outNbrs x, a y := by
    rw [card_filter, Fintype.sum_sigma, OrientedDigraph.outNbrs, sum_filter]
    apply sum_congr rfl
    intro y _
    by_cases e : D.adj x y = true <;> simp [e]
  rw [cnt]
  exact h x hx

/-- The denominator conclusion of Pillar 22, Theorem 4.1. A deficient
fractional unit cover cannot have a common denominator at most three. -/
theorem rootedTrace_smallDenominator_cover (hq : 3 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (w : Fin n → ℝ) {b : ℕ} (hb : 1 ≤ b) (hle : b ≤ 3)
    (a : Fin n → ℕ) (ha : ∀ y, (b : ℝ) * w y = a y)
    (h : ∀ x ∈ rootedTraceCenters q D r, 1 ≤ ∑ y ∈ D.outNbrs x, w y) :
    (q : ℝ) ≤ ∑ y, w y := by
  have hpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hs (S : Finset (Fin n)) :
      (b : ℝ) * ∑ y ∈ S, w y = ((∑ y ∈ S, a y : ℕ) : ℝ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    exact sum_congr rfl fun y _ => ha y
  have rows (x : Fin n) (hx : x ∈ rootedTraceCenters q D r) :
      b ≤ ∑ y ∈ D.outNbrs x, a y := by
    have hr := mul_le_mul_of_nonneg_left (h x hx) hpos.le
    rw [mul_one, hs] at hr
    exact_mod_cast hr
  have bound : b*q ≤ ∑ y, a y := by
    interval_cases b
    · have hc := rootedTrace_tau_three hq hf r (fun y => 3 * a y) (by
        intro x hx
        rw [← Finset.mul_sum]
        have := rows x hx
        omega)
      rw [← Finset.mul_sum] at hc
      omega
    · exact rootedTrace_tau_two (by omega) hf r a rows
    · exact rootedTrace_tau_three hq hf r a rows
  apply le_of_mul_le_mul_left _ hpos
  rw [hs]
  exact_mod_cast bound

end TripleCovers


/-! ## Fractional packings and the integral threshold (Pillar 22, §§2–5) -/

section TriplePacking

variable {n q : ℕ} {D : OrientedDigraph n} {r : Fin n} {u : Fin n → ℝ}

/-- A packing is supported on centers. Each head has capacity one,
including heads whose trace is contained in a larger trace. -/
structure RootedTracePacking (q : ℕ) (D : OrientedDigraph n) (r : Fin n)
    (u : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  support : ∀ i, i ∉ rootedTraceCenters q D r → u i = 0
  mass : (q : ℝ) ≤ ∑ i, u i
  cap : ∀ y, ∑ i ∈ rootedIncomingTrace q D r y, u i ≤ 1

private lemma tracePacking_column (hu : RootedTracePacking q D r u) (y : Fin n) :
    ∑ i ∈ D.inNbrs y, u i = ∑ i ∈ rootedIncomingTrace q D r y, u i := by
  symm
  unfold rootedIncomingTrace
  apply sum_subset inter_subset_left
  intro i hi hout
  exact hu.support i fun hc => hout (mem_inter.mpr ⟨hi, hc⟩)

/-- Weak duality for arbitrary real head prices. A mass-q packing at the
specified root suffices for the fractional triple-cover bound there. -/
theorem rootedTrace_fractional_three_of_packing (hu : RootedTracePacking q D r u)
    (a : Fin n → ℝ) (ha : ∀ y, 0 ≤ a y)
    (hc : ∀ x ∈ rootedTraceCenters q D r, 3 ≤ ∑ y ∈ D.outNbrs x, a y) :
    3 * (q : ℝ) ≤ ∑ y, a y := by
  have hp : ∑ i, u i * (∑ j ∈ D.outNbrs i, a j) =
      ∑ j, (∑ i ∈ D.inNbrs j, u i) * a j := by
    simp only [binary_out_sum, binary_in_sum, Finset.mul_sum, Finset.sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  calc
    _ ≤ 3 * ∑ i, u i := mul_le_mul_of_nonneg_left hu.mass (by norm_num)
    _ = ∑ i, u i * 3 := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ ∑ i, u i * (∑ j ∈ D.outNbrs i, a j) := by
      apply sum_le_sum
      intro i _
      by_cases h : i ∈ rootedTraceCenters q D r
      · exact mul_le_mul_of_nonneg_left (hc i h) (hu.nonneg i)
      · simp [hu.support i h]
    _ = _ := hp
    _ ≤ ∑ j, a j := sum_le_sum fun j _ =>
      mul_le_of_le_one_left (ha j) ((tracePacking_column hu j).le.trans (hu.cap j))

/-- Normalize the mass without increasing any load. The missing root
column is a consequence of the deadline and the girth bound. -/
theorem RootedTracePacking.normalize (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hu : RootedTracePacking q D r u) :
    ∃ v, FractionalRootPacking q D r v := by
  let t := (q : ℝ) / ∑ i, u i
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hmass := hq'.trans_le hu.mass
  have ht : 0 ≤ t := (div_pos hq' hmass).le
  have ht' : t ≤ 1 := (div_le_one hmass).mpr hu.mass
  refine ⟨fun i => t * u i, fun i => mul_nonneg ht (hu.nonneg i), ?_, ?_⟩
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ hmass.ne'
  · intro y
    rw [← binary_in_sum D (fun i => t * u i) y, ← Finset.mul_sum, tracePacking_column hu]
    have hnn : 0 ≤ ∑ i ∈ rootedIncomingTrace q D r y, u i :=
      sum_nonneg fun i _ => hu.nonneg i
    apply le_trans (mul_le_of_le_one_left hnn ht')
    by_cases hy : r = y
    · subst y
      rw [ite_eq_left rfl]
      apply le_of_eq
      apply sum_eq_zero
      intro i hi
      obtain ⟨he, hc⟩ := mem_inter.mp hi
      exact (rootedTrace_avoids_root hf hc (mem_filter.mp he).2).elim
    · rw [ite_eq_right hy]
      exact hu.cap y

/-- Only the packing belonging to a maximum-price root is used. -/
theorem rootedTracePacking_weightedBinaryCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q) (pack : ∀ x, ∃ u, RootedTracePacking q D x u) :
    WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨x, _, hx⟩ := exists_max_image univ w (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  obtain ⟨u, hu⟩ := pack x
  obtain ⟨v, hv⟩ := hu.normalize hq hf
  exact fractionalPacking_at_maximum w hw (fun i => hx i (mem_univ _)) hv

/-- Clear any common denominator. This covers denominators one, two and
three separately, without requiring the same denominator at every root. -/
theorem rootedTracePacking_of_numerators {b : ℕ} (hb : 0 < b) (l : Fin n → ℕ)
    (hs : ∀ i, i ∉ rootedTraceCenters q D r → l i = 0)
    (hm : b * q ≤ ∑ i, l i) (hc : ∀ y, ∑ i ∈ rootedIncomingTrace q D r y, l i ≤ b) :
    RootedTracePacking q D r (fun i => (l i : ℝ) / b) := by
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) hb'.le, ?_, ?_, ?_⟩
  · intro i hi
    simp [hs i hi]
  · rw [← sum_div, le_div_iff₀ hb', mul_comm]
    exact_mod_cast hm
  · intro y
    rw [← sum_div, div_le_one hb']
    exact_mod_cast hc y

theorem rootedTrace_thirds_weightedBinaryCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q)
    (pack : ∀ x, ∃ l : Fin n → ℕ, (∀ i, i ∉ rootedTraceCenters q D x → l i = 0) ∧
      3 * q ≤ ∑ i, l i ∧ ∀ y, ∑ i ∈ rootedIncomingTrace q D x y, l i ≤ 3) :
    WeightedBinaryCH q D := by
  apply rootedTracePacking_weightedBinaryCH hn hq hf
  intro x
  obtain ⟨l, hs, hm, hc⟩ := pack x
  exact ⟨_, rootedTracePacking_of_numerators (b := 3) (by decide) l hs hm hc⟩

/-- Weak duality also has a direct game-side proof. Discard a largest
atom and scale the remaining weights by the least outgoing price. -/
theorem rootedTrace_cover_threshold_weightedBinaryCH (hn : 0 < n)
    (hf : ¬ D.hasDirectedCycleLe q)
    (bound : ∀ z, ∀ a : Fin n → ℝ, (∀ y, 0 ≤ a y) →
      (∀ x ∈ rootedTraceCenters q D z, 1 ≤ ∑ y ∈ D.outNbrs x, a y) →
      (q : ℝ) ≤ ∑ y, a y) : WeightedBinaryCH q D := by
  intro w hw
  have hne : (univ : Finset (Fin n)).Nonempty := univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨z, _, hz⟩ := exists_max_image univ w hne
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i => ∑ j ∈ D.outNbrs i, w j) hne
  let b := ∑ j ∈ D.outNbrs i, w j
  refine ⟨i, ?_⟩
  change w i + (q : ℝ) * b ≤ ∑ j, w j
  have hb : 0 ≤ b := sum_nonneg fun j _ => hw j
  rcases hb.eq_or_lt with hb | hb
  · rw [← hb, mul_zero, add_zero]
    exact single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)
  let a (y : Fin n) := (w y - (if y = z then w y else 0)) / b
  have ha (y) : 0 ≤ a y := by
    apply div_nonneg _ hb.le
    split
    · exact sub_nonneg.mpr le_rfl
    · exact sub_nonneg.mpr (hw y)
  have hc (x) (hx : x ∈ rootedTraceCenters q D z) : 1 ≤ ∑ y ∈ D.outNbrs x, a y := by
    unfold a
    rw [← sum_div, le_div_iff₀ hb, one_mul]
    apply (hi x (mem_univ _)).trans
    apply sum_le_sum
    intro y hy
    have hne' : y ≠ z := by
      rintro rfl
      exact rootedTrace_avoids_root hf hx (mem_filter.mp hy).2
    simp [hne']
  have hq := bound z a ha hc
  unfold a at hq
  rw [← sum_div, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ z), le_div_iff₀ hb] at hq
  linarith only [hz i (mem_univ _), hq]

/-- At cutoff two only the game conclusion is needed. Counting the same
arcs by their heads and their tails rules out a literal failure. -/
private lemma tripleCutoffTwo : LiteralAllQCH 2 := by
  intro m hm G hd
  have eq : (∑ i, (G.inNbrs i).card) = ∑ i, (G.outNbrs i).card := by
    simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, card_filter]
    exact sum_comm
  apply False.elim
  apply eq.not_lt
  apply sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
  intro i _
  have dis : Disjoint (G.inNbrs i) (G.outNbrs i) := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    have e := (mem_filter.mp hj').2
    rw [G.antisymm _ _ (mem_filter.mp hj).2] at e
    contradiction
  have miss : i ∉ G.inNbrs i ∪ G.outNbrs i := by
    simp [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, G.irrefl]
  have bound := card_le_univ (insert i (G.inNbrs i ∪ G.outNbrs i))
  rw [card_insert_of_notMem miss, card_union_of_disjoint dis, Fintype.card_fin] at bound
  have hi : m ≤ 2 * (G.outNbrs i).card := hd i
  omega

/-- The covering-side denominator test. It suffices to exhibit a single
optimal basic price with common denominator at most three at each root. -/
theorem rootedTrace_smallDenominator_optimum_weightedBinaryCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q)
    (opt : ∀ z, ∃ w : Fin n → ℝ,
      (∀ x ∈ rootedTraceCenters q D z, 1 ≤ ∑ y ∈ D.outNbrs x, w y) ∧
      (∀ a : Fin n → ℝ, (∀ y, 0 ≤ a y) →
        (∀ x ∈ rootedTraceCenters q D z, 1 ≤ ∑ y ∈ D.outNbrs x, a y) →
        (∑ y, w y) ≤ ∑ y, a y) ∧
      ∃ b : ℕ, 1 ≤ b ∧ b ≤ 3 ∧ ∃ l : Fin n → ℕ, ∀ y, (b : ℝ) * w y = l y) :
    WeightedBinaryCH q D := by
  by_cases htwo : q = 2
  · subst q
    exact (literalAllQCH_iff_weightedBinaryCH le_rfl).mp tripleCutoffTwo n hn D hf
  have hthree : 3 ≤ q := by omega
  apply rootedTrace_cover_threshold_weightedBinaryCH hn hf
  intro z a ha hc
  obtain ⟨w, hw, hmin, b, hb, hb', l, hl⟩ := opt z
  exact (rootedTrace_smallDenominator_cover hthree hf z w hb hb' l hl hw).trans (hmin a ha hc)

/-- Integer adjugate rows clear the denominators of a nonnegative solution
of Ht = 1. No choice of signs for the minor is needed. -/
private lemma trace_minor_clears {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ)
    (t : Fin m → ℝ) (ht : ∀ j, 0 ≤ t j)
    (eq : ∀ i, ∑ j, (H i j : ℝ) * t j = 1) (i : Fin m) :
    ∃ z : ℕ, (H.det.natAbs : ℝ) * t i = z := by
  let z : ℤ := ∑ j, H.adjugate i j
  have hz : (z : ℝ) = (H.det : ℝ) * t i := by
    calc
      _ = ∑ j, (H.adjugate i j : ℝ) * (∑ k, (H j k : ℝ) * t k) := by
        simp only [z, Int.cast_sum, eq, mul_one]
      _ = ∑ k, (((H.adjugate * H) i k : ℤ) : ℝ) * t k := by
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ = _ := by
        rw [Matrix.adjugate_mul, sum_eq_single i]
        · simp [Matrix.smul_apply]
        · intro k _ hki
          simp [Matrix.smul_apply, hki.symm]
        · simp
  refine ⟨z.natAbs, ?_⟩
  simp only [Nat.cast_natAbs, Int.cast_abs, hz, abs_mul, abs_of_nonneg (ht i)]

/-- The optimal-basis version of the determinant-three criterion. At each
root one may use any optimal cover supported on the columns of a nonsingular
trace minor with tight selected rows and determinant of magnitude at most three. -/
theorem rootedTrace_determinant_three_weightedBinaryCH (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q)
    (basis : ∀ z, ∃ w : Fin n → ℝ, (∀ y, 0 ≤ w y) ∧
      (∀ x ∈ rootedTraceCenters q D z, 1 ≤ ∑ y ∈ D.outNbrs x, w y) ∧
      (∀ a : Fin n → ℝ, (∀ y, 0 ≤ a y) →
        (∀ x ∈ rootedTraceCenters q D z, 1 ≤ ∑ y ∈ D.outNbrs x, a y) →
        (∑ y, w y) ≤ ∑ y, a y) ∧
      ∃ (m : ℕ) (rows cols : Fin m → Fin n) (H : Matrix (Fin m) (Fin m) ℤ),
        (∀ i j, H i j = if rows i ∈ rootedIncomingTrace q D z (cols j) then 1 else 0) ∧
        (∀ y, w y ≠ 0 → ∃ j, cols j = y) ∧
        (∀ i, ∑ j, (H i j : ℝ) * w (cols j) = 1) ∧
        1 ≤ H.det.natAbs ∧ H.det.natAbs ≤ 3) :
    WeightedBinaryCH q D := by
  classical
  apply rootedTrace_smallDenominator_optimum_weightedBinaryCH hn hq hf
  intro z
  obtain ⟨w, hw, hc, hmin, _, _, cols, H, _, hs, he, hlo, hhi⟩ := basis z
  have cleared (y : Fin n) : ∃ a : ℕ, (H.det.natAbs : ℝ) * w y = a := by
    by_cases hy : w y = 0
    · exact ⟨0, by simp [hy]⟩
    obtain ⟨j, rfl⟩ := hs y hy
    exact trace_minor_clears H (fun k => w (cols k)) (fun k => hw (cols k)) he j
  choose a ha using cleared
  exact ⟨w, hc, hmin, H.det.natAbs, hlo, hhi, a, ha⟩

end TriplePacking

/-! ## Why the triple-cover theorem needs integrality

Substitute a directed four-cycle at every point of a directed four-cycle.
No vertex of slot 3 can be a center for a root in slot 0. The rows in
slots 0, 1 and 2 receive weights 3, 3 and 57/16, respectively.
-/

private lemma tripleExample_row (i : Fin 4) :
    (tightIntervalDigraph 3 1).outNbrs i = {i + 1} := by
  ext j
  simp only [OrientedDigraph.outNbrs, mem_filter, mem_univ, true_and, mem_singleton]
  rw [tightInterval_adj (q := 3) (d := 1) (by decide)]
  constructor
  · rintro ⟨a, ha, he⟩
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
    have h : a = 1 := by omega
    subst a
    exact he
  · intro he
    exact ⟨1, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, he⟩

/-- An unrestricted real triple cover costs 33/4 < 9 already at q = 3,
even in a five-outregular graph. -/
theorem rootedTrace_fractional_three_counterexample :
    ∃ (n : ℕ) (D : OrientedDigraph n) (r : Fin n) (w : Fin n → ℝ),
      n = 16 ∧ ¬ D.hasDirectedCycleLe 3 ∧ D.Outregular 5 ∧ (∀ y, 0 ≤ w y) ∧
      (∀ x ∈ rootedTraceCenters 3 D r, 3 ≤ ∑ y ∈ D.outNbrs x, w y) ∧
      (∑ y, w y) = 33 / 4 ∧ (∑ y, w y) < 3 * 3 := by
  let G : OrientedDigraph 4 := tightIntervalDigraph 3 1
  let s : Fin 4 → ℕ := fun _ => 4
  let H : (i : Fin 4) → OrientedDigraph (s i) := fun _ => G
  let D := lexSubstDigraph (s := s) G H
  let r := lexLeaf (s := s) 0 (0 : Fin 4)
  let c : Fin 4 → ℝ := ![0, 3 / 4, 9 / 16, 3 / 4]
  let w : Fin (∑ i, s i) → ℝ := fun z => c ((lexLeafEquiv s).symm z).1
  have hw (i : Fin 4) (a : Fin (s i)) : w (lexLeaf (s := s) i a) = c i := by
    unfold w lexLeaf
    rw [Equiv.symm_apply_apply]
  have ho (i : Fin 4) : G.outNbrs i = {i + 1} := tripleExample_row i
  have hg : ¬ G.hasDirectedCycleLe 3 := tightInterval_qfree (q := 3) (by decide) 1
  have hf : ¬ D.hasDirectedCycleLe 3 :=
    (lexSubstDigraph_qfree_iff G H (fun _ => show 0 < (4 : ℕ) by decide)).mpr ⟨hg, fun _ => hg⟩
  have hmass : (∑ y, w y) = 33 / 4 := by
    rw [lexLeaf_sum (s := s) w]
    simp only [hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Fin.sum_univ_four, s, c]
  refine ⟨_, D, r, w, by norm_num [s], hf, ?_, ?_, ?_, hmass, by rw [hmass]; norm_num⟩
  · intro x
    obtain ⟨i, a, rfl⟩ := lexLeaf_surjective (s := s) x
    unfold D
    rw [lexSubst_outDeg]
    change G.outDeg a + (∑ _j ∈ G.outNbrs i, 4) = 5
    rw [OrientedDigraph.outDeg, ho a, card_singleton, ho i, sum_singleton]
  · intro x
    obtain ⟨i, a, rfl⟩ := lexLeaf_surjective (s := s) x
    rw [hw]
    fin_cases i <;> norm_num [c]
  · intro x hx
    obtain ⟨i, a, rfl⟩ := lexLeaf_surjective (s := s) x
    have hi : i ≠ 3 := by
      intro eq
      subst i
      apply rootedTrace_avoids_root hf hx
      have hmem : (0 : Fin 4) ∈ G.outNbrs 3 := by rw [ho]; exact mem_singleton.mpr (by decide)
      exact (lexSubst_external G H (show (3 : Fin 4) ≠ 0 by decide) a 0).trans
        (mem_filter.mp hmem).2
    unfold D
    rw [lexSubst_out_sum]
    simp only [hw]
    change 3 ≤ (∑ _b ∈ G.outNbrs a, c i) + ∑ j ∈ G.outNbrs i, ∑ _b : Fin 4, c j
    rw [ho a, sum_singleton, ho i, sum_singleton, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have cases₃ : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases₃ with rfl | rfl | rfl
    · change (3 : ℝ) ≤ 0 + (↑(4 : ℕ) : ℝ) * (3 / 4)
      norm_num
    · change (3 : ℝ) ≤ 3 / 4 + (↑(4 : ℕ) : ℝ) * (9 / 16)
      norm_num
    · change (3 : ℝ) ≤ 9 / 16 + (↑(4 : ℕ) : ℝ) * (3 / 4)
      norm_num


/-! ## One-tail insertions at minimum order (Pillar 22, §7) -/

section ReturnRigidity

variable {n q : ℕ} {D : OrientedDigraph n}

/-- A walk using new arcs has an old initial segment ending at the common
tail and an old final segment starting at a new head. We can discard all
intermediate excursions, even if the walk was not simple. -/
private lemma split_one_tail_insertions {E : OrientedDigraph n} {y : Fin n}
    {T : Fin n → Prop} (he : ∀ i j, E.adj i j = true ↔ D.adj i j = true ∨ i = y ∧ T j)
    {k : ℕ} {i j : Fin n} (hw : E.hasWalk k i j) :
    D.hasWalk k i j ∨ ∃ a b z, a + b < k ∧ D.hasWalk a i y ∧ T z ∧ D.hasWalk b z j := by
  induction k generalizing i with
  | zero => exact .inl hw
  | succ k ih =>
    obtain ⟨u, e, p⟩ := hw
    rcases (he i u).mp e with e | ⟨rfl, hu⟩
    · rcases ih p with h | ⟨a, b, z, h, ha, hz, hb⟩
      · exact .inl ⟨u, e, h⟩
      · exact .inr ⟨a + 1, b, z, by omega, ⟨u, e, ha⟩, hz, hb⟩
    · rcases ih p with h | ⟨a, b, z, h, _, hz, hb⟩
      · exact .inr ⟨0, k, u, by omega, rfl, hu, h⟩
      · exact .inr ⟨0, b, z, by omega, rfl, hz, hb⟩

/-- Every missing arc has a first step outside the other row and a short
continuation. Only the order of the weighted failure is minimized. -/
theorem minimalBinaryFailure_missing_step (hq : 2 ≤ q) (h : MinimalBinaryFailure q D)
    {x y : Fin n} (hne : x ≠ y) (hxy : D.adj x y ≠ true) :
    ∃ z, D.adj x z = true ∧ D.adj y z ≠ true ∧ ∃ k < q, D.hasWalk k z y := by
  classical
  by_contra hnone
  let T (j : Fin n) := D.adj x j = true ∧ D.adj y j ≠ true
  have block (z) (hz : T z) (k) (hk : k < q) (p : D.hasWalk k z y) : False :=
    hnone ⟨z, hz.1, hz.2, k, hk, p⟩
  let E : OrientedDigraph n := {
    adj := fun i j => decide (D.adj i j = true ∨ i = y ∧ T j)
    irrefl := by
      intro i
      apply decide_eq_false
      rintro (e | ⟨hi, ht⟩)
      · simp [D.irrefl] at e
      · exact hxy (hi ▸ ht.1)
    antisymm := by
      intro i j
      simp only [decide_eq_true_eq, decide_eq_false_iff_not]
      rintro (e | ⟨hi, ht⟩) (f | ⟨hj, hs⟩)
      · simp [D.antisymm i j e] at f
      · exact block i hs 1 (by omega) ⟨y, hj ▸ e, rfl⟩
      · exact block j ht 1 (by omega) ⟨y, hi ▸ f, rfl⟩
      · exact hxy (hj ▸ ht.1) }
  have he : ∀ i j, E.adj i j = true ↔ D.adj i j = true ∨ i = y ∧ T j :=
    fun _ _ => decide_eq_true_iff
  have hf : ¬ E.hasDirectedCycleLe q := by
    rintro ⟨k, hk, hq', i, p⟩
    rcases split_one_tail_insertions he p with p' | ⟨a, b, z, hs, ha, hz, hb⟩
    · exact h.free ⟨k, hk, hq', i, p'⟩
    · exact block z hz (b + a) (by omega) (D.hasWalk_trans hb ha)
  have sub (i) : D.outNbrs i ⊆ E.outNbrs i := fun j hj =>
    mem_filter.mpr ⟨mem_univ _, (he i j).mpr (.inl (mem_filter.mp hj).2)⟩
  have hb : ¬ WeightedBinaryCH q E := by
    intro hg
    apply h.bad
    intro w hw
    obtain ⟨i, hi⟩ := hg w hw
    exact ⟨i, le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (sub i) fun j _ _ => hw j) (Nat.cast_nonneg q))) hi⟩
  have hm : MinimalBinaryFailure q E := ⟨h.pos, hf, hb, h.smaller⟩
  apply (minimalBinaryFailure_antichains hq hm).1
  refine ⟨x, y, hne, ?_⟩
  intro j hj
  have e := ((he x j).mp (mem_filter.mp hj).2).resolve_right fun a => hne a.1
  refine mem_filter.mpr ⟨mem_univ _, (he y j).mpr ?_⟩
  by_cases f : D.adj y j = true
  · exact .inl f
  · exact .inr ⟨rfl, e, f⟩

theorem minimalBinaryFailure_diameter_le (hq : 2 ≤ q) (h : MinimalBinaryFailure q D)
    (x y : Fin n) : ∃ k ≤ q, D.hasWalk k x y := by
  by_cases eq : x = y
  · exact ⟨0, Nat.zero_le _, eq⟩
  by_cases e : D.adj x y = true
  · exact ⟨1, by omega, y, e, rfl⟩
  obtain ⟨z, hxz, _, k, hk, hw⟩ := minimalBinaryFailure_missing_step hq h eq e
  exact ⟨k + 1, hk, z, hxz, hw⟩

/-- Prepending the given arc makes a shortest positive closed walk, hence
a directed cycle in the walk convention of Core. -/
theorem minimalBinaryFailure_arc_return (hq : 2 ≤ q) (h : MinimalBinaryFailure q D)
    {x y : Fin n} (e : D.adj x y = true) :
    D.hasWalk q y x ∧ (∀ k < q, ¬ D.hasWalk k y x) ∧ D.hasWalk (q + 1) x x := by
  have no (k) (hk : k < q) (p : D.hasWalk k y x) : False :=
    h.free ⟨k + 1, by omega, hk, x, y, e, p⟩
  obtain ⟨k, hk, p⟩ := minimalBinaryFailure_diameter_le hq h y x
  have eq : k = q := hk.eq_or_lt.resolve_right fun hlt => no k hlt p
  subst k
  exact ⟨p, no, y, e, p⟩

/-- Diameter and girth, each expressed by its two sharp cutoffs. -/
theorem minimalBinaryFailure_exact_diameter_girth (hq : 2 ≤ q) (h : MinimalBinaryFailure q D) :
    (∀ x y, ∃ k ≤ q, D.hasWalk k x y) ∧
    (∃ x y, ∀ k < q, ¬ D.hasWalk k x y) ∧
    ¬ D.hasDirectedCycleLe q ∧ D.hasDirectedCycleLe (q + 1) := by
  let x : Fin n := ⟨0, h.pos⟩
  have hs : (D.outNbrs x).Nonempty :=
    nonempty_iff_ne_empty.mpr fun e => h.bad (weightedBinaryCH_of_sink e)
  obtain ⟨y, hy⟩ := hs
  have e : D.adj x y = true := (mem_filter.mp hy).2
  obtain ⟨_, hl, hc⟩ := minimalBinaryFailure_arc_return hq h e
  exact ⟨minimalBinaryFailure_diameter_le hq h, ⟨y, x, hl⟩, h.free,
    q + 1, by omega, le_rfl, x, hc⟩

/-- A failure of the literal conjecture produces a minimum-order weighted
failure with the full return and diameter conclusions. -/
theorem literalFailure_has_rigid_binary_failure (hq : 2 ≤ q) (bad : ¬ LiteralAllQCH q) :
    ∃ (m : ℕ) (E : OrientedDigraph m), MinimalBinaryFailure q E ∧
      (∀ x y, ∃ k ≤ q, E.hasWalk k x y) ∧ (∃ x y, ∀ k < q, ¬ E.hasWalk k x y) ∧
      E.hasDirectedCycleLe (q+1) ∧
      ∀ x y, E.adj x y = true →
        E.hasWalk q y x ∧ (∀ k < q, ¬ E.hasWalk k y x) ∧ E.hasWalk (q+1) x x := by
  obtain ⟨m, E, hm, _⟩ := exists_irregular_minimalBinaryFailure hq bad
  obtain ⟨h₁, h₂, _, h₃⟩ := minimalBinaryFailure_exact_diameter_girth hq hm
  exact ⟨m, E, hm, h₁, h₂, h₃, fun _ _ e => minimalBinaryFailure_arc_return hq hm e⟩

end ReturnRigidity

/-! ## Cross-join loss (Pillar 23, §4) -/

section JoinLoss

variable {n q : ℕ} {D D₀ : OrientedDigraph n} {u v : Fin n}

/-- A reverse arc forbids the entire short-ball rectangle. Paths may even
leave their respective blocks during the excursion. -/
theorem reverseJoin_rectangle (hf : ¬ D.hasDirectedCycleLe q) (e : D.adj v u = true)
    {a b : ℕ} (hab : a + b + 2 ≤ q) {i j : Fin n}
    (hi : i ∈ rootedTraceCenters (a + 1) D u)
    (hj : j ∈ rootedTraceCenters (b + 1) D.rev v) : D.adj i j ≠ true := by
  obtain ⟨k, hk, p⟩ := mem_rootedTraceCenters.mp hi
  obtain ⟨l, hl, r⟩ := mem_rootedTraceCenters.mp hj
  intro f
  have s : D.hasWalk (l + 1) i v := ⟨j, f, D.rev_hasWalk_iff r⟩
  exact hf ⟨k + (l + 1) + 1, by omega, by omega, v, u, e, D.hasWalk_trans p s⟩

/-- With a complete old join from U to V, a new reverse arc loses at
least the closed short-ball weights in the old row and old column. Use
slot-normalized weights to measure the loss in units of one slot. -/
theorem reverseJoin_loss_barrier (hq : 3 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (e : D.adj v u = true) {U V : Finset (Fin n)} (hu : u ∈ U) (hv : v ∈ V)
    (join : ∀ i ∈ U, ∀ j ∈ V, D₀.adj i j = true) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i ∈ U ∩ rootedTraceCenters (q - 2 + 1) D u, w i) ≤
      ∑ i ∈ D₀.inNbrs v \ D.inNbrs v, w i ∧
    (∑ j ∈ V ∩ rootedTraceCenters (q - 2 + 1) D.rev v, w j) ≤
      ∑ j ∈ D₀.outNbrs u \ D.outNbrs u, w j := by
  constructor
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
    intro i hi
    obtain ⟨hiU, hip⟩ := mem_inter.mp hi
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, join i hiU v hv⟩, ?_⟩
    intro h
    exact reverseJoin_rectangle hf e (a := q - 2) (b := 0) (i := i) (j := v) (by omega) hip
      (mem_rootedTraceCenters.mpr ⟨0, by omega, rfl⟩) (mem_filter.mp h).2
  · refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hw i)
    intro j hj
    obtain ⟨hjV, hjp⟩ := mem_inter.mp hj
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, join u hu j hjV⟩, ?_⟩
    intro h
    exact reverseJoin_rectangle hf e (a := 0) (b := q - 2) (i := u) (j := j) (by omega)
      (mem_rootedTraceCenters.mpr ⟨0, by omega, rfl⟩) hjp (mem_filter.mp h).2

private lemma closed_ball_slot_floor (hq : 3 ≤ q) (D : OrientedDigraph n)
    {U : Finset (Fin n)} (hu : u ∈ U) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (eq : w u + (q : ℝ) * ∑ i ∈ U ∩ D.outNbrs u, w i = 1) :
    1 / (q : ℝ) ≤ ∑ i ∈ U ∩ rootedTraceCenters (q - 2 + 1) D u, w i := by
  have sub : insert u (U ∩ D.outNbrs u) ⊆ U ∩ rootedTraceCenters (q - 2 + 1) D u := by
    refine insert_subset (mem_inter.mpr ⟨hu, mem_rootedTraceCenters.mpr
      ⟨0, by omega, rfl⟩⟩) ?_
    intro i hi
    obtain ⟨hiU, h⟩ := mem_inter.mp hi
    exact mem_inter.mpr ⟨hiU, mem_rootedTraceCenters.mpr
      ⟨1, by omega, i, (mem_filter.mp h).2, rfl⟩⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => hw i))
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  rw [sum_insert (by simp [OrientedDigraph.outNbrs, D.irrefl]),
    div_le_iff₀ (zero_lt_one.trans_le hq')]
  linarith only [eq, mul_le_mul_of_nonneg_right hq' (hw u)]

/-- In the two equalized slots each of the two losses is at least 1/q. -/
theorem reverseJoin_loss_ge_inv_q (hq : 3 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (e : D.adj v u = true) {U V : Finset (Fin n)} (hu : u ∈ U) (hv : v ∈ V)
    (join : ∀ i ∈ U, ∀ j ∈ V, D₀.adj i j = true) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (eqU : w u + (q : ℝ) * ∑ i ∈ U ∩ D.outNbrs u, w i = 1)
    (eqV : w v + (q : ℝ) * ∑ j ∈ V ∩ D.inNbrs v, w j = 1) :
    1 / (q : ℝ) ≤ ∑ i ∈ D₀.inNbrs v \ D.inNbrs v, w i ∧
    1 / (q : ℝ) ≤ ∑ j ∈ D₀.outNbrs u \ D.outNbrs u, w j := by
  obtain ⟨hU, hV⟩ := reverseJoin_loss_barrier hq hf e hu hv join w hw
  exact ⟨(closed_ball_slot_floor hq D hu w hw eqU).trans hU,
    (closed_ball_slot_floor hq D.rev hv w hw eqV).trans hV⟩

end JoinLoss

/-! ## The reciprocal diagonal (Pillar 23, §5)

At scale zero the selector has identical, strictly positive rows given by
the normalized left equalizer. Continuity keeps all entries positive for
small scales. The calibrated right equalizer gives the row sums exactly.
-/

section ReciprocalDiagonal

open Matrix Filter Topology

variable {n q : ℕ} {D : OrientedDigraph n} {x y : Fin n → ℝ}

private lemma score_vecMul_formula (q : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ)
    (j : Fin n) :
    (p ᵥ* (1 + (q : ℝ) • D.adjMat)) j =
      p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i := by
  have hcol : (p ᵥ* D.adjMat) j = ∑ i ∈ D.inNbrs j, p i := (binary_in_sum D p j).symm
  rw [vecMul_add, vecMul_one, vecMul_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hcol]

/-- Invert a continuously perturbed matrix. The strict inequality is
uniform over the finitely many entries. -/
private lemma positive_selector_near_zero
    (A B : ℝ → Matrix (Fin n) (Fin n) ℝ) (hA : Continuous A) (hB : Continuous B)
    (hd : (A 0).det ≠ 0) (h0 : ∀ i j, 0 < (B 0 * (A 0)⁻¹) i j) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∃ P : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 < P i j) ∧ P * A t = B t := by
  let P (t : ℝ) := B t * (A t)⁻¹
  have hinv : ContinuousAt Inv.inv (A 0) :=
    continuousAt_matrix_inv _ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hd)
  have hP : ContinuousAt P 0 := hB.continuousAt.mul (hinv.comp hA.continuousAt)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, 0 < P t i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ => A i j) :=
      continuous_id.matrix_elem i j
    have hentry : ContinuousAt (fun t => P t i j) 0 := hc.continuousAt.comp hP
    exact continuousAt_const.eventually_lt hentry (h0 i j)
  filter_upwards [hpos, hA.matrix_det.continuousAt.eventually_ne hd] with t ht hdt
  refine ⟨P t, ht, ?_⟩
  unfold P
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdt), Matrix.mul_one]

variable [Nonempty (Fin n)]

/-- The minimum is taken over all vertices. -/
noncomputable def calibratedReciprocalDiag (x : Fin n → ℝ) (ρ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun i => ρ * univ.inf' univ_nonempty x / x i

theorem calibratedReciprocalDiag_bounds (hx : ∀ i, 0 < x i) {ρ : ℝ}
    (hp : 0 < ρ) (i : Fin n) :
    0 < calibratedReciprocalDiag x ρ i i ∧ calibratedReciprocalDiag x ρ i i ≤ ρ := by
  rw [calibratedReciprocalDiag, Matrix.diagonal_apply_eq]
  have hmin : 0 < univ.inf' univ_nonempty x := by
    rw [lt_inf'_iff]
    exact fun j _ => hx j
  exact ⟨div_pos (mul_pos hp hmin) (hx i), (div_le_iff₀ (hx i)).mpr
    (mul_le_mul_of_nonneg_left (inf'_le x (mem_univ i)) hp.le)⟩

theorem calibratedReciprocalDiag_mulVec (hx : ∀ i, 0 < x i) (ρ : ℝ) (i : Fin n) :
    (calibratedReciprocalDiag x ρ *ᵥ x) i = ρ * univ.inf' univ_nonempty x := by
  rw [calibratedReciprocalDiag, mulVec_diagonal, div_mul_cancel₀ _ (hx i).ne']

/-- The level β is an entrywise bound on the corrected score matrix. -/
def HasCalibratedDiag (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) (ρ β : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∃ P : Matrix (Fin n) (Fin n) ℝ, DATGSelector P ∧
    ∀ i j, (P * (1 + (q : ℝ) • D.adjMat - calibratedReciprocalDiag x ρ) +
      calibratedReciprocalDiag x ρ) i j ≤ β

/-- Stationary averaging cancels the entire diagonal. This direction does
not require either equalizer. -/
theorem calibratedDiag_weightedBinaryCH {ρ β : ℝ} (hβ : β ≤ 1)
    (h : HasCalibratedDiag q D x ρ β) : WeightedBinaryCH q D := by
  obtain ⟨_, _, P, hs, hbound⟩ := h
  obtain ⟨p, hp, hm, hstat⟩ := datg_stationary_of_constant_rows hs.nonneg hs.rows
  rw [one_smul] at hstat
  let M := 1 + (q : ℝ) • D.adjMat
  let E := calibratedReciprocalDiag x ρ
  have havg : p ᵥ* (P * (M - E) + E) = p ᵥ* M := by
    rw [vecMul_add, ← vecMul_vecMul, hstat, vecMul_sub, sub_add_cancel]
  apply hasCHDualCert_implies_weightedBinaryCH
  refine ⟨p, hp, hm, fun j => ?_⟩
  rw [← score_vecMul_formula]
  change (p ᵥ* M) j ≤ 1
  rw [← havg]
  calc
    _ ≤ ∑ i, p i * β :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i j) (hp i)
    _ = β := by rw [← Finset.sum_mul, hm, one_mul]
    _ ≤ 1 := hβ

/-- The level used in the calibrated equality is the attained max-min
game value. The two equalizers supply matching lower and upper bounds. -/
theorem calibratedDiag_game_value (hx : PositiveBinaryEqualizer q D x)
    (hy : PositiveBinaryEqualizer q (binaryReverse D) y) :
    IsGreatest {v : ℝ | ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ i, v ≤ binaryRowScore q D w i} (1 / ∑ i, x i) := by
  have hm : 0 < ∑ i, x i := sum_pos (fun i _ => hx.1 i) univ_nonempty
  constructor
  · refine ⟨fun i => x i / ∑ j, x j, fun i => div_nonneg (hx.1 i).le hm.le, ?_, ?_⟩
    · rw [← sum_div, div_self hm.ne']
    · intro i
      have hi := hx.2 i
      unfold binaryRowScore at hi ⊢
      apply le_of_eq
      rw [← sum_div, ← mul_div_assoc, ← add_div, hi]
  · rintro v ⟨w, _, hw, hv⟩
    have hy' : ∀ j, y j + (q : ℝ) * ∑ i ∈ D.inNbrs j, y i = 1 := hy.2
    rw [le_div_iff₀ hm, binaryEqualizer_mass hx hy, mul_comm, Finset.sum_mul]
    calc
      _ ≤ ∑ i, y i * binaryRowScore q D w i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (hy.1 i).le
      _ = 1 := by
        unfold binaryRowScore
        rw [binary_score_pairing]
        simp only [hy', one_mul, hw]

/-- Exact correction at the reciprocal mass of a positive pair, for every
sufficiently small positive scale. -/
theorem calibratedDiag_exact (hq : 2 ≤ q) (hx : PositiveBinaryEqualizer q D x)
    (hy : PositiveBinaryEqualizer q (binaryReverse D) y) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 ∧ ∃ P : Matrix (Fin n) (Fin n) ℝ,
      DATGSelector P ∧ (∀ i j, 0 < P i j) ∧
      ∀ i j, (P * (1 + (q : ℝ) • D.adjMat - calibratedReciprocalDiag x ρ) +
        calibratedReciprocalDiag x ρ) i j = 1 / ∑ l, x l := by
  let M := 1 + (q : ℝ) • D.adjMat
  let β : ℝ := 1 / ∑ i, x i
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => β
  let E := calibratedReciprocalDiag x
  let m := univ.inf' univ_nonempty x
  have hmass : 0 < ∑ i, x i := sum_pos (fun i _ => hx.1 i) univ_nonempty
  have hβ : 0 < β := div_pos one_pos hmass
  have hdet : M.det ≠ 0 := det_one_add_m_adjMat_ne_zero hq D
  have hleft (j) : (y ᵥ* M) j = 1 := (score_vecMul_formula q D y j).trans (hy.2 j)
  let Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j => β * y j
  have hYM : Y * M = J := by
    ext i j
    simp only [Matrix.mul_apply, Y, J, Matrix.of_apply, _root_.mul_assoc, ← Finset.mul_sum]
    change β * (y ᵥ* M) j = β
    rw [hleft, mul_one]
  have hstart : J * M⁻¹ = Y := by
    rw [← hYM, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.mul_one]
  have hE : Continuous E := by
    have hc : Continuous (fun t : ℝ => fun i => t * m / x i) :=
      continuous_pi fun _ => (continuous_id.mul continuous_const).div_const _
    exact hc.matrix_diagonal
  have hz : E 0 = 0 := by
    ext i j
    simp [E, calibratedReciprocalDiag, Matrix.diagonal_apply]
  have hP := positive_selector_near_zero (fun t => M - E t) (fun t => J - E t)
    (continuous_const.sub hE) (continuous_const.sub hE)
    (by rw [hz, sub_zero]; exact hdet)
    (by
      intro i j
      rw [hz, sub_zero, sub_zero, hstart]
      exact mul_pos hβ (hy.1 j))
  have hscale : ∀ᶠ t in 𝓝 (0 : ℝ), t < 1 :=
    continuousAt_id.eventually_lt continuousAt_const zero_lt_one
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), 1 - t * m ≠ 0 := by
    have hc : Continuous (fun t : ℝ => 1 - t * m) :=
      continuous_const.sub (continuous_id.mul continuous_const)
    exact hc.continuousAt.eventually_ne (by simp)
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [hP, hscale, hne] with ρ hp hr hne'
  obtain ⟨P, hpos, he⟩ := hp
  have hM : (M - E ρ) *ᵥ x = fun _ => 1 - ρ * m := by
    funext i
    rw [sub_mulVec, Pi.sub_apply]
    change (M *ᵥ x) i - (calibratedReciprocalDiag x ρ *ᵥ x) i = 1 - ρ * m
    rw [calibratedReciprocalDiag_mulVec hx.1]
    exact congrArg (fun t => t - ρ * m) ((allQ_op_mulVec_apply q D x i).trans (hx.2 i))
  have hJ : (J - E ρ) *ᵥ x = fun _ => 1 - ρ * m := by
    funext i
    rw [sub_mulVec, Pi.sub_apply]
    have hj : (J *ᵥ x) i = 1 := by
      change (∑ j, β * x j) = 1
      rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ hmass.ne'
    rw [hj]
    exact congrArg (fun t => 1 - t) (calibratedReciprocalDiag_mulVec hx.1 ρ i)
  have hrow := congrArg (fun A => A *ᵥ x) he
  change (P * (M - E ρ)) *ᵥ x = (J - E ρ) *ᵥ x at hrow
  rw [← mulVec_mulVec, hM, hJ] at hrow
  refine ⟨hr.le, P, ⟨fun i j => (hpos i j).le, ?_⟩, hpos, ?_⟩
  · intro i
    have hi := congrFun hrow i
    change (∑ j, P i j * (1 - ρ * m)) = 1 - ρ * m at hi
    rw [← Finset.sum_mul] at hi
    apply mul_right_cancel₀ hne'
    rw [hi, one_mul]
  · intro i j
    change (P * (M - E ρ) + E ρ) i j = J i j
    rw [he, sub_add_cancel]

/-- On a positive pair, weighted CH, mass at least one and feasibility of
the calibrated selector at level one are equivalent. The certificate is
available throughout a right neighborhood of zero whenever it exists. -/
theorem calibratedDiag_equivalence (hq : 2 ≤ q) (hx : PositiveBinaryEqualizer q D x)
    (hy : PositiveBinaryEqualizer q (binaryReverse D) y) :
    (WeightedBinaryCH q D ↔ 1 ≤ ∑ i, x i) ∧
    (WeightedBinaryCH q D ↔ ∃ ρ, HasCalibratedDiag q D x ρ 1) ∧
    (WeightedBinaryCH q D ↔ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), HasCalibratedDiag q D x ρ 1) := by
  have f (h : WeightedBinaryCH q D) : 1 ≤ ∑ i, x i := by
    obtain ⟨i, hi⟩ := h x fun i => (hx.1 i).le
    exact (hx.2 i).symm.le.trans hi
  have g (h : 1 ≤ ∑ i, x i) :
      ∀ᶠ ρ in 𝓝[>] (0 : ℝ), HasCalibratedDiag q D x ρ 1 := by
    have hb : 1 / (∑ i, x i) ≤ 1 := (div_le_one (zero_lt_one.trans_le h)).mpr h
    filter_upwards [calibratedDiag_exact hq hx hy, eventually_mem_nhdsWithin] with ρ he hr
    obtain ⟨hr', P, hs, _, heq⟩ := he
    exact ⟨hr, hr', P, hs, fun i j => (heq i j).le.trans hb⟩
  have k : (∃ ρ, HasCalibratedDiag q D x ρ 1) → WeightedBinaryCH q D := by
    rintro ⟨ρ, hc⟩
    exact calibratedDiag_weightedBinaryCH le_rfl hc
  exact ⟨⟨f, fun h => k (g h).exists⟩, ⟨fun h => (g (f h)).exists, k⟩,
    ⟨fun h => g (f h), fun h => k h.exists⟩⟩

end ReciprocalDiagonal

end DATG.Capstone

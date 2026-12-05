import checkpoints.shen_extension.Close72Final
import checkpoints.shen_extension.BankPriceRow

/-!
# The bank rule: the payment of order 72 with every parameter free

`Close72.no72_of_profiles` closes order `72` at `q = 8`, `r = 9`. Its count uses no property of
those numbers beyond three inequalities. This file states the count for a free order, cutoff,
radius and number of saver types.

Setting: `free : QFree D V q`, a radius `k` with `2k ≤ q`, level `|V| + 1` for the score
`2 |B_k|`. A *saver* is a row with `2 |B_k| ≤ |V|`.

* `Spec q a s t v`: `v` is a saver of type `t`: its layer `t + 1` is a bank of `q + 1` rows
  complete to its layer `t + 2` of `a` labels, and `|B_t(v)| = s t`.
* `bank_rule`: suppose the order is even, every saver has a type `t < T` with `2T ≤ q`, every
  saver is at most `δ` below the level, every row of a saver's bank is at least `σ` above the
  level, `T ≤ σ`, and `δ m < m (m - 1) + (q + 1)` for all `m`. Then there is no such digraph.
  (Classes are `(type, bank)`; a class of `m` savers has `m (m - 1)` gap incidences by
  `Close54.class_gap`; the `q + 1` bank rows pay one unit each; a row lies in at most one bank
  of each type by `RowBanks.banks_meet`.)
* `BillOK q δ`: the decidable form of the last inequality (`m ≤ δ + 1` suffices), and
  `bill_of_ok`.
* `no72_of_bank_rule`: order `72` as the instance `k = 4`, `T = 3`, `δ = 3`, `σ = 3`,
  `s t = 9 t + 1`.

The hypotheses `spec`, `deficit` and `price` are graph facts; on a given row they are supplied by
the profile theorems (`Profiles72` on `r = q + 1`) and the bank price (`BankPriceRow`).
-/

set_option linter.style.longLine false
namespace LeanCH.BR.BankRule
open Finset BRq2 BRq3
open DotTwoPassShellTransport (layer layer_subset)
open ShapeClimbRoot (mem_layer)
open ReachLedger (gap mem_gap)

variable {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}

/-- A saver of type `t`: layer `t + 1` is a bank of `q + 1` rows complete to layer `t + 2`, and
the ball of radius `t` has `s t` labels. -/
def Spec (D : CH.Digraph) (V : Finset ℕ) (q a : ℕ) (s : ℕ → ℕ) (t v : ℕ) : Prop :=
  BankPrice.Bank D V (layer D V (t + 1) v) (layer D V (t + 2) v) ∧
    (layer D V (t + 1) v).card = q + 1 ∧ (layer D V (t + 2) v).card = a ∧
    (ball D V v t).card = s t

open Classical in
/-- The type of a saver. -/
noncomputable def typ (D : CH.Digraph) (V : Finset ℕ) (q a T : ℕ) (s : ℕ → ℕ) (v : ℕ) :
    ℕ :=
  if h : ∃ t, t < T ∧ Spec D V q a s t v then h.choose else 0

theorem typ_spec {a T : ℕ} {s : ℕ → ℕ} {v : ℕ} (h : ∃ t, t < T ∧ Spec D V q a s t v) :
    typ D V q a T s v < T ∧ Spec D V q a s (typ D V q a T s v) v := by
  classical
  unfold typ
  rw [dite_eq_left h]
  exact h.choose_spec

/-- The class key: the type and the bank. -/
noncomputable def key (D : CH.Digraph) (V : Finset ℕ) (q a T : ℕ) (s : ℕ → ℕ) (v : ℕ) :
    ℕ × Finset ℕ :=
  (typ D V q a T s v, layer D V (typ D V q a T s v + 1) v)

/-- **The bank rule.** -/
theorem bank_rule {k a T δ σ : ℕ} {s : ℕ → ℕ} (free : QFree D V q) (hq : 2 ≤ q)
    (hk : 2 * k ≤ q) (hT : 2 * T ≤ q) (ne : V.Nonempty) (even : V.card % 2 = 0)
    (spec : ∀ v ∈ V, 2 * (ball D V v k).card ≤ V.card → ∃ t, t < T ∧ Spec D V q a s t v)
    (deficit : ∀ v ∈ V, V.card + 1 ≤ 2 * (ball D V v k).card + δ)
    (price : ∀ v ∈ V, ∀ t, Spec D V q a s t v → ∀ x ∈ layer D V (t + 1) v,
      V.card + 1 + σ ≤ 2 * (ball D V x k).card)
    (hσ : T ≤ σ) (bill : ∀ m, δ * m < m * (m - 1) + (q + 1)) : False := by
  classical
  set N := V.card with hN
  set R := V.filter (fun v => 2 * (ball D V v k).card ≤ N) with hR
  set P := V.filter (fun v => ¬ 2 * (ball D V v k).card ≤ N) with hP
  have RV : R ⊆ V := filter_subset _ _
  have sp : ∀ v ∈ R, typ D V q a T s v < T ∧ Spec D V q a s (typ D V q a T s v) v := fun v hv =>
    typ_spec (spec v (RV hv) (mem_filter.mp hv).2)
  -- the ledger at radii `(k, k)`
  have led := Close54.ledger_split (D := D) (V := V) (i := k) (i' := k) free (by omega)
  rw [← hN] at led
  have splitS := sum_filter_add_sum_filter_not V (fun v => 2 * (ball D V v k).card ≤ N)
    (fun v => (ball D V v k).card + (ball D V v k).card - (N + 1))
  have splitD := sum_filter_add_sum_filter_not V (fun v => 2 * (ball D V v k).card ≤ N)
    (fun v => (N + 1) - ((ball D V v k).card + (ball D V v k).card))
  rw [← hP, ← hR] at splitS splitD
  have zS : ∑ v ∈ R, ((ball D V v k).card + (ball D V v k).card - (N + 1)) = 0 :=
    sum_eq_zero (fun v hv => by have := (mem_filter.mp hv).2; omega)
  have zD : ∑ v ∈ P, ((N + 1) - ((ball D V v k).card + (ball D V v k).card)) = 0 :=
    sum_eq_zero (fun v hv => by have := (mem_filter.mp hv).2; omega)
  have capE : ∑ x ∈ P, (2 * (ball D V x k).card - (N + 1)) =
      ∑ v ∈ P, ((ball D V v k).card + (ball D V v k).card - (N + 1)) :=
    sum_congr rfl (fun v _ => by omega)
  have dfcE : ∑ v ∈ R, ((N + 1) - 2 * (ball D V v k).card) =
      ∑ v ∈ R, ((N + 1) - ((ball D V v k).card + (ball D V v k).card)) :=
    sum_congr rfl (fun v _ => by omega)
  have tot : ∑ x ∈ P, (2 * (ball D V x k).card - (N + 1)) + ∑ v ∈ V, (gap D V k k v).card =
      ∑ v ∈ R, ((N + 1) - 2 * (ball D V v k).card) := by omega
  -- a saver exists: otherwise every row is strictly above the (odd) level
  have Rne : R.Nonempty := by
    by_contra e
    rw [not_nonempty_iff_eq_empty] at e
    obtain ⟨v, hv⟩ := ne
    have vP : v ∈ P := by
      by_contra nP
      have : v ∈ R := mem_filter.mpr ⟨hv, by
        by_contra h
        exact nP (mem_filter.mpr ⟨hv, h⟩)⟩
      rw [e] at this
      simp at this
    have one := single_le_sum (f := fun x => 2 * (ball D V x k).card - (N + 1))
      (fun _ _ => Nat.zero_le _) vP
    have := (mem_filter.mp vP).2
    rw [e, sum_empty] at tot
    omega
  refine Close54.payment (R := R) (P := P) (key D V q a T s)
    (fun v => (N + 1) - 2 * (ball D V v k).card)
    (fun x => 2 * (ball D V x k).card - (N + 1))
    (fun K => ∑ w ∈ R.filter (fun v => key D V q a T s v = K),
      ((R.filter (fun v => key D V q a T s v = K)).filter (fun x => x ∈ gap D V k k w)).card)
    (fun _ => 1) (fun K => K.2) (∑ v ∈ V, (gap D V k k v).card) ?_ ?_ ?_ ?_ Rne tot.le
  · -- pair credit
    calc ∑ K ∈ R.image (key D V q a T s), ∑ w ∈ R.filter (fun v => key D V q a T s v = K),
          ((R.filter (fun v => key D V q a T s v = K)).filter (fun x => x ∈ gap D V k k w)).card
        ≤ ∑ K ∈ R.image (key D V q a T s), ∑ w ∈ R.filter (fun v => key D V q a T s v = K),
            (gap D V k k w).card :=
          sum_le_sum (fun K _ => sum_le_sum (fun w _ => card_le_card
            (fun x hx => (mem_filter.mp hx).2)))
      _ = ∑ w ∈ R, (gap D V k k w).card :=
          sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem _ hv) _
      _ ≤ ∑ v ∈ V, (gap D V k k v).card := sum_le_sum_of_subset RV
  · -- each class
    intro K hK
    obtain ⟨u, uR, rfl⟩ := mem_image.mp hK
    obtain ⟨tu, su⟩ := sp u uR
    set C := R.filter (fun v => key D V q a T s v = key D V q a T s u) with hC
    have mem : ∀ v ∈ C, v ∈ R ∧ typ D V q a T s v = typ D V q a T s u ∧
        layer D V (typ D V q a T s u + 1) v = layer D V (typ D V q a T s u + 1) u := by
      intro v hv
      obtain ⟨vR, kv⟩ := mem_filter.mp hv
      unfold key at kv
      obtain ⟨e1, e2⟩ := Prod.mk.inj kv
      rw [e1] at e2
      exact ⟨vR, e1, e2⟩
    have cg := Close54.class_gap (j := typ D V q a T s u + 1) (i := k) (i' := k)
      (s := s (typ D V q a T s u)) (Λ := layer D V (typ D V q a T s u + 1) u) (K₁ := C) (K₂ := ∅)
      free (by omega) (by omega) (by omega) (by omega)
      (fun v hv => RV (mem v hv).1) (empty_subset _) (disjoint_empty_right _)
      (fun v hv => (mem v hv).2.2) (fun v hv => absurd hv (notMem_empty v))
      (fun v hv => by
        rw [Nat.add_sub_cancel, ← (mem v hv).2.1]
        exact (sp v (mem v hv).1).2.2.2.2)
      (fun v hv => absurd hv (notMem_empty v))
    rw [union_empty, card_empty, mul_zero, add_zero] at cg
    have dle : ∑ v ∈ C, ((N + 1) - 2 * (ball D V v k).card) ≤ C.card * δ := by
      calc ∑ v ∈ C, ((N + 1) - 2 * (ball D V v k).card) ≤ ∑ _v ∈ C, δ :=
            sum_le_sum (fun v hv => by have := deficit v (RV (mem v hv).1); omega)
        _ = C.card * δ := by rw [sum_const, smul_eq_mul]
    have cq : (key D V q a T s u).2.card = q + 1 := su.2.1
    have bl := bill C.card
    show ∑ v ∈ C, ((N + 1) - 2 * (ball D V v k).card) <
      ∑ w ∈ C, (C.filter (fun x => x ∈ gap D V k k w)).card + 1 * (key D V q a T s u).2.card
    rw [cq]
    have e : C.card * δ = δ * C.card := Nat.mul_comm _ _
    omega
  · -- the payers are bank rows, above the level
    intro K hK x hx
    obtain ⟨u, uR, rfl⟩ := mem_image.mp hK
    obtain ⟨-, su⟩ := sp u uR
    have hx' : x ∈ layer D V (typ D V q a T s u + 1) u := hx
    have pr := price u (RV uR) _ su x hx'
    exact mem_filter.mpr ⟨su.1.KV hx', by omega⟩
  · -- capacities: one bank of each type
    intro x hx
    show ∑ K ∈ (R.image (key D V q a T s)).filter (fun K => x ∈ K.2), 1 ≤
      2 * (ball D V x k).card - (N + 1)
    rw [sum_const, smul_eq_mul, mul_one]
    have mem : ∀ K ∈ (R.image (key D V q a T s)).filter (fun K => x ∈ K.2),
        ∃ u ∈ R, K = key D V q a T s u := fun K hK => by
      obtain ⟨u, uR, rfl⟩ := mem_image.mp (mem_filter.mp hK).1
      exact ⟨u, uR, rfl⟩
    rcases ((R.image (key D V q a T s)).filter (fun K => x ∈ K.2)).eq_empty_or_nonempty with e | ne'
    · rw [e, card_empty]
      exact Nat.zero_le _
    obtain ⟨K0, hK0⟩ := ne'
    obtain ⟨u0, u0R, rfl⟩ := mem K0 hK0
    have xin : x ∈ layer D V (typ D V q a T s u0 + 1) u0 := (mem_filter.mp hK0).2
    have pr := price u0 (RV u0R) _ (sp u0 u0R).2 x xin
    have inj : Set.InjOn Prod.fst
        (↑((R.image (key D V q a T s)).filter (fun K => x ∈ K.2)) : Set (ℕ × Finset ℕ)) := by
      intro K hK K' hK' e
      rw [mem_coe] at hK hK'
      obtain ⟨u, uR, rfl⟩ := mem K hK
      obtain ⟨u', uR', rfl⟩ := mem K' hK'
      have xu : x ∈ layer D V (typ D V q a T s u + 1) u := (mem_filter.mp hK).2
      have xu' : x ∈ layer D V (typ D V q a T s u' + 1) u' := (mem_filter.mp hK').2
      have et : typ D V q a T s u = typ D V q a T s u' := e
      obtain ⟨-, su⟩ := sp u uR
      obtain ⟨-, su'⟩ := sp u' uR'
      have eq := RowBanks.banks_meet (q := q) free hq su.1.KV su'.1.KV su.2.1 su'.2.1
        su.1.one su'.1.one su.1.keep su'.1.keep su.1.full su'.1.full xu xu'
      exact Prod.ext et eq
    have sub : ((R.image (key D V q a T s)).filter (fun K => x ∈ K.2)).image Prod.fst ⊆
        range T := by
      intro i hi
      obtain ⟨K, hK, rfl⟩ := mem_image.mp hi
      obtain ⟨u, uR, rfl⟩ := mem K hK
      exact mem_range.mpr (sp u uR).1
    have c3 := card_le_card sub
    rw [card_image_of_injOn inj, card_range] at c3
    omega

/-- The decidable form of the bill inequality: it is enough to check `m ≤ δ + 1`. -/
def BillOK (q δ : ℕ) : Prop := ∀ m ∈ range (δ + 2), δ * m < m * (m - 1) + (q + 1)

instance {q δ : ℕ} : Decidable (BillOK q δ) := by unfold BillOK; infer_instance

theorem bill_of_ok {q δ : ℕ} (ok : BillOK q δ) (m : ℕ) : δ * m < m * (m - 1) + (q + 1) := by
  by_cases hm : m ∈ range (δ + 2)
  · exact ok m hm
  · have big : δ + 2 ≤ m := by
      have := mem_range.not.mp hm
      omega
    have : δ * m ≤ m * (m - 1) := by
      rw [Nat.mul_comm δ m]
      exact Nat.mul_le_mul_left m (by omega)
    omega

/-- **Order 72 as an instance of the bank rule** (`k = 4`, `T = 3`, `δ = 3`, `σ = 3`). -/
theorem no72_of_bank_rule (free : QFree D V 8) (reg : ∀ v ∈ V, (outN D V v).card = 9)
    (n : V.card = 72) : False := by
  have pr := Close72Final.profiles free reg
  have ne : V.Nonempty := card_pos.mp (by omega)
  refine bank_rule (k := 4) (a := 8) (T := 3) (δ := 3) (σ := 3) (s := fun t => 9 * t + 1) free
    (by norm_num) (by norm_num) (by norm_num) ne (by rw [n]) ?_ ?_ ?_ le_rfl
    (bill_of_ok (by decide))
  · intro v hv low
    obtain ⟨t, t2, sp⟩ := Close72.saver free reg pr hv (by rw [n] at low; omega)
    exact ⟨t, by omega, sp.1, sp.2.1, sp.2.2.1, sp.2.2.2.1⟩
  · intro v hv
    by_cases low : (ball D V v 4).card ≤ 36
    · obtain ⟨t, -, sp⟩ := Close72.saver free reg pr hv low
      have := sp.2.2.2.2
      omega
    · omega
  · intro v hv t sp x hx
    have := BankPrice.b1_bank free reg sp.1 sp.2.2.1 hx
    omega

#print axioms bank_rule
#print axioms bill_of_ok
#print axioms no72_of_bank_rule
end LeanCH.BR.BankRule

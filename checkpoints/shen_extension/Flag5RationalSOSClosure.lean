import checkpoints.shen_extension.Flag4RationalSOSClosure

/-!
# Exact Rational 5-Vertex Flag Algebra SOS Certificates (`Flag5RationalSOSClosure.lean`, Module #41)

Zero-`sorry`, zero-`native_decide`, `autoImplicit = false` Lean 4.35.0 formalization of all 7
polished exact rational 5-vertex Flag Algebra Sum-of-Squares certificates for `QFree 3` and
`QFree 4` `OutEq s` digraphs on BOTH Factor 3a (`|V| = q * (s - 1) + 2`) and Factor 2
`MissedParent` (`|V| = q * (s - 1) + 3`):

1. **`q = 3` (`QFree 3`, `OutEq s`, `5 ≤ |V|`):**
   - `flag5_q3_eAR`: `9 * totalEAR ≤ (41/200 + C / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)` (`≤ 0.205`)
   - `flag5_q3_var`: `9 * totalInPair - |V|*(|V|-1)*(|V|-2) ≤ (2/25 + C / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)` (`≤ 0.080`)
   - `flag5_q3_e3sum`: `3 * totalIndep3 ≤ (21/100 + C / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)` (`≤ 0.210`)
   - `flag5_q3_c4opp`: `20 * totalC4OppCov ≤ (|V| - 4) * totalC4 + C * |V|*(|V|-1)*(|V|-2)*(|V|-3)` (`≤ 5%` opposite-cover cap)
   - `flag5_q3_p2bad`: `50 * totalP2BadYY ≤ (|V| - 3) * (|V| - 4) * totalP2 + C * |V|*(|V|-1)*(|V|-2)*(|V|-3)` (`≤ 2%` bad-`YY` arc cap)
2. **`q = 4` (`QFree 4`, `OutEq s`, `5 ≤ |V|`):**
   - `flag5_q4_eAR`: `16 * totalEAR ≤ (7/20 + C / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)` (`≤ 0.350`)
   - `flag5_q4_var`: `16 * totalInPair - |V|*(|V|-1)*(|V|-2) ≤ (13/50 + C / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)` (`≤ 0.260`)
3. **Factor 2 `MissedParent` (`|V| = q * (s - 1) + 3`) corollaries:**
   - All 7 certificates transfer directly via the same unified `gap`-parameterized SOS master!
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace LeanCH.BR.Closure.Flag5RationalSOSClosure

noncomputable section

open Finset BRq2 BRq3 BR45 Flag4RationalSOSClosure
open scoped Classical

/-! ### Section 1: Public 5-Vertex `C_4` and `P_2` Block Observables -/

/-- Ordered induced directed `4`-cycles `(a → b → c → d → a, a ⊥ c, b ⊥ d)` in `(D, V)`. -/
def totalC4 (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
    if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
       D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true then 1 else 0

/-- Ordered 5-tuples `(a, b, c, d, e)` where `(a, b, c, d)` is an induced `C_4` and `e` covers
an opposite pair (`(e → a ∧ e → c) ∨ (e → b ∧ e → d)`). -/
def totalC4OppCov (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
    ∑ e ∈ (((V.erase a).erase b).erase c).erase d,
      if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
         D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
         ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)) then 1 else 0

/-- `P_2`-anchored 4-block classifier around `(a → b → c, a ⊥ c)`:
`0 = B_0`, `1 = B_1`, `2 = B_2`, `3 = B_3`, `4 = X`. -/
def p2Block (D : CH.Digraph) (a b c x : ℕ) : ℕ :=
  if D x b = true ∧ D x c ≠ true ∧ D c x ≠ true then 0
  else if D a x = true ∧ D x c = true then 1
  else if D b x = true ∧ D a x ≠ true ∧ D x a ≠ true then 2
  else if D c x = true ∧ D x a = true then 3
  else 4

/-- Ordered induced `P_2` triples `(a → b → c, a ⊥ c)` in `(D, V)`. -/
def totalP2 (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
    if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true then 1 else 0

/-- Ordered 5-tuples `(a, b, c, d, e)` where `(a, b, c)` is an induced `P_2`, `d ∈ B_i`, `e ∈ B_j`
(`i, j < 4`), `d → e`, and `(j + 4 - i) % 4 ∈ {2, 3}` (backward or diagonal `Y → Y` arc). -/
def totalP2BadYY (D : CH.Digraph) (V : Finset ℕ) : ℕ :=
  ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
    ∑ e ∈ (((V.erase a).erase b).erase c).erase d,
      if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
         p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
         ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
          (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3) then 1 else 0

/-! ### Section 2: `sum5Z` 5-Tuple Engine & `S_5` Invariance -/

private def sum5Z (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) : ℤ :=
  ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
    ∑ d ∈ ((V.erase a).erase b).erase c,
      ∑ e ∈ (((V.erase a).erase b).erase c).erase d, F a b c d e

private def fall5 (n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * ((n : ℤ) - 4)

private def fall4 (n : ℕ) : ℤ :=
  (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3)

private theorem sum5Z_add (V : Finset ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c d e => F a b c d e + G a b c d e) = sum5Z V F + sum5Z V G := by
  simp only [sum5Z, Finset.sum_add_distrib]

private theorem sum5Z_sub (V : Finset ℕ) (F G : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c d e => F a b c d e - G a b c d e) = sum5Z V F - sum5Z V G := by
  simp only [sum5Z, Finset.sum_sub_distrib]

private theorem sum5Z_nonneg (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (h : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c,
      ∀ e ∈ (((V.erase a).erase b).erase c).erase d, 0 ≤ F a b c d e) :
    0 ≤ sum5Z V F :=
  Finset.sum_nonneg fun a ha => Finset.sum_nonneg fun b hb => Finset.sum_nonneg fun c hc =>
    Finset.sum_nonneg fun d hd => Finset.sum_nonneg fun e he => h a ha b hb c hc d hd e he

private theorem sum5Z_const (V : Finset ℕ) (hn : 5 ≤ V.card) (k : ℤ) :
    sum5Z V (fun _ _ _ _ _ => k) = fall5 V.card * k := by
  unfold sum5Z fall5
  have h5 : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c,
      ∑ _e ∈ (((V.erase a).erase b).erase c).erase d, k = ((V.card : ℤ) - 4) * k := by
    intro a ha b hb c hc d hd
    rw [Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have : ((V.card - 1 - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 4 := by omega
    rw [this]
  have h4 : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∑ d ∈ ((V.erase a).erase b).erase c,
        ∑ _e ∈ (((V.erase a).erase b).erase c).erase d, k =
      ((V.card : ℤ) - 3) * (((V.card : ℤ) - 4) * k) := by
    intro a ha b hb c hc
    rw [Finset.sum_congr rfl (h5 a ha b hb c hc), Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have : ((V.card - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
    rw [this]
  have h3 : ∀ a ∈ V, ∀ b ∈ V.erase a,
      ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
        ∑ _e ∈ (((V.erase a).erase b).erase c).erase d, k =
      ((V.card : ℤ) - 2) * (((V.card : ℤ) - 3) * (((V.card : ℤ) - 4) * k)) := by
    intro a ha b hb
    rw [Finset.sum_congr rfl (h4 a ha b hb), Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have : ((V.card - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
    rw [this]
  have h2 : ∀ a ∈ V,
      ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
        ∑ _e ∈ (((V.erase a).erase b).erase c).erase d, k =
      ((V.card : ℤ) - 1) * (((V.card : ℤ) - 2) * (((V.card : ℤ) - 3) * (((V.card : ℤ) - 4) * k))) := by
    intro a ha
    rw [Finset.sum_congr rfl (h3 a ha), Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha]
    have : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
    rw [this]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring

private theorem sum_pair_swap (S : Finset ℕ) (f : ℕ → ℕ → ℤ) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, f x y) = ∑ x ∈ S, ∑ y ∈ S.erase x, f y x := by
  have h1 : ∀ x ∈ S, (∑ y ∈ S.erase x, f x y) = ∑ y ∈ S, if y = x then 0 else f x y := by
    intro x _
    have hflt : S.filter (fun y => y ≠ x) = S.erase x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hite : ∀ y ∈ S, (if y = x then (0 : ℤ) else f x y) = if y ≠ x then f x y else 0 := by
      intro y _; by_cases h : y = x <;> simp [h]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, hflt]
  have h2 : ∀ x ∈ S, (∑ y ∈ S.erase x, f y x) = ∑ y ∈ S, if y = x then 0 else f y x := by
    intro x _
    have hflt : S.filter (fun y => y ≠ x) = S.erase x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
    have hite : ∀ y ∈ S, (if y = x then (0 : ℤ) else f y x) = if y ≠ x then f y x else 0 := by
      intro y _; by_cases h : y = x <;> simp [h]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter, hflt]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x = y
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem sum5Z_swap01 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c d e => F b a c d e) = sum5Z V F := by
  unfold sum5Z
  rw [sum_pair_swap V (fun a b => ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
    ∑ e ∈ (((V.erase a).erase b).erase c).erase d, F b a c d e)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.erase_right_comm]

private theorem sum5Z_swap12 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c d e => F a c b d e) = sum5Z V F := by
  unfold sum5Z
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_pair_swap (V.erase a) (fun b c => ∑ d ∈ ((V.erase a).erase b).erase c,
    ∑ e ∈ (((V.erase a).erase b).erase c).erase d, F a c b d e)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.erase_right_comm]

private theorem sum5Z_swap23 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c d e => F a b d c e) = sum5Z V F := by
  unfold sum5Z
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [sum_pair_swap ((V.erase a).erase b) (fun c d =>
    ∑ e ∈ (((V.erase a).erase b).erase c).erase d, F a b d c e)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.erase_right_comm]

private theorem sum5Z_swap34 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c d e => F a b c e d) = sum5Z V F := by
  unfold sum5Z
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => ?_
  exact sum_pair_swap (((V.erase a).erase b).erase c) (fun d e => F a b c e d)

/-! ### Section 3: Permutations `S_4` & `S_5` via 4 Adjacent Swaps (Zero `120 × 120` Table) -/

private def br {α : Type} (c : Bool) (t f : α) : α := match c with | true => t | false => f
private def brN (c : Bool) (t f : Nat) : Nat := match c with | true => t | false => f
private def getPack (base row idx : Nat) : Nat := Nat.mod (Nat.div row (Nat.pow base idx)) base

private def allRange (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => match f k with | true => allRange k f | false => false

private def allRange2 (m n : Nat) (f : Nat → Nat → Bool) : Bool :=
  allRange m (fun i => allRange n (fun j => f i j))

private def allRange3 (a b c : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  allRange a (fun i => allRange2 b c (fun j k => f i j k))

private theorem allRange_spec {n : Nat} {f : Nat → Bool} (h : allRange n f = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ k ih =>
    unfold allRange at h
    cases hf : f k
    · rw [hf] at h; cases h
    · rw [hf] at h
      intro m hm
      by_cases hmk : m = k
      · subst hmk; exact hf
      · exact ih h m (by omega)

private theorem allRange2_spec {m n : Nat} {f : Nat → Nat → Bool} (h : allRange2 m n f = true) :
    ∀ i j, i < m → j < n → f i j = true := fun i j hi hj =>
  allRange_spec (allRange_spec h i hi) j hj

private theorem allRange3_spec {a b c : Nat} {f : Nat → Nat → Nat → Bool} (h : allRange3 a b c f = true) :
    ∀ i j k, i < a → j < b → k < c → f i j k = true := fun i j k hi hj hk =>
  allRange2_spec (allRange_spec h i hi) j k hj hk

private theorem ite_eq_left' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : P) :
    (if P then a else b) = a := by
  split_ifs; rfl

private theorem ite_eq_right' {P : Prop} [Decidable P] {α : Type*} {a b : α} (h : ¬P) :
    (if P then a else b) = b := by
  split_ifs; rfl

private def p5RowN (i : Nat) : Nat :=
  getPack 32768 (brN (Nat.ble (Nat.div i 30) 1) (brN (Nat.ble (Nat.div i 30) 0) 885960162108759114247559566150787686929653388577163217850411398732103220912428778962952195056677745057318465610578097121048802074314376 159917217708351947406852893862375012901461419549381433793098495369267817192986236870986315760638134132171714462015387911661500261516817) (brN (Nat.ble (Nat.div i 30) 2) 69838749045088639481417716109086004147860494539856992632134219366457750320689233362941279046768131292631147233013846623483680181273114 59280100551439933456147485052760755137829785233928232390193140589423443458508970395174523856864091616761222135860267439039150436753955)) (Nat.mod i 30)
private def p5Tab (p : Fin 120) (k : Fin 5) : Fin 5 := ⟨getPack 8 (p5RowN p.1) k.1 % 5, Nat.mod_lt _ (by omega)⟩

private def embedP4N (i : Nat) : Nat :=
  getPack 128 253310884524927261814682430678013870493138155569408 i
private def embedP4 (p4 : Fin 24) : Fin 120 := ⟨embedP4N p4.1 % 120, Nat.mod_lt _ (by omega)⟩

private def mulSwap01N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 229328636046734958833818306813316527933010217674153768187557339524394782169217010840 1116542955749765148333305250283331234438693975844084563521263143001704853641103706256) 1805115206254134079156565589148499911741261380783196964098203764846461694919857874378) (Nat.mod i 40)
private def mulSwap01 (r : Fin 120) : Fin 120 := ⟨mulSwap01N r.1 % 120, Nat.mod_lt _ (by omega)⟩

private def mulSwap12N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 963565697675356969889992885770236844563486076489863128329183876338152773316356735878 1300084496590589754842023365824772530430244552777316656250212055578765874280239505600) 1789586126360284964965371365321616054536470190555450749337177773408012979279259642838) (Nat.mod i 40)
private def mulSwap12 (r : Fin 120) : Fin 120 := ⟨mulSwap12N r.1 % 120, Nat.mod_lt _ (by omega)⟩

private def mulSwap23N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 504667534841279763593865297115148464565319658467608918160535876472404532523935203714 841192854070586644903549931192619271639946266626065534311779420263103691533224432034) 1728395970205213301285012017193230555232450711187125073112561398100600035229559594168) (Nat.mod i 40)
private def mulSwap23 (r : Fin 120) : Fin 120 := ⟨mulSwap23N r.1 % 120, Nat.mod_lt _ (by omega)⟩

private def mulSwap34N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 688226799108763260215920755085097630754888838341277922171922887711747411972127260673 1575429915699208639401647029537915045819236841446068469261312612967070701556419073966) 1453057072094438310594109271741517272598052954698062051994761890966542551839621690600) (Nat.mod i 40)
private def mulSwap34 (r : Fin 120) : Fin 120 := ⟨mulSwap34N r.1 % 120, Nat.mod_lt _ (by omega)⟩

private def vec5 (a b c d e : ℕ) : Fin 5 → ℕ
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d
  | ⟨4, _⟩ => e

private def applyP5 (p : Fin 120) (a b c d e : ℕ) (k : Fin 5) : ℕ :=
  vec5 a b c d e (p5Tab p k)

private def symm120 (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b c d e : ℕ) : ℤ :=
  ∑ p : Fin 120, F (applyP5 p a b c d e 0) (applyP5 p a b c d e 1)
    (applyP5 p a b c d e 2) (applyP5 p a b c d e 3) (applyP5 p a b c d e 4)

private theorem sum5Z_perm (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (p : Fin 120) :
    sum5Z V (fun a b c d e =>
      F (applyP5 p a b c d e 0) (applyP5 p a b c d e 1)
        (applyP5 p a b c d e 2) (applyP5 p a b c d e 3) (applyP5 p a b c d e 4)) = sum5Z V F := by
  fin_cases p
  · rfl
  · change sum5Z V (fun a b c d e => F a b c e d) = sum5Z V F; rw [sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F a b d c e) = sum5Z V F; rw [sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a b d e c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F a b e c d) = sum5Z V F; rw [sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a b e d c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a c b d e) = sum5Z V F; rw [sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a c b e d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F a c d b e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a c d e b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F a c e b d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a c e d b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a d b c e) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a d b e c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a d c b e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a d c e b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a d e b c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a d e c b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F a e b c d) = sum5Z V F; rw [sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a e b d c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a e c b d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a e c d b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a e d b c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F a e d c b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b a c d e) = sum5Z V F; rw [sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F b a c e d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F b a d c e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b a d e c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F b a e c d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b a e d c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b c a d e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b c a e d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F b c d a e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b c d e a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34]
  · change sum5Z V (fun a b c d e => F b c e a d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b c e d a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b d a c e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b d a e c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b d c a e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b d c e a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b d e a c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b d e c a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F b e a c d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b e a d c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b e c a d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b e c d a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b e d a c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F b e d c a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c a b d e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c a b e d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c a d b e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c a d e b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c a e b d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F c a e d b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F c b a d e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c b a e d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c b d a e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c b d e a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F c b e a d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F c b e d a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F c d a b e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c d a e b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c d b a e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c d b e a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c d e a b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F c d e b a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23]
  · change sum5Z V (fun a b c d e => F c e a b d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c e a d b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c e b a d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c e b d a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c e d a b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F c e d b a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F d a b c e) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d a b e c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d a c b e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d a c e b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d a e b c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d a e c b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d b a c e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d b a e c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d b c a e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d b c e a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d b e a c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d b e c a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d c a b e) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d c a e b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d c b a e) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d c b e a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d c e a b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d c e b a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F d e a b c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F d e a c b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F d e b a c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F d e b c a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F d e c a b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F d e c b a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12]
  · change sum5Z V (fun a b c d e => F e a b c d) = sum5Z V F; rw [sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e a b d c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e a c b d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e a c d b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e a d b c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e a d c b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e b a c d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e b a d c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e b c a d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e b c d a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e b d a c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e b d c a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e c a b d) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e c a d b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e c b a d) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e c b d a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e c d a b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e c d b a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e d a b c) = sum5Z V F; rw [sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e d a c b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e d b a c) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e d b c a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e d c a b) = sum5Z V F; rw [sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]
  · change sum5Z V (fun a b c d e => F e d c b a) = sum5Z V F; rw [sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap34, sum5Z_swap01, sum5Z_swap12, sum5Z_swap23, sum5Z_swap01, sum5Z_swap12, sum5Z_swap01]

private def swap01F (i : Fin 5) : Fin 5 := match i.1 with | 0 => 1 | 1 => 0 | _ => i
private def swap12F (i : Fin 5) : Fin 5 := match i.1 with | 1 => 2 | 2 => 1 | _ => i
private def swap23F (i : Fin 5) : Fin 5 := match i.1 with | 2 => 3 | 3 => 2 | _ => i
private def swap34F (i : Fin 5) : Fin 5 := match i.1 with | 3 => 4 | 4 => 3 | _ => i

private theorem mulSwap01_invol (r : Fin 120) : mulSwap01 (mulSwap01 r) = r := by decide +kernel +revert
private theorem mulSwap12_invol (r : Fin 120) : mulSwap12 (mulSwap12 r) = r := by decide +kernel +revert
private theorem mulSwap23_invol (r : Fin 120) : mulSwap23 (mulSwap23 r) = r := by decide +kernel +revert
private theorem mulSwap34_invol (r : Fin 120) : mulSwap34 (mulSwap34 r) = r := by decide +kernel +revert

private theorem p5Tab_mulSwap01 (r : Fin 120) (k : Fin 5) : p5Tab (mulSwap01 r) k = swap01F (p5Tab r k) := by decide +kernel +revert
private theorem p5Tab_mulSwap12 (r : Fin 120) (k : Fin 5) : p5Tab (mulSwap12 r) k = swap12F (p5Tab r k) := by decide +kernel +revert
private theorem p5Tab_mulSwap23 (r : Fin 120) (k : Fin 5) : p5Tab (mulSwap23 r) k = swap23F (p5Tab r k) := by decide +kernel +revert
private theorem p5Tab_mulSwap34 (r : Fin 120) (k : Fin 5) : p5Tab (mulSwap34 r) k = swap34F (p5Tab r k) := by decide +kernel +revert

private theorem symm120_swap01 (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b c d e : ℕ) :
    symm120 F b a c d e = symm120 F a b c d e := by
  unfold symm120
  refine Finset.sum_bij (fun r _ => mulSwap01 r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ _ r₂ _ h; have h1 := congrArg mulSwap01 h; simpa only [mulSwap01_invol] using h1
  · intro r _; exact ⟨mulSwap01 r, Finset.mem_univ _, mulSwap01_invol r⟩
  · intro r _
    have hk : ∀ k : Fin 5, applyP5 r b a c d e k = applyP5 (mulSwap01 r) a b c d e k := fun k => by
      unfold applyP5; rw [p5Tab_mulSwap01]; rcases p5Tab r k with ⟨i, hi⟩; interval_cases i <;> rfl
    rw [hk 0, hk 1, hk 2, hk 3, hk 4]

private theorem symm120_swap12 (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b c d e : ℕ) :
    symm120 F a c b d e = symm120 F a b c d e := by
  unfold symm120
  refine Finset.sum_bij (fun r _ => mulSwap12 r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ _ r₂ _ h; have h1 := congrArg mulSwap12 h; simpa only [mulSwap12_invol] using h1
  · intro r _; exact ⟨mulSwap12 r, Finset.mem_univ _, mulSwap12_invol r⟩
  · intro r _
    have hk : ∀ k : Fin 5, applyP5 r a c b d e k = applyP5 (mulSwap12 r) a b c d e k := fun k => by
      unfold applyP5; rw [p5Tab_mulSwap12]; rcases p5Tab r k with ⟨i, hi⟩; interval_cases i <;> rfl
    rw [hk 0, hk 1, hk 2, hk 3, hk 4]

private theorem symm120_swap23 (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b c d e : ℕ) :
    symm120 F a b d c e = symm120 F a b c d e := by
  unfold symm120
  refine Finset.sum_bij (fun r _ => mulSwap23 r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ _ r₂ _ h; have h1 := congrArg mulSwap23 h; simpa only [mulSwap23_invol] using h1
  · intro r _; exact ⟨mulSwap23 r, Finset.mem_univ _, mulSwap23_invol r⟩
  · intro r _
    have hk : ∀ k : Fin 5, applyP5 r a b d c e k = applyP5 (mulSwap23 r) a b c d e k := fun k => by
      unfold applyP5; rw [p5Tab_mulSwap23]; rcases p5Tab r k with ⟨i, hi⟩; interval_cases i <;> rfl
    rw [hk 0, hk 1, hk 2, hk 3, hk 4]

private theorem symm120_swap34 (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (a b c d e : ℕ) :
    symm120 F a b c e d = symm120 F a b c d e := by
  unfold symm120
  refine Finset.sum_bij (fun r _ => mulSwap34 r) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro r₁ _ r₂ _ h; have h1 := congrArg mulSwap34 h; simpa only [mulSwap34_invol] using h1
  · intro r _; exact ⟨mulSwap34 r, Finset.mem_univ _, mulSwap34_invol r⟩
  · intro r _
    have hk : ∀ k : Fin 5, applyP5 r a b c e d k = applyP5 (mulSwap34 r) a b c d e k := fun k => by
      unfold applyP5; rw [p5Tab_mulSwap34]; rcases p5Tab r k with ⟨i, hi⟩; interval_cases i <;> rfl
    rw [hk 0, hk 1, hk 2, hk 3, hk 4]

private theorem symm120_applyP5 (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) (p : Fin 120) (a b c d e : ℕ) :
    symm120 F (applyP5 p a b c d e 0) (applyP5 p a b c d e 1)
      (applyP5 p a b c d e 2) (applyP5 p a b c d e 3) (applyP5 p a b c d e 4) =
    symm120 F a b c d e := by
  fin_cases p
  · rfl
  · change symm120 F a b c e d = symm120 F a b c d e; rw [symm120_swap34]
  · change symm120 F a b d c e = symm120 F a b c d e; rw [symm120_swap23]
  · change symm120 F a b d e c = symm120 F a b c d e; rw [symm120_swap34, symm120_swap23]
  · change symm120 F a b e c d = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34]
  · change symm120 F a b e d c = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap23]
  · change symm120 F a c b d e = symm120 F a b c d e; rw [symm120_swap12]
  · change symm120 F a c b e d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34]
  · change symm120 F a c d b e = symm120 F a b c d e; rw [symm120_swap23, symm120_swap12]
  · change symm120 F a c d e b = symm120 F a b c d e; rw [symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F a c e b d = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12]
  · change symm120 F a c e d b = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F a d b c e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23]
  · change symm120 F a d b e c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap23]
  · change symm120 F a d c b e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F a d c e b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F a d e b c = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23]
  · change symm120 F a d e c b = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F a e b c d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34]
  · change symm120 F a e b d c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap23]
  · change symm120 F a e c b d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12]
  · change symm120 F a e c d b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F a e d b c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23]
  · change symm120 F a e d c b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F b a c d e = symm120 F a b c d e; rw [symm120_swap01]
  · change symm120 F b a c e d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap34]
  · change symm120 F b a d c e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23]
  · change symm120 F b a d e c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap34, symm120_swap23]
  · change symm120 F b a e c d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34]
  · change symm120 F b a e d c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap23]
  · change symm120 F b c a d e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap01]
  · change symm120 F b c a e d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap01]
  · change symm120 F b c d a e = symm120 F a b c d e; rw [symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b c d e a = symm120 F a b c d e; rw [symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b c e a d = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap01]
  · change symm120 F b c e d a = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b d a c e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F b d a e c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap01, symm120_swap23]
  · change symm120 F b d c a e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b d c e a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b d e a c = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F b d e c a = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b e a c d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01]
  · change symm120 F b e a d c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap23]
  · change symm120 F b e c a d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap01]
  · change symm120 F b e c d a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F b e d a c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F b e d c a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F c a b d e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12]
  · change symm120 F c a b e d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34]
  · change symm120 F c a d b e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap12]
  · change symm120 F c a d e b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F c a e b d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12]
  · change symm120 F c a e d b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F c b a d e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F c b a e d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap01]
  · change symm120 F c b d a e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F c b d e a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F c b e a d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap01]
  · change symm120 F c b e d a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F c d a b e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F c d a e b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12]
  · change symm120 F c d b a e = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F c d b e a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F c d e a b = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F c d e b a = symm120 F a b c d e; rw [symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F c e a b d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12]
  · change symm120 F c e a d b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12]
  · change symm120 F c e b a d = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F c e b d a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F c e d a b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F c e d b a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F d a b c e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23]
  · change symm120 F d a b e c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap23]
  · change symm120 F d a c b e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F d a c e b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F d a e b c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23]
  · change symm120 F d a e c b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F d b a c e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F d b a e c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap01, symm120_swap23]
  · change symm120 F d b c a e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F d b c e a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F d b e a c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F d b e c a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F d c a b e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F d c a e b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12]
  · change symm120 F d c b a e = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F d c b e a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F d c e a b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F d c e b a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F d e a b c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23]
  · change symm120 F d e a c b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F d e b a c = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F d e b c a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F d e c a b = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F d e c b a = symm120 F a b c d e; rw [symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F e a b c d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34]
  · change symm120 F e a b d c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap23]
  · change symm120 F e a c b d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12]
  · change symm120 F e a c d b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12]
  · change symm120 F e a d b c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23]
  · change symm120 F e a d c b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F e b a c d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01]
  · change symm120 F e b a d c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap23]
  · change symm120 F e b c a d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap01]
  · change symm120 F e b c d a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F e b d a c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F e b d c a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F e c a b d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12]
  · change symm120 F e c a d b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12]
  · change symm120 F e c b a d = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F e c b d a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F e c d a b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F e c d b a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]
  · change symm120 F e d a b c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23]
  · change symm120 F e d a c b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap12]
  · change symm120 F e d b a c = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01]
  · change symm120 F e d b c a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap12, symm120_swap01]
  · change symm120 F e d c a b = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12]
  · change symm120 F e d c b a = symm120 F a b c d e; rw [symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap34, symm120_swap01, symm120_swap12, symm120_swap23, symm120_swap01, symm120_swap12, symm120_swap01]

private theorem sum5Z_symm120 (V : Finset ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (symm120 F) = 120 * sum5Z V F := by
  unfold sum5Z symm120
  simp_rw [Finset.sum_comm (s := (((V.erase _).erase _).erase _).erase _),
           Finset.sum_comm (s := ((V.erase _).erase _).erase _),
           Finset.sum_comm (s := (V.erase _).erase _),
           Finset.sum_comm (s := V.erase _),
           Finset.sum_comm (s := V)]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin 120)),
      (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
        ∑ d ∈ ((V.erase a).erase b).erase c,
          ∑ e ∈ (((V.erase a).erase b).erase c).erase d,
            F (applyP5 p a b c d e 0) (applyP5 p a b c d e 1)
              (applyP5 p a b c d e 2) (applyP5 p a b c d e 3) (applyP5 p a b c d e 4)) =
      sum5Z V F := fun p _ => sum5Z_perm V F p
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-! ### Section 4: `G5` 10-Trit Encoding & Two-Stage `S_4 → S_5` Canonicalization -/

private def trit (D : CH.Digraph) (u v : ℕ) : Fin 3 :=
  if D u v = true then ⟨1, by omega⟩
  else if D v u = true then ⟨2, by omega⟩
  else ⟨0, by omega⟩

private def flipTrit (t : Fin 3) : Fin 3 :=
  match t.1 with | 0 => ⟨0, by omega⟩ | 1 => ⟨2, by omega⟩ | _ => ⟨1, by omega⟩

private theorem trit_symm {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q)
    (free : QFree D V q) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    trit D v u = flipTrit (trit D u v) := by
  unfold trit flipTrit
  by_cases huv : D u v = true
  · have hvu : D v u ≠ true := fun h => digonfree free hq hu hv huv h
    simp [huv, hvu]
  · by_cases hvu : D v u = true <;> simp [huv, hvu]

private theorem trit_eq_one_iff {D : CH.Digraph} {u v : ℕ} :
    trit D u v = ⟨1, by omega⟩ ↔ D u v = true := by
  unfold trit; split_ifs with h1 h2 <;> simp [h1]

private theorem trit_eq_two_iff {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q)
    (free : QFree D V q) {u v : ℕ} (hu : u ∈ V) (hv : v ∈ V) :
    trit D u v = ⟨2, by omega⟩ ↔ D v u = true := by
  unfold trit
  by_cases huv : D u v = true
  · have hvu : D v u ≠ true := fun h => digonfree free hq hu hv huv h
    simp [huv, hvu]
  · by_cases hvu : D v u = true <;> simp [huv, hvu]

private theorem trit_eq_zero_iff {D : CH.Digraph} {u v : ℕ} :
    trit D u v = ⟨0, by omega⟩ ↔ D u v ≠ true ∧ D v u ≠ true := by
  unfold trit; by_cases huv : D u v = true <;> by_cases hvu : D v u = true <;> simp [huv, hvu]

private structure G5 where
  t01 : Fin 3
  t02 : Fin 3
  t03 : Fin 3
  t04 : Fin 3
  t12 : Fin 3
  t13 : Fin 3
  t14 : Fin 3
  t23 : Fin 3
  t24 : Fin 3
  t34 : Fin 3
  deriving DecidableEq

private def g5Of (D : CH.Digraph) (a b c d e : ℕ) : G5 where
  t01 := trit D a b; t02 := trit D a c; t03 := trit D a d; t04 := trit D a e
  t12 := trit D b c; t13 := trit D b d; t14 := trit D b e
  t23 := trit D c d; t24 := trit D c e; t34 := trit D d e

private def g5Edge (g : G5) (i j : Fin 5) : Fin 3 :=
  match i.1, j.1 with
  | 0, 1 => g.t01 | 0, 2 => g.t02 | 0, 3 => g.t03 | 0, 4 => g.t04
  | 1, 2 => g.t12 | 1, 3 => g.t13 | 1, 4 => g.t14
  | 2, 3 => g.t23 | 2, 4 => g.t24 | 3, 4 => g.t34
  | 1, 0 => flipTrit g.t01 | 2, 0 => flipTrit g.t02 | 3, 0 => flipTrit g.t03 | 4, 0 => flipTrit g.t04
  | 2, 1 => flipTrit g.t12 | 3, 1 => flipTrit g.t13 | 4, 1 => flipTrit g.t14
  | 3, 2 => flipTrit g.t23 | 4, 2 => flipTrit g.t24 | 4, 3 => flipTrit g.t34
  | _, _ => ⟨0, by omega⟩

private def permG5 (p : Fin 120) (g : G5) : G5 where
  t01 := g5Edge g (p5Tab p 0) (p5Tab p 1)
  t02 := g5Edge g (p5Tab p 0) (p5Tab p 2)
  t03 := g5Edge g (p5Tab p 0) (p5Tab p 3)
  t04 := g5Edge g (p5Tab p 0) (p5Tab p 4)
  t12 := g5Edge g (p5Tab p 1) (p5Tab p 2)
  t13 := g5Edge g (p5Tab p 1) (p5Tab p 3)
  t14 := g5Edge g (p5Tab p 1) (p5Tab p 4)
  t23 := g5Edge g (p5Tab p 2) (p5Tab p 3)
  t24 := g5Edge g (p5Tab p 2) (p5Tab p 4)
  t34 := g5Edge g (p5Tab p 3) (p5Tab p 4)

private theorem g5Edge_g5Of {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q)
    (free : QFree D V q) {a b c d e : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (i j : Fin 5) (hij : i ≠ j) :
    g5Edge (g5Of D a b c d e) i j = trit D (vec5 a b c d e i) (vec5 a b c d e j) := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | rfl
    | exact (trit_symm hq free ha hb).symm
    | exact (trit_symm hq free ha hc).symm
    | exact (trit_symm hq free ha hd).symm
    | exact (trit_symm hq free ha he).symm
    | exact (trit_symm hq free hb hc).symm
    | exact (trit_symm hq free hb hd).symm
    | exact (trit_symm hq free hb he).symm
    | exact (trit_symm hq free hc hd).symm
    | exact (trit_symm hq free hc he).symm
    | exact (trit_symm hq free hd he).symm

private theorem p5Tab_inj (p : Fin 120) (i j : Fin 5) (hij : i ≠ j) : p5Tab p i ≠ p5Tab p j := by
  revert p i j; decide +kernel

private theorem g5Of_applyP5 {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q)
    (free : QFree D V q) {a b c d e : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V) (p : Fin 120) :
    g5Of D (applyP5 p a b c d e 0) (applyP5 p a b c d e 1) (applyP5 p a b c d e 2)
      (applyP5 p a b c d e 3) (applyP5 p a b c d e 4) = permG5 p (g5Of D a b c d e) := by
  unfold g5Of permG5 applyP5
  congr 1 <;> exact (g5Edge_g5Of hq free ha hb hc hd he _ _ (p5Tab_inj p _ _ (by decide))).symm

private def c4OfG5 (g : G5) : Fin 729 :=
  ⟨g.t01.1 + 3 * g.t02.1 + 9 * g.t03.1 + 27 * g.t12.1 + 81 * g.t13.1 + 243 * g.t23.1, by omega⟩

private def extOfG5 (g : G5) : Fin 81 :=
  ⟨g.t04.1 + 3 * g.t14.1 + 9 * g.t24.1 + 27 * g.t34.1, by omega⟩

private def g5FromPair (c4 : Fin 729) (ext : Fin 81) : G5 where
  t01 := ⟨c4.1 % 3, by omega⟩
  t02 := ⟨(c4.1 / 3) % 3, by omega⟩
  t03 := ⟨(c4.1 / 9) % 3, by omega⟩
  t04 := ⟨ext.1 % 3, by omega⟩
  t12 := ⟨(c4.1 / 27) % 3, by omega⟩
  t13 := ⟨(c4.1 / 81) % 3, by omega⟩
  t14 := ⟨(ext.1 / 3) % 3, by omega⟩
  t23 := ⟨(c4.1 / 243) % 3, by omega⟩
  t24 := ⟨(ext.1 / 9) % 3, by omega⟩
  t34 := ⟨(ext.1 / 27) % 3, by omega⟩

private theorem g5FromPair_eta (g : G5) : g5FromPair (c4OfG5 g) (extOfG5 g) = g := by
  rcases g with ⟨⟨t01,h01⟩,⟨t02,h02⟩,⟨t03,h03⟩,⟨t04,h04⟩,⟨t12,h12⟩,⟨t13,h13⟩,⟨t14,h14⟩,⟨t23,h23⟩,⟨t24,h24⟩,⟨t34,h34⟩⟩
  simp only [g5FromPair, c4OfG5, extOfG5]
  congr 1 <;> apply Fin.ext <;> dsimp only <;> omega

private def hasTri3 (a b c : Fin 3) : Bool :=
  (a.1 == 1 && b.1 == 2 && c.1 == 1) || (a.1 == 2 && b.1 == 1 && c.1 == 2)

private def isQFree4_3 (c4 : Fin 729) : Bool :=
  let g := g5FromPair c4 ⟨0, by omega⟩
  !(hasTri3 g.t01 g.t02 g.t12 || hasTri3 g.t01 g.t03 g.t13 ||
    hasTri3 g.t02 g.t03 g.t23 || hasTri3 g.t12 g.t13 g.t23)

private def hasCyc4 (g : G5) (a b c d : Fin 5) : Bool :=
  g5Edge g a b == ⟨1, by omega⟩ && g5Edge g b c == ⟨1, by omega⟩ &&
  g5Edge g c d == ⟨1, by omega⟩ && g5Edge g d a == ⟨1, by omega⟩

private def isQFree4_4 (c4 : Fin 729) : Bool :=
  let g := g5FromPair c4 ⟨0, by omega⟩
  isQFree4_3 c4 &&
  !(hasCyc4 g 0 1 2 3 || hasCyc4 g 0 1 3 2 || hasCyc4 g 0 2 1 3 ||
    hasCyc4 g 0 2 3 1 || hasCyc4 g 0 3 1 2 || hasCyc4 g 0 3 2 1)

private def isQFree5_3 (g : G5) : Bool :=
  !(hasTri3 g.t01 g.t02 g.t12 || hasTri3 g.t01 g.t03 g.t13 || hasTri3 g.t01 g.t04 g.t14 ||
    hasTri3 g.t02 g.t03 g.t23 || hasTri3 g.t02 g.t04 g.t24 || hasTri3 g.t03 g.t04 g.t34 ||
    hasTri3 g.t12 g.t13 g.t23 || hasTri3 g.t12 g.t14 g.t24 || hasTri3 g.t13 g.t14 g.t34 ||
    hasTri3 g.t23 g.t24 g.t34)

private def isQFree5_4 (g : G5) : Bool :=
  isQFree5_3 g &&
  !(hasCyc4 g 0 1 2 3 || hasCyc4 g 0 1 3 2 || hasCyc4 g 0 2 1 3 ||
    hasCyc4 g 0 2 3 1 || hasCyc4 g 0 3 1 2 || hasCyc4 g 0 3 2 1 ||
    hasCyc4 g 0 1 2 4 || hasCyc4 g 0 1 4 2 || hasCyc4 g 0 2 1 4 ||
    hasCyc4 g 0 2 4 1 || hasCyc4 g 0 4 1 2 || hasCyc4 g 0 4 2 1 ||
    hasCyc4 g 0 1 3 4 || hasCyc4 g 0 1 4 3 || hasCyc4 g 0 3 1 4 ||
    hasCyc4 g 0 3 4 1 || hasCyc4 g 0 4 1 3 || hasCyc4 g 0 4 3 1 ||
    hasCyc4 g 0 2 3 4 || hasCyc4 g 0 2 4 3 || hasCyc4 g 0 3 2 4 ||
    hasCyc4 g 0 3 4 2 || hasCyc4 g 0 4 2 3 || hasCyc4 g 0 4 3 2 ||
    hasCyc4 g 1 2 3 4 || hasCyc4 g 1 2 4 3 || hasCyc4 g 1 3 2 4 ||
    hasCyc4 g 1 3 4 2 || hasCyc4 g 1 4 2 3 || hasCyc4 g 1 4 3 2)

private theorem no_tri3_of_qfree {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 3 ≤ q)
    (free : QFree D V q) {x y z : ℕ} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    hasTri3 (trit D x y) (trit D x z) (trit D y z) = false := by
  by_contra h
  have ht : hasTri3 (trit D x y) (trit D x z) (trit D y z) = true := by
    cases h0 : hasTri3 (trit D x y) (trit D x z) (trit D y z) <;> simp_all
  unfold hasTri3 at ht
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
  rcases ht with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · have e1 : D x y = true := trit_eq_one_iff.mp (Fin.ext h1)
    have e2 : D z x = true := (trit_eq_two_iff (by omega) free hx hz).mp (Fin.ext h2)
    have e3 : D y z = true := trit_eq_one_iff.mp (Fin.ext h3)
    exact free x 3 (by omega) hq (.step hy e1 (.step hz e3 (.step hx e2 (.refl x))))
  · have e1 : D y x = true := (trit_eq_two_iff (by omega) free hx hy).mp (Fin.ext h1)
    have e2 : D x z = true := trit_eq_one_iff.mp (Fin.ext h2)
    have e3 : D z y = true := (trit_eq_two_iff (by omega) free hy hz).mp (Fin.ext h3)
    exact free x 3 (by omega) hq (.step hz e2 (.step hy e3 (.step hx e1 (.refl x))))

private theorem isQFree5_3_g5Of {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 3 ≤ q)
    (free : QFree D V q) {a b c d e : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V) :
    isQFree5_3 (g5Of D a b c d e) = true := by
  unfold isQFree5_3 g5Of
  simp only [no_tri3_of_qfree hq free ha hb hc, no_tri3_of_qfree hq free ha hb hd,
    no_tri3_of_qfree hq free ha hb he, no_tri3_of_qfree hq free ha hc hd,
    no_tri3_of_qfree hq free ha hc he, no_tri3_of_qfree hq free ha hd he,
    no_tri3_of_qfree hq free hb hc hd, no_tri3_of_qfree hq free hb hc he,
    no_tri3_of_qfree hq free hb hd he, no_tri3_of_qfree hq free hc hd he, Bool.or_self, Bool.not_false]

private theorem no_cyc4_of_qfree {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 4 ≤ q)
    (free : QFree D V q) {a b c d e : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V)
    (i j k l : Fin 5) (h1 : i ≠ j) (h2 : j ≠ k) (h3 : k ≠ l) (h4 : l ≠ i) :
    hasCyc4 (g5Of D a b c d e) i j k l = false := by
  by_contra h
  have ht : hasCyc4 (g5Of D a b c d e) i j k l = true := by
    cases h0 : hasCyc4 (g5Of D a b c d e) i j k l <;> simp_all
  unfold hasCyc4 at ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  rw [g5Edge_g5Of (by omega) free ha hb hc hd he i j h1,
      g5Edge_g5Of (by omega) free ha hb hc hd he j k h2,
      g5Edge_g5Of (by omega) free ha hb hc hd he k l h3,
      g5Edge_g5Of (by omega) free ha hb hc hd he l i h4] at ht
  have hv : ∀ x : Fin 5, vec5 a b c d e x ∈ V := fun x => by fin_cases x <;> assumption
  have e1 := trit_eq_one_iff.mp ht.1.1.1
  have e2 := trit_eq_one_iff.mp ht.1.1.2
  have e3 := trit_eq_one_iff.mp ht.1.2
  have e4 := trit_eq_one_iff.mp ht.2
  exact free (vec5 a b c d e i) 4 (by omega) hq
    (.step (hv j) e1 (.step (hv k) e2 (.step (hv l) e3 (.step (hv i) e4 (.refl _)))))

private theorem isQFree5_4_g5Of {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 4 ≤ q)
    (free : QFree D V q) {a b c d e : ℕ}
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (he : e ∈ V) :
    isQFree5_4 (g5Of D a b c d e) = true := by
  unfold isQFree5_4
  rw [isQFree5_3_g5Of (by omega) free ha hb hc hd he]
  have hc4 : ∀ i j k l : Fin 5, i ≠ j → j ≠ k → k ≠ l → l ≠ i →
      hasCyc4 (g5Of D a b c d e) i j k l = false :=
    no_cyc4_of_qfree hq free ha hb hc hd he
  simp [hc4]

private theorem isQFree4_3_c4OfG5 (g : G5) (h : isQFree5_3 g = true) :
    isQFree4_3 (c4OfG5 g) = true := by
  unfold isQFree4_3 isQFree5_3 at *
  dsimp only at *
  have h0 : (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t01 = g.t01 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t02 = g.t02 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t03 = g.t03 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t12 = g.t12 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t13 = g.t13 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t23 = g.t23 := by
    rcases g with ⟨⟨t01,h01⟩,⟨t02,h02⟩,⟨t03,h03⟩,_,⟨t12,h12⟩,⟨t13,h13⟩,_,⟨t23,h23⟩,_,_⟩
    simp only [g5FromPair, c4OfG5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Fin.ext <;> dsimp only <;> omega
  rw [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2]
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h ⊢
  exact ⟨⟨⟨h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.1.2⟩, h.1.1.1.2⟩

private theorem isQFree4_4_c4OfG5 (g : G5) (h : isQFree5_4 g = true) :
    isQFree4_4 (c4OfG5 g) = true := by
  unfold isQFree4_4 isQFree5_4 at *
  dsimp only at *
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨isQFree4_3_c4OfG5 g h.1, ?_⟩
  have h0 : (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t01 = g.t01 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t02 = g.t02 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t03 = g.t03 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t12 = g.t12 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t13 = g.t13 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t23 = g.t23 := by
    rcases g with ⟨⟨t01,h01⟩,⟨t02,h02⟩,⟨t03,h03⟩,_,⟨t12,h12⟩,⟨t13,h13⟩,_,⟨t23,h23⟩,_,_⟩
    simp only [g5FromPair, c4OfG5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Fin.ext <;> dsimp only <;> omega
  have heq : ∀ i j : Fin 5, i.1 < 4 → j.1 < 4 →
      g5Edge (g5FromPair (c4OfG5 g) ⟨0, by omega⟩) i j = g5Edge g i j := by
    intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [g5Edge]
  have hc : ∀ a b c d : Fin 5, a.1 < 4 → b.1 < 4 → c.1 < 4 → d.1 < 4 →
      hasCyc4 (g5FromPair (c4OfG5 g) ⟨0, by omega⟩) a b c d = hasCyc4 g a b c d := by
    intro a b c d ha hb hc' hd
    unfold hasCyc4; rw [heq a b ha hb, heq b c hb hc', heq c d hc' hd, heq d a hd ha]
  rw [hc 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
      hc 0 1 3 2 (by decide) (by decide) (by decide) (by decide),
      hc 0 2 1 3 (by decide) (by decide) (by decide) (by decide),
      hc 0 2 3 1 (by decide) (by decide) (by decide) (by decide),
      hc 0 3 1 2 (by decide) (by decide) (by decide) (by decide),
      hc 0 3 2 1 (by decide) (by decide) (by decide) (by decide)]
  have h2 := h.2
  simp only [Bool.not_eq_true', Bool.or_eq_false_iff] at h2 ⊢
  exact h2.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1

private def canon4Code3N (i : Nat) : Nat :=
  getPack 1024 759767887924814928361338620299654535743161165725610818276391070400914610180481870262857505965056 i
private def canon4Code4N (i : Nat) : Nat :=
  getPack 1024 741960828042059891448402081287627536076799835745603464637147700362198791499255598449472570368 i
private def canon4Perm3Grid (hi lo : Nat) : Nat :=
  getPack 32 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 131640506526921898538663712698878990336 21267661017584869213182629038688442568) (brN (Nat.ble hi 2) 2828600432991459047538069691649388585166 1390414075232014225599624043350256033002)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 41591628572895683326971859603495113 30572256608264633385051113703585554633) 5644074212719003439316856535601509443828)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 1384019072446140918324295112115882240235 8188054202692819050566140265638870426825) (brN (Nat.ble hi 9) 4232261964078381246964266888558246536304 2743526610026418591266006401570530796943)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 2871132473569461139905899312711826028943 24529573459594024829125799794366107591989) 12272762111729097961166655507856699663657))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 20447514273132547033406794823614253737263 7643061001856573293742637817417963251287) (brN (Nat.ble hi 16) 0 23841033359483157763228824988886434882865)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 7047781812718189792572444361447043411126 16354921873987882582797897663722052529519) 4657619454858866473109250275946443222417)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 5474509373499248329319253881348290096725 15003412474477457519266765840628220145003) 0) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 5686627681623119952324008355502857245269 28607170504932660354888125244373866163573) 32271022608482142955838569545308198972791)))) lo
private def canon4Perm3N (c : Nat) : Nat := canon4Perm3Grid (Nat.div c 27) (Nat.mod c 27)
private def canon4Idx3Grid (hi lo : Nat) : Nat :=
  getPack 64 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 740833227566891969686931925716184108698316312640 1827262879329521814865973204174794529293363847361) (brN (Nat.ble hi 2) 1854262461067758081708923153073369389744169693441 1827261735806326300263914297165010205866478543041)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 2375506044046037221811257169910662544169651687810 2649484637207735422801817764211101527651630473667) 1854268014124901210081752697499560324665577058561)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 2649494192076400745463048506194535200391604494787 2783601476299107384477810501264228359378489864708) (brN (Nat.ble hi 9) 1849913716476620266217462568961510339278797578881 2649373131106993876319317590860623745474040214467)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 2409484015008953261690502159087925066603106448130 2740739284179472811462403687193778796852014269508) 2832261542480891552265341173003089514093844681865))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 2832194640249283646835030899584939931672781579465 2687819615822403783324973682039622647779205903427) (brN (Nat.ble hi 16) 0 2876394717233372842108887096389195688356759536905)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 1849920413992506957149538922885628030811997512321 2740749897249352324067016433546061748060777661508) 2687819764192308905578908172299789792511828751427)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 2649382540752597510764427696407642094194261275587 2832272346868734988459477376287213491120568849545) 0) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 2409492498657553060948916626765935512459242681090 2832205613158479750164092850694482081124084409545) 2876394888051070717866001332140054378598837847305)))) lo
private def canon4Idx3N (c : Nat) : Nat := canon4Idx3Grid (Nat.div c 27) (Nat.mod c 27)
private def canon4Perm4Grid (hi lo : Nat) : Nat :=
  getPack 32 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 131640506526921898538663712698878990336 21267661017584869213182629038688442568) (brN (Nat.ble hi 2) 2828600432991459047538069691649388585166 1390414075232014225599624043350256033002)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 41591628572895683326971859603495113 30572256608264633385051113703585554633) 5644074212719003439316856535601509443828)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 1384019072446140880545363249158720530667 8188054202692819050566140265638870426825) (brN (Nat.ble hi 9) 4232261964078381246964266888558246536304 2743526609947190428751742063976986846607)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 2871132473569461139905899312711826028943 24529573459594024829125799794366107591989) 12272762111729097961166655507856699663657))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 20447514273132547033406794823614253737263 7643061001856573293742637817417795479127) (brN (Nat.ble hi 16) 0 23841033359483157763228824988886434882865)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 7047781812718189792572444361447043411126 16354921873987882582797897663722052529519) 4657619454858866473109142189555386330513)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 5474509373499248329319253881210851143253 15003412474477457519266765840628220145003) 0) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 5686627681623119952324008355502857245269 28607170504932660354888125244373866163573) 32271022608482142955838569545308198972791)))) lo
private def canon4Perm4N (c : Nat) : Nat := canon4Perm4Grid (Nat.div c 27) (Nat.mod c 27)
private def canon4Idx4Grid (hi lo : Nat) : Nat :=
  getPack 64 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 740833227566891969686931925716184108698316312640 1827262879329521814865973204174794529293363847361) (brN (Nat.ble hi 2) 1854262461067758081708923153073369389744169693441 1827261735806326300263914297165010205866478543041)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 2375506044046037221811257169910662544169651687810 2558140782492577421967518217922711586900757209539) 1854268014124901210081752697499560324665577058561)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 2558150339743219313040655883049776863965933232579 2690830370828702121394778335321753119011776000516) (brN (Nat.ble hi 9) 1849913716476620266217462568961510339278797578881 2558029278773230906683431388121460641156671779779)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 2409484015008953261690502159087925066603106448130 2649395431846291373924823478908715330476366414916) 2740917690147710114805750880238030697005295916169))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 2740850787916102209297469727084229015037545080009 2596475763489222350937243379994854959020645348419) (brN (Nat.ble hi 16) 0 2783623617207464680573435904317592219751102874889)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 1849920413992506957149538922885628030811997512321 2649405691022509293903264786778588496226546664516) 2596475911859127473191177868188986767527863186499)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 2558038688419416078376697394362874282320463180739 2740928146001339237300506222114068919809731515529) 0) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 2409492498657553060948916626765935512459242681090 2740861406931636720000360239786301276828619302089) 2783623782580665454862197026479235646265704121609)))) lo
private def canon4Idx4N (c : Nat) : Nat := canon4Idx4Grid (Nat.div c 27) (Nat.mod c 27)

private def canon4Code3 (i : Fin 32) : Fin 729 := ⟨canon4Code3N i.1 % 729, Nat.mod_lt _ (by omega)⟩
private def canon4Code4 (i : Fin 31) : Fin 729 := ⟨canon4Code4N i.1 % 729, Nat.mod_lt _ (by omega)⟩
private def canon4P3 (c : Fin 729) : Fin 24 := ⟨canon4Perm3N c.1 % 24, Nat.mod_lt _ (by omega)⟩
private def canon4I3 (c : Fin 729) : Fin 32 := ⟨canon4Idx3N c.1 % 32, Nat.mod_lt _ (by omega)⟩
private def canon4P4 (c : Fin 729) : Fin 24 := ⟨canon4Perm4N c.1 % 24, Nat.mod_lt _ (by omega)⟩
private def canon4I4 (c : Fin 729) : Fin 31 := ⟨canon4Idx4N c.1 % 31, Nat.mod_lt _ (by omega)⟩

private def eqG5B (a b : G5) : Bool :=
  Nat.beq a.t01.1 b.t01.1 && Nat.beq a.t02.1 b.t02.1 && Nat.beq a.t03.1 b.t03.1 &&
  Nat.beq a.t04.1 b.t04.1 && Nat.beq a.t12.1 b.t12.1 && Nat.beq a.t13.1 b.t13.1 &&
  Nat.beq a.t14.1 b.t14.1 && Nat.beq a.t23.1 b.t23.1 && Nat.beq a.t24.1 b.t24.1 &&
  Nat.beq a.t34.1 b.t34.1

private theorem eqG5B_spec (a b : G5) (h : eqG5B a b = true) : a = b := by
  cases a; cases b
  unfold eqG5B at h
  simp only [Bool.and_eq_true, Nat.beq_eq] at h
  congr 1 <;> exact Fin.ext (by tauto)

private def chkCanon4_3 (hi lo : Nat) : Bool :=
  let c : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
  match isQFree4_3 c with
  | false => true
  | true => Nat.beq (c4OfG5 (permG5 (embedP4 (canon4P3 c)) (g5FromPair c ⟨0, by omega⟩))).1
                    (canon4Code3 (canon4I3 c)).1

private theorem chkCanon4_3_all : allRange2 27 27 chkCanon4_3 = true := by decide +kernel

private theorem canon4_3_spec (c : Fin 729) (h : isQFree4_3 c = true) :
    c4OfG5 (permG5 (embedP4 (canon4P3 c)) (g5FromPair c ⟨0, by omega⟩)) = canon4Code3 (canon4I3 c) := by
  have hchk := allRange2_spec chkCanon4_3_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  unfold chkCanon4_3 at hchk
  dsimp only at hchk
  have hc : (⟨(27 * (c.1 / 27) + c.1 % 27) % 729, Nat.mod_lt _ (by omega)⟩ : Fin 729) = c :=
    Fin.ext (by dsimp only; omega)
  rw [hc, h] at hchk
  exact Fin.ext (Nat.beq_eq.mp hchk)

private def chkCanon4_4 (hi lo : Nat) : Bool :=
  let c : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
  match isQFree4_4 c with
  | false => true
  | true => Nat.beq (c4OfG5 (permG5 (embedP4 (canon4P4 c)) (g5FromPair c ⟨0, by omega⟩))).1
                    (canon4Code4 (canon4I4 c)).1

private theorem chkCanon4_4_all : allRange2 27 27 chkCanon4_4 = true := by decide +kernel

private theorem canon4_4_spec (c : Fin 729) (h : isQFree4_4 c = true) :
    c4OfG5 (permG5 (embedP4 (canon4P4 c)) (g5FromPair c ⟨0, by omega⟩)) = canon4Code4 (canon4I4 c) := by
  have hchk := allRange2_spec chkCanon4_4_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  unfold chkCanon4_4 at hchk
  dsimp only at hchk
  have hc : (⟨(27 * (c.1 / 27) + c.1 % 27) % 729, Nat.mod_lt _ (by omega)⟩ : Fin 729) = c :=
    Fin.ext (by dsimp only; omega)
  rw [hc, h] at hchk
  exact Fin.ext (Nat.beq_eq.mp hchk)

private theorem c4OfG5_permG5_embedP4 (p4 : Fin 24) (g : G5) :
    c4OfG5 (permG5 (embedP4 p4) g) = c4OfG5 (permG5 (embedP4 p4) (g5FromPair (c4OfG5 g) ⟨0, by omega⟩)) := by
  have h0 : (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t01 = g.t01 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t02 = g.t02 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t03 = g.t03 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t12 = g.t12 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t13 = g.t13 ∧
      (g5FromPair (c4OfG5 g) ⟨0, by omega⟩).t23 = g.t23 := by
    rcases g with ⟨⟨t01,h01⟩,⟨t02,h02⟩,⟨t03,h03⟩,_,⟨t12,h12⟩,⟨t13,h13⟩,_,⟨t23,h23⟩,_,_⟩
    simp only [g5FromPair, c4OfG5]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Fin.ext <;> dsimp only <;> omega
  have heq : ∀ i j : Fin 5, i.1 < 4 → j.1 < 4 →
      g5Edge g i j = g5Edge (g5FromPair (c4OfG5 g) ⟨0, by omega⟩) i j := by
    intro i j hi hj; fin_cases i <;> fin_cases j <;> simp_all [g5Edge]
  have hlt : ∀ k : Fin 5, k.1 < 4 → (p5Tab (embedP4 p4) k).1 < 4 := by
    revert p4; decide +kernel
  set g' := g5FromPair (c4OfG5 g) ⟨0, by omega⟩
  change c4OfG5 (permG5 (embedP4 p4) g) = c4OfG5 (permG5 (embedP4 p4) g')
  unfold c4OfG5 permG5
  simp only [heq _ _ (hlt 0 (by decide)) (hlt 1 (by decide)),
    heq _ _ (hlt 0 (by decide)) (hlt 2 (by decide)),
    heq _ _ (hlt 0 (by decide)) (hlt 3 (by decide)),
    heq _ _ (hlt 1 (by decide)) (hlt 2 (by decide)),
    heq _ _ (hlt 1 (by decide)) (hlt 3 (by decide)),
    heq _ _ (hlt 2 (by decide)) (hlt 3 (by decide))]

private def canon5C4_3N (i : Nat) : Nat :=
  getPack 1024 (brN (Nat.ble (Nat.div i 32) 4) (brN (Nat.ble (Nat.div i 32) 2) (brN (Nat.ble (Nat.div i 32) 1) (brN (Nat.ble (Nat.div i 32) 0) 2087963866980361761871966477194088088565693570241107300638558194441892257511884807411964313600 8351855467921447047487865908776352354262769786842608486922376692324337685430118615713080935425) 10439819334901808809359832385970440442828467851205535114846056044136087556810589736676123217924) (brN (Nat.ble (Nat.div i 32) 3) 27143520314557135287101515970650767783914324079466781700514373736640819551984621542840464315397 64726879876391214618030960793016722702978426303148978550940720239305549850485190864144077698061)) (brN (Nat.ble (Nat.div i 32) 7) (brN (Nat.ble (Nat.div i 32) 6) (brN (Nat.ble (Nat.div i 32) 5) 75166699201570184005889588053759756757342078204135265593496132485621339775405542385704758180895 81430590812234108713003155462193417730594809167769243920639499528881493683107280939780325543972) 85606518546194832236750625564955964518127261487424825884052558351704698371721337190172773620775) (brN (Nat.ble (Nat.div i 32) 8) 110655967868317627496130541248917811338163252923232030463862371687123622259343114243674857317417 707588985492302998770417439847678766620768153457481498196565885112580762584151239024693))) (Nat.mod i 32)
private def canon5Ex_3N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 32) 4) (brN (Nat.ble (Nat.div i 32) 2) (brN (Nat.ble (Nat.div i 32) 1) (brN (Nat.ble (Nat.div i 32) 0) 8912557892852845299407716263703824486310242356744889785728165281920 8912557589179900235620009565227015369426932948886277746106592613931) 10400184708185424048886818899504699378365690070574915783664987871659) (brN (Nat.ble (Nat.div i 32) 3) 8490194341526921973505309416076388554639531981506174631008650746290 7852801131017053553553184053465409854985239016348757509334713030058)) (brN (Nat.ble (Nat.div i 32) 7) (brN (Nat.ble (Nat.div i 32) 6) (brN (Nat.ble (Nat.div i 32) 5) 11033630374171256885905449580610038852118246186271540218565684319271 10823104585866483361883433275838416818368304484153676366111990621900) 13353904259560183829121537305422996750639652907080990254188473671988) (brN (Nat.ble (Nat.div i 32) 8) 8295609585932396679824287679512148286203805567372650062312908054848 4048977759415890741391909039143979601386475275052014797345832))) (Nat.mod i 32)
private def canon5C4_4N (i : Nat) : Nat :=
  getPack 1024 (brN (Nat.ble (Nat.div i 32) 4) (brN (Nat.ble (Nat.div i 32) 2) (brN (Nat.ble (Nat.div i 32) 1) (brN (Nat.ble (Nat.div i 32) 0) 2087963866980361761871966477194088088565693570241107300638558194441892257511884807411964313600 8351855467921447047487865908776352354262769786842608486922376692324337685430118615713080935425) 10439819334901808809359832385970440442828467851205535114846056044136087556810589736676123217924) (brN (Nat.ble (Nat.div i 32) 3) 27143530270744693631913325375622139189540632335213171719877221009198482278575132486657318589445 64726879876391214618030960793016730745536500677474319386224414611417642922057879238736826348557)) (brN (Nat.ble (Nat.div i 32) 7) (brN (Nat.ble (Nat.div i 32) 6) (brN (Nat.ble (Nat.div i 32) 5) 77254663076328817304962518622702557491910634635875741013689996875949548124240546597112715967519 81430590812234108713006692610569435454062046243321970963985245345427678401590043219371727295525) 87694482411230626114322351017106216833554551885217585833175624587303510769235870638728384913447) (brN (Nat.ble (Nat.div i 32) 8) 252643627904623773184696923771963476531124206351817803340355732063858471070855422918529990570026 507670199670191570214195481733989113764375673))) (Nat.mod i 32)
private def canon5Ex_4N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 32) 4) (brN (Nat.ble (Nat.div i 32) 2) (brN (Nat.ble (Nat.div i 32) 1) (brN (Nat.ble (Nat.div i 32) 0) 8912557892852845299407716263703824486310242356744889785728165281920 8912557589179900235620009565227015369426932948886277746106592613931) 10824763754957490142321436605791095965199684631713096571011981973931) (brN (Nat.ble (Nat.div i 32) 3) 10813154425780658329682464554526442539646609271842733973123636305077 10187914618715486895377130211285893505385273750058994227687957194548)) (brN (Nat.ble (Nat.div i 32) 7) (brN (Nat.ble (Nat.div i 32) 6) (brN (Nat.ble (Nat.div i 32) 5) 8275713312500804674759763781306171047501960346326660478764590111153 16767030538376575681223234890245568430734323058053009346064846427944) 14178099189740628339618615268520254781213033662883659305424809185616) (brN (Nat.ble (Nat.div i 32) 8) 10400184203646960713621557078936601803187488827645828237954696991428 12776325090298993957728028775500))) (Nat.mod i 32)
private def canon5Perm3N (i4 ext : Nat) : Nat :=
  getPack 128 (brN (Nat.ble i4 15) (brN (Nat.ble i4 7) (brN (Nat.ble i4 3) (brN (Nat.ble i4 1) (brN (Nat.ble i4 0) 950876873453993380228688761530068935227778454720610439986211621392738508377745570299752241054711945907266180652550603952956186331124257042058513566000676993297089708032 824790944054474831292001966553046480208428615836897474381827136962811707602453691042117085456604890052881935554552731024730372870042336232942814844553) (brN (Nat.ble i4 2) 85110660027676103758380901487801925286180459372515799423834976636324643439612658993820832935175254576099975259881481069821911600655304994311770068940527969554849 97728726387605695184829044231654371706726313038177123794808969880138698380202056144619295055232946536394626808287926925376442317557378434482302000644714586809)) (brN (Nat.ble i4 5) (brN (Nat.ble i4 4) 10798149098664283421216389897030195742453417756062790572124352658180163877853840513484055981200526374290376823708546523295677820175725635039388927545641123701126305 396266054719711109675833907620176458512857078807481453749187689371093922852095962402449537789622215811068885177968975478911272857178952116817002829068483148252532026396833) (brN (Nat.ble i4 6) 426483971874960981460923789992115809222029537287028108506570161066758997661905070874224139516646164473251046636465723140708948465125874923218398604992370784633501489553599 441580746562680229962791907486073468545107196092221423107111479512413343407210075729714838113597669328641484743125134327205506860142429595580855207329999487527607313133265))) (brN (Nat.ble i4 11) (brN (Nat.ble i4 9) (brN (Nat.ble i4 8) 396290429732830508323045374046028509203210157553255401778726528086038294380385015729115519506440638568862430433076199087633897270620348628706577503697953189835539367883937 615656346818663737691860001564743965704370926101022604187287613480730292348127860278756166712972785760147639685507) (brN (Nat.ble i4 10) 790541938633837770093053062951127634369324498710511915033950540063195040425940341738300587296325433947424675081423313886601669560523050150249460312737760178067577786509 4488814146753527646038917369897472940700193626867956428543144812171761170345373247842585776566179236654486019747753299536751207403663)) (brN (Nat.ble i4 13) (brN (Nat.ble i4 12) 23034438714022602561831148873251743624756079696372115900654950821008923171067697497522279104611660048939024386443039714841450736920781748641561160153573517756044169357 396266054606352647516802261222067052995291951452236457227072823705028959161893876255392869883747070609468702793054972162305663651302010745325961025501519615543547110379681) (brN (Nat.ble i4 14) 396290429721291486901867056005778082907105494321108910707713194969982138908457015721830514105216487139737857121367088839677876628832873160505720325968807872489627648020641 377419465886780241224097562243618959619123544238767089394383898762708572268397819905044403054102600752918356316106409061631816848255924355791067924826971800896033719341197)))) (brN (Nat.ble i4 23) (brN (Nat.ble i4 19) (brN (Nat.ble i4 17) (brN (Nat.ble i4 16) 396290429732823643060970178827084655404782945902032761669853884454734980506152618671662045936306078371243443134300491245808486347913980139882332925135986631270262773403809 430258164655701762847791249707470515782261085280044996607840670780852395833318004479218664884299492657706009935793257039759820044953555445540373692161014346924573751529929) (brN (Nat.ble i4 18) 396290240778444272246722080299233021121117379774183139769577365401041347205602945689455109647883865775069713828049341216281724988225681713426113897663849261086202040701345 396290429732823643060970158341850344403664938581122878615962788522920741812600697621781787578182766496605988108966553629682837362401603733790312227881675278208124460749217)) (brN (Nat.ble i4 21) (brN (Nat.ble i4 20) 396290429732823643060970178828334974280897113301491655387471006338485330694190096027715613248454591131862398084743444419359967813238922195522113743404236318475484322615713 723281379348638574713383102294594701384179308975486767178272113018366809551606627762655751003823130342360293957181794222589566678184717987778993123747790107130911543433) (brN (Nat.ble i4 22) 374246283010679529067268612227545943949963310043744218260945710518649653008089401000725247586054430177585740003244022879936730991188063923840299583215380277564260833841289 403829727460178513541468497648705408266174678391141457690447709593808171908454318447066512788774346232717671217464582181538304292527105296694137065768266971854321564111783))) (brN (Nat.ble i4 27) (brN (Nat.ble i4 25) (brN (Nat.ble i4 24) 403838710890018948956257167531229847476338821754575246909459905031278000253780035755196541841284066404368167458012481100193984412862282947332930918219091396621664650908583 396281799011404395202428302724772887988624414482504023020603835374961908858417639006889179752331748443366201660165296384842295462006267077880667094956742032457070839091361) (brN (Nat.ble i4 26) 396290321752250879669368140158371073882340717983272556989432198608243424676784715612768948497725224789908712646439851377934835845133200339138167789536114200475188194726049 79258048153402878335577377004904206115720299409475447200332070781095167971258319539513623060861084781059875484456009053268443927174403300455905157058598790311604101075081)) (brN (Nat.ble i4 29) (brN (Nat.ble i4 28) 86822327454489904677956707030964957026175564666399921768687334836383163957126930224766041586311462965286911109503546361809100055339627454593574004790115756888853414695055 169838674614390605785723379473642572964918021184896176034663488779955417921923249455678431031735958498395328586410367418751480575649586519588402552956551772447570716545185) (brN (Nat.ble i4 30) 79258048153402878303594763418694185252611770374186527449992204315691542611295748345206956570790234242227569145349744411197352171841877429081632296722881465431382995521673 362838246987155594644275265758105531562915912898612359209543312541239253404728028360978559564882069200106562786427684574655627394402075768059136712133461918905571593441409))))) ext
private def canon5Idx3N (i4 ext : Nat) : Nat :=
  getPack 512 (brN (Nat.ble i4 15) (brN (Nat.ble i4 7) (brN (Nat.ble i4 3) (brN (Nat.ble i4 1) (brN (Nat.ble i4 0) 71832921338612874178173577615554859734394285859105922559550902599511212491907328306334338478184648550686866484872777201433094661800618081732578118857993951065245788584264861158447157351272971141590968513334458404045312 270785042200911859922286070336191218254230285079671776045788279717438414252873942853829636344655241549073091695752596580658992614459663231353948651928512278595410643742844801813349286665077292078896917359518446818953217) (brN (Nat.ble i4 2) 431051978000431022464135289248091817356710941019171311944601765909973798006677306149486008465509028436987081796834780844238998705326014259927483460312900862520761713878532408040986201748542845911070689970760513031507972 595692700117674502957538907373029197105802734479745544167659408354524826695525203070117797796079805685210552566314386954060470565412508614687259966264848163115045495111313017156952083984869754288377967669700415767186947)) (brN (Nat.ble i4 5) (brN (Nat.ble i4 4) 689459146969836565921273072795747064837535383227700076645316012942227533063622916941216710053714786334744536649883821019544978805880201483943942122642844701045985176668193898688301895985564062928835744788534100097240066 735017305212262576263907776730848719063952653972012855049558818608480889992358894071236709688268502272854468371599660498898701532335898722015685068906478981695711777987288832288462127436485060253903482092654720439032328) (brN (Nat.ble i4 6) 722553187542736688469150418628153512188750735235165643485131313131941454917240059289335162714851537861604412593142488558242039672342057035349688517157577744133659401879380531653795371404156212161934319727550280707610631 711521840800843469460122895910091768523510134346901994998742254552320602314391092373594450764827128646801441904999103403737908183666755087803912983220116969126004123283374072817344426181466204990671632010004187159467526))) (brN (Nat.ble i4 11) (brN (Nat.ble i4 9) (brN (Nat.ble i4 8) 700490494070267376377976797741025114571197371099619874346368925415668074529855216886776942266254308160441146511116335066341011837565444107729370842015387269591442297100427017655459471500164249962318123820598681573528581 1038961044826193366078094163606239688234284069808449690551824345118915261184940285886477944267286919631349037408951066926028942818773187206439318577119329699766659766044951444804735577564670318919237628291700616812835342) (brN (Nat.ble i4 10) 1072118866467592937186936135970734836341195484201760874402875365138821654218672492488352065688479421629122640607253267758976938722652089329119649606547221313377539841220415635896575119367930239249270213707139863401747471 1193701534563660144296530345155893960618157572063880855440049256338106039396025323546716050540380691049675612921587414047844060948395392931798006092555801303613036132735052418595074815959048378926983144899356309494716438)) (brN (Nat.ble i4 13) (brN (Nat.ble i4 12) 1276597982418634508296515491294799938494711938098723820267174896128910209423484065999361446208056651752981059122363950874991010376792102797458044992890345442564322312933254214412863347745205581802377122597262633566232080 1353979264162129701715593194345200177811744612343096560192256882064810603821936102927795080436710477140990008951590551646801494434502177590417136014809369365782555300904051929619421174813211900556637099985318134621168153) (brN (Nat.ble i4 14) 1340308602450895793410015142953157319951073121818885147438124385036030429469742367054810634576131613759066382980540812548694825639204492202685100586764603863385296816700552950816857132380947035631563267616065280228220952 1279635922398479029235571833824291219801127062553677732415088831533340191971674745349102805554785565237964794866565141556618927805243839092052790116263680763685369392499518263666067318361789230725091377000624075230698001)))) (brN (Nat.ble i4 23) (brN (Nat.ble i4 19) (brN (Nat.ble i4 17) (brN (Nat.ble i4 16) 1329277255740546209603967205472501090901731622061378225853268525468145924470646552241501777650023820448729859573532206236635696918848978984513302937165211698976448816307708510243077736100993840690832179046893763501251607 1285151111564146838720379132666717644943269300251131037535528330780036233286139413689475988738424246591722696291840843641662253997038914486031791782858242650020771963192131164438293884026779983056896531695076563247451666) (brN (Nat.ble i4 18) 1318245898530793125155920767690457344329009241462855966003891595713186632382845076694804595295334417320012370649387302129952951710575833909933365947782813255334805315969471618587112559436037781119847274783452768103584277 1307214562320488991934787631882015527232094236004009558571943388966644360077616991056901096025683089263947484742226557683055700090926529827938816639246866553334870074634564432739589367405038249858422008965382912430067732)) (brN (Nat.ble i4 21) (brN (Nat.ble i4 20) 1296183215548817930357528931496362318288305839605169324643928732115178219873347590168921645282115069575138913954435852063841497536078515937564004485493945807809049158236121637185898177880423377239190770936110723823586323 1619237809179284334499768162980662872492512633283763950840927380401866595417102463480439030744449641715570071076977741268228218693037485100765542656563811664106656599295740635628844971975206942459370790760306162564110390) (brN (Nat.ble i4 22) 1657933629250821768602599545286375776289207667856230289984251513748327867863031408085567444734977700599044105386046778349590631586331446448763039992153712553584041405118656189389152776193735636611647302564867767580531767 1638154373253272682843575719955385996149895536551921844796951979584648669223046878931827868191372023081751821902328007826049164375456387483569404166172261122180190339951322851165410268604931305236200848759549862453482548))) (brN (Nat.ble i4 27) (brN (Nat.ble i4 25) (brN (Nat.ble i4 24) 1649186309036884203283839137597256565499651097006891112791286524238617545664730379455260604724791481368587690751602551180214269700765503851005555056879496438962294087254995050363328566845241647509612781295904717289854517 1621607500502857338198253329039364755226157292540331690894281291338451770397469507765773224241249497932296713373078763283596336261163739019800646244361944305660950086336199805363967374162201253355419120738831244664803378) (brN (Nat.ble i4 26) 1632639289002662517015655167955762858248505044636709230367394012193615974586878863029431210696360292741043307237045344697700285591810820092942214137927927309672020894780876472332563651878564940900543121706737313913541171 1693311599016479263917843247293112233321698073596598770323444172740282461179891120918958143580397746465540722798685031610073462332393443390056108491417713705656933838599455573234687600204479222813604128029133102890669137)) (brN (Nat.ble i4 29) (brN (Nat.ble i4 28) 1687795273455981868323202708898873066793065508793980714502878501374379706791921156795653931424124031330175525022933915203410697830469413408236905641994542955462473705559952233320840981165266913786723149363246029398134352 1682280336571362501095015767272212014762600810438399433476825135067208225631389063506278945941964725102705324754893954500294336083202503287711228184441933548947804247018116277273130442747859903654946421905124871862013007) (brN (Nat.ble i4 30) 1709858682049046864812079522307110387059494923775619610058445155211824118563587232798370414598355415989556476263732366095148073948555566788415101186509524680924158445073206714561831354314551241425702373148620840451502701 1746356934568009719555772685463052799119018511859685474926574571423461861996042456193241617219761596322306458101116310423313974360825044082409237615586502692590533050180904883753837154212391785337439862496828980663253141))))) ext
private def canon5Perm4N (i4 ext : Nat) : Nat :=
  getPack 128 (brN (Nat.ble i4 15) (brN (Nat.ble i4 7) (brN (Nat.ble i4 3) (brN (Nat.ble i4 1) (brN (Nat.ble i4 0) 950876873453993380228688761530068935227778454720610439986211621392738508377745570299752241054711945907266180652550603952956186331124257042058513566000676993297089708032 824790944054474831292001966553046480208428615836897474381827136962811707602453691042117085456604890052881935554552731024730372870042336232942814844553) (brN (Nat.ble i4 2) 85110660027676103758380901487801925286180459372515799423834976636324643439612658993820832935175254576099975259881481069821911600655304994311770068940527969554849 97728726387605695184829044231654371706726313038177123794808969880138698380202056144619295055232946536394626808287926925376442317557378434482302000644714586809)) (brN (Nat.ble i4 5) (brN (Nat.ble i4 4) 10798149098664283421216389897030195742453417756062790572124352658180163877853840513484055981200526374290376823708546523295677820175725635039388927545641123701126305 396266054719711109675833907620176458512857078807481453749187689371093922852095962402449537789622215811068885177968975478911272857178952116817002829068483148252532026396833) (brN (Nat.ble i4 6) 426483971874960981460923740044139004166153835181472431815909269089188715022366657127712785510698342953248963424320092559904191964688988007819862473846475604896979711156415 441580746562680229962791907486073468545107196092221423107111445164977230427677599379651266659781943419109728128458773232052440274226025925001922513163259758819791265361617))) (brN (Nat.ble i4 11) (brN (Nat.ble i4 9) (brN (Nat.ble i4 8) 396290429732830508323045374046028509203210157553255401778726528086038294380385015729115519506440638568862430433076199087633897270620348628706577503697953189835539367883937 615656346818663737691860001564743965704370926101022604187287613480730292348127860278756166712972785760147639685507) (brN (Nat.ble i4 10) 790541938633837770093053062951127634369324498710511915033950540063195040425940341738300587296325433947424675081423313886601669560523050150249460312737760178067577786509 4488814146753527646038917369897472940700193626867956428543144812171761170345373247842585776566179236654486010831925379878861043945615)) (brN (Nat.ble i4 13) (brN (Nat.ble i4 12) 23034438714022602561831148873251743624756079696372115900654950821008923171067697497522279104611660048939024386443039714841450736920781748641561160153573517756044169357 396266054606352647516802261222067052995291951452236457227072823705028959161893876255392869883747070609468702793054972162305663651302010745325961025501519615543547110379681) (brN (Nat.ble i4 14) 396290429721291486901867056005778082907105494321108910707713194969982138908457015721830514105216487081073013173647296646482451799478156814671294062520522153608171745726625 377419465886780241224097562243618959619087152949031753699351902719759409616801898839610474149152469460238241785261653143595222702938769772645224520216602237769707673899149)))) (brN (Nat.ble i4 23) (brN (Nat.ble i4 19) (brN (Nat.ble i4 17) (brN (Nat.ble i4 16) 396290429732823643060970178827084655404782945902032761669853884454734980500879400676732299170393368392651561242168506813828004645428199395323494047622105892569328533393569 430258164655701762847791249706494016167176150949526071746335528923749502691526839179776695044159897642910117731846684438690404726670450692001466352895539452535232734450121) (brN (Nat.ble i4 18) 396290240766911412177702655976813032459555014984852558546850648520111698845979446488704054563850913461907331320861997133973652800115916295858756464720363590815771158663585 396290429732823643060970158340599948613249829111433038479034710404252765920011661927502738034068400101110581362988306662802839336661937878557614391518832946231783197266337)) (brN (Nat.ble i4 21) (brN (Nat.ble i4 20) 396290429732823643060970178828334974280897113301491655387471006338485330694190096027715613248454591131862398084743444419359967813238922195522113743404236318475484322615713 723281379348638574713383102294594701384179308975486767178272113018366809551606627762655751003823130342360293957181794222589566678184717987778993123747790107130911543433) (brN (Nat.ble i4 22) 374246283010679529067268612227545943949963310043744218260945710518649653008089401000725247586054430177585740003244022879936730991188063923840299583215380277564260833841289 403829727460178513541468497648705408266158388956688497903147686410468212212467262387653475213038737929063071108823001416431044846262786314517569891693001871091372749607847))) (brN (Nat.ble i4 27) (brN (Nat.ble i4 25) (brN (Nat.ble i4 24) 403838710890018948956257167531229847476338821754575246909459905031278000248506817760266795075371356567262085675087054310625997887055523978021825970198135038752476998783911 396281799011404395202428302724772887988624414482504023020603835374961908858417639006889179752331748443366201660165296384842295462006267077880667094956742007124322935132321) (brN (Nat.ble i4 26) 396290321752250879669368140158371073882340717983272556989432198608243424676784715612768948497725224789908712646439851377934835845133200339138167789536114200475188194726049 79258048153402878335577377004904206115720299409475447200332070781095167966385599113819046935397441513860584723018589361642329795732714632611466407621512535571721840251017)) (brN (Nat.ble i4 29) (brN (Nat.ble i4 28) 169838674614390605785723379473642572964918021184896176034663488779955366516257999059968461512020911397187161004003314638691238044233576916381816419601399662018723022655649 79258048153402878303594763418694185252611770374186527449992204315691542611295748345206956570790234242227569145349744411197352171841877429081632296722881465431382995521673) 362838246987155594644275265758105531562915912898612359209543312541239253404728028360978559564882069200106562786427684574655627394402075768059136712133461918905571593441409)))) ext
private def canon5Idx4N (i4 ext : Nat) : Nat :=
  getPack 512 (brN (Nat.ble i4 15) (brN (Nat.ble i4 7) (brN (Nat.ble i4 3) (brN (Nat.ble i4 1) (brN (Nat.ble i4 0) 71832921338612874178173577615554859734394285859105922559550902599511212491907328306334338478184648550686866484872777201433094661800618081732578118857993951065245788584264861158447157351272971141590968513334458404045312 270785042200911859922286070336191218254230285079671776045788279717438414252873942853829636344655241549073091695752596580658992614459663231353948651928512278595410643742844801813349286665077292078896917359518446818953217) (brN (Nat.ble i4 2) 431051978000431022464135289248091817356710941019171311944601765909973798006677306149486008465509028436987081796834780844238998705326014259927483460312900862520761713878532408040986201748542845911070689970760513031507972 579145680083212027083047378981666029992287322339968274244590739125850114828882114963887096608122257574231422099607960775454707453261648320332067195550688296705161315153437928593618633623358086078693483071697571513110019)) (brN (Nat.ble i4 5) (brN (Nat.ble i4 4) 672912126935614879959266967257053997498579429955881158612947106940989871093045601904295434135396567456371728436832771461218637187931802451981446854245540948524801535685057418973243280759468952079854685117353893259643906 718437967026105422375127763761109528027149121075764696043980664991666025228045709999250982369381480714254544309313150561166559014731190080463985970905426387203001903430114978495022815088063687543385346207771604848482824) (brN (Nat.ble i4 6) 706006167425923748996110052318946728328857415516014265525081134762117561436865467831583711582910510183607092870826912897913617231837511149793479968741864265381763586791547428107892690145519997127032500783708362291025927 694974820725526815003004179029891423328338092304217344839372380257155713267521868558392630311454708413837823435154364094562898355997766058677755298834013265420427239659402053273209272571257153909424830392799618824410630))) (brN (Nat.ble i4 11) (brN (Nat.ble i4 9) (brN (Nat.ble i4 8) 683943474036045690415970692202332013338868579093653341627803623829383623584514557941991706318558022116501061378187419896501972367441359540659527327666464543566545774696344454866134142740278430737144058098288007294751749 1005802368453879056459857838988456629866316766364627597824582170283913436204177761471359941021404325676591512797809294403941638296913400934894967140995899191080332117009063960689336549823759921444392641258769383360311822) (brN (Nat.ble i4 10) 1038960189848709757183623307155424609080654685364198843433809406189287693519933158898165964402427774272845357750098895050722078084829648663013337754515452671705041079952162601766547003379932700159646029888591518514041871 1155016412129293449741921299768480392522169631861798656654756481338642821354317669903752587160477715551531407426237383170327153382646198429379803747419181251951864574186743943840977003504042619627986919644045890349455382)) (brN (Nat.ble i4 13) (brN (Nat.ble i4 12) 1237912859696604131932762656802054059987585322224938901985223243736797496508792946084427098050423044459765330659565385926488042978256133066209609734928253513861123953843413603874320665726624522648532497471905094862396944 1315294141727763007160984148957786609715782758325304118677141011424027618090086096669594388426352961788075028781102144110269083753785295375235269188914646568590027670682559161419616176911465465359779608463192525268869657) (brN (Nat.ble i4 14) 1301698888995974782422804809260697917754202185580236739362745109188647621867427845121172583902480108607000599828556606407201675439169987837073992982769681664495522637769042836308699050731099576495126359922348649988775960 1241026208944200124992026915691434458260611456592796089694814526478127131692172945131014349916687444918755191093476863569928099726204433813316053118538053847781194989067447360512235924125126616508251494700530110834170385)))) (brN (Nat.ble i4 23) (brN (Nat.ble i4 19) (brN (Nat.ble i4 17) (brN (Nat.ble i4 16) 1290667542286267305054237408484367947864522999650244184248641248995186903092746658400383568804184277159716567039048320526264151719575641518945702246171951302619383305523030098431859300013172363366346168934026465999608855 1246541419191506509165443188527695023557890960483679580148380876493488893611793495626858047819057211663598157229085086429835649865172780076794367098766956934442648241506907447913421147316707420108817755397753400951852562) (brN (Nat.ble i4 18) 1279636185405234150443542820305222619832000261056755682481534668011966847851410690694003435036273384844431649091530112139809609344246964873075099287960112197182904420719171275538249020078525313654866205794409518530318869 1268604848907305055880170443954160804324715733939856841936877224332861619762985954677957679494081801986369885198612287038060141480558714555315416286667746687737221335185052183041172446138924188712502292240888494425133076)) (brN (Nat.ble i4 21) (brN (Nat.ble i4 20) 1257573502135633994302911743568507425433625903599782341095836630718205370971193496975080487394847704431358884713213661020870349853077829993091354985148787363250762418987964335397395336913775205952274413090954480365095955 1552920455941517974493142505350042621928421796843747018046032408311175145481127896880915119362698746646411951893446763068986711029631265379041170816703225056229549848713484535422027176698788535141378893910538827308767286) (brN (Nat.ble i4 22) 1591616276506193149366126896050809659553273060969556022104717475390806339480925887825757844559973994935246460994879421709343202344830330385043534787534969569174086219056794083499969901184628751176089107795324661144525879 1571966335197473461236902942256199502088745272474510258295995183981935276607640952137653225793273769170113815251309046835071059030881514598241491134471355959764849159633796483251488241738068319668863979348446017025250356))) (brN (Nat.ble i4 27) (brN (Nat.ble i4 25) (brN (Nat.ble i4 24) 1582998228899997455761638244006648247731277938248963269348529194735593445013092950506928486553330022609863120007121541960329937606623097183214203617453612620644190956317492660508323004925480722515100649414666902287980085 1555419420365970590676059443357545122577864703614629710159405027568046919094747987513389378358659640522637422826506064144686236922830970232338824076208489725278552206790271461531112287357275313453793903245587704981000242) (brN (Nat.ble i4 26) 1566451208865775769493454274365154557908097278146916630354004215026666918306013376913670515879408024184280859077691014138044632170311400349929438122135697631406977507504005844863773538575749967320642381918487202502316595 1621607867109630151038264904504513060114646288867491594140446333975428580010657382640213198532673081479286115007097718202096692780049278047761462323244937628722620976650513046208248091239629360271500718182408308890586704)) (brN (Nat.ble i4 29) (brN (Nat.ble i4 28) 1616092256927615375514166152748973846397582707690487297137699055941453139834277175199848658730561684440211113979200639899925758259299599447652150638745264582046403897038604471482923429386531361927473484273396310927001679 1638154929101654145432826941415177783212198958886518667218962015936287165234578159546662138755002561524603255288608571140443900276179630959443659145510591314433536297544784577848407889686261510432339416269781433140964458) 1668986689699276330447154938874454861862809320426022843436046709981310693027207810829920727192197432322793578049682782260291248027406351956933983481869106674572041021133482514832798992556104234987632564536096449876552847)))) ext

private def canon5G5_3 (i : Fin 317) : G5 :=
  g5FromPair ⟨canon5C4_3N i.1 % 729, Nat.mod_lt _ (by omega)⟩
             ⟨canon5Ex_3N i.1 % 81, Nat.mod_lt _ (by omega)⟩

private def canon5G5_4 (i : Fin 303) : G5 :=
  g5FromPair ⟨canon5C4_4N i.1 % 729, Nat.mod_lt _ (by omega)⟩
             ⟨canon5Ex_4N i.1 % 81, Nat.mod_lt _ (by omega)⟩

private def canon5P3 (i4 : Fin 32) (ext : Fin 81) : Fin 120 :=
  ⟨canon5Perm3N i4.1 ext.1 % 120, Nat.mod_lt _ (by omega)⟩

private def canon5I3 (i4 : Fin 32) (ext : Fin 81) : Fin 317 :=
  ⟨canon5Idx3N i4.1 ext.1 % 317, Nat.mod_lt _ (by omega)⟩

private def canon5P4 (i4 : Fin 31) (ext : Fin 81) : Fin 120 :=
  ⟨canon5Perm4N i4.1 ext.1 % 120, Nat.mod_lt _ (by omega)⟩

private def canon5I4 (i4 : Fin 31) (ext : Fin 81) : Fin 303 :=
  ⟨canon5Idx4N i4.1 ext.1 % 303, Nat.mod_lt _ (by omega)⟩

private def chkCanon5_3 (i4 ext : Nat) : Bool :=
  let f4 : Fin 32 := ⟨i4 % 32, Nat.mod_lt _ (by omega)⟩
  let fe : Fin 81 := ⟨ext % 81, Nat.mod_lt _ (by omega)⟩
  let g := g5FromPair (canon4Code3 f4) fe
  match isQFree5_3 g with
  | false => true
  | true => eqG5B (permG5 (canon5P3 f4 fe) g) (canon5G5_3 (canon5I3 f4 fe))

private theorem chkCanon5_3_all : allRange2 32 81 chkCanon5_3 = true := by decide +kernel

private theorem canon5_3_spec (i4 : Fin 32) (ext : Fin 81)
    (hq : isQFree5_3 (g5FromPair (canon4Code3 i4) ext) = true) :
    permG5 (canon5P3 i4 ext) (g5FromPair (canon4Code3 i4) ext) = canon5G5_3 (canon5I3 i4 ext) := by
  have hchk := allRange2_spec chkCanon5_3_all i4.1 ext.1 i4.2 ext.2
  unfold chkCanon5_3 at hchk
  dsimp only at hchk
  have hf4 : (⟨i4.1 % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) = i4 := Fin.ext (Nat.mod_eq_of_lt i4.2)
  have hfe : (⟨ext.1 % 81, Nat.mod_lt _ (by omega)⟩ : Fin 81) = ext := Fin.ext (Nat.mod_eq_of_lt ext.2)
  rw [hf4, hfe, hq] at hchk
  exact eqG5B_spec _ _ hchk

private def chkCanon5_4 (i4 ext : Nat) : Bool :=
  let f4 : Fin 31 := ⟨i4 % 31, Nat.mod_lt _ (by omega)⟩
  let fe : Fin 81 := ⟨ext % 81, Nat.mod_lt _ (by omega)⟩
  let g := g5FromPair (canon4Code4 f4) fe
  match isQFree5_4 g with
  | false => true
  | true => eqG5B (permG5 (canon5P4 f4 fe) g) (canon5G5_4 (canon5I4 f4 fe))

private theorem chkCanon5_4_all : allRange2 31 81 chkCanon5_4 = true := by decide +kernel

private theorem canon5_4_spec (i4 : Fin 31) (ext : Fin 81)
    (hq : isQFree5_4 (g5FromPair (canon4Code4 i4) ext) = true) :
    permG5 (canon5P4 i4 ext) (g5FromPair (canon4Code4 i4) ext) = canon5G5_4 (canon5I4 i4 ext) := by
  have hchk := allRange2_spec chkCanon5_4_all i4.1 ext.1 i4.2 ext.2
  unfold chkCanon5_4 at hchk
  dsimp only at hchk
  have hf4 : (⟨i4.1 % 31, Nat.mod_lt _ (by omega)⟩ : Fin 31) = i4 := Fin.ext (Nat.mod_eq_of_lt i4.2)
  have hfe : (⟨ext.1 % 81, Nat.mod_lt _ (by omega)⟩ : Fin 81) = ext := Fin.ext (Nat.mod_eq_of_lt ext.2)
  rw [hf4, hfe, hq] at hchk
  exact eqG5B_spec _ _ hchk

/-! ### Section 5: Pure-`ℕ` `Vec27N`, Orbit-Factored Fast Slack & Universal Flag-5 SOS Master -/

private structure Vec27N where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  v16 : Nat
  v17 : Nat
  v18 : Nat
  v19 : Nat
  v20 : Nat
  v21 : Nat
  v22 : Nat
  v23 : Nat
  v24 : Nat
  v25 : Nat
  v26 : Nat

private def brV (c : Bool) (t f : Vec27N) : Vec27N := match c with | true => t | false => f

private def Vec27N.get (v : Vec27N) (k : Fin 27) : Nat :=
  match k.1 with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5 | 6 => v.v6
  | 7 => v.v7 | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | 11 => v.v11 | 12 => v.v12 | 13 => v.v13
  | 14 => v.v14 | 15 => v.v15 | 16 => v.v16 | 17 => v.v17 | 18 => v.v18 | 19 => v.v19 | 20 => v.v20
  | 21 => v.v21 | 22 => v.v22 | 23 => v.v23 | 24 => v.v24 | 25 => v.v25 | _ => v.v26

private def dot27N (u v : Vec27N) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul u.v0 v.v0) (Nat.mul u.v1 v.v1))
                            (Nat.add (Nat.mul u.v2 v.v2) (Nat.mul u.v3 v.v3)))
                   (Nat.add (Nat.add (Nat.mul u.v4 v.v4) (Nat.mul u.v5 v.v5))
                            (Nat.add (Nat.mul u.v6 v.v6) (Nat.mul u.v7 v.v7))))
          (Nat.add (Nat.add (Nat.add (Nat.add (Nat.mul u.v8 v.v8) (Nat.mul u.v9 v.v9))
                                     (Nat.add (Nat.mul u.v10 v.v10) (Nat.mul u.v11 v.v11)))
                            (Nat.add (Nat.add (Nat.mul u.v12 v.v12) (Nat.mul u.v13 v.v13))
                                     (Nat.add (Nat.mul u.v14 v.v14) (Nat.mul u.v15 v.v15))))
                   (Nat.add (Nat.add (Nat.add (Nat.mul u.v16 v.v16) (Nat.mul u.v17 v.v17))
                                     (Nat.add (Nat.mul u.v18 v.v18) (Nat.mul u.v19 v.v19)))
                            (Nat.add (Nat.add (Nat.mul u.v20 v.v20) (Nat.mul u.v21 v.v21))
                                     (Nat.add (Nat.add (Nat.mul u.v22 v.v22) (Nat.mul u.v23 v.v23))
                                              (Nat.add (Nat.mul u.v24 v.v24)
                                                       (Nat.add (Nat.mul u.v25 v.v25) (Nat.mul u.v26 v.v26)))))))

private def sum27N (u : Vec27N) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.add u.v0 u.v1) (Nat.add u.v2 u.v3))
                   (Nat.add (Nat.add u.v4 u.v5) (Nat.add u.v6 u.v7)))
          (Nat.add (Nat.add (Nat.add (Nat.add u.v8 u.v9) (Nat.add u.v10 u.v11))
                            (Nat.add (Nat.add u.v12 u.v13) (Nat.add u.v14 u.v15)))
                   (Nat.add (Nat.add (Nat.add u.v16 u.v17) (Nat.add u.v18 u.v19))
                            (Nat.add (Nat.add u.v20 u.v21)
                                     (Nat.add (Nat.add u.v22 u.v23)
                                              (Nat.add u.v24 (Nat.add u.v25 u.v26))))))

private def dot27Z (u v : Fin 27 → ℤ) : ℤ := ∑ k : Fin 27, u k * v k

private theorem dot27Z_of_nat (u v : Vec27N) (uOff : Nat) :
    dot27Z (fun k => (u.get k : ℤ) - (uOff : ℤ)) (fun k => (v.get k : ℤ) - (uOff : ℤ)) =
      (dot27N u v : ℤ) + 27 * (uOff : ℤ) * (uOff : ℤ) -
        (uOff : ℤ) * ((sum27N u : ℤ) + (sum27N v : ℤ)) := by
  unfold dot27Z dot27N sum27N
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Vec27N.get, Fin.val_zero, Fin.val_succ,
    Nat.add_eq, Nat.mul_eq, add_zero]
  push_cast
  ring

private inductive Obj5Kind
  | eAR | var | e3sum | c4opp | p2bad
  deriving DecidableEq

private def p2BlockG5 (t0x t1x t2x : Fin 3) : Nat :=
  match Nat.beq t1x.1 2 && Nat.beq t2x.1 0 with
  | true => 0
  | false => match Nat.beq t0x.1 1 && Nat.beq t2x.1 2 with
    | true => 1
    | false => match Nat.beq t1x.1 1 && Nat.beq t0x.1 0 with
      | true => 2
      | false => match Nat.beq t2x.1 1 && Nat.beq t0x.1 2 with
        | true => 3
        | false => 4

private def obj5G5 (kind : Obj5Kind) (q : ℕ) (S : ℤ) (g : G5) : ℤ :=
  match kind with
  | .eAR => if g.t01.1 == 0 && g.t02.1 == 2 && g.t12.1 == 2 then -((q : ℤ) * q * S) else 0
  | .var => if g.t01.1 == 2 && g.t02.1 == 2 then -((q : ℤ) * q * S) else 0
  | .e3sum => if g.t01.1 == 0 && g.t02.1 == 0 && g.t12.1 == 0 then -(3 * S) else 0
  | .c4opp =>
      if g.t01.1 == 1 && g.t12.1 == 1 && g.t23.1 == 1 && g.t03.1 == 2 &&
         g.t02.1 == 0 && g.t13.1 == 0 then
        if (g.t04.1 == 2 && g.t24.1 == 2) || (g.t14.1 == 2 && g.t34.1 == 2) then -(1900 * S)
        else 100 * S
      else 0
  | .p2bad =>
      if g.t01.1 == 1 && g.t12.1 == 1 && g.t02.1 == 0 then
        let b3 := p2BlockG5 g.t03 g.t13 g.t23
        let b4 := p2BlockG5 g.t04 g.t14 g.t24
        if b3 < 4 && b4 < 4 && g.t34.1 == 1 &&
           ((b4 + 4 - b3) % 4 == 2 || (b4 + 4 - b3) % 4 == 3) then -(490 * S)
        else 10 * S
      else 0

private def type3Idx (t01 t02 t12 : Fin 3) : Nat :=
  match t01.1, t02.1, t12.1 with
  | 0, 0, 0 => 0
  | 1, 0, 0 => 1
  | 1, 1, 0 => 2
  | 2, 2, 0 => 3
  | 1, 0, 1 => 4
  | 1, 1, 1 => 5
  | _, _, _ => 6

private def flagIdx27 (t0 t1 t2 : Fin 3) : Fin 27 :=
  ⟨t0.1 + 3 * t1.1 + 9 * t2.1, by omega⟩

private structure Flag5Cert where
  q : ℕ
  kind : Obj5Kind
  S : ℕ
  sm : ℕ
  alphaPos : ℕ
  alphaNeg : ℕ
  betaPos : ℕ
  betaNeg : ℕ
  yOff : ℕ
  qOff : ℕ
  uOff : ℕ
  y729N : ℕ → ℕ
  QTabRaw : ℕ → ℕ → ℕ → ℕ
  UN : ℕ → ℕ → Vec27N
  Mdiag : Fin 6 → ℤ

private def Flag5Cert.alphaS (c : Flag5Cert) : ℤ := (c.alphaPos : ℤ) - (c.alphaNeg : ℤ)
private def Flag5Cert.beta_q (c : Flag5Cert) : ℤ := (c.betaPos : ℤ) - (c.betaNeg : ℤ)
private def Flag5Cert.y729 (c : Flag5Cert) (c4 : Fin 729) : ℤ := (c.y729N c4.1 : ℤ) - (c.yOff : ℤ)
private def Flag5Cert.QTabN (c : Flag5Cert) (b i j : ℕ) : ℕ :=
  match Nat.ble i j with | true => c.QTabRaw b i j | false => c.QTabRaw b j i
private def Flag5Cert.QTab (c : Flag5Cert) (b : Fin 6) (i j : Fin 27) : ℤ :=
  (c.QTabN b.1 i.1 j.1 : ℤ) - (c.qOff : ℤ)
private def Flag5Cert.U (c : Flag5Cert) (b : Fin 6) (i k : Fin 27) : ℤ :=
  ((c.UN b.1 i.1).get k : ℤ) - (c.uOff : ℤ)

private theorem Flag5Cert.QTabN_symm (c : Flag5Cert) (b i j : ℕ) :
    c.QTabN b i j = c.QTabN b j i := by
  unfold Flag5Cert.QTabN
  by_cases h1 : i ≤ j
  · by_cases h2 : j ≤ i
    · have : i = j := by omega
      subst this; rfl
    · have hb1 : Nat.ble i j = true := Nat.ble_eq.mpr h1
      have hb2 : Nat.ble j i = false := by cases h : Nat.ble j i <;> [rfl; exact absurd (Nat.ble_eq.mp h) h2]
      simp [hb1, hb2]
  · have h2 : j ≤ i := by omega
    have hb1 : Nat.ble i j = false := by cases h : Nat.ble i j <;> [rfl; exact absurd (Nat.ble_eq.mp h) h1]
    have hb2 : Nat.ble j i = true := Nat.ble_eq.mpr h2
    simp [hb1, hb2]

private theorem Flag5Cert.QTab_symm (c : Flag5Cert) (b : Fin 6) (i j : Fin 27) :
    c.QTab b i j = c.QTab b j i := by
  unfold Flag5Cert.QTab; rw [c.QTabN_symm]

private theorem Flag5Cert.Q_spec_of_nat (c : Flag5Cert)
    (hN : ∀ b : Fin 6, ∀ i j : Fin 27, i.1 ≤ j.1 →
      Nat.add (c.QTabRaw b.1 i.1 j.1)
        (Nat.mul c.sm (Nat.mul c.uOff (Nat.add (sum27N (c.UN b.1 i.1)) (sum27N (c.UN b.1 j.1))))) =
      Nat.add c.qOff
        (Nat.mul c.sm (Nat.add (dot27N (c.UN b.1 i.1) (c.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul c.uOff c.uOff))))) :
    ∀ b : Fin 6, ∀ i j : Fin 27, c.QTab b i j = (c.sm : ℤ) * dot27Z (c.U b i) (c.U b j) := by
  have hle : ∀ b : Fin 6, ∀ i j : Fin 27, i.1 ≤ j.1 →
      c.QTab b i j = (c.sm : ℤ) * dot27Z (c.U b i) (c.U b j) := by
    intro b i j hij
    have hq : c.QTabN b.1 i.1 j.1 = c.QTabRaw b.1 i.1 j.1 := by
      unfold Flag5Cert.QTabN; simp [Nat.ble_eq.mpr hij]
    unfold Flag5Cert.QTab Flag5Cert.U
    rw [hq, dot27Z_of_nat]
    have hZ : ((Nat.add (c.QTabRaw b.1 i.1 j.1)
        (Nat.mul c.sm (Nat.mul c.uOff (Nat.add (sum27N (c.UN b.1 i.1)) (sum27N (c.UN b.1 j.1))))) : ℕ) : ℤ) =
        ((Nat.add c.qOff
        (Nat.mul c.sm (Nat.add (dot27N (c.UN b.1 i.1) (c.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul c.uOff c.uOff)))) : ℕ) : ℤ) := congrArg Nat.cast (hN b i j hij)
    simp only [Nat.add_eq, Nat.mul_eq] at hZ
    push_cast at hZ; linarith
  intro b i j
  by_cases hij : i.1 ≤ j.1
  · exact hle b i j hij
  · rw [c.QTab_symm, hle b j i (by omega)]
    congr 1; unfold dot27Z; refine Finset.sum_congr rfl fun k _ => mul_comm _ _

private def rawSlackG5 (cert : Flag5Cert) (g : G5) : ℤ :=
  let ti := type3Idx g.t01 g.t02 g.t12
  let sos : ℤ :=
    if hti : ti < 6 then
      cert.QTab ⟨ti, hti⟩ (flagIdx27 g.t03 g.t13 g.t23) (flagIdx27 g.t04 g.t14 g.t24)
    else 0
  let edgeTerm : ℤ := cert.beta_q * ((if g.t01.1 == 1 then (cert.q : ℤ) else 0) - 1)
  let regTerm : ℤ := cert.y729 (c4OfG5 g) * ((if g.t04.1 == 1 then (cert.q : ℤ) else 0) - 1)
  obj5G5 cert.kind cert.q cert.S g - (cert.alphaS + edgeTerm + regTerm + sos)

private def symmSlackG5 (cert : Flag5Cert) (g : G5) : ℤ :=
  ∑ p : Fin 120, rawSlackG5 cert (permG5 p g)

/-! #### Pure-`ℕ` Orbit-Factored `symmSlackG5` Checker (`20` `y729` + `~13` `QTab` lookups per graph!) -/

private def numArcsG5 (g : G5) : Nat :=
  Nat.add (Nat.add (Nat.add (match Nat.beq g.t01.1 0 with | true => 0 | false => 1)
                            (match Nat.beq g.t02.1 0 with | true => 0 | false => 1))
                   (Nat.add (match Nat.beq g.t03.1 0 with | true => 0 | false => 1)
                            (match Nat.beq g.t04.1 0 with | true => 0 | false => 1)))
          (Nat.add (Nat.add (match Nat.beq g.t12.1 0 with | true => 0 | false => 1)
                            (match Nat.beq g.t13.1 0 with | true => 0 | false => 1))
                   (Nat.add (Nat.add (match Nat.beq g.t14.1 0 with | true => 0 | false => 1)
                                     (match Nat.beq g.t23.1 0 with | true => 0 | false => 1))
                            (Nat.add (match Nat.beq g.t24.1 0 with | true => 0 | false => 1)
                                     (match Nat.beq g.t34.1 0 with | true => 0 | false => 1))))

private def c4At (g : G5) (a b c d : Fin 5) : Nat :=
  Nat.add (g5Edge g a b).1
    (Nat.add (Nat.mul 3 (g5Edge g a c).1)
      (Nat.add (Nat.mul 9 (g5Edge g a d).1)
        (Nat.add (Nat.mul 27 (g5Edge g b c).1)
          (Nat.add (Nat.mul 81 (g5Edge g b d).1) (Nat.mul 243 (g5Edge g c d).1)))))

private def pair20Tab (idx : Fin 20) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (br (Nat.ble idx.1 9) (br (Nat.ble idx.1 4) (br (Nat.ble idx.1 2) (br (Nat.ble idx.1 1) (br (Nat.ble idx.1 0) (0, 1, 2, 3, 4) (0, 2, 1, 3, 4)) (0, 3, 1, 2, 4)) (br (Nat.ble idx.1 3) (0, 4, 1, 2, 3) (1, 0, 2, 3, 4))) (br (Nat.ble idx.1 7) (br (Nat.ble idx.1 6) (br (Nat.ble idx.1 5) (1, 2, 0, 3, 4) (1, 3, 0, 2, 4)) (1, 4, 0, 2, 3)) (br (Nat.ble idx.1 8) (2, 0, 1, 3, 4) (2, 1, 0, 3, 4)))) (br (Nat.ble idx.1 14) (br (Nat.ble idx.1 12) (br (Nat.ble idx.1 11) (br (Nat.ble idx.1 10) (2, 3, 0, 1, 4) (2, 4, 0, 1, 3)) (3, 0, 1, 2, 4)) (br (Nat.ble idx.1 13) (3, 1, 0, 2, 4) (3, 2, 0, 1, 4))) (br (Nat.ble idx.1 17) (br (Nat.ble idx.1 16) (br (Nat.ble idx.1 15) (3, 4, 0, 1, 2) (4, 0, 1, 2, 3)) (4, 1, 0, 2, 3)) (br (Nat.ble idx.1 18) (4, 2, 0, 1, 3) (4, 3, 0, 1, 2)))))

private def triple60Tab (idx : Fin 60) : Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  (br (Nat.ble idx.1 29) (br (Nat.ble idx.1 14) (br (Nat.ble idx.1 7) (br (Nat.ble idx.1 3) (br (Nat.ble idx.1 1) (br (Nat.ble idx.1 0) (0, 1, 2, 3, 4) (0, 1, 3, 2, 4)) (br (Nat.ble idx.1 2) (0, 1, 4, 2, 3) (0, 2, 1, 3, 4))) (br (Nat.ble idx.1 5) (br (Nat.ble idx.1 4) (0, 2, 3, 1, 4) (0, 2, 4, 1, 3)) (br (Nat.ble idx.1 6) (0, 3, 1, 2, 4) (0, 3, 2, 1, 4)))) (br (Nat.ble idx.1 11) (br (Nat.ble idx.1 9) (br (Nat.ble idx.1 8) (0, 3, 4, 1, 2) (0, 4, 1, 2, 3)) (br (Nat.ble idx.1 10) (0, 4, 2, 1, 3) (0, 4, 3, 1, 2))) (br (Nat.ble idx.1 13) (br (Nat.ble idx.1 12) (1, 0, 2, 3, 4) (1, 0, 3, 2, 4)) (1, 0, 4, 2, 3)))) (br (Nat.ble idx.1 22) (br (Nat.ble idx.1 18) (br (Nat.ble idx.1 16) (br (Nat.ble idx.1 15) (1, 2, 0, 3, 4) (1, 2, 3, 0, 4)) (br (Nat.ble idx.1 17) (1, 2, 4, 0, 3) (1, 3, 0, 2, 4))) (br (Nat.ble idx.1 20) (br (Nat.ble idx.1 19) (1, 3, 2, 0, 4) (1, 3, 4, 0, 2)) (br (Nat.ble idx.1 21) (1, 4, 0, 2, 3) (1, 4, 2, 0, 3)))) (br (Nat.ble idx.1 26) (br (Nat.ble idx.1 24) (br (Nat.ble idx.1 23) (1, 4, 3, 0, 2) (2, 0, 1, 3, 4)) (br (Nat.ble idx.1 25) (2, 0, 3, 1, 4) (2, 0, 4, 1, 3))) (br (Nat.ble idx.1 28) (br (Nat.ble idx.1 27) (2, 1, 0, 3, 4) (2, 1, 3, 0, 4)) (2, 1, 4, 0, 3))))) (br (Nat.ble idx.1 44) (br (Nat.ble idx.1 37) (br (Nat.ble idx.1 33) (br (Nat.ble idx.1 31) (br (Nat.ble idx.1 30) (2, 3, 0, 1, 4) (2, 3, 1, 0, 4)) (br (Nat.ble idx.1 32) (2, 3, 4, 0, 1) (2, 4, 0, 1, 3))) (br (Nat.ble idx.1 35) (br (Nat.ble idx.1 34) (2, 4, 1, 0, 3) (2, 4, 3, 0, 1)) (br (Nat.ble idx.1 36) (3, 0, 1, 2, 4) (3, 0, 2, 1, 4)))) (br (Nat.ble idx.1 41) (br (Nat.ble idx.1 39) (br (Nat.ble idx.1 38) (3, 0, 4, 1, 2) (3, 1, 0, 2, 4)) (br (Nat.ble idx.1 40) (3, 1, 2, 0, 4) (3, 1, 4, 0, 2))) (br (Nat.ble idx.1 43) (br (Nat.ble idx.1 42) (3, 2, 0, 1, 4) (3, 2, 1, 0, 4)) (3, 2, 4, 0, 1)))) (br (Nat.ble idx.1 52) (br (Nat.ble idx.1 48) (br (Nat.ble idx.1 46) (br (Nat.ble idx.1 45) (3, 4, 0, 1, 2) (3, 4, 1, 0, 2)) (br (Nat.ble idx.1 47) (3, 4, 2, 0, 1) (4, 0, 1, 2, 3))) (br (Nat.ble idx.1 50) (br (Nat.ble idx.1 49) (4, 0, 2, 1, 3) (4, 0, 3, 1, 2)) (br (Nat.ble idx.1 51) (4, 1, 0, 2, 3) (4, 1, 2, 0, 3)))) (br (Nat.ble idx.1 56) (br (Nat.ble idx.1 54) (br (Nat.ble idx.1 53) (4, 1, 3, 0, 2) (4, 2, 0, 1, 3)) (br (Nat.ble idx.1 55) (4, 2, 1, 0, 3) (4, 2, 3, 0, 1))) (br (Nat.ble idx.1 58) (br (Nat.ble idx.1 57) (4, 3, 0, 1, 2) (4, 3, 1, 0, 2)) (4, 3, 2, 0, 1))))))

private def perm4_12Grid (hi lo : Nat) : Nat :=
  getPack 1024 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 48211157284907509268916907613109953492244670891765229732274565357964789721074688 148353317464248840133304492161151502702870939858666666746950562469230704349733942) (brN (Nat.ble hi 2) 98282237374578174701110699887130728097557805375215948239612563913597747035404315 498850878091943498158661038079296924940062881242821696298316552358661405550041331)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 598993038271284829023048622627338474150689150209723133312992549469927320178700585 548921958181614163590854830353317699545376015726272414805654550914294362864370958) 949490598898979487048405168545483896387881091593878162864358539359358021379007974)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 1049632759078320817912792753093525445598507360560779599879034536470623936007667228 999561678988650152480598960819504670993194226077328881371696537914990978693337601) (brN (Nat.ble hi 9) 198424397553919505565498284435172277308184074342117385254288561024863661664063569 298566557733260836429885868983213826518810343309018822268964558136129576292722823)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 248495477643590170997692076709193051913497208825568103761626559580496618978393196 649064118360955494455242414901359248756002284693173851820330548025560277493030212) 749206278540296825319629999449400797966628553660075288835006545136826192121689466))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 699135198450626159887436207175380023361315419176624570327668546581193234807359839 1099703839167991483344986545367546220203820495044230318386372535026256893321996855) (brN (Nat.ble hi 16) 1199845999347332814209374129915587769414446764011131755401048532137522807950656109 1149774919257662148777180337641566994809133629527681036893710533581889850636326482)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 348637637822931501862079661257234601124123477792469540776302556691762533607052450 448779798002272832726467245805276150334749746759370977790978553803028448235711704) 398708717912602167294273453531255375729436612275920259283640555247395490921382077)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 799277358629967490751823791723421572571941688143526007342344543692459149436019093 899419518809308821616211376271463121782567957110427444357020540803725064064678347) 849348438719638156184017583997442347177254822626976725849682542248092106750348720) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 1249917079437003479641567922189608544019759898494582473908386530693155765264985736 1350059239616344810505955506737650093230386167461483910923062527804421679893644990) 1299988159526674145073761714463629318625073032978033192415724529248788722579315363)))) lo
private def perm4_23Grid (hi lo : Nat) : Nat :=
  getPack 1024 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 48214782841270825232228677244791781646488667660347265008026707571022896000140288 198428023110282821528810054066854105462428071110699420530040703237921767943129169) (brN (Nat.ble hi 2) 348641263379294817825391430888916429278367474561051576052054698904820639886118050 98285862930941490664422469518812556251801802143797983515364706126655853314469915)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 248499103199953486961003846340874880067741205594150139037378701793554725257458796 398712343468965483257585223162937203883680609044502294559392697460453597200447677) 148356943020612156096616261792833330857114936627248702022702704682288810628799542)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 298570183289624152393197638614895654673054340077600857544716700349187682571788423 448783423558636148689779015436957978488993743527953013066730696016086554514777304) (brN (Nat.ble hi 9) 949494224455342803011716938177165724542125088362460198140110681572416127658073574 1099707464724354799308298314999228048358064491812812353662124677239314999601062455)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 1249920704993366795604879691821290372174003895263164509184138672906213871544051336 999565304545013468443910730451186499147438222845910916647448680128049084972403201) 1149778544814025464740492107273248822963377626296263072169462675794947956915392082))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 1299991785083037461037073484095311146779317029746615227691476671461846828858380963 1049636384634684133876104522725207273752751357329361635154786678683682042286732828) (brN (Nat.ble hi 16) 1199849624903696130172685899547269597568690760779713790676800674350580914229721709 1350062865172708126469267276369331921384630164230065946198814670017479786172710590)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 498854503648306814121972807710978753094306878011403731574068694571719511829106931 649067743917318810418554184533041076910246281461755887096082690238618383772095812) 799280984186330806715135561355103400726185684912108042618096685905517255715084693)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 548925583737977479554166599984999527699620012494854450081406693127352469143436558 699138824006989475850747976807061851515559415945206605603420688794251341086425439) 849352064276001472147329353629124175331498819395558761125434684461150213029414320) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 598996663827648144986360392259020302304933146978305168588744691682985426457766185 749209904096660141282941769081082626120872550428657324110758687349884298400755066) 899423144365672137579523145903144949936811953879009479632772683016783170343743947)))) lo
private def perm4_12N (c : Nat) : Nat := perm4_12Grid (Nat.div c 27) (Nat.mod c 27)
private def perm4_23N (c : Nat) : Nat := perm4_23Grid (Nat.div c 27) (Nat.mod c 27)

private def permOfPair20N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 30) 1) (brN (Nat.ble (Nat.div i 30) 0) 608760628795111946738588012549391472492860041531271119506752905 906664951145650366340241304506139116973957329797132343216524955) (brN (Nat.ble (Nat.div i 30) 2) 1191810255302218598551943165078513980484924924672336867770620465 1425034543056927475845590334856870640672886775865061203986589000)) (Nat.mod i 30)
private def permOfPair20 (idx : Fin 20) (s : Fin 6) : Fin 120 := ⟨permOfPair20N (6 * idx.1 + s.1) % 120, Nat.mod_lt _ (by omega)⟩
private def pair20OfPermAN (i : Nat) : Nat :=
  getPack 32 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 212108311063620722144303514727653692792554499923941313776707 727234144655613106671737476467251185356286483358879894902917) 830959768992094736501323059074099934046790290561562758756751) (Nat.mod i 40)
private def pair20OfPermSN (i : Nat) : Nat :=
  getPack 8 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 442699343958303260563399508392185920 376771167833829604822406988253518107) 946805328255388651130534351808578243) (Nat.mod i 40)
private def pair20OfPerm (p : Fin 120) : Fin 20 × Fin 6 := (⟨pair20OfPermAN p.1 % 20, Nat.mod_lt _ (by omega)⟩, ⟨pair20OfPermSN p.1 % 6, Nat.mod_lt _ (by omega)⟩)
private def permOfTriple60N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 30) 1) (brN (Nat.ble (Nat.div i 30) 0) 375643113649741499610304205479333161345801565953428052380778624 764344977583884659174470154114927768822038384607029594904072094) (brN (Nat.ble (Nat.div i 30) 2) 1153046841518027818738636102750522376298275203260631137427365564 1541748705452170978302802051386116983774512021914232679950659034)) (Nat.mod i 30)
private def permOfTriple60 (idx : Fin 60) (b : Fin 2) : Fin 120 := ⟨permOfTriple60N (2 * idx.1 + b.1) % 120, Nat.mod_lt _ (by omega)⟩
private def triple60OfPermAN (i : Nat) : Nat :=
  getPack 64 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 532851789941343157078507970416117340951766796955290646423991506813849600 1093755620029719134723999240493234330103348986439614125192755380240078100) 1654659450118095112369490510570351319254931175923937603961519253666306600) (Nat.mod i 40)
private def triple60OfPermBN (i : Nat) : Nat :=
  getPack 4 322380218563901113254980 (Nat.mod i 40)
private def triple60OfPerm (p : Fin 120) : Fin 60 × Fin 2 := (⟨triple60OfPermAN p.1 % 60, Nat.mod_lt _ (by omega)⟩, ⟨triple60OfPermBN p.1 % 2, Nat.mod_lt _ (by omega)⟩)
private def swapPos14N (i : Nat) : Nat :=
  getPack 128 (brN (Nat.ble (Nat.div i 40) 1) (brN (Nat.ble (Nat.div i 40) 0) 384673668435276298396113079197044758839612047411004894357538074945043117633775716245 1300921065949821197596088506456828189119270028929133984579336784177902601489806331426) 1499776995155930466737618311085214458334441869717576514265342836767142958958797792734) (Nat.mod i 40)
private def swapPos14 (p : Fin 120) : Fin 120 := ⟨swapPos14N p.1 % 120, Nat.mod_lt _ (by omega)⟩

private theorem pair20OfPerm_left (a : Fin 20) (s : Fin 6) :
    pair20OfPerm (permOfPair20 a s) = (a, s) := by decide +kernel +revert

private theorem pair20OfPerm_right (p : Fin 120) :
    permOfPair20 (pair20OfPerm p).1 (pair20OfPerm p).2 = p := by decide +kernel +revert

private theorem triple60OfPerm_left (a : Fin 60) (b : Fin 2) :
    triple60OfPerm (permOfTriple60 a b) = (a, b) := by decide +kernel +revert

private theorem triple60OfPerm_right (p : Fin 120) :
    permOfTriple60 (triple60OfPerm p).1 (triple60OfPerm p).2 = p := by decide +kernel +revert

private theorem swapPos14_invol (p : Fin 120) : swapPos14 (swapPos14 p) = p := by decide +kernel +revert

private theorem p5Tab_swapPos14_01 (p : Fin 120) :
    p5Tab (swapPos14 p) 0 = p5Tab p 0 ∧ p5Tab (swapPos14 p) 4 = p5Tab p 1 := by decide +kernel +revert

private theorem sum120_via_pair20 (f : Fin 120 → ℤ) :
    (∑ p : Fin 120, f p) = ∑ i : Fin 20, ∑ s : Fin 6, f (permOfPair20 i s) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun x _ => permOfPair20 x.1 x.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x₁ _ x₂ _ h
    have h1 := congrArg pair20OfPerm h
    simpa only [pair20OfPerm_left] using h1
  · intro p _
    exact ⟨pair20OfPerm p, Finset.mem_univ _, pair20OfPerm_right p⟩

private theorem sum120_via_triple60 (f : Fin 120 → ℤ) :
    (∑ p : Fin 120, f p) = ∑ i : Fin 60, (f (permOfTriple60 i 0) + f (permOfTriple60 i 1)) := by
  have hpart : (∑ p : Fin 120, f p) =
      (∑ p ∈ (Finset.univ : Finset (Fin 120)).filter (fun p => (triple60OfPerm p).2 = 0), f p) +
      (∑ p ∈ (Finset.univ : Finset (Fin 120)).filter (fun p => ¬((triple60OfPerm p).2 = 0)), f p) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => (triple60OfPerm p).2 = 0) f).symm
  have h0 : (∑ p ∈ (Finset.univ : Finset (Fin 120)).filter (fun p => (triple60OfPerm p).2 = 0), f p) =
      ∑ i : Fin 60, f (permOfTriple60 i 0) := by
    symm
    refine Finset.sum_bij (fun i _ => permOfTriple60 i 0) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [triple60OfPerm_left]⟩
    · intro i₁ _ i₂ _ h
      have h1 := congrArg (fun p => (triple60OfPerm p).1) h
      simpa only [triple60OfPerm_left] using h1
    · intro p hp
      have hb0 : (triple60OfPerm p).2 = 0 := (Finset.mem_filter.mp hp).2
      refine ⟨(triple60OfPerm p).1, Finset.mem_univ _, ?_⟩
      rw [← hb0]; exact triple60OfPerm_right p
  have h1 : (∑ p ∈ (Finset.univ : Finset (Fin 120)).filter (fun p => ¬((triple60OfPerm p).2 = 0)), f p) =
      ∑ i : Fin 60, f (permOfTriple60 i 1) := by
    symm
    refine Finset.sum_bij (fun i _ => permOfTriple60 i 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [triple60OfPerm_left]; dsimp only; decide⟩
    · intro i₁ _ i₂ _ h
      have h1 := congrArg (fun p => (triple60OfPerm p).1) h
      simpa only [triple60OfPerm_left] using h1
    · intro p hp
      have hb1 : (triple60OfPerm p).2 = 1 := by
        have hne : (triple60OfPerm p).2.1 ≠ 0 := fun h0' => (Finset.mem_filter.mp hp).2 (Fin.ext h0')
        have hlt := (triple60OfPerm p).2.2
        exact Fin.ext (by omega)
      refine ⟨(triple60OfPerm p).1, Finset.mem_univ _, ?_⟩
      rw [← hb1]; exact triple60OfPerm_right p
  rw [hpart, h0, h1, Finset.sum_add_distrib]

private def chkPerm4_12 (hi lo : Nat) : Bool :=
  let c : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
  Nat.beq (perm4_12N c.1) (c4At (g5FromPair c ⟨0, by omega⟩) 0 2 1 3)

private theorem chkPerm4_12_all : allRange2 27 27 chkPerm4_12 = true := by decide +kernel

private theorem perm4_12N_spec (c : Fin 729) :
    let g := g5FromPair c ⟨0, by omega⟩
    perm4_12N c.1 = c4At g 0 2 1 3 := by
  have hchk := allRange2_spec chkPerm4_12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  unfold chkPerm4_12 at hchk; dsimp only at hchk
  have hcN : (27 * (c.1 / 27) + c.1 % 27) % 729 = c.1 := by omega
  simp only [hcN] at hchk
  exact Nat.beq_eq.mp hchk

private def chkPerm4_23 (hi lo : Nat) : Bool :=
  let c : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
  Nat.beq (perm4_23N c.1) (c4At (g5FromPair c ⟨0, by omega⟩) 0 1 3 2)

private theorem chkPerm4_23_all : allRange2 27 27 chkPerm4_23 = true := by decide +kernel

private theorem perm4_23N_spec (c : Fin 729) :
    let g := g5FromPair c ⟨0, by omega⟩
    perm4_23N c.1 = c4At g 0 1 3 2 := by
  have hchk := allRange2_spec chkPerm4_23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  unfold chkPerm4_23 at hchk; dsimp only at hchk
  have hcN : (27 * (c.1 / 27) + c.1 % 27) % 729 = c.1 := by omega
  simp only [hcN] at hchk
  exact Nat.beq_eq.mp hchk

private theorem c4At_lt (g : G5) (a b c d : Fin 5) : c4At g a b c d < 729 := by
  unfold c4At
  simp only [Nat.add_eq, Nat.mul_eq]
  have := (g5Edge g a b).2; have := (g5Edge g a c).2; have := (g5Edge g a d).2
  have := (g5Edge g b c).2; have := (g5Edge g b d).2; have := (g5Edge g c d).2
  omega

private theorem flipTrit_flip (t : Fin 3) : flipTrit (flipTrit t) = t := by
  revert t; decide +kernel

private theorem g5Edge_flip (g : G5) (i j : Fin 5) :
    g5Edge g j i = flipTrit (g5Edge g i j) := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (flipTrit_flip _).symm

private theorem c4At_swap12 (g : G5) (a b c d : Fin 5) (_hbc : b ≠ c) :
    perm4_12N (c4At g a b c d) = c4At g a c b d := by
  have hlt := c4At_lt g a b c d
  have hs := perm4_12N_spec ⟨c4At g a b c d, hlt⟩
  dsimp only at hs
  rw [hs]
  have h1 := (g5Edge g a b).2; have h2 := (g5Edge g a c).2; have h3 := (g5Edge g a d).2
  have h4 := (g5Edge g b c).2; have h5 := (g5Edge g b d).2; have h6 := (g5Edge g c d).2
  have hfl : (g5Edge g c b).1 = (flipTrit (g5Edge g b c)).1 := by rw [g5Edge_flip]
  have hm0 : (c4At g a b c d) % 3 = (g5Edge g a b).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm1 : (c4At g a b c d / 3) % 3 = (g5Edge g a c).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm2 : (c4At g a b c d / 9) % 3 = (g5Edge g a d).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm3 : (c4At g a b c d / 27) % 3 = (g5Edge g b c).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm4 : (c4At g a b c d / 81) % 3 = (g5Edge g b d).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm5 : (c4At g a b c d / 243) % 3 = (g5Edge g c d).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hfl2 : (flipTrit ⟨(c4At g a b c d / 27) % 3, by omega⟩).1 = (g5Edge g c b).1 := by
    rw [hfl]; exact congrArg (fun t => (flipTrit t).1) (Fin.ext hm3)
  let g' := g5FromPair ⟨c4At g a b c d, hlt⟩ ⟨0, by omega⟩
  have he02 : (g5Edge g' 0 2).1 = (g5Edge g a c).1 := hm1
  have he01 : (g5Edge g' 0 1).1 = (g5Edge g a b).1 := hm0
  have he03 : (g5Edge g' 0 3).1 = (g5Edge g a d).1 := hm2
  have he21 : (g5Edge g' 2 1).1 = (g5Edge g c b).1 := hfl2
  have he23 : (g5Edge g' 2 3).1 = (g5Edge g c d).1 := hm5
  have he13 : (g5Edge g' 1 3).1 = (g5Edge g b d).1 := hm4
  change c4At g' 0 2 1 3 = c4At g a c b d
  unfold c4At
  rw [he02, he01, he03, he21, he23, he13]

private theorem c4At_swap23 (g : G5) (a b c d : Fin 5) (_hcd : c ≠ d) :
    perm4_23N (c4At g a b c d) = c4At g a b d c := by
  have hlt := c4At_lt g a b c d
  have hs := perm4_23N_spec ⟨c4At g a b c d, hlt⟩
  dsimp only at hs
  rw [hs]
  have h1 := (g5Edge g a b).2; have h2 := (g5Edge g a c).2; have h3 := (g5Edge g a d).2
  have h4 := (g5Edge g b c).2; have h5 := (g5Edge g b d).2; have h6 := (g5Edge g c d).2
  have hfl : (g5Edge g d c).1 = (flipTrit (g5Edge g c d)).1 := by rw [g5Edge_flip]
  have hm0 : (c4At g a b c d) % 3 = (g5Edge g a b).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm1 : (c4At g a b c d / 3) % 3 = (g5Edge g a c).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm2 : (c4At g a b c d / 9) % 3 = (g5Edge g a d).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm3 : (c4At g a b c d / 27) % 3 = (g5Edge g b c).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm4 : (c4At g a b c d / 81) % 3 = (g5Edge g b d).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hm5 : (c4At g a b c d / 243) % 3 = (g5Edge g c d).1 := by unfold c4At; simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hfl2 : (flipTrit ⟨(c4At g a b c d / 243) % 3, by omega⟩).1 = (g5Edge g d c).1 := by
    rw [hfl]; exact congrArg (fun t => (flipTrit t).1) (Fin.ext hm5)
  let g' := g5FromPair ⟨c4At g a b c d, hlt⟩ ⟨0, by omega⟩
  have he01 : (g5Edge g' 0 1).1 = (g5Edge g a b).1 := hm0
  have he03 : (g5Edge g' 0 3).1 = (g5Edge g a d).1 := hm2
  have he02 : (g5Edge g' 0 2).1 = (g5Edge g a c).1 := hm1
  have he13 : (g5Edge g' 1 3).1 = (g5Edge g b d).1 := hm4
  have he12 : (g5Edge g' 1 2).1 = (g5Edge g b c).1 := hm3
  have he32 : (g5Edge g' 3 2).1 = (g5Edge g d c).1 := hfl2
  change c4At g' 0 1 3 2 = c4At g a b d c
  unfold c4At
  rw [he01, he03, he02, he13, he12, he32]

private theorem pair20_p5Tab_0 (idx : Fin 20) (s : Fin 6) :
    p5Tab (permOfPair20 idx s) 0 = (pair20Tab idx).1 := by decide +kernel +revert

private theorem pair20_p5Tab_s0 (idx : Fin 20) :
    p5Tab (permOfPair20 idx 0) 1 = (pair20Tab idx).2.2.1 ∧
    p5Tab (permOfPair20 idx 0) 2 = (pair20Tab idx).2.2.2.1 ∧
    p5Tab (permOfPair20 idx 0) 3 = (pair20Tab idx).2.2.2.2 := by decide +kernel +revert

private theorem pair20_p5Tab_s1 (idx : Fin 20) :
    p5Tab (permOfPair20 idx 1) 1 = (pair20Tab idx).2.2.1 ∧
    p5Tab (permOfPair20 idx 1) 2 = (pair20Tab idx).2.2.2.2 ∧
    p5Tab (permOfPair20 idx 1) 3 = (pair20Tab idx).2.2.2.1 := by decide +kernel +revert

private theorem pair20_p5Tab_s2 (idx : Fin 20) :
    p5Tab (permOfPair20 idx 2) 1 = (pair20Tab idx).2.2.2.1 ∧
    p5Tab (permOfPair20 idx 2) 2 = (pair20Tab idx).2.2.1 ∧
    p5Tab (permOfPair20 idx 2) 3 = (pair20Tab idx).2.2.2.2 := by decide +kernel +revert

private theorem pair20_p5Tab_s3 (idx : Fin 20) :
    p5Tab (permOfPair20 idx 3) 1 = (pair20Tab idx).2.2.2.1 ∧
    p5Tab (permOfPair20 idx 3) 2 = (pair20Tab idx).2.2.2.2 ∧
    p5Tab (permOfPair20 idx 3) 3 = (pair20Tab idx).2.2.1 := by decide +kernel +revert

private theorem pair20_p5Tab_s4 (idx : Fin 20) :
    p5Tab (permOfPair20 idx 4) 1 = (pair20Tab idx).2.2.2.2 ∧
    p5Tab (permOfPair20 idx 4) 2 = (pair20Tab idx).2.2.1 ∧
    p5Tab (permOfPair20 idx 4) 3 = (pair20Tab idx).2.2.2.1 := by decide +kernel +revert

private theorem pair20_p5Tab_s5 (idx : Fin 20) :
    p5Tab (permOfPair20 idx 5) 1 = (pair20Tab idx).2.2.2.2 ∧
    p5Tab (permOfPair20 idx 5) 2 = (pair20Tab idx).2.2.2.1 ∧
    p5Tab (permOfPair20 idx 5) 3 = (pair20Tab idx).2.2.1 := by decide +kernel +revert

private theorem pair20_rem_ne (idx : Fin 20) :
    (pair20Tab idx).2.2.1 ≠ (pair20Tab idx).2.2.2.1 ∧
    (pair20Tab idx).2.2.1 ≠ (pair20Tab idx).2.2.2.2 ∧
    (pair20Tab idx).2.2.2.1 ≠ (pair20Tab idx).2.2.2.2 := by decide +kernel +revert

private theorem y729N_pair20_inv (yN : ℕ → ℕ)
    (h12 : ∀ c : Fin 729, yN (perm4_12N c.1) = yN c.1)
    (h23 : ∀ c : Fin 729, yN (perm4_23N c.1) = yN c.1)
    (g : G5) (idx : Fin 20) (s : Fin 6) :
    let (a, _, r0, r1, r2) := pair20Tab idx
    yN (c4OfG5 (permG5 (permOfPair20 idx s) g)).1 = yN (c4At g a r0 r1 r2) := by
  have hs12 : ∀ a b c d : Fin 5, b ≠ c → yN (c4At g a c b d) = yN (c4At g a b c d) := fun a b c d hbc => by
    rw [← c4At_swap12 g a b c d hbc]; exact h12 ⟨c4At g a b c d, c4At_lt g a b c d⟩
  have hs23 : ∀ a b c d : Fin 5, c ≠ d → yN (c4At g a b d c) = yN (c4At g a b c d) := fun a b c d hcd => by
    rw [← c4At_swap23 g a b c d hcd]; exact h23 ⟨c4At g a b c d, c4At_lt g a b c d⟩
  have hc4eq : ∀ p : Fin 120, (c4OfG5 (permG5 p g)).1 =
      c4At g (p5Tab p 0) (p5Tab p 1) (p5Tab p 2) (p5Tab p 3) := fun _ => by
    unfold c4OfG5 permG5 c4At; simp only [Nat.add_eq, Nat.mul_eq]; ring
  dsimp only
  rw [hc4eq]
  have h0 := pair20_p5Tab_0 idx s
  have hr0 := pair20_p5Tab_s0 idx
  have hr1 := pair20_p5Tab_s1 idx
  have hr2 := pair20_p5Tab_s2 idx
  have hr3 := pair20_p5Tab_s3 idx
  have hr4 := pair20_p5Tab_s4 idx
  have hr5 := pair20_p5Tab_s5 idx
  have hne := pair20_rem_ne idx
  rcases hpair : pair20Tab idx with ⟨a, e, r0, r1, r2⟩
  rw [hpair] at h0 hr0 hr1 hr2 hr3 hr4 hr5 hne
  dsimp only at h0 hr0 hr1 hr2 hr3 hr4 hr5 hne
  fin_cases s <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h0 ⊢
  · rw [h0, hr0.1, hr0.2.1, hr0.2.2]
  · rw [h0, hr1.1, hr1.2.1, hr1.2.2, hs23 a r0 r1 r2 hne.2.2]
  · rw [h0, hr2.1, hr2.2.1, hr2.2.2, hs12 a r0 r1 r2 hne.1]
  · rw [h0, hr3.1, hr3.2.1, hr3.2.2, hs23 a r1 r0 r2 hne.2.1, hs12 a r0 r1 r2 hne.1]
  · rw [h0, hr4.1, hr4.2.1, hr4.2.2, hs12 a r0 r2 r1 hne.2.1, hs23 a r0 r1 r2 hne.2.2]
  · rw [h0, hr5.1, hr5.2.1, hr5.2.2, hs23 a r2 r0 r1 hne.1, hs12 a r0 r2 r1 hne.2.1, hs23 a r0 r1 r2 hne.2.2]

-- Pure-`ℕ` fast orbit-factored evaluators (using ONLY `Nat.add`, `Nat.mul`, `Nat.ble`, `Nat.beq`!)
private def sumRangeNat (n : Nat) (off : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => Nat.add (f off) (sumRangeNat k (Nat.add off 1) f)

private def regPairPos (c : Flag5Cert) (g : G5) (idx : Nat) : Nat :=
  let (a, e, r0, r1, r2) := pair20Tab ⟨idx % 20, Nat.mod_lt _ (by omega)⟩
  let yv := c.y729N (c4At g a r0 r1 r2)
  match Nat.beq (g5Edge g a e).1 1 with
  | true => Nat.mul (Nat.sub c.q 1) yv
  | false => 0

private def regPairNeg (c : Flag5Cert) (g : G5) (idx : Nat) : Nat :=
  let (a, e, r0, r1, r2) := pair20Tab ⟨idx % 20, Nat.mod_lt _ (by omega)⟩
  let yv := c.y729N (c4At g a r0 r1 r2)
  match Nat.beq (g5Edge g a e).1 1 with
  | true => 0
  | false => yv

private def sosTripleSum (c : Flag5Cert) (g : G5) (idx : Nat) : Nat :=
  let (a, b, c', d, e) := triple60Tab ⟨idx % 60, Nat.mod_lt _ (by omega)⟩
  let ti := type3Idx (g5Edge g a b) (g5Edge g a c') (g5Edge g b c')
  match Nat.ble ti 5 with
  | false => 0
  | true =>
    let f3 := Nat.add (Nat.add (g5Edge g a d).1 (Nat.mul 3 (g5Edge g b d).1)) (Nat.mul 9 (g5Edge g c' d).1)
    let f4 := Nat.add (Nat.add (g5Edge g a e).1 (Nat.mul 3 (g5Edge g b e).1)) (Nat.mul 9 (g5Edge g c' e).1)
    c.QTabN ti f3 f4

private def sosTripleCnt (g : G5) (idx : Nat) : Nat :=
  let (a, b, c', _, _) := triple60Tab ⟨idx % 60, Nat.mod_lt _ (by omega)⟩
  let ti := type3Idx (g5Edge g a b) (g5Edge g a c') (g5Edge g b c')
  match Nat.ble ti 5 with | true => 1 | false => 0

private def objTriplePos (kind : Obj5Kind) (S : Nat) (g : G5) (idx : Nat) : Nat :=
  match kind with
  | .eAR | .var | .e3sum => 0
  | .c4opp =>
    let (a, b, c', d, e) := triple60Tab ⟨idx % 60, Nat.mod_lt _ (by omega)⟩
    match Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0 with
    | false => 0
    | true =>
      let chk (x y : Fin 5) : Nat :=
        match Nat.beq (g5Edge g c' x).1 1 && Nat.beq (g5Edge g a x).1 2 && Nat.beq (g5Edge g b x).1 0 with
        | false => 0
        | true =>
          match (Nat.beq (g5Edge g a y).1 2 && Nat.beq (g5Edge g c' y).1 2) ||
                (Nat.beq (g5Edge g b y).1 2 && Nat.beq (g5Edge g x y).1 2) with
          | true => 0
          | false => Nat.mul 100 S
      Nat.add (chk d e) (chk e d)
  | .p2bad =>
    let (a, b, c', d, e) := triple60Tab ⟨idx % 60, Nat.mod_lt _ (by omega)⟩
    match Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0 with
    | false => 0
    | true =>
      let bd := p2BlockG5 (g5Edge g a d) (g5Edge g b d) (g5Edge g c' d)
      let be := p2BlockG5 (g5Edge g a e) (g5Edge g b e) (g5Edge g c' e)
      let chk (bx by_ : Nat) (x y : Fin 5) : Nat :=
        match Nat.ble bx 3 && Nat.ble by_ 3 && Nat.beq (g5Edge g x y).1 1 &&
              (Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 2 ||
               Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 3) with
        | true => 0
        | false => Nat.mul 10 S
      Nat.add (chk bd be d e) (chk be bd e d)

private def objTripleNeg (kind : Obj5Kind) (q S : Nat) (g : G5) (idx : Nat) : Nat :=
  let (a, b, c', d, e) := triple60Tab ⟨idx % 60, Nat.mod_lt _ (by omega)⟩
  match kind with
  | .eAR =>
    match Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 2 && Nat.beq (g5Edge g b c').1 2 with
    | true => Nat.mul 2 (Nat.mul (Nat.mul q q) S)
    | false => 0
  | .var =>
    match Nat.beq (g5Edge g a b).1 2 && Nat.beq (g5Edge g a c').1 2 with
    | true => Nat.mul 2 (Nat.mul (Nat.mul q q) S)
    | false => 0
  | .e3sum =>
    match Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 0 && Nat.beq (g5Edge g b c').1 0 with
    | true => Nat.mul 6 S
    | false => 0
  | .c4opp =>
    match Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0 with
    | false => 0
    | true =>
      let chk (x y : Fin 5) : Nat :=
        match Nat.beq (g5Edge g c' x).1 1 && Nat.beq (g5Edge g a x).1 2 && Nat.beq (g5Edge g b x).1 0 with
        | false => 0
        | true =>
          match (Nat.beq (g5Edge g a y).1 2 && Nat.beq (g5Edge g c' y).1 2) ||
                (Nat.beq (g5Edge g b y).1 2 && Nat.beq (g5Edge g x y).1 2) with
          | true => Nat.mul 1900 S
          | false => 0
      Nat.add (chk d e) (chk e d)
  | .p2bad =>
    match Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0 with
    | false => 0
    | true =>
      let bd := p2BlockG5 (g5Edge g a d) (g5Edge g b d) (g5Edge g c' d)
      let be := p2BlockG5 (g5Edge g a e) (g5Edge g b e) (g5Edge g c' e)
      let chk (bx by_ : Nat) (x y : Fin 5) : Nat :=
        match Nat.ble bx 3 && Nat.ble by_ 3 && Nat.beq (g5Edge g x y).1 1 &&
              (Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 2 ||
               Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 3) with
        | true => Nat.mul 490 S
        | false => 0
      Nat.add (chk bd be d e) (chk be bd e d)

private def fastSlackLHS (c : Flag5Cert) (g : G5) : Nat :=
  let m := numArcsG5 g
  let objN := sumRangeNat 60 0 (objTripleNeg c.kind c.q c.S g)
  let regP := sumRangeNat 20 0 (regPairPos c g)
  let sosN := sumRangeNat 60 0 (sosTripleSum c g)
  Nat.add objN
    (Nat.add (Nat.mul 120 c.alphaPos)
      (Nat.add (Nat.mul 6 (Nat.mul c.betaPos (Nat.mul c.q m)))
        (Nat.add (Nat.mul 120 c.betaNeg)
          (Nat.add (Nat.mul 6 regP)
            (Nat.add (Nat.mul 120 c.yOff) (Nat.mul 2 sosN))))))

private def fastSlackRHS (c : Flag5Cert) (g : G5) : Nat :=
  let m := numArcsG5 g
  let objP := sumRangeNat 60 0 (objTriplePos c.kind c.S g)
  let regN := sumRangeNat 20 0 (regPairNeg c g)
  let cnt6 := sumRangeNat 60 0 (sosTripleCnt g)
  Nat.add objP
    (Nat.add (Nat.mul 120 c.alphaNeg)
      (Nat.add (Nat.mul 6 (Nat.mul c.betaNeg (Nat.mul c.q m)))
        (Nat.add (Nat.mul 120 c.betaPos)
          (Nat.add (Nat.mul 6 regN)
            (Nat.add (Nat.mul 6 (Nat.mul c.q (Nat.mul m c.yOff)))
              (Nat.mul 2 (Nat.mul cnt6 c.qOff)))))))

private def fastSlackNonneg (c : Flag5Cert) (g : G5) : Bool :=
  Nat.ble (fastSlackLHS c g) (fastSlackRHS c g)

private theorem sumRangeNat_eq_fin (n : Nat) (f : Nat → Nat) :
    (sumRangeNat n 0 f : ℤ) = ∑ i : Fin n, (f i.1 : ℤ) := by
  have hgen : ∀ k off, (sumRangeNat k off f : ℤ) = ∑ i : Fin k, (f (off + i.1) : ℤ) := by
    intro k; induction k with
    | zero => intro off; simp [sumRangeNat]
    | succ k ih =>
      intro off; unfold sumRangeNat
      simp only [Nat.add_eq]
      rw [Nat.cast_add, ih (off + 1), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 1; refine Finset.sum_congr rfl fun i _ => by congr 2; omega
  simpa only [Nat.zero_add] using hgen n 0

private theorem sum_arcs_pair20 (g : G5) :
    (∑ i : Fin 20, if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (1 : ℤ) else 0) =
      (numArcsG5 g : ℤ) := by
  have hpair_ind : ∀ t : Fin 3,
      (if t.1 == 1 then (1 : ℤ) else 0) + (if (flipTrit t).1 == 1 then (1 : ℤ) else 0) =
      ((match Nat.beq t.1 0 with | true => 0 | false => 1 : Nat) : ℤ) := by
    intro ⟨t, ht⟩; interval_cases t <;> rfl
  have h20 : (∑ i : Fin 20, if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (1 : ℤ) else 0) =
      ((if g.t01.1 == 1 then 1 else 0) + (if (flipTrit g.t01).1 == 1 then 1 else 0)) +
      ((if g.t02.1 == 1 then 1 else 0) + (if (flipTrit g.t02).1 == 1 then 1 else 0)) +
      ((if g.t03.1 == 1 then 1 else 0) + (if (flipTrit g.t03).1 == 1 then 1 else 0)) +
      ((if g.t04.1 == 1 then 1 else 0) + (if (flipTrit g.t04).1 == 1 then 1 else 0)) +
      ((if g.t12.1 == 1 then 1 else 0) + (if (flipTrit g.t12).1 == 1 then 1 else 0)) +
      ((if g.t13.1 == 1 then 1 else 0) + (if (flipTrit g.t13).1 == 1 then 1 else 0)) +
      ((if g.t14.1 == 1 then 1 else 0) + (if (flipTrit g.t14).1 == 1 then 1 else 0)) +
      ((if g.t23.1 == 1 then 1 else 0) + (if (flipTrit g.t23).1 == 1 then 1 else 0)) +
      ((if g.t24.1 == 1 then 1 else 0) + (if (flipTrit g.t24).1 == 1 then 1 else 0)) +
      ((if g.t34.1 == 1 then 1 else 0) + (if (flipTrit g.t34).1 == 1 then 1 else 0)) := by
    have hidx : ∀ k : Fin 20, g5Edge g (pair20Tab k).1 (pair20Tab k).2.1 =
        match k.1 with
        | 0 => g.t01 | 1 => g.t02 | 2 => g.t03 | 3 => g.t04
        | 4 => flipTrit g.t01 | 5 => g.t12 | 6 => g.t13 | 7 => g.t14
        | 8 => flipTrit g.t02 | 9 => flipTrit g.t12 | 10 => g.t23 | 11 => g.t24
        | 12 => flipTrit g.t03 | 13 => flipTrit g.t13 | 14 => flipTrit g.t23 | 15 => g.t34
        | 16 => flipTrit g.t04 | 17 => flipTrit g.t14 | 18 => flipTrit g.t24 | _ => flipTrit g.t34 := by
      intro k; fin_cases k <;> rfl
    simp_rw [hidx]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    ring
  rw [h20, hpair_ind g.t01, hpair_ind g.t02, hpair_ind g.t03, hpair_ind g.t04,
      hpair_ind g.t12, hpair_ind g.t13, hpair_ind g.t14, hpair_ind g.t23,
      hpair_ind g.t24, hpair_ind g.t34]
  unfold numArcsG5; simp only [Nat.add_eq]; push_cast; ring

private theorem symmSlackG5_eq_fast (c : Flag5Cert) (hq1 : 1 ≤ c.q)
    (h12 : ∀ c4 : Fin 729, c.y729N (perm4_12N c4.1) = c.y729N c4.1)
    (h23 : ∀ c4 : Fin 729, c.y729N (perm4_23N c4.1) = c.y729N c4.1) (g : G5) :
    symmSlackG5 c g = (fastSlackRHS c g : ℤ) - (fastSlackLHS c g : ℤ) := by
  unfold symmSlackG5 rawSlackG5
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  -- 1. alphaS
  have hAlpha : (∑ _p : Fin 120, c.alphaS) = 120 * ((c.alphaPos : ℤ) - (c.alphaNeg : ℤ)) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; unfold Flag5Cert.alphaS; simp
  -- 2. edgeTerm: note `(permG5 p g).t01` has same 120-sum as `(permG5 p g).t04` via swap14!
  -- Actually `sum120_via_pair20` uses `(p 0, p 4)`, so swap `1 ↔ 4` inside `Fin 120`!
  have hEdge : (∑ p : Fin 120, c.beta_q * ((if (permG5 p g).t01.1 == 1 then (c.q : ℤ) else 0) - 1)) =
      6 * c.beta_q * ((c.q : ℤ) * (numArcsG5 g : ℤ) - 20) := by
    -- Biject `p` via swapping outputs 1 and 4 so `(permG5 p g).t01` becomes `(permG5 p' g).t04`!
    have hsw : (∑ p : Fin 120, c.beta_q * ((if (permG5 p g).t01.1 == 1 then (c.q : ℤ) else 0) - 1)) =
        ∑ p : Fin 120, c.beta_q * ((if (permG5 p g).t04.1 == 1 then (c.q : ℤ) else 0) - 1) := by
      refine Finset.sum_bij (fun p _ => swapPos14 p) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro p₁ _ p₂ _ h; have h1 := congrArg swapPos14 h; simpa only [swapPos14_invol] using h1
      · intro p _; exact ⟨swapPos14 p, Finset.mem_univ _, swapPos14_invol p⟩
      · intro p _
        have h01 := p5Tab_swapPos14_01 p
        unfold permG5; dsimp only; rw [h01.1, h01.2]
    rw [hsw, sum120_via_pair20]
    have hpair : ∀ i : Fin 20,
        (∑ s : Fin 6, c.beta_q * ((if (permG5 (permOfPair20 i s) g).t04.1 == 1 then (c.q : ℤ) else 0) - 1)) =
        6 * (c.beta_q * ((if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (c.q : ℤ) else 0) - 1)) := by
      intro i
      have h0 : ∀ s : Fin 6, p5Tab (permOfPair20 i s) 0 = (pair20Tab i).1 := by revert i; decide +kernel
      have h4 : ∀ s : Fin 6, p5Tab (permOfPair20 i s) 4 = (pair20Tab i).2.1 := by revert i; decide +kernel
      have hc : ∀ s ∈ (Finset.univ : Finset (Fin 6)),
          c.beta_q * ((if (permG5 (permOfPair20 i s) g).t04.1 == 1 then (c.q : ℤ) else 0) - 1) =
          c.beta_q * ((if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (c.q : ℤ) else 0) - 1) := by
        intro s _; unfold permG5; dsimp only; rw [h0 s, h4 s]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hq_pull : (∑ i : Fin 20, if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (c.q : ℤ) else 0) =
        (c.q : ℤ) * (numArcsG5 g : ℤ) := by
      rw [← sum_arcs_pair20 g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hq_pull]; simp; ring
  -- 3. regTerm via `sum120_via_pair20` + `y729N_pair20_inv`
  have hReg : (∑ p : Fin 120, c.y729 (c4OfG5 (permG5 p g)) * ((if (permG5 p g).t04.1 == 1 then (c.q : ℤ) else 0) - 1)) =
      6 * ((sumRangeNat 20 0 (regPairPos c g) : ℤ) - (sumRangeNat 20 0 (regPairNeg c g) : ℤ)) +
        120 * (c.yOff : ℤ) - 6 * (c.q : ℤ) * (numArcsG5 g : ℤ) * (c.yOff : ℤ) := by
    rw [sum120_via_pair20]
    have hpair : ∀ i : Fin 20,
        (∑ s : Fin 6, c.y729 (c4OfG5 (permG5 (permOfPair20 i s) g)) *
          ((if (permG5 (permOfPair20 i s) g).t04.1 == 1 then (c.q : ℤ) else 0) - 1)) =
        6 * (((regPairPos c g i.1 : ℤ) - (regPairNeg c g i.1 : ℤ)) +
             (c.yOff : ℤ) * (1 - if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (c.q : ℤ) else 0)) := by
      intro i
      have h0 : ∀ s : Fin 6, p5Tab (permOfPair20 i s) 0 = (pair20Tab i).1 := by revert i; decide +kernel
      have h4 : ∀ s : Fin 6, p5Tab (permOfPair20 i s) 4 = (pair20Tab i).2.1 := by revert i; decide +kernel
      have hmod20 : (⟨i.1 % 20, Nat.mod_lt _ (by omega)⟩ : Fin 20) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      have hc : ∀ s ∈ (Finset.univ : Finset (Fin 6)),
          c.y729 (c4OfG5 (permG5 (permOfPair20 i s) g)) *
            ((if (permG5 (permOfPair20 i s) g).t04.1 == 1 then (c.q : ℤ) else 0) - 1) =
          ((regPairPos c g i.1 : ℤ) - (regPairNeg c g i.1 : ℤ)) +
            (c.yOff : ℤ) * (1 - if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (c.q : ℤ) else 0) := by
        intro s _
        have hy := y729N_pair20_inv c.y729N h12 h23 g i s
        unfold Flag5Cert.y729 regPairPos regPairNeg
        rw [hmod20]
        have ht04 : (permG5 (permOfPair20 i s) g).t04 = g5Edge g (pair20Tab i).1 (pair20Tab i).2.1 := by
          unfold permG5; dsimp only; rw [h0 s, h4 s]
        rw [ht04]
        rcases hpair_eq : pair20Tab i with ⟨a, e, r0, r1, r2⟩
        dsimp only at hy
        rw [hpair_eq] at hy
        dsimp only at hy
        rw [hy]
        have hqsub : ((Nat.sub c.q 1 : ℕ) : ℤ) = (c.q : ℤ) - 1 := by simp only [Nat.sub_eq]; omega
        dsimp only
        cases hbeq : Nat.beq (g5Edge g a e).1 1
        · dsimp only
          have hne : ((g5Edge g a e).1 == 1) = false := hbeq
          simp only [hne, Bool.false_eq_true, ↓reduceIte]; push_cast; ring
        · dsimp only
          have heq : ((g5Edge g a e).1 == 1) = true := hbeq
          simp only [heq, ↓reduceIte]; simp only [Nat.mul_eq]; push_cast; rw [hqsub]; ring
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul, Nat.cast_ofNat]
    simp_rw [hpair, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
             ← sumRangeNat_eq_fin, ← Finset.mul_sum, Finset.sum_sub_distrib,
             Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hq_pull : (∑ i : Fin 20, if (g5Edge g (pair20Tab i).1 (pair20Tab i).2.1).1 == 1 then (c.q : ℤ) else 0) =
        (c.q : ℤ) * (numArcsG5 g : ℤ) := by
      rw [← sum_arcs_pair20 g, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hq_pull]; simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
  -- 4. sosTerm via `sum120_via_triple60` + `QTab_symm`
  have hSos : (∑ p : Fin 120,
        if hti : type3Idx (permG5 p g).t01 (permG5 p g).t02 (permG5 p g).t12 < 6 then
          c.QTab ⟨type3Idx (permG5 p g).t01 (permG5 p g).t02 (permG5 p g).t12, hti⟩
            (flagIdx27 (permG5 p g).t03 (permG5 p g).t13 (permG5 p g).t23)
            (flagIdx27 (permG5 p g).t04 (permG5 p g).t14 (permG5 p g).t24)
        else 0) =
      2 * (sumRangeNat 60 0 (sosTripleSum c g) : ℤ) - 2 * (sumRangeNat 60 0 (sosTripleCnt g) : ℤ) * (c.qOff : ℤ) := by
    rw [sum120_via_triple60, sumRangeNat_eq_fin, sumRangeNat_eq_fin]
    have h60 : ∀ i : Fin 60,
        (let p0 := permOfTriple60 i 0; let p1 := permOfTriple60 i 1
         (if hti : type3Idx (permG5 p0 g).t01 (permG5 p0 g).t02 (permG5 p0 g).t12 < 6 then
            c.QTab ⟨_, hti⟩ (flagIdx27 (permG5 p0 g).t03 (permG5 p0 g).t13 (permG5 p0 g).t23)
              (flagIdx27 (permG5 p0 g).t04 (permG5 p0 g).t14 (permG5 p0 g).t24) else 0) +
         (if hti : type3Idx (permG5 p1 g).t01 (permG5 p1 g).t02 (permG5 p1 g).t12 < 6 then
            c.QTab ⟨_, hti⟩ (flagIdx27 (permG5 p1 g).t03 (permG5 p1 g).t13 (permG5 p1 g).t23)
              (flagIdx27 (permG5 p1 g).t04 (permG5 p1 g).t14 (permG5 p1 g).t24) else 0)) =
        2 * (sosTripleSum c g i.1 : ℤ) - 2 * (sosTripleCnt g i.1 : ℤ) * (c.qOff : ℤ) := by
      intro i
      have hp : p5Tab (permOfTriple60 i 0) 0 = (triple60Tab i).1 ∧
          p5Tab (permOfTriple60 i 0) 1 = (triple60Tab i).2.1 ∧
          p5Tab (permOfTriple60 i 0) 2 = (triple60Tab i).2.2.1 ∧
          p5Tab (permOfTriple60 i 0) 3 = (triple60Tab i).2.2.2.1 ∧
          p5Tab (permOfTriple60 i 0) 4 = (triple60Tab i).2.2.2.2 ∧
          p5Tab (permOfTriple60 i 1) 0 = (triple60Tab i).1 ∧
          p5Tab (permOfTriple60 i 1) 1 = (triple60Tab i).2.1 ∧
          p5Tab (permOfTriple60 i 1) 2 = (triple60Tab i).2.2.1 ∧
          p5Tab (permOfTriple60 i 1) 3 = (triple60Tab i).2.2.2.2 ∧
          p5Tab (permOfTriple60 i 1) 4 = (triple60Tab i).2.2.2.1 := by revert i; decide +kernel
      have hmod60 : (⟨i.1 % 60, Nat.mod_lt _ (by omega)⟩ : Fin 60) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
      unfold sosTripleSum sosTripleCnt permG5 Flag5Cert.QTab flagIdx27
      dsimp only
      rw [hmod60, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
          hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2]
      simp only [Nat.add_eq, Nat.mul_eq]
      rcases triple60Tab i with ⟨a, b, c', d, e⟩
      dsimp only
      set ti := type3Idx (g5Edge g a b) (g5Edge g a c') (g5Edge g b c')
      by_cases hti : ti < 6
      · have hti_ble : Nat.ble ti 5 = true := Nat.ble_eq.mpr (by omega)
        rw [hti_ble]; dsimp only
        simp only [hti, ↓reduceDIte]
        rw [c.QTabN_symm ti ((g5Edge g a e).1 + 3 * (g5Edge g b e).1 + 9 * (g5Edge g c' e).1)
          ((g5Edge g a d).1 + 3 * (g5Edge g b d).1 + 9 * (g5Edge g c' d).1)]
        push_cast; ring
      · have hti_ble : Nat.ble ti 5 = false := by cases h : Nat.ble ti 5 <;> [rfl; exact absurd (by have := Nat.ble_eq.mp h; omega) hti]
        rw [hti_ble]; dsimp only
        simp only [hti, ↓reduceDIte]; push_cast; ring
    simp_rw [h60, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  -- 5. objTerm via `sum120_via_triple60`
  have hObj : (∑ p : Fin 120, obj5G5 c.kind c.q c.S (permG5 p g)) =
      (sumRangeNat 60 0 (objTriplePos c.kind c.S g) : ℤ) - (sumRangeNat 60 0 (objTripleNeg c.kind c.q c.S g) : ℤ) := by
    rw [sum120_via_triple60, sumRangeNat_eq_fin, sumRangeNat_eq_fin, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : p5Tab (permOfTriple60 i 0) 0 = (triple60Tab i).1 ∧
        p5Tab (permOfTriple60 i 0) 1 = (triple60Tab i).2.1 ∧
        p5Tab (permOfTriple60 i 0) 2 = (triple60Tab i).2.2.1 ∧
        p5Tab (permOfTriple60 i 0) 3 = (triple60Tab i).2.2.2.1 ∧
        p5Tab (permOfTriple60 i 0) 4 = (triple60Tab i).2.2.2.2 ∧
        p5Tab (permOfTriple60 i 1) 0 = (triple60Tab i).1 ∧
        p5Tab (permOfTriple60 i 1) 1 = (triple60Tab i).2.1 ∧
        p5Tab (permOfTriple60 i 1) 2 = (triple60Tab i).2.2.1 ∧
        p5Tab (permOfTriple60 i 1) 3 = (triple60Tab i).2.2.2.2 ∧
        p5Tab (permOfTriple60 i 1) 4 = (triple60Tab i).2.2.2.1 := by revert i; decide +kernel
    have hmod60 : (⟨i.1 % 60, Nat.mod_lt _ (by omega)⟩ : Fin 60) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
    unfold obj5G5 objTriplePos objTripleNeg permG5
    dsimp only
    rw [hmod60, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
        hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2]
    rcases triple60Tab i with ⟨a, b, c', d, e⟩
    dsimp only
    cases c.kind
    · -- eAR
      dsimp only
      by_cases hcond : ((g5Edge g a b).1 == 0 && (g5Edge g a c').1 == 2 && (g5Edge g b c').1 == 2) = true
      · have hb : (Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 2 && Nat.beq (g5Edge g b c').1 2) = true := hcond
        rw [hb]; dsimp only
        simp only [hcond, ↓reduceIte, Nat.mul_eq]; push_cast; ring
      · have hbf : (Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 2 && Nat.beq (g5Edge g b c').1 2) = false := by
          cases h0 : (Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 2 && Nat.beq (g5Edge g b c').1 2)
          · rfl
          · exact absurd h0 hcond
        rw [hbf]; dsimp only
        simp only [hcond]; simp
    · -- var
      dsimp only
      by_cases hcond : ((g5Edge g a b).1 == 2 && (g5Edge g a c').1 == 2) = true
      · have hb : (Nat.beq (g5Edge g a b).1 2 && Nat.beq (g5Edge g a c').1 2) = true := hcond
        rw [hb]; dsimp only
        simp only [hcond, ↓reduceIte, Nat.mul_eq]; push_cast; ring
      · have hbf : (Nat.beq (g5Edge g a b).1 2 && Nat.beq (g5Edge g a c').1 2) = false := by
          cases h0 : (Nat.beq (g5Edge g a b).1 2 && Nat.beq (g5Edge g a c').1 2)
          · rfl
          · exact absurd h0 hcond
        rw [hbf]; dsimp only
        simp only [hcond]; simp
    · -- e3sum
      dsimp only
      by_cases hcond : ((g5Edge g a b).1 == 0 && (g5Edge g a c').1 == 0 && (g5Edge g b c').1 == 0) = true
      · have hb : (Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 0 && Nat.beq (g5Edge g b c').1 0) = true := hcond
        rw [hb]; dsimp only
        simp only [hcond, ↓reduceIte, Nat.mul_eq]; push_cast; ring
      · have hbf : (Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 0 && Nat.beq (g5Edge g b c').1 0) = false := by
          cases h0 : (Nat.beq (g5Edge g a b).1 0 && Nat.beq (g5Edge g a c').1 0 && Nat.beq (g5Edge g b c').1 0)
          · rfl
          · exact absurd h0 hcond
        rw [hbf]; dsimp only
        simp only [hcond]; simp
    · -- c4opp
      dsimp only
      by_cases hp3 : (Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0) = true
      · rw [hp3]; dsimp only
        have hp3' : (g5Edge g a b).1 = 1 ∧ (g5Edge g b c').1 = 1 ∧ (g5Edge g a c').1 = 0 := by
          simp only [Bool.and_eq_true, Nat.beq_eq] at hp3; exact ⟨hp3.1.1, hp3.1.2, hp3.2⟩
        have hterm : ∀ x y : Fin 5,
            (if ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g c' x).1 == 1 &&
                (g5Edge g a x).1 == 2 && (g5Edge g a c').1 == 0 && (g5Edge g b x).1 == 0) = true then
              if ((g5Edge g a y).1 == 2 && (g5Edge g c' y).1 == 2 ||
                 (g5Edge g b y).1 == 2 && (g5Edge g x y).1 == 2) = true then -(1900 * (c.S : ℤ))
              else 100 * (c.S : ℤ)
            else 0) =
            ((match Nat.beq (g5Edge g c' x).1 1 && Nat.beq (g5Edge g a x).1 2 && Nat.beq (g5Edge g b x).1 0 with
              | false => 0
              | true => match (Nat.beq (g5Edge g a y).1 2 && Nat.beq (g5Edge g c' y).1 2) ||
                              (Nat.beq (g5Edge g b y).1 2 && Nat.beq (g5Edge g x y).1 2) with
                | true => 0 | false => Nat.mul 100 c.S : Nat) : ℤ) -
            ((match Nat.beq (g5Edge g c' x).1 1 && Nat.beq (g5Edge g a x).1 2 && Nat.beq (g5Edge g b x).1 0 with
              | false => 0
              | true => match (Nat.beq (g5Edge g a y).1 2 && Nat.beq (g5Edge g c' y).1 2) ||
                              (Nat.beq (g5Edge g b y).1 2 && Nat.beq (g5Edge g x y).1 2) with
                | true => Nat.mul 1900 c.S | false => 0 : Nat) : ℤ) := by
          intro x y
          have h1 : ((g5Edge g a b).1 == 1) = true := beq_iff_eq.mpr hp3'.1
          have h2 : ((g5Edge g b c').1 == 1) = true := beq_iff_eq.mpr hp3'.2.1
          have h3 : ((g5Edge g a c').1 == 0) = true := beq_iff_eq.mpr hp3'.2.2
          have hcond_eq : ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g c' x).1 == 1 &&
              (g5Edge g a x).1 == 2 && (g5Edge g a c').1 == 0 && (g5Edge g b x).1 == 0) =
              (Nat.beq (g5Edge g c' x).1 1 && Nat.beq (g5Edge g a x).1 2 && Nat.beq (g5Edge g b x).1 0) := by
            rw [h1, h2, h3]
            have e1 : ((g5Edge g c' x).1 == 1) = Nat.beq (g5Edge g c' x).1 1 := rfl
            have e2 : ((g5Edge g a x).1 == 2) = Nat.beq (g5Edge g a x).1 2 := rfl
            have e3 : ((g5Edge g b x).1 == 0) = Nat.beq (g5Edge g b x).1 0 := rfl
            rw [e1, e2, e3]
            cases Nat.beq (g5Edge g c' x).1 1 <;> cases Nat.beq (g5Edge g a x).1 2 <;>
              cases Nat.beq (g5Edge g b x).1 0 <;> rfl
          rw [hcond_eq]
          cases hcnd : (Nat.beq (g5Edge g c' x).1 1 && Nat.beq (g5Edge g a x).1 2 && Nat.beq (g5Edge g b x).1 0)
          · dsimp only; simp
          · dsimp only
            simp only [↓reduceIte]
            cases ho : ((Nat.beq (g5Edge g a y).1 2 && Nat.beq (g5Edge g c' y).1 2) ||
                        (Nat.beq (g5Edge g b y).1 2 && Nat.beq (g5Edge g x y).1 2))
            · dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_eq]; push_cast; ring
            · dsimp only; simp only [↓reduceIte, Nat.mul_eq]; push_cast; ring
        rw [hterm d e, hterm e d]; simp only [Nat.add_eq]; push_cast; ring
      · have hp3f : (Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0) = false := by
          cases h0 : (Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0)
          · rfl
          · exact absurd h0 hp3
        rw [hp3f]; dsimp only
        have hno : ∀ x : Fin 5, ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g c' x).1 == 1 &&
            (g5Edge g a x).1 == 2 && (g5Edge g a c').1 == 0 && (g5Edge g b x).1 == 0) = false := fun x => by
          refine Bool.eq_false_iff.mpr fun ht => hp3 ?_
          simp only [Bool.and_eq_true, beq_iff_eq] at ht
          simp only [Bool.and_eq_true, Nat.beq_eq]
          exact ⟨⟨ht.1.1.1.1.1, ht.1.1.1.1.2⟩, ht.1.2⟩
        rw [hno d, hno e]; simp
    · -- p2bad
      dsimp only
      by_cases hp3 : (Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0) = true
      · rw [hp3]; dsimp only
        have hterm : ∀ x y : Fin 5,
            let bx := p2BlockG5 (g5Edge g a x) (g5Edge g b x) (g5Edge g c' x)
            let by_ := p2BlockG5 (g5Edge g a y) (g5Edge g b y) (g5Edge g c' y)
            (if ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = true then
              if bx < 4 ∧ by_ < 4 ∧ ((g5Edge g x y).1 == 1) = true ∧
                 (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3)) = true then -(490 * (c.S : ℤ))
              else 10 * (c.S : ℤ)
            else 0) =
            ((match Nat.ble bx 3 && Nat.ble by_ 3 && Nat.beq (g5Edge g x y).1 1 &&
                    (Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 2 ||
                     Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 3) with
              | true => 0 | false => Nat.mul 10 c.S : Nat) : ℤ) -
            ((match Nat.ble bx 3 && Nat.ble by_ 3 && Nat.beq (g5Edge g x y).1 1 &&
                    (Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 2 ||
                     Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 3) with
              | true => Nat.mul 490 c.S | false => 0 : Nat) : ℤ) := by
          intro x y
          dsimp only
          set bx := p2BlockG5 (g5Edge g a x) (g5Edge g b x) (g5Edge g c' x)
          set by_ := p2BlockG5 (g5Edge g a y) (g5Edge g b y) (g5Edge g c' y)
          have hb1 : decide (bx < 4) = Nat.ble bx 3 := by
            cases h : Nat.ble bx 3
            · have : ¬(bx ≤ 3) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
              simp [show ¬(bx < 4) by omega]
            · have := Nat.ble_eq.mp h; simp [show bx < 4 by omega]
          have hb2 : decide (by_ < 4) = Nat.ble by_ 3 := by
            cases h : Nat.ble by_ 3
            · have : ¬(by_ ≤ 3) := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
              simp [show ¬(by_ < 4) by omega]
            · have := Nat.ble_eq.mp h; simp [show by_ < 4 by omega]
          have hcond : (decide (bx < 4) && decide (by_ < 4) && ((g5Edge g x y).1 == 1) &&
              (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3))) =
              (Nat.ble bx 3 && Nat.ble by_ 3 && Nat.beq (g5Edge g x y).1 1 &&
              (Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 2 ||
               Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 3)) := by
            rw [hb1, hb2]; rfl
          have hp3b : ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = true := hp3
          simp only [hp3b, ↓reduceIte]
          cases hcnd : (Nat.ble bx 3 && Nat.ble by_ 3 && Nat.beq (g5Edge g x y).1 1 &&
              (Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 2 ||
               Nat.beq (Nat.mod (Nat.sub (Nat.add by_ 4) bx) 4) 3))
          · have hnc : ¬ (bx < 4 ∧ by_ < 4 ∧ ((g5Edge g x y).1 == 1) = true ∧
                (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3)) = true) := by
              intro hx
              have ht : (decide (bx < 4) && decide (by_ < 4) && ((g5Edge g x y).1 == 1) &&
                  (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3))) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨hx.1, hx.2.1⟩, hx.2.2.1⟩, hx.2.2.2⟩
              rw [hcond, hcnd] at ht; cases ht
            simp only [hnc, ↓reduceIte, Nat.mul_eq]; push_cast; ring
          · have hcnd' : bx < 4 ∧ by_ < 4 ∧ ((g5Edge g x y).1 == 1) = true ∧
                (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3)) = true := by
              rw [← hcond] at hcnd; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
              exact ⟨hcnd.1.1.1, hcnd.1.1.2, hcnd.1.2, hcnd.2⟩
            rw [ite_eq_left' hcnd']; simp only [Nat.mul_eq]; push_cast; ring
        have htd := hterm d e
        have hte := hterm e d
        have hl : (if ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = true then
            let b3 := p2BlockG5 (g5Edge g a d) (g5Edge g b d) (g5Edge g c' d)
            let b4 := p2BlockG5 (g5Edge g a e) (g5Edge g b e) (g5Edge g c' e)
            if (decide (b3 < 4) && decide (b4 < 4) && ((g5Edge g d e).1 == 1) &&
               (((b4 + 4 - b3) % 4 == 2) || ((b4 + 4 - b3) % 4 == 3))) = true then -(490 * (c.S : ℤ))
            else 10 * (c.S : ℤ) else 0) =
            (if ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = true then
              let bx := p2BlockG5 (g5Edge g a d) (g5Edge g b d) (g5Edge g c' d)
              let by_ := p2BlockG5 (g5Edge g a e) (g5Edge g b e) (g5Edge g c' e)
              if bx < 4 ∧ by_ < 4 ∧ ((g5Edge g d e).1 == 1) = true ∧
                 (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3)) = true then -(490 * (c.S : ℤ))
              else 10 * (c.S : ℤ) else 0) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
        have hr : (if ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = true then
            let b3 := p2BlockG5 (g5Edge g a e) (g5Edge g b e) (g5Edge g c' e)
            let b4 := p2BlockG5 (g5Edge g a d) (g5Edge g b d) (g5Edge g c' d)
            if (decide (b3 < 4) && decide (b4 < 4) && ((g5Edge g e d).1 == 1) &&
               (((b4 + 4 - b3) % 4 == 2) || ((b4 + 4 - b3) % 4 == 3))) = true then -(490 * (c.S : ℤ))
            else 10 * (c.S : ℤ) else 0) =
            (if ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = true then
              let bx := p2BlockG5 (g5Edge g a e) (g5Edge g b e) (g5Edge g c' e)
              let by_ := p2BlockG5 (g5Edge g a d) (g5Edge g b d) (g5Edge g c' d)
              if bx < 4 ∧ by_ < 4 ∧ ((g5Edge g e d).1 == 1) = true ∧
                 (((by_ + 4 - bx) % 4 == 2) || ((by_ + 4 - bx) % 4 == 3)) = true then -(490 * (c.S : ℤ))
              else 10 * (c.S : ℤ) else 0) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
        rw [hl, hr, htd, hte]; simp only [Nat.add_eq]; push_cast; ring
      · have hp3f : (Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0) = false := by
          cases h0 : (Nat.beq (g5Edge g a b).1 1 && Nat.beq (g5Edge g b c').1 1 && Nat.beq (g5Edge g a c').1 0)
          · rfl
          · exact absurd h0 hp3
        have hp3b : ((g5Edge g a b).1 == 1 && (g5Edge g b c').1 == 1 && (g5Edge g a c').1 == 0) = false := hp3f
        rw [hp3f]; dsimp only; rw [hp3b]; simp
  rw [hObj, hAlpha, hEdge, hReg, hSos]
  unfold fastSlackRHS fastSlackLHS Flag5Cert.beta_q
  simp only [Nat.add_eq, Nat.mul_eq]
  generalize sumRangeNat 60 0 (objTriplePos c.kind c.S g) = oP
  generalize sumRangeNat 60 0 (objTripleNeg c.kind c.q c.S g) = oN
  generalize sumRangeNat 20 0 (regPairPos c g) = rP
  generalize sumRangeNat 20 0 (regPairNeg c g) = rN
  generalize sumRangeNat 60 0 (sosTripleSum c g) = sS
  generalize sumRangeNat 60 0 (sosTripleCnt g) = sC
  generalize numArcsG5 g = nA
  push_cast; ring

private theorem symmSlackG5_nonneg_of_fast (c : Flag5Cert) (hq1 : 1 ≤ c.q)
    (h12 : ∀ c4 : Fin 729, c.y729N (perm4_12N c4.1) = c.y729N c4.1)
    (h23 : ∀ c4 : Fin 729, c.y729N (perm4_23N c4.1) = c.y729N c4.1)
    {g : G5} (hfast : fastSlackNonneg c g = true) :
    0 ≤ symmSlackG5 c g := by
  rw [symmSlackG5_eq_fast c hq1 h12 h23 g]
  have hle : fastSlackLHS c g ≤ fastSlackRHS c g := Nat.ble_eq.mp hfast
  omega

private theorem sum5Z_psd_block (V : Finset ℕ) (hn : 5 ≤ V.card)
    (D : CH.Digraph) (b : Fin 6) (sm M : ℤ) (hsm : 0 ≤ sm) (hM : 0 ≤ M)
    (Q U : Fin 27 → Fin 27 → ℤ)
    (hQ : ∀ i j : Fin 27, Q i j = sm * dot27Z (U i) (U j))
    (hdiag : ∀ i : Fin 27, Q i i ≤ M) :
    -(M * fall4 V.card) ≤
      sum5Z V (fun a b' c d e =>
        if type3Idx (trit D a b') (trit D a c) (trit D b' c) = b.1 then
          Q (flagIdx27 (trit D a d) (trit D b' d) (trit D c d))
            (flagIdx27 (trit D a e) (trit D b' e) (trit D c e))
        else 0) := by
  unfold sum5Z fall4
  have hinner : ∀ a ∈ V, ∀ b' ∈ V.erase a, ∀ c ∈ (V.erase a).erase b',
      -(M * ((V.card : ℤ) - 3)) ≤
      ∑ d ∈ ((V.erase a).erase b').erase c,
        ∑ e ∈ (((V.erase a).erase b').erase c).erase d,
          (if type3Idx (trit D a b') (trit D a c) (trit D b' c) = b.1 then
            Q (flagIdx27 (trit D a d) (trit D b' d) (trit D c d))
              (flagIdx27 (trit D a e) (trit D b' e) (trit D c e))
          else 0) := by
    intro a ha b' hb c hc
    set W := ((V.erase a).erase b').erase c
    have hWcard : (W.card : ℤ) = (V.card : ℤ) - 3 := by
      have : W.card = V.card - 3 := by
        rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
      omega
    by_cases hty : type3Idx (trit D a b') (trit D a c) (trit D b' c) = b.1
    · simp only [hty, ↓reduceIte]
      set fl : ℕ → Fin 27 := fun x => flagIdx27 (trit D a x) (trit D b' x) (trit D c x)
      have hsplit : (∑ d ∈ W, ∑ e ∈ W.erase d, Q (fl d) (fl e)) + (∑ d ∈ W, Q (fl d) (fl d)) =
          ∑ d ∈ W, ∑ e ∈ W, Q (fl d) (fl e) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [add_comm]
        exact Finset.add_sum_erase W (fun e => Q (fl d) (fl e)) hd
      have hsq : 0 ≤ ∑ d ∈ W, ∑ e ∈ W, Q (fl d) (fl e) := by
        have h1 : (∑ d ∈ W, ∑ e ∈ W, Q (fl d) (fl e)) =
            sm * ∑ k : Fin 27, (∑ d ∈ W, U (fl d) k) * (∑ e ∈ W, U (fl e) k) := by
          have hrw : ∀ d ∈ W, ∑ e ∈ W, Q (fl d) (fl e) =
              sm * ∑ k : Fin 27, U (fl d) k * ∑ e ∈ W, U (fl e) k := fun d _ => by
            have ha' : ∀ e ∈ W, Q (fl d) (fl e) = sm * ∑ k : Fin 27, U (fl d) k * U (fl e) k :=
              fun e _ => hQ (fl d) (fl e)
            rw [Finset.sum_congr rfl ha', ← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl hrw, ← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun k _ => ?_; rw [← Finset.sum_mul]
        rw [h1]
        exact mul_nonneg hsm (Finset.sum_nonneg fun k _ => mul_self_nonneg _)
      have hdb : (∑ d ∈ W, Q (fl d) (fl d)) ≤ (W.card : ℤ) * M := by
        calc (∑ d ∈ W, Q (fl d) (fl d))
            ≤ ∑ _d ∈ W, M := Finset.sum_le_sum fun d _ => hdiag (fl d)
          _ = (W.card : ℤ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hWcard] at hdb; linarith
    · simp only [hty, ↓reduceIte, Finset.sum_const_zero]
      have : 0 ≤ M * ((V.card : ℤ) - 3) := mul_nonneg hM (by omega)
      linarith
  have hsum :
      (∑ a ∈ V, ∑ b' ∈ V.erase a, ∑ _c ∈ (V.erase a).erase b', -(M * ((V.card : ℤ) - 3))) =
      -(M * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3))) := by
    have h3 : ∀ a ∈ V, ∀ b' ∈ V.erase a,
        (∑ _c ∈ (V.erase a).erase b', -(M * ((V.card : ℤ) - 3))) =
        ((V.card : ℤ) - 2) * -(M * ((V.card : ℤ) - 3)) := by
      intro a ha b' hb
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
      rw [this]
    have h2 : ∀ a ∈ V,
        (∑ b' ∈ V.erase a, ∑ _c ∈ (V.erase a).erase b', -(M * ((V.card : ℤ) - 3))) =
        ((V.card : ℤ) - 1) * (((V.card : ℤ) - 2) * -(M * ((V.card : ℤ) - 3))) := by
      intro a ha
      rw [Finset.sum_congr rfl (h3 a ha), Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
  calc -(M * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3)))
      = ∑ a ∈ V, ∑ b' ∈ V.erase a, ∑ _c ∈ (V.erase a).erase b', -(M * ((V.card : ℤ) - 3)) := hsum.symm
    _ ≤ _ := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b' hb =>
        Finset.sum_le_sum fun c hc => hinner a ha b' hb c hc

private theorem sum5Z_edge_bound {D : CH.Digraph} {V : Finset ℕ} {q s g : ℕ}
    (hq : 2 ≤ q) (hn : 5 ≤ V.card) (free : QFree D V q) (reg : OutEq s D V)
    (hord : (V.card : ℤ) = (q : ℤ) * ((s : ℤ) - 1) + (g : ℤ))
    (beta_q edgePen : ℤ) (heP0 : 0 ≤ edgePen)
    (heP : -edgePen ≤ beta_q * ((q : ℤ) + 1 - (g : ℤ))) :
    -(edgePen * fall4 V.card) ≤
      sum5Z V (fun a b _ _ _ => beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) := by
  unfold sum5Z fall4
  have hinner3 : ∀ a ∈ V, ∀ b ∈ V.erase a,
      (∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
        ∑ _e ∈ (((V.erase a).erase b).erase c).erase d,
          beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) =
      ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
        (beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) := by
    intro a ha b hb
    have h5 : ∀ c ∈ (V.erase a).erase b, ∀ d ∈ ((V.erase a).erase b).erase c,
        (∑ _e ∈ (((V.erase a).erase b).erase c).erase d,
          beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) =
        ((V.card : ℤ) - 4) * (beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) := by
      intro c hc d hd
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc,
          Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 4 := by omega
      rw [this]
    have h4 : ∀ c ∈ (V.erase a).erase b,
        (∑ d ∈ ((V.erase a).erase b).erase c, ∑ _e ∈ (((V.erase a).erase b).erase c).erase d,
          beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) =
        ((V.card : ℤ) - 3) * (((V.card : ℤ) - 4) * (beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1))) := by
      intro c hc
      rw [Finset.sum_congr rfl (h5 c hc), Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have : ((V.card - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
    rw [this]; ring
  have hba : ∀ a ∈ V,
      (∑ b ∈ V.erase a, beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) =
      beta_q * ((q : ℤ) + 1 - (g : ℤ)) := by
    intro a ha
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem ha]
    have hsum_out : (∑ b ∈ V.erase a, if (trit D a b).1 == 1 then (q : ℤ) else 0) = (s : ℤ) * (q : ℤ) := by
      have hite : ∀ b ∈ V.erase a, (if (trit D a b).1 == 1 then (q : ℤ) else 0) =
          if D a b = true then (q : ℤ) else 0 := fun b _ => by
        by_cases h : D a b = true
        · have ht := trit_eq_one_iff.mpr h; simp [h, ht]
        · have ht : (trit D a b).1 ≠ 1 := fun h1 => h (trit_eq_one_iff.mp (Fin.ext h1))
          simp [h, ht]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      have hflt : (V.erase a).filter (fun b => D a b = true) = outN D V a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
        exact ⟨fun ⟨⟨_, hbV⟩, hab⟩ => ⟨hbV, hab⟩,
               fun ⟨hbV, hab⟩ => ⟨⟨fun h => loopfree free (by omega) ha (h ▸ hab), hbV⟩, hab⟩⟩
      rw [hflt, reg a ha]
    rw [hsum_out]
    have hc : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
    rw [hc, hord]; ring
  have htot :
      (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
        ∑ _e ∈ (((V.erase a).erase b).erase c).erase d,
          beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) =
      (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
        (beta_q * ((q : ℤ) + 1 - (g : ℤ))) := by
    have ha' : ∀ a ∈ V,
        (∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ d ∈ ((V.erase a).erase b).erase c,
          ∑ _e ∈ (((V.erase a).erase b).erase c).erase d,
            beta_q * ((if (trit D a b).1 == 1 then (q : ℤ) else 0) - 1)) =
        ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (beta_q * ((q : ℤ) + 1 - (g : ℤ))) := by
      intro a ha
      rw [Finset.sum_congr rfl (hinner3 a ha), ← Finset.mul_sum, hba a ha]
    rw [Finset.sum_congr rfl ha', Finset.sum_const, nsmul_eq_mul]; ring
  rw [htot]
  have hv0 : (0 : ℤ) ≤ (V.card : ℤ) := by omega
  have hv2 : (0 : ℤ) ≤ (V.card : ℤ) - 2 := by omega
  have hv3 : (0 : ℤ) ≤ (V.card : ℤ) - 3 := by omega
  have hv4 : (0 : ℤ) ≤ (V.card : ℤ) - 4 := by omega
  have hf_nn : 0 ≤ (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) := by positivity
  have hf_le : (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) ≤
      (V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) := by
    have h1 : (V.card : ℤ) - 4 ≤ (V.card : ℤ) - 1 := by omega
    have h2 : 0 ≤ (V.card : ℤ) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3) := by positivity
    nlinarith
  nlinarith

private def outDeg0C4N (c4 : Nat) : Nat :=
  Nat.add (match Nat.beq (Nat.mod c4 3) 1 with | true => 1 | false => 0)
    (Nat.add (match Nat.beq (Nat.mod (Nat.div c4 3) 3) 1 with | true => 1 | false => 0)
      (match Nat.beq (Nat.mod (Nat.div c4 9) 3) 1 with | true => 1 | false => 0))

private def outDeg0C4 (c4 : Fin 729) : ℤ :=
  (if c4.1 % 3 == 1 then 1 else 0) +
  (if (c4.1 / 3) % 3 == 1 then 1 else 0) +
  (if (c4.1 / 9) % 3 == 1 then 1 else 0)

private theorem outDeg0C4_eq_nat (c4 : Fin 729) : outDeg0C4 c4 = (outDeg0C4N c4.1 : ℤ) := by
  unfold outDeg0C4 outDeg0C4N
  have hmod : ∀ a b : Nat, Nat.mod a b = a % b := fun _ _ => rfl
  have hdiv : ∀ a b : Nat, Nat.div a b = a / b := fun _ _ => rfl
  simp only [Nat.add_eq, hmod, hdiv]
  have h1 : ∀ x : Nat, (if x == 1 then (1 : ℤ) else 0) = ((match Nat.beq x 1 with | true => 1 | false => 0 : Nat) : ℤ) := by
    intro x; cases h : Nat.beq x 1
    · have : (x == 1) = false := h; simp [this]
    · have : (x == 1) = true := h; simp [this]
  rw [h1, h1, h1]; push_cast; ring

private theorem Flag5Cert.diag_of_nat (c : Flag5Cert) (b : Fin 6) (i : Fin 27) (M : Nat)
    (hM : c.Mdiag b = (M : ℤ))
    (hN : Nat.ble (c.QTabRaw b.1 i.1 i.1) (Nat.add c.qOff M) = true) :
    c.QTab b i i ≤ c.Mdiag b := by
  have hle : c.QTabRaw b.1 i.1 i.1 ≤ Nat.add c.qOff M := Nat.ble_eq.mp hN
  simp only [Nat.add_eq] at hle
  have hq : c.QTabN b.1 i.1 i.1 = c.QTabRaw b.1 i.1 i.1 := by
    unfold Flag5Cert.QTabN; simp [Nat.ble_eq.mpr le_rfl]
  unfold Flag5Cert.QTab; rw [hq, hM]; omega

private theorem Flag5Cert.lin_of_nat (c : Flag5Cert) (posP linPen : Nat) (c4 : Fin 729)
    (hN : Nat.ble
      (Nat.add (Nat.mul (c.y729N c4.1) (Nat.mul c.q (outDeg0C4N c4.1))) (Nat.mul c.yOff posP))
      (Nat.add linPen (Nat.add (Nat.mul (c.y729N c4.1) posP) (Nat.mul c.yOff (Nat.mul c.q (outDeg0C4N c4.1))))) = true) :
    -(linPen : ℤ) ≤ c.y729 c4 * ((posP : ℤ) - (c.q : ℤ) * outDeg0C4 c4) := by
  have hle : Nat.add (Nat.mul (c.y729N c4.1) (Nat.mul c.q (outDeg0C4N c4.1))) (Nat.mul c.yOff posP) ≤
      Nat.add linPen (Nat.add (Nat.mul (c.y729N c4.1) posP) (Nat.mul c.yOff (Nat.mul c.q (outDeg0C4N c4.1)))) :=
    Nat.ble_eq.mp hN
  simp only [Nat.add_eq, Nat.mul_eq] at hle
  have hZ : ((c.y729N c4.1 * (c.q * outDeg0C4N c4.1) + c.yOff * posP : ℕ) : ℤ) ≤
      ((linPen + (c.y729N c4.1 * posP + c.yOff * (c.q * outDeg0C4N c4.1)) : ℕ) : ℤ) := by exact_mod_cast hle
  unfold Flag5Cert.y729; rw [outDeg0C4_eq_nat]; push_cast at hZ ⊢; linarith

private theorem sum5Z_reg_bound {D : CH.Digraph} {V : Finset ℕ} {q s g : ℕ}
    (hq : 3 ≤ q) (hn : 5 ≤ V.card) (free : QFree D V q) (reg : OutEq s D V)
    (hord : (V.card : ℤ) = (q : ℤ) * ((s : ℤ) - 1) + (g : ℤ))
    (y729 : Fin 729 → ℤ) (linPen : ℤ)
    (hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -linPen ≤ y729 c4 * ((q : ℤ) + 4 - (g : ℤ) - (q : ℤ) * outDeg0C4 c4)) :
    -(linPen * fall4 V.card) ≤
      sum5Z V (fun a b c d e =>
        y729 (c4OfG5 (g5Of D a b c d e)) * ((if (trit D a e).1 == 1 then (q : ℤ) else 0) - 1)) := by
  unfold sum5Z fall4
  have hinner : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c,
      -linPen ≤ ∑ e ∈ (((V.erase a).erase b).erase c).erase d,
        y729 (c4OfG5 (g5Of D a b c d e)) * ((if (trit D a e).1 == 1 then (q : ℤ) else 0) - 1) := by
    intro a ha b hb c hc d hd
    have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
    have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hdV : d ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
    have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    set c4 := c4OfG5 (g5Of D a b c d a)
    have hc4_indep : ∀ e, c4OfG5 (g5Of D a b c d e) = c4 := fun _ => rfl
    simp_rw [hc4_indep]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have hcard4 : ((V.card - 1 - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 4 := by omega
    rw [hcard4]
    have hsum_e :
        (∑ e ∈ (((V.erase a).erase b).erase c).erase d, if (trit D a e).1 == 1 then (q : ℤ) else 0) =
        (q : ℤ) * ((s : ℤ) - outDeg0C4 c4) := by
      have hite : ∀ e ∈ (((V.erase a).erase b).erase c).erase d,
          (if (trit D a e).1 == 1 then (q : ℤ) else 0) = if D a e = true then (q : ℤ) else 0 :=
        fun e _ => by
          by_cases h : D a e = true
          · have ht := trit_eq_one_iff.mpr h; simp [h, ht]
          · have ht : (trit D a e).1 ≠ 1 := fun h1 => h (trit_eq_one_iff.mp (Fin.ext h1))
            simp [h, ht]
      rw [Finset.sum_congr rfl hite, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
      have hflt : ((((V.erase a).erase b).erase c).erase d).filter (fun e => D a e = true) =
          (((outN D V a).erase b).erase c).erase d := by
        ext e; simp only [Finset.mem_filter, Finset.mem_erase, mem_outN]
        constructor
        · rintro ⟨⟨hed, hec, heb, _, heV⟩, hae⟩; exact ⟨hed, hec, heb, heV, hae⟩
        · rintro ⟨hed, hec, heb, heV, hae⟩
          exact ⟨⟨hed, hec, heb, fun h => loopfree free (by omega) ha (h ▸ hae), heV⟩, hae⟩
      rw [hflt]
      have hd_sub : ∀ (S : Finset ℕ) (x : ℕ),
          ((S.erase x).card : ℤ) = (S.card : ℤ) - if x ∈ S then 1 else 0 := fun S x => by
        by_cases hx : x ∈ S
        · simp only [hx, ↓reduceIte]; rw [Finset.card_erase_of_mem hx]
          have : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩; omega
        · simp only [hx, ↓reduceIte, sub_zero]; rw [Finset.erase_eq_of_notMem hx]
      rw [hd_sub, hd_sub, hd_sub, reg a ha]
      have hb_mem : (b ∈ outN D V a) ↔ D a b = true := by simp [mem_outN, hbV]
      have hc_mem : (c ∈ (outN D V a).erase b) ↔ D a c = true := by simp [Finset.mem_erase, mem_outN, hcb, hcV]
      have hd_mem : (d ∈ ((outN D V a).erase b).erase c) ↔ D a d = true := by
        simp [Finset.mem_erase, mem_outN, hdc, hdb, hdV]
      have hdeg0 : outDeg0C4 c4 =
          (if D a b = true then 1 else 0) + (if D a c = true then 1 else 0) + (if D a d = true then 1 else 0) := by
        have hg : c4.1 % 3 = (trit D a b).1 ∧ (c4.1 / 3) % 3 = (trit D a c).1 ∧ (c4.1 / 9) % 3 = (trit D a d).1 := by
          change (c4OfG5 (g5Of D a b c d a)).1 % 3 = _ ∧
            ((c4OfG5 (g5Of D a b c d a)).1 / 3) % 3 = _ ∧
            ((c4OfG5 (g5Of D a b c d a)).1 / 9) % 3 = _
          unfold c4OfG5 g5Of
          dsimp only
          have := (trit D a b).2; have := (trit D a c).2; have := (trit D a d).2
          have := (trit D b c).2; have := (trit D b d).2; have := (trit D c d).2
          refine ⟨by omega, by omega, by omega⟩
        unfold outDeg0C4; rw [hg.1, hg.2.1, hg.2.2]
        have htr : ∀ x : ℕ, (if (trit D a x).1 == 1 then (1 : ℤ) else 0) = if D a x = true then 1 else 0 := by
          intro x; by_cases h : D a x = true
          · have ht := trit_eq_one_iff.mpr h; simp [h, ht]
          · have ht : (trit D a x).1 ≠ 1 := fun h1 => h (trit_eq_one_iff.mp (Fin.ext h1))
            simp [h, ht]
        rw [htr b, htr c, htr d]
      have heq_ite : ∀ {P Q : Prop} [Decidable P] [Decidable Q], (P ↔ Q) →
          (if P then (1 : ℤ) else 0) = if Q then 1 else 0 := by
        intro P Q _ _ hiff
        by_cases hP : P
        · simp [hP, hiff.mp hP]
        · simp [hP, mt hiff.mpr hP]
      rw [heq_ite hd_mem, heq_ite hc_mem, heq_ite hb_mem, hdeg0]; ring
    rw [hsum_e, hord]
    have hqfree : isQFree4_3 c4 = true :=
      isQFree4_3_c4OfG5 (g5Of D a b c d a) (isQFree5_3_g5Of hq free ha hbV hcV hdV ha)
    have hbound := hlin c4 hqfree
    have halg : y729 c4 * ((q : ℤ) * ((s : ℤ) - outDeg0C4 c4) - ((q : ℤ) * ((s : ℤ) - 1) + (g : ℤ) - 4)) =
        y729 c4 * ((q : ℤ) + 4 - (g : ℤ) - (q : ℤ) * outDeg0C4 c4) := by ring
    rw [halg]; exact hbound
  have hsum4 :
      (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
        ∑ _d ∈ ((V.erase a).erase b).erase c, (-linPen)) =
      -(linPen * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3))) := by
    have h4 : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
        (∑ _d ∈ ((V.erase a).erase b).erase c, (-linPen)) = ((V.card : ℤ) - 3) * (-linPen) := by
      intro a ha b hb c hc
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hc,
          Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
      rw [this]
    have h3 : ∀ a ∈ V, ∀ b ∈ V.erase a,
        (∑ c ∈ (V.erase a).erase b, ∑ _d ∈ ((V.erase a).erase b).erase c, (-linPen)) =
        ((V.card : ℤ) - 2) * (((V.card : ℤ) - 3) * (-linPen)) := by
      intro a ha b hb
      rw [Finset.sum_congr rfl (h4 a ha b hb), Finset.sum_const, nsmul_eq_mul,
          Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 2 := by omega
      rw [this]
    have h2 : ∀ a ∈ V,
        (∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, ∑ _d ∈ ((V.erase a).erase b).erase c, (-linPen)) =
        ((V.card : ℤ) - 1) * (((V.card : ℤ) - 2) * (((V.card : ℤ) - 3) * (-linPen))) := by
      intro a ha
      rw [Finset.sum_congr rfl (h3 a ha), Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 : ℕ) : ℤ) = (V.card : ℤ) - 1 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]; ring
  calc -(linPen * ((V.card : ℤ) * ((V.card : ℤ) - 1) * ((V.card : ℤ) - 2) * ((V.card : ℤ) - 3)))
      = ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          ∑ _d ∈ ((V.erase a).erase b).erase c, (-linPen) := hsum4.symm
    _ ≤ _ := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
        Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun d hd => hinner a ha b hb c hc d hd

private theorem symmSlackG5_nonneg_of_canon3 {D : CH.Digraph} {V : Finset ℕ} (cert : Flag5Cert)
    (free : QFree D V 3)
    (hcan : ∀ i : Fin 317, 0 ≤ symmSlackG5 cert (canon5G5_3 i)) :
    ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c,
      ∀ e ∈ (((V.erase a).erase b).erase c).erase d,
      0 ≤ symmSlackG5 cert (g5Of D a b c d e) := by
  intro a ha b hb c hc d hd e he
  have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
  have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hdV : d ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
  have heV : e ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).2).2
  have hsymm : ∀ (p : Fin 120) {a' b' c' d' e' : ℕ},
      a' ∈ V → b' ∈ V → c' ∈ V → d' ∈ V → e' ∈ V →
      symmSlackG5 cert (g5Of D a' b' c' d' e') = symmSlackG5 cert (permG5 p (g5Of D a' b' c' d' e')) := by
    intro p a' b' c' d' e' ha' hb' hc' hd' he'
    have hmemP : ∀ k : Fin 5, applyP5 p a' b' c' d' e' k ∈ V := fun k => by
      unfold applyP5; have : ∀ x : Fin 5, vec5 a' b' c' d' e' x ∈ V := fun x => by fin_cases x <;> assumption
      exact this (p5Tab p k)
    have h1 : symmSlackG5 cert (g5Of D a' b' c' d' e') =
        symm120 (fun x0 x1 x2 x3 x4 => rawSlackG5 cert (g5Of D x0 x1 x2 x3 x4)) a' b' c' d' e' := by
      unfold symmSlackG5 symm120
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [g5Of_applyP5 (by omega) free ha' hb' hc' hd' he' r]
    have h2 : symm120 (fun x0 x1 x2 x3 x4 => rawSlackG5 cert (g5Of D x0 x1 x2 x3 x4))
        (applyP5 p a' b' c' d' e' 0) (applyP5 p a' b' c' d' e' 1)
        (applyP5 p a' b' c' d' e' 2) (applyP5 p a' b' c' d' e' 3) (applyP5 p a' b' c' d' e' 4) =
        symmSlackG5 cert (permG5 p (g5Of D a' b' c' d' e')) := by
      unfold symmSlackG5 symm120
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [g5Of_applyP5 (by omega) free (hmemP 0) (hmemP 1) (hmemP 2) (hmemP 3) (hmemP 4) r,
          g5Of_applyP5 (by omega) free ha' hb' hc' hd' he' p]
    rw [h1, ← symm120_applyP5 _ p a' b' c' d' e', h2]
  set g0 := g5Of D a b c d e
  set p4 := canon4P3 (c4OfG5 g0)
  set p1 := embedP4 p4
  have hmem1 : ∀ k : Fin 5, applyP5 p1 a b c d e k ∈ V := fun k => by
    unfold applyP5; have : ∀ x : Fin 5, vec5 a b c d e x ∈ V := fun x => by fin_cases x <;> assumption
    exact this (p5Tab p1 k)
  rw [hsymm p1 ha hbV hcV hdV heV, ← g5Of_applyP5 (by omega) free ha hbV hcV hdV heV p1]
  set g1 := g5Of D (applyP5 p1 a b c d e 0) (applyP5 p1 a b c d e 1) (applyP5 p1 a b c d e 2)
    (applyP5 p1 a b c d e 3) (applyP5 p1 a b c d e 4)
  have hg1_eq : g1 = permG5 p1 g0 := g5Of_applyP5 (by omega) free ha hbV hcV hdV heV p1
  have hq4_0 : isQFree4_3 (c4OfG5 g0) = true :=
    isQFree4_3_c4OfG5 g0 (isQFree5_3_g5Of (by omega) free ha hbV hcV hdV heV)
  have hc4_g1 : c4OfG5 g1 = canon4Code3 (canon4I3 (c4OfG5 g0)) := by
    rw [hg1_eq, c4OfG5_permG5_embedP4, canon4_3_spec (c4OfG5 g0) hq4_0]
  set i4 := canon4I3 (c4OfG5 g0)
  set ext1 := extOfG5 g1
  have hg1_pair : g1 = g5FromPair (canon4Code3 i4) ext1 := by
    rw [← hc4_g1, g5FromPair_eta]
  set p2 := canon5P3 i4 ext1
  rw [hsymm p2 (hmem1 0) (hmem1 1) (hmem1 2) (hmem1 3) (hmem1 4)]
  change 0 ≤ symmSlackG5 cert (permG5 p2 g1)
  have hq5_1 : isQFree5_3 (g5FromPair (canon4Code3 i4) ext1) = true := by
    rw [← hg1_pair]
    exact isQFree5_3_g5Of (by omega) free (hmem1 0) (hmem1 1) (hmem1 2) (hmem1 3) (hmem1 4)
  rw [hg1_pair, canon5_3_spec i4 ext1 hq5_1]
  exact hcan (canon5I3 i4 ext1)

private theorem symmSlackG5_nonneg_of_canon4 {D : CH.Digraph} {V : Finset ℕ} (cert : Flag5Cert)
    (free : QFree D V 4)
    (hcan : ∀ i : Fin 303, 0 ≤ symmSlackG5 cert (canon5G5_4 i)) :
    ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c,
      ∀ e ∈ (((V.erase a).erase b).erase c).erase d,
      0 ≤ symmSlackG5 cert (g5Of D a b c d e) := by
  intro a ha b hb c hc d hd e he
  have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
  have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  have hdV : d ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
  have heV : e ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).2).2
  have hsymm : ∀ (p : Fin 120) {a' b' c' d' e' : ℕ},
      a' ∈ V → b' ∈ V → c' ∈ V → d' ∈ V → e' ∈ V →
      symmSlackG5 cert (g5Of D a' b' c' d' e') = symmSlackG5 cert (permG5 p (g5Of D a' b' c' d' e')) := by
    intro p a' b' c' d' e' ha' hb' hc' hd' he'
    have hmemP : ∀ k : Fin 5, applyP5 p a' b' c' d' e' k ∈ V := fun k => by
      unfold applyP5; have : ∀ x : Fin 5, vec5 a' b' c' d' e' x ∈ V := fun x => by fin_cases x <;> assumption
      exact this (p5Tab p k)
    have h1 : symmSlackG5 cert (g5Of D a' b' c' d' e') =
        symm120 (fun x0 x1 x2 x3 x4 => rawSlackG5 cert (g5Of D x0 x1 x2 x3 x4)) a' b' c' d' e' := by
      unfold symmSlackG5 symm120
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [g5Of_applyP5 (by omega) free ha' hb' hc' hd' he' r]
    have h2 : symm120 (fun x0 x1 x2 x3 x4 => rawSlackG5 cert (g5Of D x0 x1 x2 x3 x4))
        (applyP5 p a' b' c' d' e' 0) (applyP5 p a' b' c' d' e' 1)
        (applyP5 p a' b' c' d' e' 2) (applyP5 p a' b' c' d' e' 3) (applyP5 p a' b' c' d' e' 4) =
        symmSlackG5 cert (permG5 p (g5Of D a' b' c' d' e')) := by
      unfold symmSlackG5 symm120
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [g5Of_applyP5 (by omega) free (hmemP 0) (hmemP 1) (hmemP 2) (hmemP 3) (hmemP 4) r,
          g5Of_applyP5 (by omega) free ha' hb' hc' hd' he' p]
    rw [h1, ← symm120_applyP5 _ p a' b' c' d' e', h2]
  set g0 := g5Of D a b c d e
  set p4 := canon4P4 (c4OfG5 g0)
  set p1 := embedP4 p4
  have hmem1 : ∀ k : Fin 5, applyP5 p1 a b c d e k ∈ V := fun k => by
    unfold applyP5; have : ∀ x : Fin 5, vec5 a b c d e x ∈ V := fun x => by fin_cases x <;> assumption
    exact this (p5Tab p1 k)
  rw [hsymm p1 ha hbV hcV hdV heV, ← g5Of_applyP5 (by omega) free ha hbV hcV hdV heV p1]
  set g1 := g5Of D (applyP5 p1 a b c d e 0) (applyP5 p1 a b c d e 1) (applyP5 p1 a b c d e 2)
    (applyP5 p1 a b c d e 3) (applyP5 p1 a b c d e 4)
  have hg1_eq : g1 = permG5 p1 g0 := g5Of_applyP5 (by omega) free ha hbV hcV hdV heV p1
  have hq4_0 : isQFree4_4 (c4OfG5 g0) = true :=
    isQFree4_4_c4OfG5 g0 (isQFree5_4_g5Of (by omega) free ha hbV hcV hdV heV)
  have hc4_g1 : c4OfG5 g1 = canon4Code4 (canon4I4 (c4OfG5 g0)) := by
    rw [hg1_eq, c4OfG5_permG5_embedP4, canon4_4_spec (c4OfG5 g0) hq4_0]
  set i4 := canon4I4 (c4OfG5 g0)
  set ext1 := extOfG5 g1
  have hg1_pair : g1 = g5FromPair (canon4Code4 i4) ext1 := by
    rw [← hc4_g1, g5FromPair_eta]
  set p2 := canon5P4 i4 ext1
  rw [hsymm p2 (hmem1 0) (hmem1 1) (hmem1 2) (hmem1 3) (hmem1 4)]
  change 0 ≤ symmSlackG5 cert (permG5 p2 g1)
  have hq5_1 : isQFree5_4 (g5FromPair (canon4Code4 i4) ext1) = true := by
    rw [← hg1_pair]
    exact isQFree5_4_g5Of (by omega) free (hmem1 0) (hmem1 1) (hmem1 2) (hmem1 3) (hmem1 4)
  rw [hg1_pair, canon5_4_spec i4 ext1 hq5_1]
  exact hcan (canon5I4 i4 ext1)

private theorem flag5_cert_master {D : CH.Digraph} {V : Finset ℕ} {s g : ℕ} (cert : Flag5Cert)
    (hq3 : 3 ≤ cert.q) (hn : 5 ≤ V.card)
    (free : QFree D V cert.q) (reg : OutEq s D V)
    (hord : (V.card : ℤ) = (cert.q : ℤ) * ((s : ℤ) - 1) + (g : ℤ))
    (edgePen linPen : ℤ)
    (hM : ∀ b : Fin 6, 0 ≤ cert.Mdiag b)
    (hQ : ∀ b : Fin 6, ∀ i j : Fin 27, cert.QTab b i j = (cert.sm : ℤ) * dot27Z (cert.U b i) (cert.U b j))
    (hdiag : ∀ b : Fin 6, ∀ i : Fin 27, cert.QTab b i i ≤ cert.Mdiag b)
    (heP0 : 0 ≤ edgePen) (heP : -edgePen ≤ cert.beta_q * ((cert.q : ℤ) + 1 - (g : ℤ)))
    (hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -linPen ≤ cert.y729 c4 * ((cert.q : ℤ) + 4 - (g : ℤ) - (cert.q : ℤ) * outDeg0C4 c4))
    (hsymm_nn : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c,
      ∀ e ∈ (((V.erase a).erase b).erase c).erase d,
      0 ≤ symmSlackG5 cert (g5Of D a b c d e)) :
    cert.alphaS * fall5 V.card -
      (cert.Mdiag 0 + cert.Mdiag 1 + cert.Mdiag 2 + cert.Mdiag 3 + cert.Mdiag 4 + cert.Mdiag 5 +
        edgePen + linPen) * fall4 V.card ≤
      sum5Z V (fun a b c d e => obj5G5 cert.kind cert.q cert.S (g5Of D a b c d e)) := by
  have h120 : 0 ≤ 120 * sum5Z V (fun a b c d e => rawSlackG5 cert (g5Of D a b c d e)) := by
    rw [← sum5Z_symm120]
    refine sum5Z_nonneg V _ fun a ha b hb c hc d hd e he => ?_
    have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
    have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hdV : d ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
    have heV : e ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).2).2
    have heq : symm120 (fun x0 x1 x2 x3 x4 => rawSlackG5 cert (g5Of D x0 x1 x2 x3 x4)) a b c d e =
        symmSlackG5 cert (g5Of D a b c d e) := by
      unfold symm120 symmSlackG5
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [g5Of_applyP5 (by omega) free ha hbV hcV hdV heV r]
    rw [heq]; exact hsymm_nn a ha b hb c hc d hd e he
  have hraw : 0 ≤ sum5Z V (fun a b c d e => rawSlackG5 cert (g5Of D a b c d e)) := by linarith
  have hdecomp :
      sum5Z V (fun a b c d e => rawSlackG5 cert (g5Of D a b c d e)) =
      sum5Z V (fun a b c d e => obj5G5 cert.kind cert.q cert.S (g5Of D a b c d e)) -
      cert.alphaS * fall5 V.card -
      sum5Z V (fun a b _ _ _ => cert.beta_q * ((if (trit D a b).1 == 1 then (cert.q : ℤ) else 0) - 1)) -
      sum5Z V (fun a b c d e => cert.y729 (c4OfG5 (g5Of D a b c d e)) *
        ((if (trit D a e).1 == 1 then (cert.q : ℤ) else 0) - 1)) -
      sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 0 then
        cert.QTab 0 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                    (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
      sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 1 then
        cert.QTab 1 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                    (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
      sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 2 then
        cert.QTab 2 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                    (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
      sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 3 then
        cert.QTab 3 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                    (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
      sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 4 then
        cert.QTab 4 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                    (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
      sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 5 then
        cert.QTab 5 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                    (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) := by
    have hpt : ∀ a b c d e,
        rawSlackG5 cert (g5Of D a b c d e) =
        obj5G5 cert.kind cert.q cert.S (g5Of D a b c d e) - cert.alphaS -
        cert.beta_q * ((if (trit D a b).1 == 1 then (cert.q : ℤ) else 0) - 1) -
        cert.y729 (c4OfG5 (g5Of D a b c d e)) * ((if (trit D a e).1 == 1 then (cert.q : ℤ) else 0) - 1) -
        (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 0 then
          cert.QTab 0 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                      (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
        (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 1 then
          cert.QTab 1 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                      (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
        (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 2 then
          cert.QTab 2 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                      (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
        (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 3 then
          cert.QTab 3 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                      (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
        (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 4 then
          cert.QTab 4 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                      (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
        (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 5 then
          cert.QTab 5 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                      (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) := by
      intro a b c d e
      unfold rawSlackG5 g5Of; dsimp only
      generalize hti : type3Idx (trit D a b) (trit D a c) (trit D b c) = ti
      have hti_le : ti ≤ 6 := by rw [← hti]; unfold type3Idx; split <;> omega
      interval_cases ti <;> simp <;> ring
    have hcongr : sum5Z V (fun a b c d e => rawSlackG5 cert (g5Of D a b c d e)) =
        sum5Z V (fun a b c d e =>
          obj5G5 cert.kind cert.q cert.S (g5Of D a b c d e) - cert.alphaS -
          cert.beta_q * ((if (trit D a b).1 == 1 then (cert.q : ℤ) else 0) - 1) -
          cert.y729 (c4OfG5 (g5Of D a b c d e)) * ((if (trit D a e).1 == 1 then (cert.q : ℤ) else 0) - 1) -
          (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 0 then
            cert.QTab 0 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                        (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
          (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 1 then
            cert.QTab 1 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                        (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
          (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 2 then
            cert.QTab 2 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                        (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
          (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 3 then
            cert.QTab 3 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                        (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
          (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 4 then
            cert.QTab 4 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                        (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0) -
          (if type3Idx (trit D a b) (trit D a c) (trit D b c) = 5 then
            cert.QTab 5 (flagIdx27 (trit D a d) (trit D b d) (trit D c d))
                        (flagIdx27 (trit D a e) (trit D b e) (trit D c e)) else 0)) := by
      unfold sum5Z
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun e _ => hpt a b c d e
    rw [hcongr]
    simp only [sum5Z_sub, sum5Z_const V hn cert.alphaS]; ring
  have hsm : (0 : ℤ) ≤ (cert.sm : ℤ) := Nat.cast_nonneg cert.sm
  have hB0 := sum5Z_psd_block V hn D 0 cert.sm (cert.Mdiag 0) hsm (hM 0) (cert.QTab 0) (cert.U 0) (hQ 0) (hdiag 0)
  have hB1 := sum5Z_psd_block V hn D 1 cert.sm (cert.Mdiag 1) hsm (hM 1) (cert.QTab 1) (cert.U 1) (hQ 1) (hdiag 1)
  have hB2 := sum5Z_psd_block V hn D 2 cert.sm (cert.Mdiag 2) hsm (hM 2) (cert.QTab 2) (cert.U 2) (hQ 2) (hdiag 2)
  have hB3 := sum5Z_psd_block V hn D 3 cert.sm (cert.Mdiag 3) hsm (hM 3) (cert.QTab 3) (cert.U 3) (hQ 3) (hdiag 3)
  have hB4 := sum5Z_psd_block V hn D 4 cert.sm (cert.Mdiag 4) hsm (hM 4) (cert.QTab 4) (cert.U 4) (hQ 4) (hdiag 4)
  have hB5 := sum5Z_psd_block V hn D 5 cert.sm (cert.Mdiag 5) hsm (hM 5) (cert.QTab 5) (cert.U 5) (hQ 5) (hdiag 5)
  have hE := sum5Z_edge_bound (by omega) hn free reg hord cert.beta_q edgePen heP0 heP
  have hR := sum5Z_reg_bound hq3 hn free reg hord cert.y729 linPen hlin
  change _ ≤ sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 0 then _ else 0) at hB0
  change _ ≤ sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 1 then _ else 0) at hB1
  change _ ≤ sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 2 then _ else 0) at hB2
  change _ ≤ sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 3 then _ else 0) at hB3
  change _ ≤ sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 4 then _ else 0) at hB4
  change _ ≤ sum5Z V (fun a b c d e => if type3Idx (trit D a b) (trit D a c) (trit D b c) = 5 then _ else 0) at hB5
  linarith

/-! ### Section 6: Exact `sum5Z` Objective Bridges -/

private theorem sum5Z_of_3 (V : Finset ℕ) (hn : 5 ≤ V.card) (F : ℕ → ℕ → ℕ → ℤ) :
    sum5Z V (fun a b c _ _ => F a b c) =
      ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
        ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b, F a b c := by
  unfold sum5Z
  have h4 : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      (∑ d ∈ ((V.erase a).erase b).erase c,
        ∑ _e ∈ (((V.erase a).erase b).erase c).erase d, F a b c) =
      ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * F a b c := by
    intro a ha b hb c hc
    have h5 : ∀ d ∈ ((V.erase a).erase b).erase c,
        (∑ _e ∈ (((V.erase a).erase b).erase c).erase d, F a b c) = ((V.card : ℤ) - 4) * F a b c := by
      intro d hd
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc,
          Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
      have : ((V.card - 1 - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 4 := by omega
      rw [this]
    rw [Finset.sum_congr rfl h5, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have : ((V.card - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 3 := by omega
    rw [this]; ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (h4 a ha b hb)

private theorem sum5Z_obj_eAR {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn : 5 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum5Z V (fun a b c d e => obj5G5 .eAR q S (g5Of D a b c d e)) =
      -((q : ℤ) * q * S * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalEAR D V : ℤ)) := by
  have h1 : sum5Z V (fun a b c d e => obj5G5 .eAR q S (g5Of D a b c d e)) =
      ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
        ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          (if (trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2 then
            -((q : ℤ) * q * S) else 0) :=
    sum5Z_of_3 V hn (fun a b c =>
      if (trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2 then
        -((q : ℤ) * q * S) else 0)
  rw [h1]
  have hsum :
      (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
        (if (trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2 then
          -((q : ℤ) * q * S) else 0)) =
      -((q : ℤ) * q * S) * (totalEAR D V : ℤ) := by
    have hsw : ∀ a ∈ V,
        (∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          (if (trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2 then
            -((q : ℤ) * q * S) else 0)) =
        ∑ c ∈ V.erase a, ∑ b ∈ (V.erase a).erase c,
          (if D c a = true ∧ D c b = true ∧ D a b ≠ true ∧ D b a ≠ true then
            -((q : ℤ) * q * S) else 0) := by
      intro a ha
      rw [sum_pair_swap (V.erase a)]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun b hb => ?_
      have hcV : c ∈ V := (Finset.mem_erase.mp hc).2
      have hbV : b ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
      have hiff : ((trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2) = true ↔
          (D c a = true ∧ D c b = true ∧ D a b ≠ true ∧ D b a ≠ true) := by
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨h0, h2a⟩, h2b⟩
          have hz := trit_eq_zero_iff.mp (Fin.ext h0)
          exact ⟨(trit_eq_two_iff hq free ha hcV).mp (Fin.ext h2a),
                 (trit_eq_two_iff hq free hbV hcV).mp (Fin.ext h2b), hz.1, hz.2⟩
        · rintro ⟨hca, hcb, hab, hba⟩
          exact ⟨⟨congrArg Fin.val (trit_eq_zero_iff.mpr ⟨hab, hba⟩),
                  congrArg Fin.val ((trit_eq_two_iff hq free ha hcV).mpr hca)⟩,
                 congrArg Fin.val ((trit_eq_two_iff hq free hbV hcV).mpr hcb)⟩
      by_cases hcnd : D c a = true ∧ D c b = true ∧ D a b ≠ true ∧ D b a ≠ true
      · rw [ite_eq_left' (hiff.mpr hcnd), ite_eq_left' hcnd]
      · have hf : ((trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2) = false := by
          cases h0 : ((trit D a b).1 == 0 && (trit D a c).1 == 2 && (trit D b c).1 == 2)
          · rfl
          · exact absurd (hiff.mp h0) hcnd
        rw [ite_eq_right' (by simp [hf]), ite_eq_right' hcnd]
    rw [Finset.sum_congr rfl hsw]
    unfold totalEAR; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    have hc_eq : ∀ c ∈ V.erase a,
        (∑ b ∈ (V.erase a).erase c,
          if D c a = true ∧ D c b = true ∧ D a b ≠ true ∧ D b a ≠ true then
            -((q : ℤ) * q * S) else 0) =
        if D c a = true then
          -((q : ℤ) * q * S) * ((outN D (V \ insert a (inN D V a ∪ outN D V a)) c).card : ℤ)
        else 0 := by
      intro c hc
      have hcV : c ∈ V := (Finset.mem_erase.mp hc).2
      by_cases hca : D c a = true
      · simp only [hca, true_and, ↓reduceIte]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hflt_b : ((V.erase a).erase c).filter (fun b => D c b = true ∧ D a b ≠ true ∧ D b a ≠ true) =
            outN D (V \ insert a (inN D V a ∪ outN D V a)) c := by
          ext b
          simp only [Finset.mem_filter, Finset.mem_erase, mem_outN, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_union, mem_inN]
          constructor
          · rintro ⟨⟨_, hba, hbV⟩, hcb, hab, hba'⟩
            refine ⟨⟨hbV, ?_⟩, hcb⟩
            rintro (rfl | ⟨_, h1⟩ | ⟨_, h2⟩)
            · exact hba rfl
            · exact hba' h1
            · exact hab h2
          · rintro ⟨⟨hbV, hnot⟩, hcb⟩
            exact ⟨⟨fun h => loopfree free (by omega) hcV (h ▸ hcb),
                    fun h => hnot (Or.inl h), hbV⟩, hcb,
                   fun h => hnot (Or.inr (Or.inr ⟨hbV, h⟩)),
                   fun h => hnot (Or.inr (Or.inl ⟨hbV, h⟩))⟩
        rw [hflt_b]
      · simp [hca]
    rw [Finset.sum_congr rfl hc_eq, ← Finset.sum_filter]
    have hflt : (V.erase a).filter (fun c => D c a = true) = inN D V a := by
      ext c; simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
      exact ⟨fun ⟨⟨_, hcV⟩, hca⟩ => ⟨hcV, hca⟩,
             fun ⟨hcV, hca⟩ => ⟨⟨fun h => loopfree free (by omega) ha (h ▸ hca), hcV⟩, hca⟩⟩
    rw [hflt]
  rw [hsum]; ring

private theorem sum5Z_obj_var {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn : 5 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum5Z V (fun a b c d e => obj5G5 .var q S (g5Of D a b c d e)) =
      -((q : ℤ) * q * S * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalInPair D V : ℤ)) := by
  have h1 : sum5Z V (fun a b c d e => obj5G5 .var q S (g5Of D a b c d e)) =
      ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
        ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          (if (trit D a b).1 == 2 && (trit D a c).1 == 2 then -((q : ℤ) * q * S) else 0) :=
    sum5Z_of_3 V hn (fun a b c =>
      if (trit D a b).1 == 2 && (trit D a c).1 == 2 then -((q : ℤ) * q * S) else 0)
  rw [h1]
  have hsum :
      (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
        (if (trit D a b).1 == 2 && (trit D a c).1 == 2 then -((q : ℤ) * q * S) else 0)) =
      -((q : ℤ) * q * S) * (totalInPair D V : ℤ) := by
    unfold totalInPair; push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hb_eq : ∀ b ∈ V.erase a,
        (∑ c ∈ (V.erase a).erase b,
          if (trit D a b).1 == 2 && (trit D a c).1 == 2 then -((q : ℤ) * q * S) else 0) =
        if D b a = true then -((q : ℤ) * q * S) * (((inN D V a).card - 1 : ℕ) : ℤ) else 0 := by
      intro b hb
      have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
      by_cases hba : D b a = true
      · have h2b : (trit D a b).1 = 2 := congrArg Fin.val ((trit_eq_two_iff hq free ha hbV).mpr hba)
        have hc_ite : ∀ c ∈ (V.erase a).erase b,
            (if (trit D a b).1 == 2 && (trit D a c).1 == 2 then -((q : ℤ) * q * S) else 0) =
            if D c a = true then -((q : ℤ) * q * S) else 0 := fun c hc => by
          have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
          by_cases hca : D c a = true
          · have h2c : (trit D a c).1 = 2 := congrArg Fin.val ((trit_eq_two_iff hq free ha hcV).mpr hca)
            simp [h2b, h2c, hca]
          · have h2c : (trit D a c).1 ≠ 2 := fun h => hca ((trit_eq_two_iff hq free ha hcV).mp (Fin.ext h))
            simp [h2b, h2c, hca]
        simp only [hba, ↓reduceIte]
        rw [Finset.sum_congr rfl hc_ite, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hflt : ((V.erase a).erase b).filter (fun c => D c a = true) = (inN D V a).erase b := by
          ext c; simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
          exact ⟨fun ⟨⟨hcb, _, hcV⟩, hca⟩ => ⟨hcb, hcV, hca⟩,
                 fun ⟨hcb, hcV, hca⟩ => ⟨⟨hcb, fun h => loopfree free (by omega) ha (h ▸ hca), hcV⟩, hca⟩⟩
        rw [hflt, Finset.card_erase_of_mem (mem_inN.mpr ⟨hbV, hba⟩)]
      · have h2b : (trit D a b).1 ≠ 2 := fun h => hba ((trit_eq_two_iff hq free ha hbV).mp (Fin.ext h))
        rw [ite_eq_right' hba]
        exact Finset.sum_eq_zero fun c _ => by simp [h2b]
    rw [Finset.sum_congr rfl hb_eq, ← Finset.sum_filter]
    have hflt : (V.erase a).filter (fun b => D b a = true) = inN D V a := by
      ext b; simp only [Finset.mem_filter, Finset.mem_erase, mem_inN]
      exact ⟨fun ⟨⟨_, hbV⟩, hba⟩ => ⟨hbV, hba⟩,
             fun ⟨hbV, hba⟩ => ⟨⟨fun h => loopfree free (by omega) ha (h ▸ hba), hbV⟩, hba⟩⟩
    rw [hflt, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]; ring

private theorem sum5Z_obj_e3sum {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hn : 5 ≤ V.card) (S : ℤ) :
    sum5Z V (fun a b c d e => obj5G5 .e3sum q S (g5Of D a b c d e)) =
      -(3 * S * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalIndep3 D V : ℤ)) := by
  have h1 : sum5Z V (fun a b c d e => obj5G5 .e3sum q S (g5Of D a b c d e)) =
      ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
        ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          (if (trit D a b).1 == 0 && (trit D a c).1 == 0 && (trit D b c).1 == 0 then -(3 * S) else 0) :=
    sum5Z_of_3 V hn (fun a b c =>
      if (trit D a b).1 == 0 && (trit D a c).1 == 0 && (trit D b c).1 == 0 then -(3 * S) else 0)
  rw [h1]
  have hsum :
      (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
        (if (trit D a b).1 == 0 && (trit D a c).1 == 0 && (trit D b c).1 == 0 then -(3 * S) else 0)) =
      -(3 * S) * (totalIndep3 D V : ℤ) := by
    unfold totalIndep3; push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    have hiff : ((trit D a b).1 == 0 && (trit D a c).1 == 0 && (trit D b c).1 == 0) = true ↔
        (D a b ≠ true ∧ D b a ≠ true ∧ D a c ≠ true ∧ D c a ≠ true ∧ D b c ≠ true ∧ D c b ≠ true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have e1 := trit_eq_zero_iff.mp (Fin.ext h1)
        have e2 := trit_eq_zero_iff.mp (Fin.ext h2)
        have e3 := trit_eq_zero_iff.mp (Fin.ext h3)
        exact ⟨e1.1, e1.2, e2.1, e2.2, e3.1, e3.2⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨⟨congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h1, h2⟩),
                congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h3, h4⟩)⟩,
               congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h5, h6⟩)⟩
    by_cases hcnd : D a b ≠ true ∧ D b a ≠ true ∧ D a c ≠ true ∧ D c a ≠ true ∧ D b c ≠ true ∧ D c b ≠ true
    · rw [ite_eq_left' (hiff.mpr hcnd), ite_eq_left' hcnd]; ring
    · have hf : ((trit D a b).1 == 0 && (trit D a c).1 == 0 && (trit D b c).1 == 0) = false := by
        cases h0 : ((trit D a b).1 == 0 && (trit D a c).1 == 0 && (trit D b c).1 == 0)
        · rfl
        · exact absurd (hiff.mp h0) hcnd
      rw [ite_eq_right' (by simp [hf]), ite_eq_right' hcnd]; ring
  rw [hsum]; ring

private theorem sum5Z_obj_c4opp {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn : 5 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum5Z V (fun a b c d e => obj5G5 .c4opp q S (g5Of D a b c d e)) =
      100 * S * ((V.card : ℤ) - 4) * (totalC4 D V : ℤ) - 2000 * S * (totalC4OppCov D V : ℤ) := by
  have hpt : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c, ∀ e ∈ (((V.erase a).erase b).erase c).erase d,
      obj5G5 .c4opp q S (g5Of D a b c d e) =
        (if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
            D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true then 100 * S else 0) -
        (if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
            D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
            ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)) then 2000 * S else 0) := by
    intro a ha b hb c hc d hd e he
    have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
    have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hdV : d ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
    have heV : e ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).2).2
    have hc4_iff : ((trit D a b).1 == 1 && (trit D b c).1 == 1 && (trit D c d).1 == 1 &&
        (trit D a d).1 == 2 && (trit D a c).1 == 0 && (trit D b d).1 == 0) = true ↔
        (D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
         D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
        have z5 := trit_eq_zero_iff.mp (Fin.ext h5)
        have z6 := trit_eq_zero_iff.mp (Fin.ext h6)
        exact ⟨trit_eq_one_iff.mp (Fin.ext h1), trit_eq_one_iff.mp (Fin.ext h2),
               trit_eq_one_iff.mp (Fin.ext h3), (trit_eq_two_iff hq free ha hdV).mp (Fin.ext h4),
               z5.1, z5.2, z6.1, z6.2⟩
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        exact ⟨⟨⟨⟨⟨congrArg Fin.val (trit_eq_one_iff.mpr h1),
                   congrArg Fin.val (trit_eq_one_iff.mpr h2)⟩,
                  congrArg Fin.val (trit_eq_one_iff.mpr h3)⟩,
                 congrArg Fin.val ((trit_eq_two_iff hq free ha hdV).mpr h4)⟩,
                congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h5, h6⟩)⟩,
               congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h7, h8⟩)⟩
    have hopp_iff : (((trit D a e).1 == 2 && (trit D c e).1 == 2) ||
        ((trit D b e).1 == 2 && (trit D d e).1 == 2)) = true ↔
        ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨(trit_eq_two_iff hq free ha heV).mp (Fin.ext h1),
                        (trit_eq_two_iff hq free hcV heV).mp (Fin.ext h2)⟩
        · exact Or.inr ⟨(trit_eq_two_iff hq free hbV heV).mp (Fin.ext h1),
                        (trit_eq_two_iff hq free hdV heV).mp (Fin.ext h2)⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact Or.inl ⟨congrArg Fin.val ((trit_eq_two_iff hq free ha heV).mpr h1),
                        congrArg Fin.val ((trit_eq_two_iff hq free hcV heV).mpr h2)⟩
        · exact Or.inr ⟨congrArg Fin.val ((trit_eq_two_iff hq free hbV heV).mpr h1),
                        congrArg Fin.val ((trit_eq_two_iff hq free hdV heV).mpr h2)⟩
    unfold obj5G5 g5Of; dsimp only
    by_cases hc4 : D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
        D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true
    · rw [ite_eq_left' (hc4_iff.mpr hc4), ite_eq_left' hc4]
      by_cases hopp : (D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)
      · have hall : D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
            D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
            ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)) :=
          ⟨hc4.1, hc4.2.1, hc4.2.2.1, hc4.2.2.2.1, hc4.2.2.2.2.1, hc4.2.2.2.2.2.1,
           hc4.2.2.2.2.2.2.1, hc4.2.2.2.2.2.2.2, hopp⟩
        rw [ite_eq_left' (hopp_iff.mpr hopp), ite_eq_left' hall]; ring
      · have hof : (((trit D a e).1 == 2 && (trit D c e).1 == 2) ||
            ((trit D b e).1 == 2 && (trit D d e).1 == 2)) = false := by
          cases h0 : (((trit D a e).1 == 2 && (trit D c e).1 == 2) ||
            ((trit D b e).1 == 2 && (trit D d e).1 == 2))
          · rfl
          · exact absurd (hopp_iff.mp h0) hopp
        have hnot : ¬ (D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
            D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
            ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true))) :=
          fun hx => hopp hx.2.2.2.2.2.2.2.2
        rw [ite_eq_right' (by simp [hof]), ite_eq_right' hnot]; ring
    · have hf : ((trit D a b).1 == 1 && (trit D b c).1 == 1 && (trit D c d).1 == 1 &&
          (trit D a d).1 == 2 && (trit D a c).1 == 0 && (trit D b d).1 == 0) = false := by
        cases h0 : ((trit D a b).1 == 1 && (trit D b c).1 == 1 && (trit D c d).1 == 1 &&
          (trit D a d).1 == 2 && (trit D a c).1 == 0 && (trit D b d).1 == 0)
        · rfl
        · exact absurd (hc4_iff.mp h0) hc4
      have hnot : ¬ (D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
          D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
          ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true))) :=
        fun hx => hc4 ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.1,
          hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2.1⟩
      rw [ite_eq_right' (by simp [hf]), ite_eq_right' hc4, ite_eq_right' hnot]; ring
  have hcongr : sum5Z V (fun a b c d e => obj5G5 .c4opp q S (g5Of D a b c d e)) =
      sum5Z V (fun a b c d _ =>
        if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
           D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true then 100 * S else 0) -
      sum5Z V (fun a b c d e =>
        if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
           D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
           ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)) then 2000 * S else 0) := by
    rw [← sum5Z_sub]; unfold sum5Z
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
      Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd =>
      Finset.sum_congr rfl fun e he => hpt a ha b hb c hc d hd e he
  rw [hcongr]
  have hA :
      sum5Z V (fun a b c d _ =>
        if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
           D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true then 100 * S else 0) =
      100 * S * ((V.card : ℤ) - 4) * (totalC4 D V : ℤ) := by
    unfold sum5Z totalC4; push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc,
        Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    have hcard4 : ((V.card - 1 - 1 - 1 - 1 : ℕ) : ℤ) = (V.card : ℤ) - 4 := by omega
    rw [hcard4]; split_ifs <;> ring
  have hB :
      sum5Z V (fun a b c d e =>
        if D a b = true ∧ D b c = true ∧ D c d = true ∧ D d a = true ∧
           D a c ≠ true ∧ D c a ≠ true ∧ D b d ≠ true ∧ D d b ≠ true ∧
           ((D e a = true ∧ D e c = true) ∨ (D e b = true ∧ D e d = true)) then 2000 * S else 0) =
      2000 * S * (totalC4OppCov D V : ℤ) := by
    unfold sum5Z totalC4OppCov; push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hA, hB]

private theorem p2BlockG5_eq {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q)
    (free : QFree D V q) {a b c x : ℕ} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hx : x ∈ V) :
    p2BlockG5 (trit D a x) (trit D b x) (trit D c x) = p2Block D a b c x := by
  unfold p2BlockG5 p2Block
  have h0 : (Nat.beq (trit D b x).1 2 && Nat.beq (trit D c x).1 0) = true ↔
      (D x b = true ∧ D x c ≠ true ∧ D c x ≠ true) := by
    simp only [Bool.and_eq_true, Nat.beq_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hz := trit_eq_zero_iff.mp (Fin.ext h2)
      exact ⟨(trit_eq_two_iff hq free hb hx).mp (Fin.ext h1), hz.2, hz.1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨congrArg Fin.val ((trit_eq_two_iff hq free hb hx).mpr h1),
             congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h3, h2⟩)⟩
  have h1 : (Nat.beq (trit D a x).1 1 && Nat.beq (trit D c x).1 2) = true ↔
      (D a x = true ∧ D x c = true) := by
    simp only [Bool.and_eq_true, Nat.beq_eq]
    exact ⟨fun ⟨a1, a2⟩ => ⟨trit_eq_one_iff.mp (Fin.ext a1), (trit_eq_two_iff hq free hc hx).mp (Fin.ext a2)⟩,
           fun ⟨a1, a2⟩ => ⟨congrArg Fin.val (trit_eq_one_iff.mpr a1),
                            congrArg Fin.val ((trit_eq_two_iff hq free hc hx).mpr a2)⟩⟩
  have h2 : (Nat.beq (trit D b x).1 1 && Nat.beq (trit D a x).1 0) = true ↔
      (D b x = true ∧ D a x ≠ true ∧ D x a ≠ true) := by
    simp only [Bool.and_eq_true, Nat.beq_eq]
    constructor
    · rintro ⟨a1, a2⟩
      have hz := trit_eq_zero_iff.mp (Fin.ext a2)
      exact ⟨trit_eq_one_iff.mp (Fin.ext a1), hz.1, hz.2⟩
    · rintro ⟨a1, a2, a3⟩
      exact ⟨congrArg Fin.val (trit_eq_one_iff.mpr a1),
             congrArg Fin.val (trit_eq_zero_iff.mpr ⟨a2, a3⟩)⟩
  have h3 : (Nat.beq (trit D c x).1 1 && Nat.beq (trit D a x).1 2) = true ↔
      (D c x = true ∧ D x a = true) := by
    simp only [Bool.and_eq_true, Nat.beq_eq]
    exact ⟨fun ⟨a1, a2⟩ => ⟨trit_eq_one_iff.mp (Fin.ext a1), (trit_eq_two_iff hq free ha hx).mp (Fin.ext a2)⟩,
           fun ⟨a1, a2⟩ => ⟨congrArg Fin.val (trit_eq_one_iff.mpr a1),
                            congrArg Fin.val ((trit_eq_two_iff hq free ha hx).mpr a2)⟩⟩
  have hm : ∀ {b : Bool} {P : Prop} [Decidable P] {x y x' y' : ℕ},
      (b = true ↔ P) → x = x' → y = y' →
      (match b with | true => x | false => y) = (if P then x' else y') := by
    intro b P _ x y x' y' hiff hx hy
    by_cases hP : P
    · simp [hP, hiff.mpr hP, hx]
    · have hbf : b = false := by cases b <;> simp_all
      simp [hP, hbf, hy]
  exact hm h0 rfl (hm h1 rfl (hm h2 rfl (hm h3 rfl rfl)))

private theorem sum5Z_obj_p2bad {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} (hq : 2 ≤ q) (hn : 5 ≤ V.card)
    (free : QFree D V q) (S : ℤ) :
    sum5Z V (fun a b c d e => obj5G5 .p2bad q S (g5Of D a b c d e)) =
      10 * S * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalP2 D V : ℤ) -
        500 * S * (totalP2BadYY D V : ℤ) := by
  have hpt : ∀ a ∈ V, ∀ b ∈ V.erase a, ∀ c ∈ (V.erase a).erase b,
      ∀ d ∈ ((V.erase a).erase b).erase c, ∀ e ∈ (((V.erase a).erase b).erase c).erase d,
      obj5G5 .p2bad q S (g5Of D a b c d e) =
        (if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true then 10 * S else 0) -
        (if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
            p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
            ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
             (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3) then 500 * S else 0) := by
    intro a ha b hb c hc d hd e he
    have hbV : b ∈ V := (Finset.mem_erase.mp hb).2
    have hcV : c ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
    have hdV : d ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2).2
    have heV : e ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).2).2).2
    have hp2_iff : ((trit D a b).1 == 1 && (trit D b c).1 == 1 && (trit D a c).1 == 0) = true ↔
        (D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true) := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have hz := trit_eq_zero_iff.mp (Fin.ext h3)
        exact ⟨trit_eq_one_iff.mp (Fin.ext h1), trit_eq_one_iff.mp (Fin.ext h2), hz.1, hz.2⟩
      · rintro ⟨h1, h2, h3, h4⟩
        exact ⟨⟨congrArg Fin.val (trit_eq_one_iff.mpr h1),
                congrArg Fin.val (trit_eq_one_iff.mpr h2)⟩,
               congrArg Fin.val (trit_eq_zero_iff.mpr ⟨h3, h4⟩)⟩
    unfold obj5G5 g5Of; dsimp only
    rw [p2BlockG5_eq hq free ha hbV hcV hdV, p2BlockG5_eq hq free ha hbV hcV heV]
    by_cases hp2 : D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true
    · rw [ite_eq_left' (hp2_iff.mpr hp2), ite_eq_left' hp2]
      have hbad_iff : (p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ (trit D d e).1 = 1 ∧
          ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
           (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3)) ↔
          (p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
          ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
           (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3)) := by
        have hde : (trit D d e).1 = 1 ↔ D d e = true :=
          ⟨fun h => trit_eq_one_iff.mp (Fin.ext h), fun h => congrArg Fin.val (trit_eq_one_iff.mpr h)⟩
        tauto
      by_cases hbad : p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
          ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
           (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3)
      · have hbad' := hbad_iff.mpr hbad
        have hcond_t : (decide (p2Block D a b c d < 4) && decide (p2Block D a b c e < 4) &&
            ((trit D d e).1 == 1) &&
            (((p2Block D a b c e + 4 - p2Block D a b c d) % 4 == 2) ||
             ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 == 3))) = true := by
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
          exact ⟨⟨⟨hbad'.1, hbad'.2.1⟩, hbad'.2.2.1⟩, hbad'.2.2.2⟩
        have hall : D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
            p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
            ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
             (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3) :=
          ⟨hp2.1, hp2.2.1, hp2.2.2.1, hp2.2.2.2, hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2⟩
        rw [ite_eq_left' hcond_t, ite_eq_left' hall]; ring
      · have hcond_f : (decide (p2Block D a b c d < 4) && decide (p2Block D a b c e < 4) &&
            ((trit D d e).1 == 1) &&
            (((p2Block D a b c e + 4 - p2Block D a b c d) % 4 == 2) ||
             ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 == 3))) = false := by
          cases h0 : (decide (p2Block D a b c d < 4) && decide (p2Block D a b c e < 4) &&
            ((trit D d e).1 == 1) &&
            (((p2Block D a b c e + 4 - p2Block D a b c d) % 4 == 2) ||
             ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 == 3)))
          · rfl
          · exfalso; apply hbad
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h0
            exact hbad_iff.mp ⟨h0.1.1.1, h0.1.1.2, h0.1.2, h0.2⟩
        have hnot : ¬ (D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
            p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
            ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
             (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3)) :=
          fun hx => hbad ⟨hx.2.2.2.2.1, hx.2.2.2.2.2.1, hx.2.2.2.2.2.2.1, hx.2.2.2.2.2.2.2⟩
        rw [ite_eq_right' (by simp [hcond_f]), ite_eq_right' hnot]; ring
    · have hf : ((trit D a b).1 == 1 && (trit D b c).1 == 1 && (trit D a c).1 == 0) = false := by
        cases h0 : ((trit D a b).1 == 1 && (trit D b c).1 == 1 && (trit D a c).1 == 0)
        · rfl
        · exact absurd (hp2_iff.mp h0) hp2
      have hnot : ¬ (D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
          p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
          ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
           (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3)) :=
        fun hx => hp2 ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩
      rw [ite_eq_right' (by simp [hf]), ite_eq_right' hp2, ite_eq_right' hnot]; ring
  have hcongr : sum5Z V (fun a b c d e => obj5G5 .p2bad q S (g5Of D a b c d e)) =
      sum5Z V (fun a b c _ _ =>
        if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true then 10 * S else 0) -
      sum5Z V (fun a b c d e =>
        if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
           p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
           ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
            (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3) then 500 * S else 0) := by
    rw [← sum5Z_sub]; unfold sum5Z
    exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
      Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd =>
      Finset.sum_congr rfl fun e he => hpt a ha b hb c hc d hd e he
  rw [hcongr]
  have hA :
      sum5Z V (fun a b c _ _ =>
        if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true then 10 * S else 0) =
      10 * S * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalP2 D V : ℤ) := by
    rw [sum5Z_of_3 V hn]; unfold totalP2; push_cast
    have hmul :
        (∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true then 10 * S else 0) =
        10 * S * ∑ a ∈ V, ∑ b ∈ V.erase a, ∑ c ∈ (V.erase a).erase b,
          if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true then (1 : ℤ) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    rw [hmul]; ring
  have hB :
      sum5Z V (fun a b c d e =>
        if D a b = true ∧ D b c = true ∧ D a c ≠ true ∧ D c a ≠ true ∧
           p2Block D a b c d < 4 ∧ p2Block D a b c e < 4 ∧ D d e = true ∧
           ((p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 2 ∨
            (p2Block D a b c e + 4 - p2Block D a b c d) % 4 = 3) then 500 * S else 0) =
      500 * S * (totalP2BadYY D V : ℤ) := by
    unfold sum5Z totalP2BadYY; push_cast
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hA, hB]


/-! ### Section 7: All 7 Exact Rational 5-Vertex SOS Certificates & 14 Public Theorems -/

-- Certificate `q3EAR` (`cert_flag5_q3_eAR.json`, q=3, S=6000000, sm=3, M=20)
private def q3EAR_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 15001444796548045413009344010675521886458880328416619331793853444029065479163150355729742423217149293979460723837543912822273154057393016588589027914442459698364151543640074537146252582766651936676077506100925010323690582181025687752273673435968723715015292629865080797750239267130689506400 27839047644371808696664462126013099453031763782644122461862415822372627417163189470310510019759806009590901501860300367465201877695210211008188925068285236740340130729756671252250622665989771884291057409171672692443975710232373482668570118991333068371644060192042373797025577332033323894000) (brN (Nat.ble hi 2) 27839047644533255505377814535107001487071644272649333873582601009527615748075619856731662486617350439530851078419180094724922506598070059276022076942157328007864713314169897487398880481963438404764786097068041305751527132462650245954369533514090878878682393342406723104816853638111167350000 27839047644371808696664462126013108204364828384260010154960876333984747073627431079065687413174852786553643700271244507678712809140065245878573537691531873654776781052323600932416244653642655781333582170826663141424988207605612216222810680401652586835306998885390391564756040735126061942000)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 23881026857509459559981393465978824548258236426299619447385024891936806109360031417030902151857086948010477621109177441283175291016824915817765005767573163047165294911225516033063173741989305371722622330663162712830926107289185751559909564096169414352029386260444572210762892381830684309600 28431298597451475732144647754669247623749715363996370738042428356815728483036231000364891316472556534594405434572435544333129783911396907537305018670020802808007887498098376630783744198847023282783727486240961940960530011510805068314472176474640564781037203037483078164899970436034476079200) 27839047644533255505377814535107044426096261431933870663317596239018681995365408655253177999479074011382795509845794087041629618607943853218501897179234982243666455399510266123746617302504503641997852879693166520258993948389071534580535173653444822434906595410692812645227650709408318326000)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 28431298597451475732144647754669264835730970465592892016672087862832121484254702390586611498266757103161805400634927650553429685234989353645307911446810426924942623902472540924498401561471666092533059919823972773050794083239422963270267379358243635106058233317208901629331814977720301615200 27378304749259504887576985838825898366245448397048261572010830656165235826428134341130609575998688148590317928752954070122570432616860944573391090616997705550714372034345032440121757903070437715202262807861095566481780655430137618325819040385845248469526914947636103191978440861825172732000) (brN (Nat.ble hi 9) 27839047644574582507322405824290628714431606241031369010419011846368619519364483992535996923148996499597063770569658411936315402292765871061640748116204401736181481162665009974345962365329082711796187447172332932552514997610603777371660579620824147023643048375392279534111397177043059574000 28431298597451475732142120679435546934971930651753208429755243961485587474563371128763463063827121485266916967437807290819712586980242225917369418530348364578481398498407034526124787150332755576539566258882408318669714712636116817894001037313925415180765643088244365212318990781653202991200)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 23881026857593340897725184319011139636961272393848541164040731766168046561887683446978730132811866752565115546525045601338261904732176564098108940539722102240566497726849660443505658028177885894774559683837302535240886415679378423250399862396500280235271305164249268929977188401197522581600 27378304749135645600799751872452609192853626082497243809509290777303943572674033446207030656575054051868408391678618368455353746512873252291126408199045947766562256986353859326506137394732483186719853754282888500382443729279032713307648311200757523272364266148644378392709381314807923964000) 15920839469314327101938228280898915801351707903411533975379173869474273112727777845412838777941826443153215339699463009849460649780268212662791469211315294390926382087996009550169377893251283086529537556029706922653513907208059797804406349499796662189230951721389833303376503202929614485600))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 15920839469314327101937678555195357961008376479598348112178167080629181214049312162747706504999257968540746504918067883545412161668863117871824703312617991530198435153209110406833435252666197295202749089631446911554517684304145330979998575311899585199031597644042685672114431367781457557600 28431298597532757015524415149442247718991594705500447732652485077349703287495826963824989425275665709133856723089175553748899527551409009362631169292670296051150803000118295014719824127004614773355620645598571291464853190959220532210001204597495215735619144536797340423165178827612633135200) (brN (Nat.ble hi 16) 9631919678413053014317592890669107654558009288526564317761677838274607051537864751713078649884712395711601733159035223883548381248756774335871097129988667283977197783845989783645523125938111686194217631665447909978883077409630183438722890345770170893831989792671923692148174378240065734000 15920839469267860850791850793837313030945385017853693653436840290543188696686342025446133289919317335297225119985467466137464564334096412989299909088268646028424332097359594177333277717106658928455382951402430735505327914846324344604198648703708815201698586470542337451511861236411571861600)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 27839047644574582507322405824290662902123158798700018113108244540891013581772495483260213570478305023045957490778356015005034552756935448986868442284987766511162506305271485059039532368439391882285429734527860393603074662854817245079023535843681404681044547793034602540646546158367933302000 27378304749135645600799751872452635421077807506198971200333690319317457488764980196195790785659124504793897636553085453075805825966478956095750697377023161209131275456725051297786770944350193293324032987219691299952358306968400361815355555830748309009808979695408746398015345328145630460000) 28431298597532757015524415149442247718991594803645285169058062633716238290708425783851990172871403767284581965544722563609223069444714039916300937027624139510558747981418251184589011903723776815166118696580443368307711074054887007447089921601695137983650040022055509075327128188953311279200)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 28431298597451475732142120679435564146953185655204892284988487523426688654251858531473857240898416405609555521980019812949858237332743859489162415543720796036507041774008011474350934329567971289590869364423244990841269472804159351752373548902397952271986439013022081572630377569189902383200 15920839469314327101938228280898905961740294113376738165299713717831675559520395750732800697635486947001913756990158131807866972855011886154779247004408865580490780690045554281192312451678871908159713262990550243768564502510495302257290013423700873873659725848796967889782836489900957333600) 9631919678413053014317592890669107654558009288526564317761677838274607051537864751713078649884712395711601733159035223883548381248756774335871097129988667283977197783845989783645523125938111686194217631665447909978883077409630183438722890345770170893831989792671923692148174378240065734000) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 23881026857593340897725184319011157399525455031045311079480821425790551878882299032970849689556622912693744753704987806030277757606947779025936468077546939147179452865244374184660333250468615722274841428053486653638412493728301960608823746514350055512511554258879582945310946901627412117600 15920839469314327101937678555195348121396962694960476485669983395005250734847244077254883044236187042015328805841493918108526513014963746664257091449981197296824095279488430941496982686517574884389048601211594849918813750242302232064646785663356430326657822491274529495093458256053837461600) 15920839469267860850791850793837313030945385023250617838135663343714235883064753249357653871384912746396442643973254422626010935552700115441959997176869241178917327917111094586147471377584852903013446385326583944423647366328225714615797659710229446385107370175928679783274632025320365717600)))) lo
private def q3EAR_y729N (c : Nat) : Nat := q3EAR_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q3EAR_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 18019569245544457509863062660840694896601430060529799235841147658498865902378861277227020216484524303806171789575381602884363058156687625227155567151122282498398512985308681117267115766106214839005185564956722398418184844278521720559641104099849157549545083147652835123215306537350866254553 317779024796152498573051095550000227385447230361119868035599847940543351648882335957099518025184408959328193363484973912981015282879640561670440337260374758561606858823378229780745816703022353826740344420364365677667623947542855383024107876752589920470171174901512482722244833210) (brN (Nat.ble i 2) 4191303256550034632787445514951533029623319990239019776766593373995787622793803507075395646635409127745528012450996303959451997114025241144772939016335452716309579849228484950215116284718038560430137319258830702239473115566589454868877996435748010591112315878308607760 67296202978889025681644881929798662745444706478613698446554056489832657414852381650926976623065319948145057713794723450561889479001943596439935022098589121103580386012781704660035319177265187553014288265385162489044397601248227343010911171227988349191044884)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1082604601711444853038948011329551689749425345968444879676930945170663538412903649123374729740310100319650363356884335784104595691733197697703259058227608373476140267820714754944091947916215115317384340409573050920149745119213917728579401206626818 16587455419742871230259671653487093911041034914424958476760334243720296068176000155182565456573077077740014434202714994115350997306858975204729678782454344674415818446631155239911684894747808426164506028886094255978582652863285179828958) 187960621783645508767376121028574210439948925813335759312842702206218431474243237073279372877574579845939297730790779388783942221757915301288539860551767827808746803825447214829144069538373109366846950056048009020961530869280)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3512596289343438954218603809608836708478396099541058969525156740995696215802240193296892623943223801768064972723868090253323294764290255246047559807733958556118315694814407702777576443364177945617213355712359550454 55363509593698026848592666288200347219260133511004029732712385766192406608681005802361803650397474241427170915988134601952041826383272548673157095281163623805593396915475418673453994253700552609026326774) (brN (Nat.ble i 9) 638976596655003840794924070813655849627446513381746943069922254251422969002285889812023755253728248366255444075178051321456994753683602042841839902899808144332494136087475048499567643951476756 10279511272567732258597157726352902912026732932947418954484513915237983896784348907058767308406901172119105870085556050105204677949337242532295395280135356778885915799583343126409360)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 157519831643942847746560519859725677669721875418746340980678677794240170474682065717431648819759127524666386313174860336401978999357694330595708722787039917245575232336198 2176757669824999625559699858581236157940612379482884803350616207221593611327223960601810153957344618567891983817445170326313116527496562696973889508174650311180) 16708112690036942956013321494455534888909311519217306803752850765574861770580794745508633954407923929470384695936525152876327572646465214157206698803))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 316197303700352933450516245390125626623592251488791174343019620820974129767842988581179799099663114937922026289249666176950166774805025878 7063421437559149604441661261837504198946073595234765733232185643105302733765345062600552211457526607022333174798086778048864984) (brN (Nat.ble i 16) 66969015848090159762194227631690641479058611672305722907802192158216970151948303014828917423990006325708072226497442 1713261497049071336174687930754516989764204668054493567998275432422026509054143371191445021725746429797048)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 16946885571375838725832471431884248028969798770725891782746905478078406661781858046199836473653 316709912512863773493198770637393599570071605707358896342570485615002472353686993985) 4991760605542152910534262442960068325564610560667670528955344520584666259)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 67066263674048913207203849778260287430544984892654466539572108 635855371966160221086279304757828582156152827130626) 16267294387757058991320820297774032593673) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 223821654891299582516967544854 3445132493842397277) 59646924)))) (Nat.sub j i)
private def q3EAR_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 15063640440436187232871972105406001383541277050223773590240862898878210976973422431848037530087635479547402734672751923342012449280342446776347266306012250653776532752318513966813614334461272355179054315530901598973226951200288002334170332594875958690649087704332626084883055220300147516738 261054773082557195780264981288887711022532160433868937178075640539790118589298276779167994741745148267504175555346254243828337712061413769964173661067477013955954699992921911644522959165101054749798464529013825045546542065339954248309032031005586643184620668155692064767762675130) (brN (Nat.ble i 2) 4716922924676786335714964865405512294159159542699137597560465844273306483679835459030237557838615859664227258801944608347889972620339742817156839174712061896872084296827069993443193426435880656963478030031232322537440088820109321470386497702102936836795990544500836372 65745078774346675372589235167722303041540332948536523001856671420637842676149360153050055872390530365977168567593107709961111525328331139875766937321282079580456644966922311234595108685766492047679207257028660340194990061208449306529084529404675000393975597)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 983216700523168016281322271144731237597120605994300992891022447767935910517993547326217311941925314396271178616532263748386965042342071443752739117157908269585070606408234471117352172792860298920904512703806778979463123084467530369100239337082151 14489198790564932629568441774982053397115233073091694536682039803135296267967164013600791968572213570775759334549887441668114526864308371433924366600710268997674518240607650399662898023630759811760187371734417546960347366117582915980118) 178399426119430921007320648080429234818120969528922540372972125408476381821797981601165273228932212313454001064902377188835826203929395290056018128943044262764537436980715891830164037502534405879272999945670233105310972299818)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3129970282856060994933663189340423474089479790569356232947741387723987220971950424741608500595846203721829845813206131362006369224923833845073936660240566524790377705812644767154539608731437712385571462414516016718 43353744450479596078601371781011919850766631564369166405092021459071231017855433622055721490400021743714880773126947864497232897386285469382897341738291587519423697548851407984037058133453594553457757281) (brN (Nat.ble i 9) 583141280291966661506251387203729683627060588468260932728475658750538653760291534302854287916190776849798307466779807107173584706098974393751759345208290769892790160270682607436311265250303756 9202898358767271000742583059551263090136461095354172241698643567789215702891326429343001958309764068227231037468206995924204382379230967777963600325674318053160756988168008792832204)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 87961135705116014412770940318223799103982022223530818157484182438056877871335085880841422236232526466981172593238194714366904672033084965089307499983129870854653591866438 1923058637252557907993356407853784552623312586282105713991084349568300868079363418793139149614774167481729076112904680526723242467432845501353766635920572927137) 25862878103156030789126809970815044919468423681045974755565264460867195774141882321274825699394423451562748179705964090161242900461346492081302583725))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 423960871101391515988195112327535278120507721111405919338058430311857085315834487867769739022119779588762698780212011050605496337741335382 5993643246099093323685705774702386600386808983820722976054060807110570210701191333416952137563824854100817321025025171568842655) (brN (Nat.ble i 16) 80325053043452627869266631776850524021559418283808846853123018464475383185047487716016765411175486517444801908960854 1747383018459042633591336381572806447901308047105745570969840899627685923488546357090331180817873978973709)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 17875181664672710818692694795264451621223003963370628883786112893924322489116599324438536304577 307763453849795459202153507788077874809587299836886349386830380397876387749954248973) 3374821902028244285685575251550160573940927826051475685380802398943623924)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 72927484432259794413536630838378841916866060608668613044001063 743732149361604067423000005739239203531573178328668) 12405297409688072516587911928258650131286) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 175641446397586850487991373619 3310307354378680296) 52083993)))) (Nat.sub j i)
private def q3EAR_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 18172142408228635606541027947229744959421417479199542263051524108314497873165102092970684191366283137201579206478051392801313757280961104774478640539009778766523363145956154594488102003283531617461060710071499318064362365838474220420966584277259607259109280835084194732270749505388459593033 233720754871348418059831104363338498886492973291301531202054565457578451256973844734503520014711684602369518244332952516324814126369488846961158267744529814592011626641408948893508548938780731424758744446555599381874999881594611640577573282939284876702149148740147803901625116652) (brN (Nat.ble i 2) 2861199406923483837077667055496946069253576507398859308325984014216361821433794898944089750398939748721115864400170565575681660523367353454173643550794532268582935987081593400322066917797311820196460186601282590084913269390889254465680905848666335007578634858343691968 50990290416384470900610434213370838112479888604453406756964071424641209136797870144408299569358140797148561657968696737888484336186072228789476387923471794317531504242619526290073905512285229424166765469663866146762267265973808936705952043625392706456203542)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 980395036446604919033154945169096949862267106457424952452591602516045368133763348977758630063788736013733421189626602108862252088711099810768377936488070820634747193604038284744695528482183382799169093689931301002635287469681393422086184541613639 14489198790564932629568441774982053397115233073091694536682039803135296267967164013600791968572213570775759334549887441668114526864308371433924366600710268997674518240607650399662898023630759811760187371734417546960347366117582915980118) 205424693654348871068605962626013608102701075714102346102367377436016491189641439254647942196768093620401882519296972041618448452765662426129808857461225038144828049133959013968477554876800841292980776697406992892699281411275)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3319884657896044238091501023515892015945068993707156771026959138155248334382000283353934540878109455925485164834670761613890565260412884416218533615016984202346061519403849920715523786254722374534356636255196282819 57979789701803813971451320198307019423395026559431846990052965675588830279878646031984042239953823974037241726400348170143880236357375739618136124123735694801379789202155719083500276743859945549290015212) (brN (Nat.ble i 9) 484149531820444510540932844254398932571973234766298575846429003066717549700515184853244189700311776301636614700313814917928591330307631241077810520036620179110404075090011574619101473470757446 9309406002202974701735568845062624336679350802544203590465828754780836952434911365482239812457930757672422106520129357488100627674384322066645970615450287311304415072583478880497301)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 137583168697590259698390181542296964831625738693965160480191596834523033266436579919305821411847193104055327852731454284084981075168345796596612199242308696576721364142934 2052993808645749224827600746828259453436112946638836516445960372936200704168919115064364442188319820724816753557143704389883438065232880026673269657882766861600) 21709348214734196804518403878862953228360500649307387761029260345014963236440611177016050660444800917255456621060309486485511187370446290047682999682))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 423960871101391515988195112327535278120507721111405919338058430311857085315834487867769739022119779588762698780212011050605496337741335382 8430650606434387149657861358597562582313173282572981190793915818748131509815549096019539307956898054455122000689933330113102078) (brN (Nat.ble i 16) 103547399828587823996647346157593781339954894790504880400046326325973454285677305396144923969235974275432451226992414 1306430299044267248468036108523944105601490795357149635857698474964998409250714168244002401239775945640790)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 18521007608826215694112538310102585542329065388670809023348821007848925869329934472699891370140 299340360952876578279867886923082586563668799774598631336501023508704387403393532002) 5227794517387384922432044150713067678714874082613199826351381850965412284)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 80053565709951035514456831972152989740869968669648909787201343 983243357036700104394698757952447809456915741146802) 12405297409688072516587911928258650131286) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 224941592437514227211556092253 3599846767846751154) 56099214)))) (Nat.sub j i)
private def q3EAR_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 22091837657824310296118194315485004382573819136309933464699443101562857330429043606767769309516655064959193230993987632115126034698687685260471009047337540203722141673277743672547575732774275525073142218127259106486001501478682795243041858526473561822665795973997920129271597899353231645577 319098205827029524374990565435622623172185481762824434301720537225067302858585034467693744464616538850118079012066642470347983545115417873361538019611682442461511000411722851756093315729517050966350548755006406881506029125899020953920143214729633321011263022988298218624246270342) (brN (Nat.ble i 2) 4574896346904638331263906947460162741744253023445396938070374229763669886753064505398448876752977354096297908074894078054297493430181973412514934820593800159485910639797679387537962292717677982922957501693408439662730447579987645875023866471091637426137409365153889515 68421964283578059559160339718795005100223134497047662916014479248158876327498133405629333528326505065938682509055634177287846931991052783318119702505920337628290103844927731355459452190102365953525096601161098087682817493399487885143427996025215708793269733)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 993407432192431389960324086665244081505882460607388032022634390114191355186250112640397155322260271691451795933004152373393115236611936298355762696640474363134594576506826064814720875229374943360102129895778822783013795416810776105623368458427977 14149616917591354932534221316672563866763533401904021934731935583637673872957822983090068440122824296984102713960147520478910534475150438375086120053409622577248824208809137179756122555213458942833765075015909401656575660824200029356608) 210806276957925023642639648479637974838766204630167172645994645652861138209350902480275837403009259285998526529919237217264261124146577280128555351855048648292211678524731703315337762732009708222360087872729256209327177461281)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3068207188731414711337201809572053958076366490357181510905056259612001977340390181934684034772802488022048014367799973694133262823647720347374664530958862059167157843929962236398378578467320614762288504561878911830 43601908516659799014616946547622074123005303047428739664011204307952809462024050159524239630879268395669461181716519417559594754605459929322264518515726758599508067155347493024791922384027486913062978067) (brN (Nat.ble i 9) 649705397152672778301973369112221271185027850085281023771846866353762038027289930009257077873100229427635624988342607853649206191444007685948015557251837496271576431260967880025579436064763365 9432979443383786571360824352620361090203762203227947425750635485881129662916744862289471041964523507595221407442796751941502902925152051932347300597533712429308529520198596133248237)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 134358807978434257754500494781958673044452856834346659965015043565837068098185627450068582588106904378533219406082772104245245563153215667038439951917920213078075923448501 2055301941836935465742590821597828404706747628419235134514455075271920245909157702402857634615790336997083361571838394227409481770826089278476715405370879065596) 28414011259873752599971561881182229995271958146900065691705407859715252537691040206330845732555689447818546126873018013643300728545507154114538587066))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 412560607117541502845917961397425059000126610581900544513942620382633005036616591872873039203374761352994080148306901773076205048371298208 6161695906777754419238131158183832148569248600737268825158264215251112988064094032675381531540964232375654528310966274896642864) (brN (Nat.ble i 16) 89777206542378046215265938999319148263845973998463781212593981756859886598781459476029312983524920654314669055888214 1313227351550493331695831741909077681850723273192762769999260736977146312957649243600119658027688222210821)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 19007840308890197317096948187971364276355065247021754789378792383568892153942200207214113844709 276647376645445659735387245647955952425519797919924178741819910335148599531195026262) 3931404419417282207071002282953776384498088800705719677065798841840124504)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 58510124987726328707103168940459648593717936593627416704271449 852485546748220560320343987852787208687671660989270) 12469616337986065376982894032228621696688) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 185411928203395817718299442216 2626923906623556438) 39270519)))) (Nat.sub j i)
private def q3EAR_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 10313910940260364392704351595616083540720892726383658325035162509567530185797610642179671743147834641462071783470202751500619822702018272969985593587573008881966299126943245517466174436202771775626554972358020613123198262741362652844734932883824397796956697928876414337954478857319502423202 357079117000824942884208565906238662730829354757766075400507678745396514593184552575741254332981778627021734304076366258223763934355547391591506067303577434111060468538115222449901027347369004127566294179385081539586240096541005119013785442761430634809398410386136706674924296237) (brN (Nat.ble i 2) 4781415447247918459858734224014485199341701405502729913871132807867278537516408195184250613849452141797762374110008038316077017160566099067347353936686717917768454768354839710288793291620817433038622581842016301924970377381941155043096288503747633414919935244956188254 57922007762254159289839521553921431037704424796216994084553669910984530290533271962312244220028141279006725951262102516695430374698192987004396165747098397537697683673799915509959867802954520670489320732413788591549484068453974292394760543580352813586295080)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1553187061512815288588065935692017771067466712011892996556633579709392266225677411192831179509531637043371466913385086640137249212351702894684192734723388681944587478160404272232058120409263159400042808391074790718751284918220483959312974930350415 14489198790564932629568441774982053397115233073091694536682039803135296267967164013600791968572213570775759334549887441668114526864308371433924366600710268997674518240607650399662898023630759811760187371734417546960347366117582915980118) 80495236081580007835019304001737303920931802256454644672685825859190082124752690448030156355676159684031328006225825873443417382310977781227103944758628605898361658628826705514378563341443603921336894247117081237707488855993)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 1080635269311359072077650977683900552861354011927159393404689149064054006119411487772230321276674790477116315147613525588625007838986563062942681942725339944042186867583833978901992403055075563518789262895406487930 36670978102294072038982892393183601908398042981407831921012924632483825334786864977343849389353486456210962603563329295746938485581783971746354725586052850710004950333773673107757145959387640274246280066) (brN (Nat.ble i 9) 377225896040565017324658182059378306869082933019985568554675941130134799507093058755605842713069760873745141979188279880992573221151482278020923753017234225727769876622359231679069382750861881 3249043699840980377350067033433523329504414132428087686756077771668337375650186534709882882085550514649246996008230012700153689085119210326779665610918947296939380888293477371185540)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 221414474296764078279200528184700543671407780617344501265938570534641689514279307697861399329641762128676828570612007472636625449722689681943249082679336742043749700431624 858145063634614547745200142542279995474249999963273980531378499463219860278681135072135497163708610302422394649144234603103254145831178912157984014940530381747) 16507086868958540700996571941581111452947160676158412860267286747168420479038182437980230453244313841995441739090449579916612084660049503087169216639))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 423960871101391515988195112327535278120507721111405919338058430311857085315834487867769739022119779588762698780212011050605496337741335382 6169442656412015145007100543116907328956698200074692712777445999554141385536560670411123123225403536180422798209649205827816278) (brN (Nat.ble i 16) 89777206542378046215265938999319148263845973998463781212593981756859886598781459476029312983524920654314669055888214 1306430299044267248468036108523944105601490795357149635857698474964998409250714168244002401239775945640790)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 16804427827692706633841042003508147137001207580455255023396012621700231441508278904213038897060 233369786572682313632902202065185958070726481012737290739617359126090728156943188934) 5519424472977800871771858476259228702881704344782635893028735110796651491)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 40340356729351551565444018801797611068407353639642407847957118 1098276599670751323696763089886959105194671280857188) 12405297409688072516587911928258650131286) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 154372805008076247885324133860 4005148263057565806) 72450330)))) (Nat.sub j i)
private def q3EAR_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 10343294627099935004952439015218929586221329486506331380213945166773899927546549196403487572997953627542901179116071456978102366430409123701421320072789208915893721755423729883950800812133505101660079800959157578747242006435441694537704315315159300809164422211374433228903262545626880559074 654009594044088034704428717159056161442300597677351054141347095940287564530026499284816220493872590267526284739876704065901423554932524629969410569844699666325037333411918370906371962455511341089873119598595726867627986532997213606392113760808874581695317955425346257824598462112) (brN (Nat.ble i 2) 4746947379982298414968243311821816847734602690557545417423384662830119914751619760541390544928992522213188721707801662799659567738318097736831273669330295706289929435190732479581970372591920726451996945215570398462097220590426773455172579186199195574029088983085487576 110012628137036308964710498756941079913268490237326329865816832956779529512463025469809607166017821156824764116057251841411844492395593411465409404082648703789862341149887111375295777219477329279346850504024340840256935617227497162292444151248190352262703013)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 710623165318086140409081702549991206901795476856860505313259593570466786360550315674726544193039172023508704946313988678771283970346780999627348107214249856932873834881843520935075274155714343385488252599437943581301004933944204966737915262010487 14489198790564932629568441774982053397115233073091694536682039803135296267967164013600791968572213570775759334549887441668114526864308371433924366600710268997674518240607650399662898023630759811760187371734417546960347366117582915980118) 347091629674766964784003905344905163401791284541655701120725565507838213489643307536674256997929053786065795788456859234857806461408598523405000244097749235236664283951873053628943094969000953965708934339061089101755371103575)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 2519437587334779300149984064587897064850684462374910884895044182166370608498071800708396328250779397411552601020532548552103479889330425485444193428886271599244559146540288109760887553260233490721899759141506267866 79763705980999119855874724395833231143437868760636283364217354567813424470356731678093668011561023892152161031417310370653441025776030178494676963762138011989564279088150276923029127350348493075228659216) (brN (Nat.ble i 9) 416133445160318275217903966087732597010335612126252916387357379716046809015585272359567458847543393931050188862951991794510155215738577523949861663616068035925339401825987094283676126921367733 11920205933891030848654277712815636014190157286980825930877291493599632033494404661074114797180339422838783434838453785537002196172930744773235156360184033139961027856669187510910786)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 137583168697590259698390181542296964831625738693965160480191596834523033266436579919305821411847193104055327852731454284084981075168345796596612199242308696576721364142934 1383295642591636743355130506098672969448010686172545789541925384209081711196187347777673860376365436442062837351098846249218556557967187674513692678028645637056) 11663873859142415229645767832202762370968782769823577720262239380973732783228849419052316034397209607835699020841948604199994571173202684342249734743))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 423960871101391515988195112327535278120507721111405919338058430311857085315834487867769739022119779588762698780212011050605496337741335382 6169442656412015145007100543116907328956698200074692712777445999554141385536560670411123123225403536180422798209649205827816278) (brN (Nat.ble i 16) 89777206542378046215265938999319148263845973998463781212593981756859886598781459476029312983524920654314669055888214 1306430299044267248468036108523944105601490795357149635857698474964998409250714168244002401239775945640790)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 6486107055860064597990217072941486306311708509710507675768849784573592099276513838638188461912 407801566176403534763261155633843639088153993193596579915874323545395749424091118148) 409919249155442584768530348320323602178436839901534683743591695399786304)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 112081285033627512246228032866005958360007872413744193639826142 242121331509973429308779548440801174432301460241963) 12405297409688072516587911928258650131286) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 156595736249776542832793230173 3079719562536039978) 80238333)))) (Nat.sub j i)
private def q3EAR_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q3EAR_qB0 i j) (q3EAR_qB1 i j)) (q3EAR_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q3EAR_qB3 i j) (q3EAR_qB4 i j)) (q3EAR_qB5 i j)))
private def q3EAR_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 6261 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5189 3680 4996 2332 4483 3154 3591 3454 3365 3648 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 2) (Vec27N.mk 5740 3750 4246 3124 3858 3351 3557 3486 3445 3550 3499 3507 3501 3517 3509 3510 3509 3496 3569 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5189 3680 4996 5095 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 4203 4958 2647 3540 3770 3883 3437 3577 3630 3439 3523 3518 3587 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4815 5278 2217 3959 4006 4224 3388 3632 3732 3366 3540 3535 3568 3472 3483 3530 3504 3515 3511 3520 3511 3572 3510 3510 3510 3510 3510)) (Vec27N.mk 5740 3750 4246 4059 3528 3475 3580 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 4815 5278 2217 3277 4247 4134 3403 3628 3695 3396 3528 3528 3564 3479 3485 3576 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4518 5137 2212 3722 4495 4341 3369 3658 3765 3358 3547 3534 3576 3469 3478 3531 3502 3520 3511 3513 3512 3525 3505 3516 3570 3510 3510)) (brV (Nat.ble i 9) (Vec27N.mk 5189 5689 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4203 3056 4048 5045 3777 3871 3466 3562 3630 3439 3589 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 4815 3093 3828 5687 4013 4213 3414 3619 3732 3366 3574 3556 3525 3484 3501 3508 3493 3515 3511 3573 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4203 3056 4048 2430 4703 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 2441 3075 3556 2915 1355 2479 3659 3341 3224 3667 3447 3464 3461 3595 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 2116 3989 3367 4251 1407 2911 3580 3410 3364 3573 3482 3487 3489 3537 3522 3506 3518 3511 3510 3505 3505 3506 3570 3510 3510 3510 3510) (Vec27N.mk 4815 3093 3828 2000 5315 3731 3497 3589 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 16) (Vec27N.mk 2116 3989 3367 1829 2263 2594 3639 3365 3236 3676 3444 3464 3484 3544 3525 3506 3575 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 1131 2685 3037 3719 4328 4003 3425 3587 3653 3432 3536 3531 3522 3489 3511 3508 3504 3535 3505 3513 3517 3508 3508 3525 3509 3571 3510))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 5740 4430 3757 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4815 2596 4194 5397 4255 4124 3437 3594 3695 3396 3568 3588 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 4518 2906 3858 5485 4500 4335 3391 3632 3765 3358 3583 3560 3530 3484 3499 3505 3489 3520 3511 3525 3571 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 4815 2596 4194 2393 5316 3742 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2116 2227 4667 3221 2266 2589 3654 3355 3236 3676 3469 3476 3453 3551 3580 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1131 3275 2602 3252 4325 4007 3414 3592 3653 3432 3528 3522 3532 3484 3502 3516 3511 3535 3505 3509 3511 3513 3507 3573 3510 3510 3510)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 4518 2906 3858 2417 5583 3934 3464 3581 3623 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 1131 3275 2602 4063 4039 4113 3398 3607 3699 3396 3544 3536 3536 3479 3500 3515 3504 3580 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 2637 4086 3645 4114 5654 4464 3358 3665 3780 3378 3574 3549 3561 3448 3501 3510 3503 3535 3504 3509 3516 3509 3506 3526 3514 3522 3584)))))
private def q3EAR_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 5660 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4926 3116 3667 5056 3510 3489 3321 3510 3510 3595 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 2) (Vec27N.mk 2562 5351 3489 2945 3510 3523 3596 3510 3510 3485 3510 3500 3526 3522 3511 3518 3510 3512 3570 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2745 5448 3602 4030 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 2637 5404 3494 3000 3510 3518 3588 3510 3510 3488 3510 3499 3573 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 4763 3226 3317 1811 3510 3483 3722 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 2417 5359 3556 3545 3510 3525 3522 3510 3510 3496 3510 3499 3521 3519 3502 3569 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2689 5425 3604 4024 3510 3521 3467 3510 3510 3519 3510 3498 3517 3520 3500 3518 3510 3502 3511 3513 3506 3569 3510 3510 3510 3510 3510)) (brV (Nat.ble i 9) (Vec27N.mk 3103 5621 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3605 3677 3501 3435 3556 3509 3520 3502 3526 3513 5228 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 5331 4628 3550 3724 3510 3478 3493 3510 3510 3534 3510 3493 3513 3521 3516 3513 3510 3493 3513 3576 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3622 3802 3516 3528 5221 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3161 5628 3559 3575 3510 3510 3520 3510 3510 3509 3510 3493 3524 3572 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3590 3718 3516 3573 3537 3508 3503 5234 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 16) (Vec27N.mk 4455 3041 3501 3537 3469 3492 3499 3509 3536 3519 3487 3513 3507 3510 3514 3504 4999 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 1953 2117 3546 4006 3510 3538 3445 3510 3510 3504 3510 3527 3499 3496 3504 3507 3510 3517 3501 3492 3508 3510 3571 3510 3510 3510 3510))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2851 5554 3590 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3846 1455 3417 2989 3510 3506 3553 3510 3510 3497 3510 3574 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 5244 2243 3486 3548 3510 3485 3492 3510 3510 3526 3510 3510 3504 3509 3516 3505 3510 3507 3503 3520 3568 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 1492 4239 3539 3616 3510 3585 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5092 2143 3430 3022 3510 3484 3555 3510 3510 3513 3510 3520 3501 3505 3571 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3630 3618 3524 3615 3518 3510 3497 3530 5237 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2678 1854 3367 2440 3510 3520 3622 3510 3510 3473 3510 3525 3508 3495 3515 3508 3510 3575 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1604 2524 3485 3426 3510 3541 3513 3510 3510 3485 3510 3525 3507 3498 3500 3507 3510 3523 3507 3491 3501 3507 3517 3570 3510 3510 3510)))))
private def q3EAR_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 5951 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5243 5208 3492 3586 3750 3550 3510 3521 3556 3592 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 2) (Vec27N.mk 3485 4068 3698 3534 1145 3419 3510 3485 3529 3536 3483 3491 3498 3533 3507 3504 3507 3502 3570 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5646 4406 3510 3590 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 5775 3192 3443 3496 4355 3500 3510 3507 3480 3497 3536 3531 3569 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3291 3702 3520 3518 3357 3514 5443 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 5549 2870 3417 3482 4682 3514 3510 3511 3474 3488 3543 3533 3525 3497 3506 3568 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 1207 2787 3482 3478 3864 3538 3510 3518 3505 3494 3503 3505 3507 3507 3520 3507 3518 3519 3506 3514 3565 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 9) (Vec27N.mk 5646 4410 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5775 3192 3443 3496 4355 3500 3510 3507 3480 3497 3578 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5531 3652 3402 3517 4866 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 2146 4639 3643 3560 1840 3490 3511 3505 3560 3553 3470 3483 3491 3579 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2620 3677 3331 3518 5765 3633 3510 3582 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 16) (Vec27N.mk 1247 2839 3559 3480 2895 3492 3510 3505 3508 3496 3497 3502 3504 3511 3522 3507 3568 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 3291 3702 5449 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5549 2870 3417 3482 4682 3514 3510 3511 3474 3488 3543 3576 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1207 2787 3482 3478 3864 3538 3510 3518 3505 3494 3503 3505 3507 3507 3520 3507 3518 3519 3506 3565 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2620 3677 3331 3518 5765 3652 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 1247 2839 3559 3480 2895 3492 3510 3505 3508 3496 3497 3502 3504 3511 3569 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1867 4404 3387 3550 5065 3635 3510 3544 3591 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2130 1544 3477 3423 3917 3485 3510 3503 3452 3451 3527 3532 3515 3487 3520 3521 3519 3573 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 2562 2152 3368 3450 5293 3564 3510 3525 3474 3470 3534 3530 3520 3489 3520 3518 3518 3526 3499 3510 3510 3570 3510 3510 3510 3510 3510)))))
private def q3EAR_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 3789 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3625 3510 3512 3510 3267 3510 3510 3514 3487 3569 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 2) (Vec27N.mk 3709 3511 3514 3511 2961 3510 3510 3518 3459 3523 3510 3510 3539 3570 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3509 3510 3510 3992 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 3526 3509 3511 3510 3463 3481 3510 3514 3504 3508 3500 3987 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3444 3511 3515 3511 2936 3511 3510 3520 3432 3525 3510 3510 3568 3526 3540 3529 3570 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3511 3510 3510 3510 3506 3508 3992 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3444 3511 3515 3511 2936 3511 3510 3520 3432 3525 3510 3510 3568 3526 3540 3529 3524 3510 3505 3568 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 9) (Vec27N.mk 3509 3992 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3526 3510 3511 3509 3463 3539 3510 3510 3504 3508 3987 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3444 3511 3515 3511 2936 3511 3510 3520 3432 3525 3510 3510 3568 3526 3580 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3178 3509 3506 3509 3998 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3504 3512 3515 3512 2931 3511 3510 3522 3435 3525 3511 3511 3597 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 3808 3511 3514 3511 3006 3510 3510 3511 3468 3521 3510 3510 3519 3521 3510 3510 3510 3570 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3513 3506 3508 3514 3482 2925 3510 3586 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 16) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3633 3514 3510 3505 3682 4053 3510 3469 3539 3509 3510 3510 3476 3507 3494 3500 3503 3512 3490 3502 3573 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 3511 3510 3992 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3444 3511 3515 3511 2936 3511 3510 3520 3432 3525 3510 3510 3568 3526 3540 3573 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3513 3514 3512 3506 3482 4100 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3633 3505 3507 3514 3682 2966 3509 3539 3539 3509 3510 3510 3476 3507 3494 3500 3503 3512 3577 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3291 3509 3506 3509 4051 3510 3510 3509 3597 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3278 3509 3506 3509 4046 3510 3510 3506 3561 3502 3510 3510 3486 3500 3502 3505 3506 3497 3510 3507 3509 3566 3510 3510 3510 3510 3510)))))
private def q3EAR_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 6888 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3869 1611 4256 5566 5192 3538 3733 3509 3617 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 2) (Vec27N.mk 5019 1255 4042 5103 4604 3518 3669 3509 3569 3509 3535 3491 3507 3517 3508 3495 3568 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 5305 4284 3995 6222 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 858 4527 3119 3543 1741 3457 3297 3511 3453 3501 3489 3591 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3245 6260 3857 3121 5370 3579 3709 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3661 6534 3776 3204 4943 3566 3642 3510 3526 3526 3516 3503 3522 3507 3568 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4819 5515 2910 2932 1299 3448 3231 3511 3427 3515 3484 3528 3490 3494 3505 3524 3502 3504 3508 3574 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 9) (Vec27N.mk 3454 6887 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4374 6652 3716 3592 4365 3549 3576 3510 3512 3572 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 2922 240 3427 3735 2958 3480 3480 3510 3519 3496 3509 3516 3507 3517 3500 3512 3516 3566 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4131 6753 3702 3836 4113 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 2162 5573 3613 1960 5208 3593 3680 3509 3534 3517 3514 3495 3577 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 3983 3482 6193 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4809 2767 4310 5909 5159 3537 3719 3509 3582 3513 3578 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3661 349 3211 2501 2977 3496 3477 3510 3505 3503 3507 3495 3510 3529 3502 3514 3512 3516 3566 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2168 5839 3245 1525 3919 3590 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2964 521 3344 2098 3893 3527 3578 3509 3534 3504 3509 3490 3522 3575 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3853 5326 3682 4388 3062 3493 3444 5626 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2226 2927 2674 1983 1002 3443 3216 3511 3436 3499 3478 3529 3500 3509 3499 3572 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1490 1894 3298 4625 1672 3433 3321 3511 3483 3487 3497 3553 3498 3503 3500 3521 3513 3518 3502 3507 3574 3510 3510 3510 3510 3510 3510)))))
private def q3EAR_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 7252 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2383 1897 833 5171 3068 3534 3509 3500 3577 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 2) (Vec27N.mk 4049 3594 4268 2618 0 3486 3510 3455 3498 3493 3536 3516 3504 3496 3511 3501 3583 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 4654 1090 2701 5996 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 6100 1931 5270 3683 2221 3476 3509 3490 3508 3519 3527 3577 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1494 3220 3797 5722 3151 3575 5228 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1180 5768 3009 2073 4584 3512 3510 3516 3502 3503 3490 3493 3520 3510 3570 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 318 1699 3563 4181 3246 3507 3511 3485 3526 3488 3535 3507 3512 3495 3504 3504 3506 3508 3573 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 9) (Vec27N.mk 4692 5135 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 6047 2894 1099 4572 3021 3526 3508 3510 3519 3586 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 1596 4067 4442 2845 6462 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1782 5013 5556 1589 4446 3485 3511 3507 3494 3494 3509 3506 3569 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 5467 2923 6644 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 2601 1219 5480 5180 2393 3515 3513 3510 3510 3471 3596 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 5861 4792 3720 909 3439 3453 3505 3474 3502 3552 3468 3521 3512 3541 3510 3521 3513 3573 3510 3510 3510 3510 3510 3510 3510 3510 3510))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3249 2881 585 5630 2817 3600 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 6045 4886 2311 1901 4792 3478 3505 3505 3513 3561 3457 3513 3511 3585 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 4702 3806 3235 5571 6365 3566 3513 3623 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510) (Vec27N.mk 6373 2380 1712 4610 3230 3517 3507 3509 3522 3551 3492 3523 3499 3524 3499 3568 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510 3510)) (Vec27N.mk 1691 2014 1687 5413 2283 3553 3512 3506 3527 3498 3535 3505 3501 3495 3514 3505 3514 3503 3519 3568 3510 3510 3510 3510 3510 3510 3510)))))
private def q3EAR_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q3EAR_uB0 i) (q3EAR_uB1 i)) (q3EAR_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q3EAR_uB3 i) (q3EAR_uB4 i)) (q3EAR_uB5 i)))

private def q3EARCert : Flag5Cert where
  q := 3
  kind := Obj5Kind.eAR
  S := 6000000
  sm := 3
  alphaPos := 0
  alphaNeg := 1230000
  betaPos := 0
  betaNeg := 0
  yOff := 16582000
  qOff := 38226774
  uOff := 3510
  y729N := q3EAR_y729N
  QTabRaw := q3EAR_QTabRaw
  UN := q3EAR_UN
  Mdiag := fun b => match b.1 with
    | 0 => 22714242 | 1 => 13867782 | 2 => 17882262
    | 3 => 1046787 | 4 => 34239240 | _ => 42011559

private def q3EAR_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 22714242 | 1 => 13867782 | 2 => 17882262
  | 3 => 1046787 | 4 => 34239240 | _ => 42011559

private theorem q3EAR_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3EARCert.y729N (perm4_12N c)) (q3EARCert.y729N c)) = true := by decide +kernel

private theorem q3EAR_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3EARCert.y729N (perm4_23N c)) (q3EARCert.y729N c)) = true := by decide +kernel

private theorem q3EAR_y12 (c : Fin 729) : q3EARCert.y729N (perm4_12N c.1) = q3EARCert.y729N c.1 := by
  have h := allRange2_spec q3EAR_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3EAR_y23 (c : Fin 729) : q3EARCert.y729N (perm4_23N c.1) = q3EARCert.y729N c.1 := by
  have h := allRange2_spec q3EAR_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3EAR_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q3EARCert.UN b i
        let uj := q3EARCert.UN b j
        Nat.beq
          (Nat.add (q3EARCert.QTabRaw b i j)
            (Nat.mul q3EARCert.sm (Nat.mul q3EARCert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q3EARCert.qOff
            (Nat.mul q3EARCert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q3EARCert.uOff q3EARCert.uOff)))))) = true := by decide +kernel

private theorem q3EAR_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q3EARCert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q3EARCert.sm (Nat.mul q3EARCert.uOff (Nat.add (sum27N (q3EARCert.UN b.1 i.1)) (sum27N (q3EARCert.UN b.1 j.1))))) =
      Nat.add q3EARCert.qOff
        (Nat.mul q3EARCert.sm (Nat.add (dot27N (q3EARCert.UN b.1 i.1) (q3EARCert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q3EARCert.uOff q3EARCert.uOff)))) := by
  have h := allRange3_spec q3EAR_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q3EAR_Q_spec (b : Fin 6) (i j : Fin 27) :
    q3EARCert.QTab b i j = (q3EARCert.sm : ℤ) * dot27Z (q3EARCert.U b i) (q3EARCert.U b j) :=
  q3EARCert.Q_spec_of_nat q3EAR_QN_spec b i j

private theorem q3EAR_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q3EARCert.QTabRaw b i i) (Nat.add q3EARCert.qOff (q3EAR_MdiagN b))) = true := by decide +kernel

private theorem q3EAR_diag_spec (b : Fin 6) (i : Fin 27) :
    q3EARCert.QTab b i i ≤ q3EARCert.Mdiag b :=
  q3EARCert.diag_of_nat b i (q3EAR_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q3EAR_diagN_all b.1 i.1 b.2 i.2)

private theorem q3EAR_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3EARCert.y729N c4.1) (Nat.mul q3EARCert.q (outDeg0C4N c4.1))) (Nat.mul q3EARCert.yOff 5))
          (Nat.add 10995200 (Nat.add (Nat.mul (q3EARCert.y729N c4.1) 5) (Nat.mul q3EARCert.yOff (Nat.mul q3EARCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3EAR_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -10995200 ≤ q3EARCert.y729 c4 * (3 + 4 - 2 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3EAR_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3EARCert.lin_of_nat 5 10995200 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(10995200 : ℤ) ≤ q3EARCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (3 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q3EAR_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3EARCert.y729N c4.1) (Nat.mul q3EARCert.q (outDeg0C4N c4.1))) (Nat.mul q3EARCert.yOff 4))
          (Nat.add 21988800 (Nat.add (Nat.mul (q3EARCert.y729N c4.1) 4) (Nat.mul q3EARCert.yOff (Nat.mul q3EARCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3EAR_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -21988800 ≤ q3EARCert.y729 c4 * (3 + 4 - 3 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3EAR_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3EARCert.lin_of_nat 4 21988800 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(21988800 : ℤ) ≤ q3EARCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((4 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((4 : ℕ) : ℤ) = (3 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q3EAR_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 316 with
      | false => true
      | true => fastSlackNonneg q3EARCert (canon5G5_3 ⟨idx % 317, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q3EAR_canon_fast (i : Fin 317) :
    fastSlackNonneg q3EARCert (canon5G5_3 i) = true := by
  have hchk := allRange2_spec q3EAR_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 316 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 317, Nat.mod_lt _ (by omega)⟩ : Fin 317) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q3EAR_canon_spec (i : Fin 317) :
    0 ≤ symmSlackG5 q3EARCert (canon5G5_3 i) :=
  symmSlackG5_nonneg_of_fast q3EARCert (by decide) q3EAR_y12 q3EAR_y23 (q3EAR_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS bound (`cert_flag5_q3_eAR.json`, `|V| = 3*(s-1) + 2`):
`9 * totalEAR ≤ (41/200 + (8922317/375000) / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)`. -/
theorem flag5_q3_eAR {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (9 : ℝ) * (totalEAR D V : ℝ) ≤
      ((41 : ℝ) / 200 + ((8922317 : ℝ) / 375000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(10995200 : ℤ) ≤ q3EARCert.y729 c4 * ((3 : ℤ) + 4 - (2 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3EAR_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3EARCert (by decide) hn free reg hord 0 10995200
    (fun b => by fin_cases b <;> decide) q3EAR_Q_spec q3EAR_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3EARCert free q3EAR_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .eAR 3 (6000000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_eAR (by omega) hn free] at hm
  have hA : q3EARCert.alphaS = (-1230000 : ℤ) := by decide
  have hMsum : (q3EARCert.Mdiag 0 + q3EARCert.Mdiag 1 + q3EARCert.Mdiag 2 + q3EARCert.Mdiag 3 +
      q3EARCert.Mdiag 4 + q3EARCert.Mdiag 5 + 0 + 10995200 : ℤ) = (142757072 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-1230000 : ℝ) * (fall5 V.card : ℝ) - (142757072 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((3 : ℝ) * 3 * (6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) := by
    have hcast : (((-1230000 : ℤ) * fall5 V.card - (142757072 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((3 : ℤ) * 3 * (6000000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalEAR D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (6000000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : (9 : ℝ) * (totalEAR D V : ℝ) * ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((41 : ℝ) / 200 + ((8922317 : ℝ) / 375000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((41 : ℝ) / 200 + ((8922317 : ℝ) / 375000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        (9 : ℝ) * (totalEAR D V : ℝ) * ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((3 : ℝ) * 3 * (6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) -
        ((-1230000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (142757072 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Exact rational 5-vertex Flag Algebra SOS bound (`cert_flag5_q3_eAR.json`, `|V| = 3*(s-1) + 3`):
`9 * totalEAR ≤ (41/200 + (3203139/125000) / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)`. -/
theorem flag5_q3_eAR_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 3) :
    (9 : ℝ) * (totalEAR D V : ℝ) ≤
      ((41 : ℝ) / 200 + ((3203139 : ℝ) / 125000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(21988800 : ℤ) ≤ q3EARCert.y729 c4 * ((3 : ℤ) + 4 - (3 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3EAR_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3EARCert (by decide) hn free reg hord 0 21988800
    (fun b => by fin_cases b <;> decide) q3EAR_Q_spec q3EAR_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3EARCert free q3EAR_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .eAR 3 (6000000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_eAR (by omega) hn free] at hm
  have hA : q3EARCert.alphaS = (-1230000 : ℤ) := by decide
  have hMsum : (q3EARCert.Mdiag 0 + q3EARCert.Mdiag 1 + q3EARCert.Mdiag 2 + q3EARCert.Mdiag 3 +
      q3EARCert.Mdiag 4 + q3EARCert.Mdiag 5 + 0 + 21988800 : ℤ) = (153750672 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-1230000 : ℝ) * (fall5 V.card : ℝ) - (153750672 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((3 : ℝ) * 3 * (6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) := by
    have hcast : (((-1230000 : ℤ) * fall5 V.card - (153750672 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((3 : ℤ) * 3 * (6000000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalEAR D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (6000000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : (9 : ℝ) * (totalEAR D V : ℝ) * ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((41 : ℝ) / 200 + ((3203139 : ℝ) / 125000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((41 : ℝ) / 200 + ((3203139 : ℝ) / 125000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        (9 : ℝ) * (totalEAR D V : ℝ) * ((6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((3 : ℝ) * 3 * (6000000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) -
        ((-1230000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (153750672 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

-- Certificate `q3Var` (`cert_flag5_q3_var.json`, q=3, S=600000, sm=3, M=10)
private def q3Var_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 2212634690554479469931828878768957031067726393333521225707332361187610922652955986818409165637021728497103406571319260583223811496769881264001512163011320533397271296828081939504218513882054498508283587233225527328596664996806562499657855144518086084120340426302216768805298512488042204000 4005826057029172774913182554585658742809088618951143602971675057636444582484104002307036591235030710690991729125167070953443924129089147512300811328043252633870376293698032815237589083537614721503571032188736826342637279469404533134555632207494323823899250232907004002092927713922151759500) (brN (Nat.ble hi 2) 4005826057049821061003484119813604488147679192509850677443918143263324373905844898456882958493144844873378144575941363240088330549959556278082486574489894682912461909565211687119298778807873371376605817673858821293421757327772203691312693359626598852140388025464168244626986718751782223500 4005826057029172774913182554585657555010548570081456203173500493220183253620862767787084877742890635519955617570431124902996511461137709189565608575958251767453954475551306204470613639867679585458527694770455204364277398390973433928051248128449087408318837542621459081036226014566839631500)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 1865683440780913432501285171690439076428628011276066351597337354692058574336476308231683145410072251760462667886091170899571241767879078531733194071482026326263258681823703114150933137539492037512787030087906055946253835169568341809555379679110994508132309235870638385010864998825173376900 5322939666393771640106206565296081061654411539211301486503541643130429511252251329858511969081123515061107897528209943850823539090304800520027561779750910403583358149481688295547318057636046519278081136065017677097265382301926212066685867150333788145747522634764272977508314556134538276100) 4005826057049821061003484119813607672793794944528052834171156231724351623078932305979566613473444221522531692180729500089204817654019326789810721011799581667563062239204857046846581214353383622313241560066135792614081305414890011001964151547220112321210926115975264257041454001585288527500)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 5322939666393771640106206565296092565007149785574132952089420011380119696592324152756959206441068336088792311280589161603986936313531826281200700601281922650224355213205577047316057568752563696384554953679826403475947009358280740396113989866537037615202030187661670199859325862837173284100 8385207025730776614987366223203739285407692480574628651114383823481652535394624793310402692716114680676874835957866004005148258130692949732974189589138988288407561566123754198398070402585930950129717039062779597039257737535708821975754982610925687927032186980531253013450353739799154869400) (brN (Nat.ble hi 9) 4005826057044211840989429392400572266513353949703085484207253057205105697001536121505729350409944366186754539838340418488385482153029232573574660428024255195223308409184182246960868125436745479254282956666499071254730971896205413231125630268317224807550427853018069105868357237968631119500 5322939666393771640106818998008426556836870851653316256679021035727974546016247858508513476938819880089392124476200175210749845916790461306898038202723716102840834523172070570838942353705555516512913018647591865227488667571949424046019231414206052931930494259893397634003276611531783204100)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 1865683440806101670474583873572119139812929990177258744838024039318798639827964666602741763867595133727857719719282561278519143208331501418812130446708400860377100656308383593424222397577404654648966308351915761129411636472856895300559484343746765652312129023200093080734760682078708096900 8385207025692218721655652193690499151066752327805406459654140350982037130000253452725013569380638529398399078786570947872101074568463444544542373537057721061598827630605075060327176236935055293890871458283139233352377403590343492625762437303226904197372848098596181379591569847415427253400) 5422790528334135276237214692421372023817277120246226907335099109883031007820718004390956793131949681140191395609519054428830105148751531442104354972578565825521008580223787136287780064079312547882651356155747466652433229103066947669285249348745671474156514290349019813498875616445650295000))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 5422790528334135276237065317389061847205592326305760400517032645107796155552945533920058951849067922532525111999158730655051151269040521136761285209920528791707443129990532255250030231148054160136005093410988128007313738167024450744550645280554076588724559674908810818206308418737460599000 5322939666448094687518192708532770433285882240461170676845140469310529958266056078143809182784386112314431891448870639676858028776838743413254852644602679243827477138402985340654324020390366678735870822286508545659522892298707600125125346772299917568271313534414172097827261255739718692100) (brN (Nat.ble hi 16) 1593083036425982342122025706304974951959401536287115866475285106697137697476043171393576740150392728047198101155588590340309962031892433318873481545573930701546005466287300179750706291472552473197217541708217189597641100476640437890425847247757162627754409311625981058864164940885369936200 5422790528352306072294196376288848148592530895837567837569187535157509170264359388741429735487657586015239894613728767886692360775442888264914911477105940817555746282393398148189851543348905246598407065422274542604923537334214488219253647872719870087765262116999282878899331815944541559000)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 4005826057044211840989429392400576638958009750590975039735582191135557135193616567685194333164731206342378018307394409603350368560435327431092408578076121718984454451753582069287309138589222485995508093741635214222747976020083942589147230729983131188301979497127056408773768169289839951500 8385207025692218721655652193690507316018259578699843929599329408228361496916616600562146584309289283233303012833491706130436130067260041085091208395673010319065963771492055614690872562843652011144847054128084327508767617658153237127495963842770227322764740630334872297467265966304088245400) 5322939666448094687518192708532770433285882182884428864351713319495268239792355351699588058176277529168799420993371280317752055173478841503854880551345466534947572541473005047451897374176802894886168157390535187842739771172891248084389678962690889086722672690126511880343240531424525348100)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 5322939666393771640106818998008438060189609155592889533384787720082157641433615032055182126383635416798991634098005035829052097215263646093849242350701891668149984556788281412156746251764373337381141125242376125538863630965096844844499502798810777363040598259781747392532068992000670756100 5422790528334135276237214692421375871633011716847733229562234469929047523767518347911817813845898675748316005006808806082412247480938206437533631911965228797885940976988580633444888875147989996429846552350668130914688245925938442259465970575499715386501667734102890975256133966240732535000) 1593083036425982342122025706304974951959401536287115866475285106697137697476043171393576740150392728047198101155588590340309962031892433318873481545573930701546005466287300179750706291472552473197217541708217189597641100476640437890425847247757162627754409311625981058864164940885369936200) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 1865683440806101670474583873572124473629791750331312649318370152995997266956592779613392611879577817463113088590702292351963525651623913235887284022115133629947543067761511376360454908803068659764314731893620026542315711286412254968067593308256515050628810866508057202946165859851805056900 5422790528334135276237065317389065695021326883068485178934035015691169372192914196975302808117989539956642216064227581524268312393177071758992488400945478041846373882038505325592961555827696398345629186832112532059414489229910185661429050906043575029743560626968293942610324065293751671000) 5422790528352306072294196376288848148592530855998786293568249465698728937863330741120973381439396602539153542113720045234933194465993001717310063661077087942221792827684095481815239551380877303571318546555947429548792452306389882707774423077878448839102016366957534985381410863330415991000)))) lo
private def q3Var_y729N (c : Nat) : Nat := q3Var_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q3Var_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 3973665250357489087442665783192293509535169017071704756197317095456968140347635211678936998171565444979077765039472181998545753204547503397618513986721794552249829286084823986306695591326648192315217222819734041796893920572850059962492173264106958951653322411533166052617144554589703104713 50049888494669767864570908217207382100204819683220526072685565821116740018136743017395906965527262316549538363306645619056490731416532046955178052795458359089698694018048685914509180316205054851223087872935420549910802818453528425995537027151896682577863099300874997725378501486) (brN (Nat.ble i 2) 932189870925626887071716809832472540032222556112484101068782761958638484073261137663162011572731852146963045353482507262607755153380830237703975994741400950317285140220904570768027621894823788923857137555280539092543682892953419576225377353291655601851179415824974751 10597659931608837827517017716774620119156309511682108764726725160151561745774897793830264880475957507339972290299947966158550292069790030103789005707202754877056438831883338637602276953918601046068859925255775262034929524797906971142277033096280255089728807)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 156315501378239322429564175905655686403333864941327772449009571037251630975954292342495301876074334023961860146669606108472974290607728042736508573445817456925923408709468354310340807545250394774303587446969425477879899691597352967795261363837311 2591504817507528060100999699285814884762860225358812143700961842746976709349613955382969788974641886890819018775867781765957350313600063497315610670450535781267421172156855539346073821490428067503220352788119727265764084931174114547072) 41797315005080208968823469997424949950762247552306631106304275082874701146928780738964254134465570488690859230699428582227602517823659186505182035918372952844872181593783462257480455967172731568762699699514784025551833351092)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 548811498813966884872060918196892886941669239879896070016100827241234716431760760109034934273025651632631022445776452964452213669515965370542778971061237027102206076324160935426846542128789932180589653015384053858 9023113551902425358787989460475429518637972512273708977430486409981006432259638977191047725727438015037547614754016879976949527917536106225412091088046995642372167523815021151675995276643320429378130983) (brN (Nat.ble i 9) 100637477418513564806815504189756286902416203976041476602747011488002322706645766410025868888528143434652700527082935216165840363077122748301858441957403632105870079977633003596862134851854012 1484345984556928201861957318636166773986656622698525041882925823125047977957978393897309495607410303890983666006003127639452255992416035040379281740770637619213826171385643119532556)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 24601687436214090463692378620442695035481859014688160458939309579656023881409451945467753286955113394098118389692561933340748335380687850849981560355252538478380991142151 314325630965843842139211178140450310407857329715189208150028381179766244610307136585372240373507350297539821315748470883362459591354734947276537546651298289900) 5150827947171268755185055828535499184478013542615389462190361585997851401789566613973902366370717235958242143609733375985128638864320229236834397904))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 84624429921729289739135651744354604805154615882597912174307205997268556065055315130936113284320876239985101810283532777629922967647805467 1103361319499062896498830146988304510090912329225646266550593134078232171061699803878503571290853210700799782338248186792273906) (brN (Nat.ble i 16) 17920518949912275811520994914651667375888969514664107228181515106751463827838564324491553889286088002284277255758028 219274585050369930270969877689041120332234415684738543492489458105215273841104153225291450059891998580244)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 3769561432384971583634726868941814518260166939662749447772334167325873611200345215910187061271 49467965427152684468420982654468077442075831983961923780088843127469673755904859356) 813634445769449461019930095183130656745905922499268699315483551035938056)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 10476016917837480093964811170539465499060781714051640980693016 170147036711040006860355377705892870848083669670814) 2082601063319430878589153485969477196360) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 36484077863289983297198086314 440945463152465268) 7369305)))) (Nat.sub j i)
private def q3Var_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 4017176178332475541304736305869168189737138947416116851745806592566837904607257728822155293905740079224110217256508670733544439160004202609163661384683845252097124418903811358002654404075481822515170398716707438847356826986879855933596201407259855827226741516634721491329850404520561071202 40562927453502965101259201462505890334893407270082574940012097608370749778994463653672865621533613301218552290202554079606748154990340675754578360171757997588360707738823319268721190198854254957052970260066286988344559448379857069593224929730129669215839581325631687458261425302) (brN (Nat.ble i 2) 1311795444936126833090335960726083324155595079335218850296881629052122619636479532202611291104716317143580830795477760774265896566129741011278834952741486234791691999824614539045170501726809977525438168694138829120528534994261331143646821292112161743783259552923900358 4628913200422288051025796238607733951493994165096373198228511302939239778870785689643788339679354766574278573289195614997976133987084209935398321426794582193219234797090758967173363069717470722232073478671591474692708714237920404785386357581263406546144500)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 216880711813237193781567772195942807178385732456276653252745666797123071983930295023101171193847450673821948429429296423117090004309022290690807032139845674172373042163003818600698701947500687720206136141084497323489654069899644162624138251459212 2591985810044358640427222101968539734899093142993386047614854133247971146489749557946374313859378609115472566429260035875037508501985477037584179478455658307436964845005562066560038637541140870884284508208587497085672794573262541052054) 3147247729171987658008051781747005533886601772280016447408793429945151168489389244756128108373468355609311920025071598340494379638886090641140126244424800955739409970166208647864389550905099520625217235715688180377506138024)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 593562785624989285506071805573338707917239655614476940323247811357994339006389351165544986796008495757845793553340761114630194827141002230318913437357547174391039134386972931245934486293540940523860683361057188533 4014154681969838231295823193157244661155956283113382548558055388266078269193709404750652920843020995596522769407893953722022561657496579164902242059977025126575631593007755957222136249413824987805352745) (brN (Nat.ble i 9) 225971545779056335458815980613014555618966046164648993085699551374596078769964122982848585118586842518037331685661090624159109343383048165380624859000619792563777177101474633258124518236474813 3163936566625534976800775402029549553605893787668195178496592589218721580088153091222275985505690530259253831920854979465111935516164094828033609246262184586648984046294414333692494)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 22390500099418835807961001828223041767452264603197986067095353278640734300596792204701505864209111653557707213914937121530191506825246119477626016286916783761943256223165 359516176221640740189703522270622453383073499812417733307848276904370730317991282492398884026546798180973375172829627525320637269184820636086773397007186905117) 8794907678313786262794391427960350475524909384022826159898830510722343924164073756013672980800092620306577904523970282352781609464345059426315652346))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 75842741741139861123175740553808920723349520710748510709577643332656591766798828229494062833110698469479684372999274828493341851889719446 1194934194416719955740994514754329768368540706201596039848637812634787624632409524531109768595909271204100045154845216717406020) (brN (Nat.ble i 16) 30022561227433533382057046883478872113122955328235252849830002689673410860436631004087896972893706679459238110153516 63157479845790400569661544667640514184286758349353625460138023000541442921904635619894095546487948824255)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 5613450988749180260672244732710684284112746662582914477374142291241490362995728561488362019009 44272975054413533543466665533311708942100940188245633113479542520416007825386493029) 1442533018222932030539322678896874748815675033182917745086903132619913537)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 12460747295249289366977972776304039736518018828771713717752297 170741730684775817650971336024786722930215575729189) 2219194816778259348670911698284201924758) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 20636746253033756496130852719 182067374542937499) 13746780)))) (Nat.sub j i)
private def q3Var_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 4734544501733644815847899833656870290288713410049957088805750655797628921267440149040948956539004349443091387022918659263774429313337495541266109342356521756505510690408278046258416659469927374743804261973164068138384913654015729467529324541528538187058558765223964611644377990515236627606 41337618553510699793629369940378243429787571311079310056711252588717025767230954049118228918429108451880025368368185820119357530229889891926194189697516506124686288956076986929533938854314412074974182311775959698256312794635121912634715212137701232171617173166166453785472624303) (brN (Nat.ble i 2) 488947138253068261714077214838979468055935445263265982178648172870968854816044028548641966060868648498981304211660109895995143296581110484537959319705437684680540557672775998193774421558681957349722770210282795222388750510798659800143441494459325522614455353480661764 13483403597053242585345280928808202322938320958391119280906114250562963070574591645517702639913265181138269994709351109307439093732398324295977733460623786658941057051123387840413317657338270036706016476374083518147393748810114314303041103841886142226324626)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 169161144666464591300836646306791453841065934259010096354788649610755371126729854305549920754639747350235721337485082548609468027596571611546176349236763059837364138509935242496070131109815604581152876109215490494260461944853608625440830734556039 2591985810044358640427222101968539734899093142993386047614854133247971146489749557946374313859378609115472566429260035875037508501985477037584179478455658307436964845005562066560038637541140870884284508208587497085672794573262541052054) 42683735480374832163033868303005761365250538713927721339724823815002591567081572647100419076573221118884905180732974695569614316655819175829865587535470343910812313820677902005938752639196753703786625198754535511695163744380)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 512539147186351252547597625156051019389429834823033368288519511607706329630195605176614431053793052865718240420131496339531000833224012751456226930217009299763366759889202954766522266512109615598938022391246579093 10495173848374802443182858870032104530475744843046391647300643612062285282870878712855439312398821190816340745423213456126312419247361319820049376680528288956468358729763727974695926295409991987347412521) (brN (Nat.ble i 9) 128043382019670267417299891869912592480729620208635220386787011070283051974994810779518907911110283761825326105070621399428667199622163437116203847103087301627624453486307999942614976218616686 1606985258783685873927747324428848413409011155556330612723951793528008969258219358168358095105119501063201659638979903958032499528476211974428653520750396130854823683256806643424399)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 24612376855324296497192904168236574052464268819834564660394120100438835623323374599304120035628612185820865846679385947354097535251467194146537136216804146786270169290902 501757829831246702534643334598783006537418421338065752956302429002954208485004891229484387812367214236477865668890133191954011399315228765217630538995783262896) 7433876374181496806543859464964418726561263314131871225258508693247315123896634404288066766709406770233910339148426650567739082730076594914580585219))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 75842741741139861123175740553808920723349520710748510709577643332656591766798828229494062833110698469479684372999274828493341851889719446 1232190250094197997977462635349378542693667859525429735087945872315286308883887258479578790519538413479596932161999798126600550) (brN (Nat.ble i 16) 11978821294057034566847982092796673754971143790777672795602710663911306978015127456689235332498427847667392967957644 233708491813902374440576241702334779767593202810360872385968905473611096551989641705875766254586670110870)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 3850253122147206506351240957105216634353458520046413993826714305444499782915300202430898463333 46224990857828973536998106654499763491504717568356597344528535935833854982632072117) 946490956703953942172776755744502767310122664791909590154881571625459200)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 11703738940561615241999902719144644162043894739752589427302530 113752666944571107075220108769316951581295790872051) 2219194816778259348670911698284201924758) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 20002102698791255045406285279 667963827963649218) 9789036)))) (Nat.sub j i)
private def q3Var_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1334282846055521733336506922132569408796037230236423390994304737974955380241228553608174101868913632190311334879255852193971112042030538480729472771054525181754251328978597850846208759544647986427002218381435766622419231633792504023994718204168422083803109965351456366924700832961062224345 63378860947749544292765048454019607467068698535280529520418662049007311625880812541462232253686119680900780891125531577978261372038640489289892000554308891257877987181610635508916414081942666169424276978334741850261942177358270646204062541658815052792678761272783367375323901538) (brN (Nat.ble i 2) 985026860494383473602527952812416361558321749205943797160534004782434800310171575788187037507356721943164162091274226890461166253782545289649453175989480195807932537504200626715697605148907452620865983566105955493030819483689591311915154202668253257733427308319661431 12201966580806347876101622082549927513511093580220518454468824815660326026335261028478004697058149834066319086083712959139328176141661879107541688217082964144415117269238456170330231251311419322270732672367995029308019238145769099998982021268857924782896490)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 217835904882186752621839319799219815485125432651381662679627094106501153748300744722430686687156212742520313901315331692006818048893527529592251024478545150350688894271701878769014673466996544777626572443105194111270863730338528504963849620185299 2750488204030184143275157535827957523387744825346657979769167574361072121688518007625218629271106012885138567002109717286829826798605410494708825208411748976065370048390577140662283572644314791989692627072703443547641985582811969793216) 21502091923023610284640766349501885516875498773342097925074539522444637420244421985225587900972638740491729713849610584744130313169060917062742494576926305731970310481059023988286877312541286930625501313980883587331116744787)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 548874344980799542570136058905136603263893057983949623951170366533373331107878098966084500524137808117020537137376003314048477525856999888960929535176804702389325185468258980382594483000832128105917556107220899990 8629913805601818136312234948351865190156349515587415476298755918425272266011682118957749670650633359165107416087927308725467415001963358504178449379044781951472382626184924840126816603658574280442557931) (brN (Nat.ble i 9) 115898049245779360633173916503079236963909802952830908084369662276534486388277782250295943171786338387970696545649058529903905013692828089404483578799985047389951501683742333695292291146561429 2068650702191934958956532216391374216364777082771094240077711139004941510090855154180632524562437786236908738107704204470315604546584410327602186473026488536620417556639638540935796)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 26120545927103494403324585538670276118142222202129194077089170483311590972670355147960749900019874433521846233481954067646080005259784484139498809490424291347976068313903 177925958298277423114467726495837944035738640288494753099243069655568006501557961707429125896622659854173339684177607291993995544022397563600576090777234421485) 6421830797372839095673813770032732592966705637006512124230697232390075951958561892729604969308237711151075153571237612303697874295893685710129621865))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 61447195958767461137887158788390320638760270823910198314554607270877160190718442673036523400508587787715991686158530633758873396655930227 992434158973793338347336963118668956413356567664120854423273228064755235760384066315981191968182382153534383928180405668133177) (brN (Nat.ble i 16) 16060325266211110661744340056097907935122804587238323789692255012513200811415901997719905073638242529979637512558742 298443867999453683674970230481740960011259482370457301475354653661722994252571547705044632215276106002918)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 1939360698106620868331055008503529936145724009771527482689658078663566989444720981773200111020 49489698154871813126030104427812460452394647467012616399175970090332696039255464086) 778051107412572083161842390606947975526749115143713852567408522281133692)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 9421629335841900018886559131328691008651701651377343985333988 152501906584245375781565228970151465284733810268310) 2833782007994395196201794747530837208488) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 27680840605316857169831771238 469932781546789014) 11515596)))) (Nat.sub j i)
private def q3Var_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 2905475367156308035768339850348345047501690929197394280854770487113292652849803083291710832328999087051286038558496534800678240059226855212093699193594106548117742826058462059202703073621545289675484762028198677060027590959074999864908252406499170430052966429737736075452474761167450207889 67573401186849577040208597284669557520586090067903063914637384199213813984168297336294506535200744667858307608473285995104706418571989476822277664423782841552172661033052141888732518809516862179033855821402930273281198746470202394289949377877793908589582689291306062984787090051) (brN (Nat.ble i 2) 942832472969417738358497050627877865851267946767802409441699182055308854219122980293419599148513998488869629362116987729811344882816273601447715273460151049876892083342987763677627843861052539422287004355811605026821774118436514966562334534363486449836845653073521247 4931683692579679262184683115421847237647066107925120206018607804892955762537943073039004170248722318291827540953396668327271762037628705766453192620735345123220514732735396659622349342190644278748550572914552722083248080309672284359843241399257974429887048)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 71767083984215519978719365845146864840179064897422912576972278633846817435275065091136531283084589644783866064904523943685108253530684589912516593139561083014230030061939086964801833601484984668477432591612196894902739198486218441982341594655193 2591985810044358640427222101968539734899093142993386047614854133247971146489749557946374313859378609115472566429260035875037508501985477037584179478455658307436964845005562066560038637541140870884284508208587497085672794573262541052054) 33798549187133643941109184290474241556377929038585217369222103106861828383823257786477472162906834524695090760540275165300739564115280901437384484111390742810441461782307949097396800813398872028315800735920211512006743310247)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 789180992108374058674333268099061369486081191097908865585023557474366061774695671864623574239202925648085470172976820603788209587837370871261436184434753178977523673950608988571973101352057428869848665349155314925 12756219555661477573666999944882980602042503088333984690608815477830987817855947141942086262651234009488702863883035785438874769829651592368105689307496981283668545160010082085115236514656753189468416443) (brN (Nat.ble i 9) 134087188492325364246626499676331497762276348816067240214835997871834452435268436399565426927182257086050927094866572018440941895971140871863000652737636131303249787250513371856761547666521201 2159928976170371353164353740534719888221296200556602211107421830188428210988582912396764991666956434024063643204007717051865844849540081863741370439744075656107023086185164746114701)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 9916703738711080307251300295831154489089167380479501961386568644432512767119188823067938071334921004800858644342836404217098992587369736558897017353678227307478825478563 572008982211534453108498654321219370637419338071943491831522621377526573301592970315950063727752621834607175910555203373659345964548271875170466612126977272359) 4574026217298022876223664740897001033865240977527452873069663082273382090573169949627984506077829624613132489715297689368424878955091511444891171425))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 75842741741139861123175740553808920723349520710748510709577643332656591766798828229494062833110698469479684372999274828493341851889719446 1103657148503987425984461741664693119285941367135798074153392274931780292052991400552768941752011574418861482597993378709264534) (brN (Nat.ble i 16) 16060325266211110661744340056097907935122804587238323789692255012513200811415901997719905073638242529979637512558742 233708491813902374440576241702334779767593202810360872385968905473611096551989641705875766254586670110870)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 4163744305464409744127768037246895391684779620002357300950358248785410785896067451968398894816 79039347211425643616188523198321875420423811945236337399545318153763262275239979433) 1150173564389244917356654788078371596078413915023013267405620715119356335)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 16737255791820569598620775753818646896296254620698808387283474 73939213445605441493759188390818521704131154329141) 2219194816778259348670911698284201924758) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 28820130408825635243180057190 189343736334297603) 10922439)))) (Nat.sub j i)
private def q3Var_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 4367208341259341108330176702953119770774763569004386613633444525036819936655846498948157807535675254647899031864237256795100833281721207354198963402185585567059918421582195415331442267014463306038871325444004653119633919414948567898780837030166211567361812975014519495331919002283835420834 60518437680024985514897553130061847440402476836612843814962492113351588772479597385321632469845141607409498316007267013167639134271612483129642202338334827578324669975211772903950134353372050909351440875826148505157717813010416180799064880216451581437158214298546652461216878002) (brN (Nat.ble i 2) 926870230447626150067795313542204670550242061444878349836661369967213331661642046975852460288504702851250467978780210564415311542028359736648114575365969231088016976715346136937740583490748911699158277380032743382485691164093754319428207350763882782564307059451674992 10250298665959935164212409295685991570107840264438461198454899515917824149372116102263445204365692296179394603117757239575352987794477772287197370941568044435460733041538037791122729949760848667393595547925525691479065795968925707410640814223428886134572981)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 219260880405030476879618011596800158577311235516232818371289281711344202135981665204861668600970278841925639578478741927397982426318867653011914307418096860209211996547929827169803074677262178318233827960124740501157102042893151495465720394074088 2591985810044358640427222101968539734899093142993386047614854133247971146489749557946374313859378609115472566429260035875037508501985477037584179478455658307436964845005562066560038637541140870884284508208587497085672794573262541052054) 30017801218075014123777471226387764527916897207440824718097087374329521646471232440780531899394643587731391274125158834110131041005711277724115297016506021921543964055931860757629214471840078117728209667750070840439459855771)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 424599781664991278781121172306765305129586187562583000554211222031228640351175752962833729398801981290466409302671765774737512214359612959879771117267561752966089082512575524373108120594263189110351731570710464815 7457487161294517955953357334505713193550999940169657339898442307093833755999108347259326041615271524570112354885517528779493444933815407027294331473361396837431404291888347251768391834740085960020301652) (brN (Nat.ble i 9) 123881333718308863066546464097739830360190243567239689182633670597700479308670443434662481650258097254813016363798749196346481938697761500227970723057406592086194015733866258189454366620304562 1985125494312123979812927451986264757392464657714409422205837180287796113454900290675828325630294317706925464586698775460267862237789722716528838525934013856404127095188892054502958)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 24612376855324296497192904168236574052464268819834564660394120100438835623323374599304120035628612185820865846679385947354097535251467194146537136216804146786270169290902 273814201175246359421037850785414593790957164925434366773707828656850701431618793330474500822759265866739729889673304066096064220425099951016085690396213299569) 3999305144977766761335852162040312542265675856763770626828710411291846567196962419499348464516579517004317508197258582325507117739005780627232706690))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 75842741741139861123175740553808920723349520710748510709577643332656591766798828229494062833110698469479684372999274828493341851889719446 1103657148503987425984461741664693119285941367135798074153392274931780292052991400552768941752011574418861482597993378709264534) (brN (Nat.ble i 16) 16060325266211110661744340056097907935122804587238323789692255012513200811415901997719905073638242529979637512558742 233708491813902374440576241702334779767593202810360872385968905473611096551989641705875766254586670110870)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 3527646003893654223573982395781804635748985795868117363685535323599410560933811726882415142365 58494320633756494088208108950455542271622325197485054746558122856176750272460408490) 664032332656971941615026588170436649256902925997342760008880462704723767)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 12930444918725560737867365306414644417137279899697233865784317 146800564969598665991222950269226542739344426586473) 2219194816778259348670911698284201924758) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 34359820470657265691473733868 550056461608468203) 7812903)))) (Nat.sub j i)
private def q3Var_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q3Var_qB0 i j) (q3Var_qB1 i j)) (q3Var_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q3Var_qB3 i j) (q3Var_qB4 i j)) (q3Var_qB5 i j)))
private def q3Var_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 1752 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1554 2069 1128 1478 1843 1635 1478 1483 1463 1495 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 2) (Vec27N.mk 1176 898 1485 1195 1309 1726 1465 1483 1474 1464 1469 1469 1468 1479 1475 1469 1475 1465 1494 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1554 2069 1128 1878 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1828 2167 1300 1417 1423 1450 1462 1482 1477 1476 1473 1471 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1551 1745 2079 1566 1096 1365 1443 1465 1483 1468 1477 1465 1475 1468 1470 1479 1470 1476 1478 1475 1470 1492 1473 1473 1473 1473 1473)) (Vec27N.mk 1176 898 1485 1421 1335 1093 1527 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1551 1745 2079 1085 1585 1461 1461 1491 1474 1476 1471 1464 1474 1465 1471 1495 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1741 719 1474 1436 1440 1458 1473 1463 1494 1471 1474 1478 1472 1466 1474 1471 1475 1471 1474 1470 1478 1471 1474 1473 1492 1473 1473)) (brV (Nat.ble i 9) (Vec27N.mk 1554 2272 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1828 2037 1243 1816 1491 1640 1443 1458 1477 1476 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1551 1462 1346 1918 991 1076 1489 1451 1483 1468 1475 1482 1478 1472 1471 1467 1471 1476 1478 1492 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1828 2037 1243 1560 1847 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 943 1527 1455 1485 1482 1479 1489 1479 1448 1472 1471 1468 1470 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1069 957 1768 1465 1139 1345 1479 1469 1472 1468 1470 1470 1470 1479 1472 1470 1471 1473 1479 1477 1474 1476 1492 1473 1473 1473 1473) (Vec27N.mk 1551 1462 1346 878 1819 1813 1470 1509 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 16) (Vec27N.mk 1069 957 1768 1116 1475 1459 1488 1489 1467 1471 1467 1469 1469 1478 1472 1477 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1669 1531 715 1591 1579 1521 1493 1467 1471 1474 1471 1482 1478 1477 1475 1467 1472 1469 1473 1471 1474 1469 1471 1471 1475 1494 1473))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1176 1012 2010 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1551 1218 991 1975 1505 1242 1506 1451 1474 1476 1475 1498 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1741 891 1804 1124 1456 1501 1461 1480 1494 1471 1471 1471 1474 1464 1475 1475 1474 1471 1474 1470 1493 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 1551 1218 991 1417 1844 1883 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1069 780 1483 1484 1482 1479 1492 1468 1467 1471 1469 1477 1468 1480 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1669 1903 1692 1142 1723 1918 1427 1494 1471 1474 1477 1463 1470 1473 1471 1479 1474 1469 1473 1468 1475 1472 1471 1494 1473 1473 1473)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1741 891 1804 1463 1167 1302 1464 1462 1507 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1669 1903 1692 1875 1289 1053 1480 1455 1476 1478 1475 1474 1475 1470 1469 1473 1469 1497 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1476 1090 1606 1394 1402 1442 1471 1471 1479 1470 1473 1473 1473 1470 1472 1473 1472 1473 1474 1472 1474 1472 1472 1474 1474 1475 1489)))))
private def q3Var_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 2991 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2491 1226 793 2314 1666 1479 1485 1464 1469 1495 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 2) (Vec27N.mk 511 2518 1091 1102 1419 1478 1462 1480 1476 1466 1476 1466 1476 1476 1471 1473 1474 1463 1493 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2296 299 1944 1635 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 0 1830 1496 1395 1455 1468 1473 1469 1485 1470 1481 1479 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1369 120 1161 2064 1593 1475 1501 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 439 1731 1144 2082 1609 1466 1483 1459 1482 1474 1483 1484 1480 1470 1473 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1046 770 1227 1962 1573 1472 1484 1468 1476 1473 1471 1478 1475 1469 1471 1477 1473 1473 1470 1475 1471 1489 1473 1473 1473 1473 1473)) (brV (Nat.ble i 9) (Vec27N.mk 1662 2979 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1234 2949 1243 1586 1512 1472 1471 1468 1476 1470 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1529 900 2668 760 1285 1465 1469 1482 1471 1471 1472 1475 1470 1476 1471 1474 1477 1474 1469 1491 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1260 1909 279 2249 1673 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1185 2234 2427 640 1281 1462 1460 1480 1473 1468 1478 1471 1475 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1186 1343 2221 546 1258 1474 1456 1498 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 16) (Vec27N.mk 1775 2653 2050 791 1328 1472 1455 1477 1466 1468 1475 1469 1472 1480 1474 1470 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1095 703 382 2069 1621 1483 1482 1473 1476 1476 1473 1472 1471 1467 1474 1475 1469 1473 1474 1468 1470 1472 1492 1473 1473 1473 1473))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2501 2317 1980 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1576 1495 923 2852 1767 1462 1500 1445 1475 1479 1482 1503 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1411 2934 1864 1571 1488 1464 1473 1458 1471 1474 1485 1478 1475 1475 1470 1478 1474 1472 1476 1472 1493 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 1692 2215 242 1888 1604 1502 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1930 1279 2537 539 1250 1468 1461 1489 1468 1469 1465 1467 1472 1477 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 157 803 1777 1308 1426 1462 1475 1471 1495 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2043 242 2153 1510 1450 1465 1480 1475 1473 1473 1471 1476 1469 1474 1474 1473 1471 1493 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1490 2900 1988 1481 1467 1464 1470 1464 1474 1470 1480 1481 1478 1479 1474 1475 1477 1471 1472 1476 1483 1468 1471 1491 1473 1473 1473)))))
private def q3Var_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 2465 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 881 2108 1211 1518 1074 1471 1477 1459 1485 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 2) (Vec27N.mk 917 1287 1216 1236 755 1470 1466 1467 1476 1475 1472 1475 1471 1470 1474 1476 1474 1469 1489 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1983 2193 1221 1849 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 635 1314 1461 1936 1673 1445 1479 1477 1476 1477 1475 1481 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1496 1554 726 1748 2058 1479 1500 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 609 1281 1532 1888 1627 1444 1480 1476 1480 1475 1481 1481 1480 1476 1471 1488 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1964 1181 1689 2168 1826 1435 1473 1492 1466 1470 1471 1473 1477 1474 1471 1478 1470 1475 1473 1469 1489 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 9) (Vec27N.mk 1983 2323 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 635 1547 1706 1129 1792 1501 1473 1465 1476 1477 1493 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1558 1529 1819 1725 2362 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 2043 1478 1764 1670 2204 1476 1474 1484 1468 1470 1469 1476 1468 1489 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1604 992 1604 2318 1457 1417 1477 1499 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 16) (Vec27N.mk 1851 1681 1108 996 813 1490 1465 1465 1475 1472 1468 1466 1469 1466 1478 1472 1490 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1496 1885 2375 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 609 1476 1632 1139 1788 1502 1475 1463 1480 1475 1483 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1964 1469 1711 979 2136 1515 1470 1475 1466 1470 1477 1476 1469 1472 1470 1470 1472 1475 1473 1489 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 1604 1401 1601 610 1916 1536 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1851 1546 1187 1611 617 1451 1464 1473 1475 1472 1466 1468 1470 1466 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 755 1744 1205 1387 912 1469 1468 1461 1493 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1891 1278 1820 1638 2262 1475 1476 1480 1464 1472 1471 1477 1469 1475 1466 1476 1468 1488 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1914 1481 1792 1689 2273 1476 1479 1480 1466 1467 1476 1476 1475 1479 1471 1473 1471 1479 1472 1474 1475 1490 1473 1473 1473 1473 1473)))))
private def q3Var_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 2722 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1444 1118 577 1414 683 1456 1472 1462 1458 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 2) (Vec27N.mk 1287 1200 1038 1184 1324 1465 1464 1472 1474 1474 1472 1472 1470 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1335 787 2187 2221 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1082 1441 1159 1667 2077 1491 1484 1475 1481 1471 1465 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1424 1172 1606 1229 1787 1476 1465 1476 1484 1472 1474 1477 1470 1474 1473 1477 1489 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 2104 1877 1799 2089 2188 1497 1504 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1443 946 1756 885 1435 1463 1454 1477 1481 1472 1482 1470 1467 1474 1478 1472 1476 1472 1471 1493 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 9) (Vec27N.mk 1335 2714 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1082 1427 1915 956 1280 1460 1452 1480 1481 1471 1497 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1424 1569 1437 1095 1810 1474 1468 1480 1484 1472 1476 1475 1470 1474 1490 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2290 1766 2164 1568 2038 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 852 1847 2081 1855 1701 1485 1476 1480 1475 1467 1475 1476 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1622 1923 2402 1745 2103 1489 1477 1482 1483 1468 1473 1472 1472 1470 1478 1474 1478 1490 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1511 2496 2093 1210 1712 1472 1468 1497 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 16) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1128 1082 556 1337 820 1456 1473 1462 1461 1477 1473 1471 1472 1475 1474 1473 1476 1468 1474 1467 1490 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2104 1808 2497 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1443 1573 942 1198 2053 1484 1480 1477 1481 1472 1468 1480 1467 1474 1476 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 1511 1105 2202 2137 2143 1504 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1128 1080 618 1280 755 1455 1469 1461 1461 1477 1471 1472 1472 1475 1476 1468 1475 1468 1490 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1617 1778 2332 1439 2313 1487 1472 1483 1502 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 261 1333 1309 1268 1503 1471 1462 1477 1484 1466 1476 1478 1474 1475 1473 1471 1473 1476 1474 1471 1474 1491 1473 1473 1473 1473 1473)))))
private def q3Var_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 1998 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1143 1478 1481 1465 1476 1475 1474 1473 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 2) (Vec27N.mk 1237 1478 1478 1467 1475 1475 1475 1472 1472 1471 1475 1472 1473 1474 1473 1472 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2639 1452 1454 1505 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 2639 1452 1454 1495 1464 1467 1473 1474 1471 1471 1469 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1676 1470 1469 1475 1472 1473 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 618 1490 1486 1458 1479 1477 1469 1471 1472 1477 1476 1471 1470 1470 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 307 1494 1492 1451 1482 1479 1473 1472 1475 1475 1477 1470 1473 1471 1474 1471 1474 1471 1475 1491 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 9) (Vec27N.mk 1173 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 932 1481 1482 1461 1478 1476 1473 1471 1475 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 2639 1452 1454 1495 1464 1467 1473 1474 1471 1471 1469 1476 1473 1475 1472 1475 1472 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 307 1494 1492 1451 1496 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1712 1466 1470 1476 1472 1472 1474 1476 1471 1471 1473 1473 1490 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1035 1482 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 307 1494 1492 1451 1482 1479 1473 1472 1475 1475 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 307 1494 1492 1451 1482 1479 1473 1472 1475 1475 1477 1470 1473 1471 1474 1471 1474 1471 1491 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 307 1494 1492 1451 1482 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2479 1455 1457 1493 1465 1468 1473 1475 1475 1466 1470 1476 1477 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1683 1467 1470 1477 1471 1472 1474 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2639 1452 1454 1495 1464 1467 1473 1474 1471 1471 1469 1476 1473 1475 1472 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 307 1494 1492 1451 1482 1479 1473 1472 1475 1475 1477 1470 1473 1471 1474 1471 1474 1471 1475 1475 1491 1473 1473 1473 1473 1473 1473)))))
private def q3Var_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 1987 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1007 2341 1470 1462 1471 1468 1471 1475 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 2) (Vec27N.mk 1222 2425 1472 1455 1469 1471 1469 1475 1479 1469 1471 1474 1473 1466 1475 1474 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1437 489 1467 1506 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 2404 1793 1488 1453 1458 1487 1470 1471 1469 1480 1476 1493 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1188 531 1466 1497 1485 1469 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 527 1200 1454 1490 1487 1463 1475 1473 1478 1469 1469 1468 1472 1474 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1275 1296 1469 1478 1478 1472 1475 1474 1474 1475 1474 1471 1473 1471 1476 1474 1472 1475 1489 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 9) (Vec27N.mk 1077 2375 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2452 1372 1488 1460 1460 1484 1470 1470 1467 1495 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 925 655 1459 1497 1498 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 548 1135 1457 1490 1490 1459 1475 1473 1476 1464 1466 1468 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1853 1243 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2456 1419 1491 1458 1459 1485 1471 1471 1470 1479 1494 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1822 552 1478 1483 1473 1475 1475 1469 1469 1476 1475 1470 1470 1477 1471 1473 1469 1492 1473 1473 1473 1473 1473 1473 1473 1473 1473))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2391 1827 1491 1452 1459 1499 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 1973 624 1477 1484 1473 1479 1477 1470 1466 1475 1480 1471 1473 1493 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1472 1879 1475 1467 1469 1474 1469 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473) (Vec27N.mk 2450 1354 1491 1462 1460 1484 1467 1470 1471 1479 1476 1480 1472 1476 1468 1491 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473 1473)) (Vec27N.mk 1914 1833 1481 1460 1464 1481 1470 1472 1473 1475 1478 1476 1471 1471 1472 1477 1474 1475 1474 1490 1473 1473 1473 1473 1473 1473 1473)))))
private def q3Var_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q3Var_uB0 i) (q3Var_uB1 i)) (q3Var_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q3Var_uB3 i) (q3Var_uB4 i)) (q3Var_uB5 i)))

private def q3VarCert : Flag5Cert where
  q := 3
  kind := Obj5Kind.var
  S := 600000
  sm := 3
  alphaPos := 0
  alphaNeg := 648000
  betaPos := 0
  betaNeg := 1475000
  yOff := 2742600
  qOff := 6838422
  uOff := 1473
  y729N := q3Var_y729N
  QTabRaw := q3Var_QTabRaw
  UN := q3Var_UN
  Mdiag := fun b => match b.1 with
    | 0 => 1935414 | 1 => 6915333 | 2 => 2952729
    | 3 => 4680003 | 4 => 4084146 | _ => 2914515

private def q3Var_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 1935414 | 1 => 6915333 | 2 => 2952729
  | 3 => 4680003 | 4 => 4084146 | _ => 2914515

private theorem q3Var_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3VarCert.y729N (perm4_12N c)) (q3VarCert.y729N c)) = true := by decide +kernel

private theorem q3Var_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3VarCert.y729N (perm4_23N c)) (q3VarCert.y729N c)) = true := by decide +kernel

private theorem q3Var_y12 (c : Fin 729) : q3VarCert.y729N (perm4_12N c.1) = q3VarCert.y729N c.1 := by
  have h := allRange2_spec q3Var_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3Var_y23 (c : Fin 729) : q3VarCert.y729N (perm4_23N c.1) = q3VarCert.y729N c.1 := by
  have h := allRange2_spec q3Var_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3Var_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q3VarCert.UN b i
        let uj := q3VarCert.UN b j
        Nat.beq
          (Nat.add (q3VarCert.QTabRaw b i j)
            (Nat.mul q3VarCert.sm (Nat.mul q3VarCert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q3VarCert.qOff
            (Nat.mul q3VarCert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q3VarCert.uOff q3VarCert.uOff)))))) = true := by decide +kernel

private theorem q3Var_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q3VarCert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q3VarCert.sm (Nat.mul q3VarCert.uOff (Nat.add (sum27N (q3VarCert.UN b.1 i.1)) (sum27N (q3VarCert.UN b.1 j.1))))) =
      Nat.add q3VarCert.qOff
        (Nat.mul q3VarCert.sm (Nat.add (dot27N (q3VarCert.UN b.1 i.1) (q3VarCert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q3VarCert.uOff q3VarCert.uOff)))) := by
  have h := allRange3_spec q3Var_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q3Var_Q_spec (b : Fin 6) (i j : Fin 27) :
    q3VarCert.QTab b i j = (q3VarCert.sm : ℤ) * dot27Z (q3VarCert.U b i) (q3VarCert.U b j) :=
  q3VarCert.Q_spec_of_nat q3Var_QN_spec b i j

private theorem q3Var_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q3VarCert.QTabRaw b i i) (Nat.add q3VarCert.qOff (q3Var_MdiagN b))) = true := by decide +kernel

private theorem q3Var_diag_spec (b : Fin 6) (i : Fin 27) :
    q3VarCert.QTab b i i ≤ q3VarCert.Mdiag b :=
  q3VarCert.diag_of_nat b i (q3Var_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q3Var_diagN_all b.1 i.1 b.2 i.2)

private theorem q3Var_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3VarCert.y729N c4.1) (Nat.mul q3VarCert.q (outDeg0C4N c4.1))) (Nat.mul q3VarCert.yOff 5))
          (Nat.add 3596800 (Nat.add (Nat.mul (q3VarCert.y729N c4.1) 5) (Nat.mul q3VarCert.yOff (Nat.mul q3VarCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3Var_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -3596800 ≤ q3VarCert.y729 c4 * (3 + 4 - 2 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3Var_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3VarCert.lin_of_nat 5 3596800 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(3596800 : ℤ) ≤ q3VarCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (3 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q3Var_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3VarCert.y729N c4.1) (Nat.mul q3VarCert.q (outDeg0C4N c4.1))) (Nat.mul q3VarCert.yOff 4))
          (Nat.add 7193400 (Nat.add (Nat.mul (q3VarCert.y729N c4.1) 4) (Nat.mul q3VarCert.yOff (Nat.mul q3VarCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3Var_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -7193400 ≤ q3VarCert.y729 c4 * (3 + 4 - 3 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3Var_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3VarCert.lin_of_nat 4 7193400 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(7193400 : ℤ) ≤ q3VarCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((4 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((4 : ℕ) : ℤ) = (3 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q3Var_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 316 with
      | false => true
      | true => fastSlackNonneg q3VarCert (canon5G5_3 ⟨idx % 317, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q3Var_canon_fast (i : Fin 317) :
    fastSlackNonneg q3VarCert (canon5G5_3 i) = true := by
  have hchk := allRange2_spec q3Var_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 316 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 317, Nat.mod_lt _ (by omega)⟩ : Fin 317) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q3Var_canon_spec (i : Fin 317) :
    0 ≤ symmSlackG5 q3VarCert (canon5G5_3 i) :=
  symmSlackG5_nonneg_of_fast q3VarCert (by decide) q3Var_y12 q3Var_y23 (q3Var_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS indegree-variance bound (`cert_flag5_q3_var.json`, `|V| = 3*(s-1) + 2`):
`9 * totalInPair - |V|*(|V|-1)*(|V|-2) ≤ (2/25 + (1501447/30000) / (|V| - 4)) * |V|*(|V|-1)*(|V|-2)`. -/
theorem flag5_q3_var {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (9 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) ≤
      ((2 : ℝ) / 25 + ((1501447 : ℝ) / 30000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(3596800 : ℤ) ≤ q3VarCert.y729 c4 * ((3 : ℤ) + 4 - (2 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3Var_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3VarCert (by decide) hn free reg hord 2950000 3596800
    (fun b => by fin_cases b <;> decide) q3Var_Q_spec q3Var_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3VarCert free q3Var_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .var 3 (600000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_var (by omega) hn free] at hm
  have hA : q3VarCert.alphaS = (-648000 : ℤ) := by decide
  have hMsum : (q3VarCert.Mdiag 0 + q3VarCert.Mdiag 1 + q3VarCert.Mdiag 2 + q3VarCert.Mdiag 3 +
      q3VarCert.Mdiag 4 + q3VarCert.Mdiag 5 + 2950000 + 3596800 : ℤ) = (30028940 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-648000 : ℝ) * (fall5 V.card : ℝ) - (30028940 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((3 : ℝ) * 3 * (600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) := by
    have hcast : (((-648000 : ℤ) * fall5 V.card - (30028940 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((3 : ℤ) * 3 * (600000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalInPair D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (600000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : ((9 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
        ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((2 : ℝ) / 25 + ((1501447 : ℝ) / 30000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((2 : ℝ) / 25 + ((1501447 : ℝ) / 30000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        ((9 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
          ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((3 : ℝ) * 3 * (600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) -
        ((-648000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (30028940 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Exact rational 5-vertex Flag Algebra SOS indegree-variance bound (`cert_flag5_q3_var.json`, `|V| = 3*(s-1) + 3`):
`9 * totalInPair - |V|*(|V|-1)*(|V|-2) ≤ (2/25 + (1607527/30000) / (|V| - 4)) * |V|*(|V|-1)*(|V|-2)`. -/
theorem flag5_q3_var_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 3) :
    (9 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) ≤
      ((2 : ℝ) / 25 + ((1607527 : ℝ) / 30000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(7193400 : ℤ) ≤ q3VarCert.y729 c4 * ((3 : ℤ) + 4 - (3 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3Var_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3VarCert (by decide) hn free reg hord 1475000 7193400
    (fun b => by fin_cases b <;> decide) q3Var_Q_spec q3Var_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3VarCert free q3Var_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .var 3 (600000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_var (by omega) hn free] at hm
  have hA : q3VarCert.alphaS = (-648000 : ℤ) := by decide
  have hMsum : (q3VarCert.Mdiag 0 + q3VarCert.Mdiag 1 + q3VarCert.Mdiag 2 + q3VarCert.Mdiag 3 +
      q3VarCert.Mdiag 4 + q3VarCert.Mdiag 5 + 1475000 + 7193400 : ℤ) = (32150540 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-648000 : ℝ) * (fall5 V.card : ℝ) - (32150540 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((3 : ℝ) * 3 * (600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) := by
    have hcast : (((-648000 : ℤ) * fall5 V.card - (32150540 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((3 : ℤ) * 3 * (600000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalInPair D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (600000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : ((9 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
        ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((2 : ℝ) / 25 + ((1607527 : ℝ) / 30000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((2 : ℝ) / 25 + ((1607527 : ℝ) / 30000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        ((9 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
          ((600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((3 : ℝ) * 3 * (600000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) -
        ((-648000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (32150540 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

-- Certificate `q3E3` (`cert_flag5_q3_e3sum.json`, q=3, S=2400000, sm=3, M=20)
private def q3E3_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 16277026488147913038845745987085981354211913056389949546218742774401865217330818878523374091207006249452874818175169463098292372168146369132751386970110469448232805628168940579454976806518787144122301138199791540863413113348531399513683032103859981493115909579852865367329601155585245032800 7393029845519509132037287194849160290115313922124781055575854195346319904503939453392773971158566954952948289914430378879753245312568693629925965929808340018899526463570951976360795453350337777469480609314776933988596734712442722064266989259498684459068594894567759203721911631136755659200) (brN (Nat.ble hi 2) 7393029845528496055963577669417165486815689474414937983095596681880904198313468434199571628565468362864033236642381936613537577420644442724280280724501091554311870106739388293820782754583357141794215559144367419536005448560636591615355609234351442612922988930841583037830589620230623179200 7393029845519509132037287194849163779049783828188330466074958532624396009207129723517818541341695679176909619647307457119840703814948022382347594408135488822053161937219909438899253696944156511308696254616325384637738786839744416127888161532974746355426307104801439927979587822129319883200)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 4060950238569526803350089199159097358175386381781124988867408352866592436294965652359505553689058352261128726016059755819458211301759805565568120280648854556387797362663838005593554626270760008005395965527379969403830856860880070038896756769928577399955914330977684899997557553834786440400 11799943861628589030800153947984944354352733748168698418476051020418534382689680235161536504995075155805661444902289771294711854295086426176353945957929088813668271966296161779571015213906521351237664630121193484703340224620094189076903121836266430900074942011924497419586079110135503082400) 7393029845528496055963577669417170878805324984788626689149946359768427640916547285137621110014226678258945289303787651631087580279141140231952933371325171433676589275963700386336712192672976084575933505927369542716010842839737834444269726164091048984606456250877136804551350499622588363200)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 11799943861628589030800153947984983848833182482201925758805131700420789141717195171513252463650666815798417036804813074506023227649864193047411351149309170797523260319295285729328756060449323678945693074421727747108209922344455109116159897425014375020741086725304235345939135365096102122400 6641853960379082318381989039592184467609710333087065008239340725241448257119766439302787194428265106662922790163719795877321413013824866489945604761659335044014176401301772339733482296440234863519774261776603766418531903837583692474516991608968919949655380139817879655813941086759014730000) (brN (Nat.ble hi 9) 7393029845544972083168154373210619862012329265570574255479868390351378986650319689127836957217926620753616022031483294655268227016448334297938901721848502903334392364157011597898009213670968384199991085349410100933584292672948580447636649046573655605234867407779907372316881833668972491200 11799943861628589030800562662870781191346562991667860234374884905341481412726994152929822042326108491217726026063868746191962248215692901351271275156385617275721745088771941478661460225553239266478277276241883300710828858890485309252110194050622328377712599153344285910094233758237677802400)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 4060950238621270928178842199070121506156574037441012471821158779735678975204797345227453929216042306617540254790802809865481366520660601741051601922707782194051758110158169361663238529691823271979278965034261799699988001543246106642373589851190553744750632006573862625852372990067506824400 6641853960346279031721860600505903658427064547719330912480363381964762040447754447113414618317205241720817763172212735944248894444470516901100639682257614788349996431333011003181533129923207782925956828448780679892629173176843318782128401649319821913520335925667004231434803829844595018000) 11525775119127997778597452797032556488852067941116580795414633152075079346995645914177600818735741954141293891282114616558715098048112290847604015731616184985441873898635660230352633454439714452314282438125355473535577565533950771642872964204411133570552396806977255478525861628412022957600))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 11525775119127997778596668824119239507913139908624027001067113043468823702715446130092196931054108903530439292696809206010044943610637632487565128763762359983494174445752832650961690668393449136610649978281150596919850481318354424120376105566021245834826457565353040770266181225449902253600 11799943861815096441532374951157899519872994910014335560012734723100015195115026602164302302779770711732945806074401754713272901249345761967396138560726511749521138451695487228176904094334688591103290517204772983381633330625516199130940020089168113160677492673881060936575056731908036842400) (brN (Nat.ble hi 16) 5049584136315302886507399500492382502870804869558504940728851633318587264529548055698476379156783367410450861578707333751324495710510939009564263754095855893925375453776984584922642723338873025595439194041374488664119308197889103284857425542989340828263192236500757872426879116205315368400 11525775119271927185931830150131037729861400823150041847964526986428033439621363211360079942296525816321556850706986432551759904636887718211551081766732985624088084334751755346177698776708179016419507770082463552636622171301143485512278921403683673324010866142501780969643681927208226989600)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 7393029845544972083168154373210621765067494869880713545442258271304493130341362881482468515067835510686190429368017524705433120037217409964837531307768480289438813907318637713656276215633226347466205772816266530210384157692203684139820334074821808304487493230989998345603314999456763851200 6641853960346279031721860600505910604793210195480557082062438422961172954828763038535655644215871045629253231050113569638877155098978333421743025220650145361096450212569378883797523058839502018777057056254591980792250887986267447018673389803704059189611088187169552118654457983979344202000) 11799943861815096441532374951157899519872994871152313945255436397468464345504000243321595453709144471315254856763184087767618583339747161065460183751453118115487355692030767287935452745485582120204397285626919475241567626502407476484178688751150537978259379051612268614990501135009405162400)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 11799943861628589030800562662870820685827011764563109191228162919537050881738814316000681811225218284935988923966842355238567854594660312732160181430056843938759559025156395634721283114642074014043193363834497975560105819536043080184543636489461673909709439795532452044995024249922214122400 11525775119127997778597452797032586967089590580132168571618366323478564759590505197269123432066635472785782766357486829310485016129834527082043240924113428858446291581879431465079869106197159234945382924934677834832274121547720603405679473359438758641145996728602718211304181493367689389600) 5049584136315302886507399500492382502870804869558504940728851633318587264529548055698476379156783367410450861578707333751324495710510939009564263754095855893925375453776984584922642723338873025595439194041374488664119308197889103284857425542989340828263192236500757872426879116205315368400) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 4060950238621270928178842199070132463401213467620555315136830164316020518271960077762720899777946274397625810216293453649146978727994000759798902910425699638008474230464646602631904959270358521441013273817854569616811740535808200984240367158215187920171314215418368060666754625085406856400 11525775119127997778596668824119269986150662398994986784856012458540137898868173082550387159754571149328990996975959597450853571588074656235238386778129775126710008703592201707022743734726875824480238314160973163365552262620093795917422507799401453614559432476139837947978622577927639213600) 11525775119271927185931830150131037729861400674505413856138710103981433923672639873493176045237459311409450686066390902821908196669223940804300662663999927343107123302530343632900700183476760656659008858342063768359024252255027937013596519859109090673559146422628147628483067617211961517600)))) lo
private def q3E3_y729N (c : Nat) : Nat := q3E3_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q3E3_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 21677245726384927553230906408208279271724449864994039453573520422259315569861815125908970883261504672358881565519591072224005486288645825928629253634477529087196315512180817356055012128759175284390591848215242462552209678805499679714981688594502541210212549046339350461599493465073167730975 274843209628529757624494421868785002923387831597063151872929522360943448150183418324453706190131969963633058928699947663605509025161704056218859283939723398223079256344397160963167804218392768363975270555135734375468797045041116547939267649192869593673397050026086910117930449708) (brN (Nat.ble i 2) 4465553675634202640799752605209768887078239682249990789952768292931047593625100799700389546078135141569656357684719509406641709163212669521392764313171614389727985966083508061413155745053463476400589081233939934491346397964208091734017290117371773315604801811108584673 58203266858254622319415402360225469453001107624052265917543321856609628968083524615146326048085351833131314565009169004160400203855675686153308922653065912102231875787934107193680438250082551422656421392614653671679481889408621138628122171595125519842655158)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 838766722457258156343939061687153918504468172458892144612297571671819484632765701421431319138038516158487715466853095676154269986316770773144618364697325630784356984226295656556277047364740011128277002544942178859660579992376845341433913807532603 13284597880159393903124872741585303779104546092203472634119334377919444383503780945869850905919713101555214652133446176679472783798470950355852165342448153014298532262117202287772747053990829672367856243994684167830907275347036591473837) 200249483995619091142997129218319279086080155299919787276285946293245176957059722616775456623520584725316862038507683487972650635876240895216232695391215205973737307756994124209771934120058790816212920103686157128621867648237)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 2813109780434075655604762683346373462248279720474805135020414367486870802621545331801992471146971853193015199052297147449017028282032875682673904835695801792880844111447486306922603467392305412839958335723382885868 37774404876332380934837653701097107852250441125007563396151939127905392369573570607312117372121199269749949706687814761681248747316812715752341600956172617950378402820650377111560884085969019799580821040) (brN (Nat.ble i 9) 552674083262038389093887405558099848701617283336329701698158302964269367053785112439460372660330508702002132201991874744326217400629762936283814931162399092059175035636860991912096794306787720 7964590721691553101643189555598339473139403120547420794427245417497206296901886058738727441524435951211757031558656914693935338459695179880935995843240730531421085317612787759379441)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 126144626387940916607887174117186542155421431230877111988997081306185883640098481173585522865244786508922150946401265953878772719091465321642146963251036725814270383208525 1686493369102859671575885660707617061328562284950190662327548276472958602446729617049867908879486822275916029488385527311596337136582121848272288583972984257882) 20871732624623376710334641219762865514491907736642035965218702989181453204922133464945788288635564609138230777767365549297598950469935442887969461396))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 337560512969349484406768299189431963614910652417171298445485362556655843119838215464684310374006058441320146418266697375521914899900393818 5656209357170264884832670233145107504313802978122089974749147994967820865887068306418568766829085134579176001846827867607513930) (brN (Nat.ble i 16) 71478302154234308513025066728253964145972935833679347403789752813571357444988455296790100566571551054550882499157635 1155203237117652032248567022054014315134095514479855650948059609748769191944126178207210273306410835889391)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 18055586166038680729344710065340460989619618964773170685476050031638390018159549586017430252934 253646421565159513649945316849928138820188904828554754201912435204340533221361565354) 3405940420455680360771264895033414579107510867568473517030437205679126449)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 53709144412055229280558833077354115331531141877353680558734427 678726993555185127249788843850199084360794844424148) 10969319360172624439083620744870131258284) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 152736816698367603207316293366 2322887638502986593) 36130767)))) (Nat.sub j i)
private def q3E3_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 22641299699585385159466672146896918639254186881722589379903210404570126454711534401957925631612068772325432494454698882526913332794210950387959364658633550534616320502138686142698483326565427842480564183016933082592379013735890117303423708035182769951566783726209944223323336190473323789352 363687194056920337293104851179069027033645505468884899946259810073781901460811467460582966037107945838489638157090095259688311278819248076101012547364576600340376764677687900734471273096555889399473913286320870302194878281024980822225157773714029296591613081551301155604262789577) (brN (Nat.ble i 2) 3474501259510049122254649225696111547905597912952912966675219290105617107211484494402620033954427242007375473694636227788838865151960878617795382795543904164460085103784100638915337627335415147579937739088089083853503257525028513062747651405561730278653179192509705784 91588900848353074077953396966855174174461505563395092634335715301657041495593005264091605989217870847416294459671845456426906505260622992943459174919045397341897726616591042426950667456266020421808122867834706923881672618097370730288168319129506024950590281)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 992591329726731957598069922342541536695509531074109135777301684366765580923056178493334809123786130930209064918981602771392172553373232652764501019171506770646216206081826059119088052551578564800285939806931306081904440280036256372245925685349063 12792031950804870819738398997342857585710601005417470396253515670924885729867539370057414237062091205700998378626081935457032394313303004463899717753154576253866700128317581893530495027082902947540033174559691447836056304162953725409436) 191610251667644910055556975277251243646086809987287678406630640622332491944698196898771468451528113061580050929241185599061890247097690249929892975599846673455768627138068959884962920430390868714020558602703415562980663099419)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 4266797730871635603490941685602692862622199897732176976557382621164627929106308524301400529953221807353869225964783469012277950993584395039458863208175418721671158118044307601338528867176522765786335424152266057520 62362276565552234579020693958244630575775010612911590198272999528704488629139042665694960707363727332652326396656674437946586593729065013706795683189838860666786363364679173420702700941441706761632322807) (brN (Nat.ble i 9) 902903314393991458721817121431632963260877144409469232082942493426974367395035454857836397733581168417305292985698717679661956776671278434656864925905076493295532529029180314911760922839071060 5616013449828427267065605850879074437684881765046144747822644515837326168180462987271150578439389427867829615074432432592384742340257302973165221954518804273783609386018363661069856)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 94062472614234633167242536736198112664904707608574509606214108212681934349325479567221585763572049477946478743158226928744839397267446247835895273062632659182657014325242 821085306387630070690681926686275352314050128191209433122555205409836959613763749337308319689915957950386378519590985678522936114951554913305059993640173030087) 14572237634736551054735354767737075639772786973767189706179397072275843782753849936705793068130408378992200712872487731429637937352163934679163967128))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 374300959453439238137907297613411285412422636420524600370834222036171582963624523339415597878567930295884540453578286054808610988619921564 3235884622149385166766972044793568347880951241052512812002832465963184393844440572041766267641722939798205892933678319742785583) (brN (Nat.ble i 16) 92439037660438724767020369810138250444468704736798563116716281392737669138816185593116303617362982387395400647542761 907969641204102499167882833540485680621960681497180256765313086687872588638089320708098723388511881250672)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 22710571942244557753497993590305922342113843209377791557396745331675836296966239780502502352820 207587823942456419953476281147540048808939682948520246509018160075849544302370736719) 2969007936687794032588594855990317972073315309001949604121316223446144954)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 72195412844588286861003251278742532039002815723075865695732275 431615825726992652961889623165635134409767176344226) 10952224696323560894703222790334506530972) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 212734171187431846958439838947 2934279943972955445) 45235557)))) (Nat.sub j i)
private def q3E3_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 15333790171329915167465575214554393756020294825740348438272435961255746313406492731076540539625208740848100639664976036917061089013730927426218972882100131567480407172833069840479643804288371751931916540759031299514585427208898109798415852092310775467202459088759681271168958518547476830415 355918449690735877745222879100550028496687082776470860719212973694636817513115424514894161567006077090090413539922391260878918495496300859623470248331001010508872761851023354983792589400543834752493716681839476751917230452732155638901332630360387034148581370461637105144174151240) (brN (Nat.ble i 2) 3151150071775103906034206187797245876928634719692222851046187140533132711529080791938274080905516133028737858323250089832720111089008705569743544298325699849183921047633882400151391749283978696805473492407093308721679891602152946604179666880757864271355766432079726704 59430673002642738542495869026216284156527886463715821932445213555940036394756306354877924488241489396969702804555337934578999981720226622237182710377245433250818659095159205879324562847806117522280228660284206234092973024684007099986895609446179473142238994)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 816642406850427174537080574375653091113307854872125033651453805540450236014582212328217335488740919391931204062412671732909593820804674033180103237072502515110578719191564333688361312090092497255746189329480371400966751335017580944868844383156625 12792031950804870819738398997342857585710601005417470396253515670924885729867539370057414237062091205700998378626081935457032394313303004463899717753154576253866700128317581893530495027082902947540033174559691447836056304162953725409436) 158058450702321710984139019047633694427499387696724564668489363446433669761703491368282798686267832962203550948996414122971577325690804526436862903445926098789783306613178036656074352186013949028139765369443490946554879714440)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 2515837055806891034084172863017867306377840941682438797262978265151614704396590134811783150026766359036231886044041663470625867740416891781688539918583998093222082411209173858725881866194977024330741273128404174432 46933808238066237736328752253458791639147365885575556399804084864596531829421849642245887094138227624533723514086836300313837312678197946394232488308350265422815986394096081937789638982077789479043251771) (brN (Nat.ble i 9) 564324412425380548275765297165035609619410396831958845769430228946469488519495070452372423035045868163962053430427386757701069807391260148168351673351483690350133531604382533880879057645259431 7753577327047958397450394261622734833175276463701780927189090640124142847403387593592702770342584596020671606376577740355104077464687446503040415359680480826194145798536739400894906)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 121467605994791527998658887580151244937732180481459327640091661146311989578767268415338428089432811501523582918358636668865075323464533711490196933982296388977392198285468 1432630143264721753255838095320259507280204003771228700962401621866739699597050075237863501833010771822354646552422122756503403737761869372519160322465027584634) 33737481199915879430332320008051728855780377967303301518463035337980184710079997908612073901430510395942976867462463521196256941207524412841656760830))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 374300959453439238137907297613411285412422636420524600370834222036171582963624523339415597878567930295884540453578286054808610988619921564 5420987535460819503400411041792527732153418436125328566599806543561374076409230968043689207216097696177301199291648744131054208) (brN (Nat.ble i 16) 98303092497556912901250554378231882835416102700716062595439482128526843024981400354879409782987580491935801212066509 1153403881638802006156745633202494439203065942031785259166980001267384638148302066236709829393309042407580)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 14252261459280599072397981546494962144763608760853526825623835887364161202382987641459392034596 226847905704359265289973758250326628653026377254542226691442328695182984198171050791) 4231266110258524191231928169853891935963564741168650831005952602191609208)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 51481827653052219434032960557229747070295640014067537249227465 933354560650430832144612592545575325456237040687200) 10952224696323560894703222790334506530972) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 214930779956678272787347586895 1974676566608364678) 49986030)))) (Nat.sub j i)
private def q3E3_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 16344986646231568973428993086055487106964097140633923586485493015965821898097082833022849908754855280229622823438292683672926533838877735308338902454471327437856247452525271447503153869283082252909223716113689561501132111927509135914288803381956771831389008521333673089781491992376338820103 273273414127596272198292092452310597292477983456901995367054483458055632877348003773462945603169385692589577847142611657738642210925966127644371303423727260006824172521939607654007826851676341935099276119940557958143876616504303810076430838434410733259575506525055816910104697387) (brN (Nat.ble i 2) 3637610455238989931133878339024998161537270888596346183644130311846565407747555574742055279431759408627074566181751383103362609059531735454639627815691657098714743965119453237293983619727488731082651143599405373415627441884124789466202451943045004571757261006363890938 74706068305293263837074142846117075508014899353817603825241120924655441177082215395389811356817675320718008400731769967439491259098401263707758733081452816895243405629752595505268918335306573411798998524856937454206815922561385633929646418960121890503664595)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 785263330007742053874592601379490455283857315192449248310454298059312607763918017445277490159569401898551838731076184495680320097097744909383967289521703516591876456573187180044062816301630315341317714116257790295239468490444429682894286810787771 10011270781110753344316984854880994224637682424068369896097320773665456407195426380807931340392449910969957921055725438318763855222459027259625963785252602876422261136309006741542348466420999668647527505665151511813422138486833595214167) 230244533147537395121262873876500664903199210425677788235565868150505418588143039045261743360266237221188162309674817504934291474041464465217092997885817643683416233149379178190017768074302025717725452876005281708259572316873)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 2708818131165356703714953863936179016704498474951223759410050077832146581596277902704020428791204236669940437558372248377522262766881265310699745803966644361525698370836974031620347184010955687525802191918091925660 47528226069656148803680217195769446818147250824446589784049962009686850093386760990564398941570268432073563566349556337350006026969842405553587779543353143760614795731742070969994038283566246049321586717) (brN (Nat.ble i 9) 709343695537003202174999090623996009042545017405435844340551645267769199341398540797141072850273667941368646233899166638517208341402156364365339683201628286927991168631479326709654669434819843 7456623543135658006905284545033525604220703620857744143424723237191934477788325535790809434738674557043727197254842489257602128704541801130168541790524722639045438550024186200599259)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 95060637621099357127828778733278628847128095737379031441007087648946781415740474039683812789214162486669548158860035230601464694037812272294410029712377117703540196431577 1909458720572571168001822715036344947519657594832427809973067397453750549731443315913814767865149200679477567668864828585151701089604002469917782143401800790146) 25752223701721016433402831832779403722370504300120023301555627356539061523696079165743048661407623282391332159386108926940890358386163120483591269539))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 441563441920764274381160768018267811472089567297323602400297157526695644321777205473678706537811845104299644063076076800440575850845987046 5993563357736356579589901964689389077645166980087630774284124872566750608041013745102944030841070601536309906017411654132967561) (brN (Nat.ble i 16) 79261311211489752016998610310328405791984456383327191689873012936471289156796021958654312190176029733786131273808028 999784855992317694005938168773272003091134286492270147440750104887282204699448822538952587997953389764744)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 20759661906434502569539956104768518639834875385440620730528234565924794842409049658263155371511 244242772309766162751981765206899785367444991223418781222190864006668720922435975324) 4285394627263024942013225281306015399286601475500213823329206294625390372)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 56906746930508915494859037870459294492644774093403921937861041 752631150226451607632237464164617127213170451216540) 9493115937882147526645498443731488220703) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 164986484238857287424154014586 2319223790879570076) 43259136)))) (Nat.sub j i)
private def q3E3_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 19156619629069699168918539142979051908867909139149632357596051514494529223029014266481499708507366097879415048941514172996727389136193101890506996274436982610506852398370368806798399156602191120805126434763247071826644592672454646864014073534124991298669967871950883438552187703570616557087 141966543801373195086185323915706122741543633240577716098289587987316488197206534630637013692357555878166542415779071136954137572578687851628303541469390989538841446445369172865237811825302977090617226726617380392553764150746804261532395165882601349354255689070325200306303413106) (brN (Nat.ble i 2) 6096168134057252545001605810204179425407684393781129003882760076796312628895188338538513454868025308276338451025672458004404409642704856514780535344934692903342373489017615158320553250771553440792788601706673192558271224408973533930162103240258480827305350422160210221 80481668898580703220945090915597630759665491208259440212693139237646830879963979099677780504930391410503957649068459258075677283060442503722371327417366868177679957377005492141931007713627072982182185340261328678543829407368099096310106071969903738397321673)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 443834553413781112479809708739254515057145145082541154717861731430127492100967149220055216912282514699882802034007062322808293943003460967160341145068482496716535000738201104894060864707573574126954054908897488783993905741294824890966038108708143 12792031950804870819738398997342857585710601005417470396253515670924885729867539370057414237062091205700998378626081935457032394313303004463899717753154576253866700128317581893530495027082902947540033174559691447836056304162953725409436) 241269787002589266630799778942263250075425094107543504613677560029341443111238001850396182884268844729430182499594461250622035531183704278947259201954533044225798958285059211462144106039382320479066590271577429331332298859368)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 4054056953686337213565501558061263809703747276757800990013702883724243917583610598494516526834356985284583914946986794920044755959195096796486598888310986076668963037128701538488635059036972874534239521101014640007 56912397593916154332980295024777389049629551149137355928128316680626727321675861643390415244336741308888591705502804638802784942309895300853281077288151605719231040626711687615501717376330110758834070900) (brN (Nat.ble i 9) 337639119162869373898147610318013055939496607942013252348789491502790408765234846117506585094215346138623023290863349198397766983581637487370764588511728351392068632553042363941456095110198379 7644669342045317153676061885800513777920543348511458163821966874088967129796069591470180692966961099483704773900726453366234438249282464579358155301771479406973095715493317148824794)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 61417126819111416404678840211127315631840562555045118705192600308418047965530020848027806258778654191432917806261745001549973643685321880351410139658354082546370589757062 2644051567344511332108973345429426498338370799824489995616201463103930738251098631029515855431736651949403741390193102390758857265465604252422294894393363543913) 14191593902122917691791437468626195957708417254787569362549669309795429142905697172372982463494001890397657777719162955948094102371023841950715718413))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 374300959453439238137907297613411285412422636420524600370834222036171582963624523339415597878567930295884540453578286054808610988619921564 5446795831862825989634545077764942622342243505707659647608441039282065801142373287285090160418882883035760321269892826309785756) (brN (Nat.ble i 16) 79261311211489752016998610310328405791984456383327191689873012936471289156796021958654312190176029733786131273808028 1153403881638802006156745633202494439203065942031785259166980001267384638148302066236709829393309042407580)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 24930877996071965605542876496222455412198777401652170222309748976849514534882364749737921881626 191069365947296154441082692586848756895609106177972800779632027845342771335073818507) 4831957838523613834034483932013791411646791813197897627930234505011204516)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 77151489631175702950110935660388129615632656848029291530170309 380552092289698430308188735521240123459644032552570) 10952224696323560894703222790334506530972) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 140134940898212663691772957515 1470907414228531356) 50859570)))) (Nat.sub j i)
private def q3E3_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 21883105791480470377529853470434355292144110318717392536031467711392176881271338274801995034084446566559564470910384750139706896611131246314212400406112479201421700360448119151830198212615969214855055772962403586440133289190798769158434712899923137188944132392462552583601584009407281299368 281176328395115555995529991323729703404228211776484766015755071405418416143335138220099671470961364344893765277228321368127852019462455900536707987957835766333852546200370519730655368863073760676830646661595355635228278813638180723609266221865715130622459642925531105373785096717) (brN (Nat.ble i 2) 3692596555907833914997616555891442114977597551688241906609702852605975846831600203154486556198928705224312162234106696833946248590189021598467831381907339137347161946301480791537737955253558117167984217087064556417032061793234394753060793880465605009818610084223591715 68088070462934258163191549984784115141348419787996210113506642361381073171013267829896038064454989540565854622290922097084205331536574587932774857800008217456776407689265712282774582341038089538318598447648985707625354673538581314148606816574362096290434720)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 887858285666472379097357689792953898733949553515624394563134389623241548626078493740380932686969273593543777193894389094375540138069345566546352987561826657297573874715445980256321372456906413176844667413531634388517451779002738557733367023341375 12792031950804870819738398997342857585710601005417470396253515670924885729867539370057414237062091205700998378626081935457032394313303004463899717753154576253866700128317581893530495027082902947540033174559691447836056304162953725409436) 149012461080106102302368070269585326034343138011128484541801354723765265752266971335339246885697135066791332215791859134027683059668179421885941511286020542127180844397178635107762832836004524708075394702447679576060147998976)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 2388700704376783627664313093027474368630772705672840526915056125216829263612928777066636450921365185780802721967131506031191717902531051493786702058295051828280484065183344662553751602113551500564547524853180604402 44314686423419789163251951461688050852017194693288030760942455807174908108735877704363923655650096429786620503711338071636380817994541192352548079763819853727991712798482217083069916009618770778719039636) (brN (Nat.ble i 9) 527647132983592456941043969869002620485858282839841540509256029733085829628249167468901941311082808527118505704992584194181865583224693091581375995189846568976361918813184979073559777638810680 10248855906025642530467072685019915896952306058802307688958218860194592603882634205637830101999605985130165697685324119352111408687092763628070925160553331086038982083274350223885668)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 121467605994791527998658887580151244937732180481459327640091661146311989578767268415338428089432811501523582918358636668865075323464533711490196933982296388977392198285468 1735852852272006490588649769566255873735169943264990881169806559321186088851706395688953509392517157207104547070416913568603690123830303488038930182070920186517) 19982438986918869566487387582900045248875279115846114927322942822033710076779051616352785941270751627944932627907863288919096436554695516736332434285))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 374300959453439238137907297613411285412422636420524600370834222036171582963624523339415597878567930295884540453578286054808610988619921564 5446795831862825989634545077764942622342243505707659647608441039282065801142373287285090160418882883035760321269892826309785756) (brN (Nat.ble i 16) 79261311211489752016998610310328405791984456383327191689873012936471289156796021958654312190176029733786131273808028 1153403881638802006156745633202494439203065942031785259166980001267384638148302066236709829393309042407580)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 15631885849356240363687317593789359399821388170039203597185527251918458352364915993512802456130 252155243803354915624354966217816838613097392072973246059959276086866814485853387838) 3079337516538038807151187339615312543432749900904346460292293152940179214)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 57429467367411482641338191145822956486085409896437332573620501 721837924443865501039307176951989274967421197509713) 10952224696323560894703222790334506530972) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 165491668837997632699194436992 2784072087077591376) 37074231)))) (Nat.sub j i)
private def q3E3_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q3E3_qB0 i j) (q3E3_qB1 i j)) (q3E3_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q3E3_qB3 i j) (q3E3_qB4 i j)) (q3E3_qB5 i j)))
private def q3E3_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 4709 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2800 3002 4741 1808 4317 3605 3386 3416 3325 3422 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 2) (Vec27N.mk 4227 3178 4625 2152 4135 3573 3397 3407 3329 3383 3356 3362 3355 3362 3364 3359 3364 3355 3404 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2800 3002 4741 5209 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 2906 4185 1533 3184 2760 3204 3329 3330 3394 3350 3361 3363 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3925 4925 1751 3346 2766 3208 3339 3339 3389 3340 3357 3366 3379 3360 3364 3372 3362 3372 3363 3362 3373 3401 3366 3366 3366 3366 3366)) (Vec27N.mk 4227 3178 4625 4818 3386 3393 3418 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3925 4925 1751 3051 2846 3236 3340 3337 3391 3349 3362 3358 3377 3360 3364 3402 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2863 1191 4170 3458 3674 3436 3381 3386 3354 3375 3379 3368 3359 3369 3375 3362 3362 3367 3368 3374 3363 3362 3363 3367 3404 3366 3366)) (brV (Nat.ble i 9) (Vec27N.mk 2800 5694 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2906 2011 2640 4675 2767 3212 3348 3340 3394 3350 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3925 2152 3162 5247 2775 3223 3363 3332 3389 3340 3380 3373 3359 3361 3362 3367 3364 3372 3363 3402 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2906 2011 2640 1928 3547 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 971 3383 3379 3381 3420 3357 3350 3366 3363 3385 3376 3360 3376 3407 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 2141 3889 2855 4511 2879 3239 3345 3341 3389 3362 3368 3362 3368 3375 3369 3363 3369 3368 3348 3371 3364 3372 3404 3366 3366 3366 3366) (Vec27N.mk 3925 2152 3162 1450 3842 3476 3374 3415 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 16) (Vec27N.mk 2141 3889 2855 2129 3548 3397 3343 3380 3354 3376 3361 3361 3368 3375 3368 3370 3406 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3415 2605 3415 3375 3395 3376 3365 3364 3367 3365 3367 3372 3364 3359 3364 3369 3359 3359 3361 3364 3367 3368 3359 3355 3374 3392 3366))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 4227 5288 3557 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3925 1919 3282 5112 2855 3246 3363 3344 3391 3349 3378 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 2863 4253 2611 1357 3663 3423 3350 3374 3354 3375 3358 3360 3378 3368 3362 3366 3375 3367 3368 3361 3405 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3925 1919 3282 1609 3841 3485 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2141 2003 3813 3424 3559 3413 3368 3371 3354 3376 3369 3370 3361 3376 3406 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3415 3521 2949 2746 3392 3369 3356 3371 3367 3365 3363 3369 3367 3359 3358 3371 3364 3359 3361 3368 3374 3363 3359 3394 3366 3366 3366)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 2863 4253 2611 5226 2574 3169 3343 3326 3425 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3415 3521 2949 3904 3067 3292 3355 3351 3387 3356 3366 3366 3366 3358 3359 3365 3359 3397 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 4252 3405 3441 3367 3367 3377 3375 3367 3373 3354 3366 3375 3366 3356 3361 3375 3362 3362 3369 3374 3365 3375 3364 3359 3363 3355 3392)))))
private def q3E3_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 6600 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 6450 4028 3332 4590 3283 3414 3351 3330 3380 3409 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 2) (Vec27N.mk 256 3388 3404 2031 3379 3322 3380 3402 3338 3356 3355 3355 3372 3371 3362 3367 3364 3361 3403 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5488 5777 3343 4439 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 584 5024 3397 2381 3380 3344 3382 3406 3341 3357 3350 3360 3407 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 2862 3706 3378 3158 3378 3333 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3686 6736 3379 3361 3365 3351 3368 3378 3351 3366 3349 3359 3372 3364 3351 3400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4153 6591 3353 4027 3361 3332 3366 3364 3364 3363 3357 3357 3371 3360 3351 3371 3375 3364 3360 3362 3360 3403 3366 3366 3366 3366 3366)) (brV (Nat.ble i 9) (Vec27N.mk 3648 6740 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5184 775 3318 4562 3333 3432 3346 3318 3398 3377 3411 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1984 2424 3351 1209 1372 3397 3436 3502 3296 3373 3383 3325 3362 3362 3397 3364 3294 3363 3363 3421 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 1452 818 3418 2448 4047 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 478 1617 3359 3186 3520 3309 3369 3367 3374 3361 3366 3363 3366 3403 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 1970 1442 3411 2161 3532 2977 3391 3429 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 16) (Vec27N.mk 4108 4122 3375 5837 5364 2909 3305 3251 3427 3361 3357 3393 3374 3370 3332 3365 3453 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 0 3048 3342 3526 3435 3385 3358 3361 3376 3352 3363 3361 3376 3374 3358 3367 3370 3362 3362 3372 3373 3365 3404 3366 3366 3366 3366))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 6526 4580 3416 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5581 1702 3311 5265 3756 3489 3329 3285 3419 3372 3383 3413 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3033 2456 3364 5714 5594 3351 3286 3209 3446 3353 3358 3404 3373 3368 3333 3372 3444 3365 3365 3333 3413 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2027 6017 3287 3343 2142 4433 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4906 353 3366 3321 3293 3369 3364 3360 3372 3379 3385 3374 3354 3372 3412 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3291 5137 3219 6072 2944 4248 3315 3265 3456 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 6545 3962 3338 4361 3304 3416 3353 3335 3385 3374 3368 3373 3361 3362 3370 3364 3364 3406 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3905 5235 3365 3512 3225 3414 3364 3368 3364 3368 3353 3366 3370 3363 3353 3369 3366 3359 3360 3365 3362 3372 3368 3399 3366 3366 3366)))))
private def q3E3_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 5693 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2401 4001 2458 3504 3312 3354 3324 3347 3387 3412 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 2) (Vec27N.mk 2238 1867 3255 1998 3362 3352 3305 3343 3304 3358 3363 3356 3367 3351 3364 3358 3363 3348 3402 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5366 3631 2879 4418 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 5152 3687 1950 3058 3303 3334 3270 3316 3340 3376 3391 3376 3402 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 5346 3088 3900 4417 3439 3363 3499 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 5151 3687 1949 3054 3308 3331 3270 3321 3343 3382 3388 3383 3374 3366 3360 3403 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 1067 3247 3116 3147 3338 3363 3352 3361 3376 3378 3369 3365 3367 3371 3373 3366 3367 3359 3370 3368 3401 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 9) (Vec27N.mk 5366 4555 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5152 3744 1980 2992 3302 3333 3268 3316 3340 3376 3411 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5334 3356 3623 3476 3413 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 2256 4280 3774 4357 3379 3388 3433 3400 3427 3376 3364 3365 3365 3406 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3112 1901 3294 5149 3423 3336 3462 3439 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 16) (Vec27N.mk 1069 3685 3431 3193 3347 3379 3365 3374 3395 3382 3365 3357 3364 3368 3367 3360 3400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 5346 4016 4400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5151 3741 1978 2993 3304 3340 3264 3315 3343 3382 3388 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 1067 3247 3117 3146 3338 3363 3352 3361 3376 3378 3368 3365 3368 3371 3367 3365 3373 3359 3370 3401 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3112 4647 4748 2027 3369 3444 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 1069 3257 3205 3679 3356 3369 3381 3381 3395 3382 3362 3358 3370 3368 3400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3523 4954 3846 4983 3377 3397 3464 3414 3457 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5067 3478 4757 4108 3447 3392 3468 3408 3369 3347 3346 3353 3359 3358 3357 3357 3356 3399 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 2313 4984 2724 4490 3324 3371 3379 3374 3439 3394 3374 3369 3370 3384 3379 3370 3380 3374 3364 3366 3366 3398 3366 3366 3366 3366 3366)))))
private def q3E3_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 5147 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4944 3992 3901 3367 3373 3360 3382 3347 3348 3401 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 2) (Vec27N.mk 3799 2870 2943 3358 3367 3365 3360 3368 3363 3367 3370 3370 3374 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2360 3597 4816 3424 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 2872 1663 3519 3378 3353 3329 3343 3394 3378 3368 3360 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4261 2019 3331 3365 3357 3329 3354 3377 3370 3373 3359 3371 3372 3370 3373 3367 3405 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3054 4954 4010 3368 3377 3389 3413 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 1629 3745 3447 3378 3356 3381 3363 3378 3378 3357 3369 3364 3363 3362 3365 3372 3355 3366 3363 3400 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 9) (Vec27N.mk 2360 4835 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2872 3250 1660 3336 3363 3402 3360 3356 3378 3368 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 4261 3119 2042 3339 3365 3390 3366 3345 3370 3373 3372 3359 3372 3370 3406 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3350 3835 3766 3370 3403 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 1924 2572 2688 3365 3350 3370 3349 3384 3380 3365 3367 3367 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 3115 4296 4160 3376 3373 3369 3379 3361 3360 3365 3364 3364 3359 3361 3359 3365 3360 3398 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 2297 2446 4451 3393 3351 3331 3349 3419 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 16) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4668 4082 2387 3339 3375 3398 3379 3332 3359 3366 3371 3358 3366 3372 3371 3361 3368 3357 3365 3355 3399 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 3054 4251 4834 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 1629 3506 3727 3382 3354 3368 3358 3384 3378 3357 3363 3369 3363 3362 3355 3401 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2297 4292 2287 3348 3364 3431 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 4668 2511 4227 3380 3365 3320 3364 3373 3359 3366 3358 3369 3366 3372 3369 3355 3370 3357 3400 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1809 2711 2806 3377 3357 3368 3342 3385 3409 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 2316 4459 4299 3382 3373 3374 3376 3370 3357 3369 3365 3365 3365 3357 3359 3381 3359 3373 3365 3379 3367 3400 3366 3366 3366 3366 3366)))))
private def q3E3_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 3813 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3623 5740 3330 3353 3342 3364 3366 3346 3406 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 2) (Vec27N.mk 3286 1112 3398 3386 3384 3374 3371 3367 3355 3373 3360 3364 3365 3370 3375 3359 3396 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3387 1748 3387 3403 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 3430 5753 3334 3351 3353 3359 3359 3358 3376 3362 3360 3400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3389 1923 3382 3377 3368 3372 3401 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3268 980 3394 3374 3381 3379 3374 3377 3358 3369 3365 3362 3360 3362 3402 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3354 1215 3394 3378 3384 3372 3372 3365 3358 3367 3369 3366 3362 3363 3367 3365 3374 3362 3372 3399 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 9) (Vec27N.mk 3416 5351 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3172 3823 3356 3361 3367 3365 3370 3385 3371 3400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3416 5753 3336 3352 3345 3354 3361 3362 3376 3368 3373 3369 3374 3369 3361 3365 3371 3401 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3287 979 3394 3375 3412 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3509 5506 3335 3350 3349 3362 3358 3357 3368 3370 3367 3373 3397 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 3483 981 3426 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3336 4430 3347 3361 3364 3363 3360 3363 3372 3365 3398 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3330 1630 3385 3376 3378 3374 3368 3364 3359 3369 3362 3366 3366 3361 3363 3361 3368 3361 3397 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3372 978 3403 3381 3388 3407 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3416 5753 3329 3355 3349 3357 3362 3362 3373 3367 3371 3367 3372 3401 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1259 4477 3310 3363 3413 3356 3360 3523 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3339 5148 3338 3354 3353 3364 3365 3365 3373 3370 3369 3376 3366 3365 3364 3397 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 2792 1049 3390 3387 3395 3369 3374 3409 3354 3373 3360 3355 3357 3362 3368 3368 3371 3364 3374 3371 3400 3366 3366 3366 3366 3366 3366)))))
private def q3E3_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 5224 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4764 4740 4071 1620 3232 3414 3354 3331 3503 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 2) (Vec27N.mk 2315 1032 3738 2507 3350 3350 3365 3355 3387 3363 3367 3370 3369 3364 3374 3353 3404 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4868 5504 3126 4104 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 4760 1351 4499 2996 3388 3321 3382 3373 3385 3376 3350 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 1728 1743 4696 2785 3401 3306 3415 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1447 5288 3191 3223 3349 3385 3372 3362 3370 3356 3376 3350 3382 3356 3405 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3729 1599 2007 3786 3362 3385 3356 3378 3338 3372 3376 3364 3369 3362 3366 3370 3373 3351 3401 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 9) (Vec27N.mk 2176 5818 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5758 3991 2364 3921 3340 3405 3351 3366 3366 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3070 4871 3542 3841 3419 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 793 3473 4143 2930 3392 3343 3378 3367 3366 3352 3371 3357 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 3319 5914 4333 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 3050 4859 2580 3585 3343 3404 3353 3368 3363 3365 3408 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3676 2149 5522 2661 3401 3291 3396 3370 3397 3367 3338 3384 3365 3385 3358 3362 3371 3405 3366 3366 3366 3366 3366 3366 3366 3366 3366))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3861 5748 2228 3822 3335 3443 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 4595 2408 4987 2744 3378 3316 3379 3370 3401 3368 3349 3379 3358 3403 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3772 2292 3239 3449 3368 3359 3367 3400 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366) (Vec27N.mk 5443 4745 2557 4112 3363 3401 3348 3365 3351 3377 3369 3365 3352 3367 3364 3405 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366 3366)) (Vec27N.mk 4070 3340 2670 3720 3364 3388 3354 3376 3349 3372 3367 3361 3363 3363 3367 3365 3368 3365 3368 3401 3366 3366 3366 3366 3366 3366 3366)))))
private def q3E3_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q3E3_uB0 i) (q3E3_uB1 i)) (q3E3_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q3E3_uB3 i) (q3E3_uB4 i)) (q3E3_uB5 i)))

private def q3E3Cert : Flag5Cert where
  q := 3
  kind := Obj5Kind.e3sum
  S := 2400000
  sm := 3
  alphaPos := 0
  alphaNeg := 504000
  betaPos := 1293600
  betaNeg := 0
  yOff := 8693200
  qOff := 33749148
  uOff := 3366
  y729N := q3E3_y729N
  QTabRaw := q3E3_QTabRaw
  UN := q3E3_UN
  Mdiag := fun b => match b.1 with
    | 0 => 17226744 | 1 => 34402989 | 2 => 16245297
    | 3 => 9516831 | 4 => 17120973 | _ => 22293639

private def q3E3_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 17226744 | 1 => 34402989 | 2 => 16245297
  | 3 => 9516831 | 4 => 17120973 | _ => 22293639

private theorem q3E3_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3E3Cert.y729N (perm4_12N c)) (q3E3Cert.y729N c)) = true := by decide +kernel

private theorem q3E3_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3E3Cert.y729N (perm4_23N c)) (q3E3Cert.y729N c)) = true := by decide +kernel

private theorem q3E3_y12 (c : Fin 729) : q3E3Cert.y729N (perm4_12N c.1) = q3E3Cert.y729N c.1 := by
  have h := allRange2_spec q3E3_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3E3_y23 (c : Fin 729) : q3E3Cert.y729N (perm4_23N c.1) = q3E3Cert.y729N c.1 := by
  have h := allRange2_spec q3E3_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3E3_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q3E3Cert.UN b i
        let uj := q3E3Cert.UN b j
        Nat.beq
          (Nat.add (q3E3Cert.QTabRaw b i j)
            (Nat.mul q3E3Cert.sm (Nat.mul q3E3Cert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q3E3Cert.qOff
            (Nat.mul q3E3Cert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q3E3Cert.uOff q3E3Cert.uOff)))))) = true := by decide +kernel

private theorem q3E3_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q3E3Cert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q3E3Cert.sm (Nat.mul q3E3Cert.uOff (Nat.add (sum27N (q3E3Cert.UN b.1 i.1)) (sum27N (q3E3Cert.UN b.1 j.1))))) =
      Nat.add q3E3Cert.qOff
        (Nat.mul q3E3Cert.sm (Nat.add (dot27N (q3E3Cert.UN b.1 i.1) (q3E3Cert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q3E3Cert.uOff q3E3Cert.uOff)))) := by
  have h := allRange3_spec q3E3_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q3E3_Q_spec (b : Fin 6) (i j : Fin 27) :
    q3E3Cert.QTab b i j = (q3E3Cert.sm : ℤ) * dot27Z (q3E3Cert.U b i) (q3E3Cert.U b j) :=
  q3E3Cert.Q_spec_of_nat q3E3_QN_spec b i j

private theorem q3E3_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q3E3Cert.QTabRaw b i i) (Nat.add q3E3Cert.qOff (q3E3_MdiagN b))) = true := by decide +kernel

private theorem q3E3_diag_spec (b : Fin 6) (i : Fin 27) :
    q3E3Cert.QTab b i i ≤ q3E3Cert.Mdiag b :=
  q3E3Cert.diag_of_nat b i (q3E3_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q3E3_diagN_all b.1 i.1 b.2 i.2)

private theorem q3E3_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3E3Cert.y729N c4.1) (Nat.mul q3E3Cert.q (outDeg0C4N c4.1))) (Nat.mul q3E3Cert.yOff 5))
          (Nat.add 8510400 (Nat.add (Nat.mul (q3E3Cert.y729N c4.1) 5) (Nat.mul q3E3Cert.yOff (Nat.mul q3E3Cert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3E3_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -8510400 ≤ q3E3Cert.y729 c4 * (3 + 4 - 2 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3E3_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3E3Cert.lin_of_nat 5 8510400 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(8510400 : ℤ) ≤ q3E3Cert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (3 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q3E3_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3E3Cert.y729N c4.1) (Nat.mul q3E3Cert.q (outDeg0C4N c4.1))) (Nat.mul q3E3Cert.yOff 4))
          (Nat.add 17020000 (Nat.add (Nat.mul (q3E3Cert.y729N c4.1) 4) (Nat.mul q3E3Cert.yOff (Nat.mul q3E3Cert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3E3_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -17020000 ≤ q3E3Cert.y729 c4 * (3 + 4 - 3 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3E3_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3E3Cert.lin_of_nat 4 17020000 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(17020000 : ℤ) ≤ q3E3Cert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((4 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((4 : ℕ) : ℤ) = (3 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q3E3_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 316 with
      | false => true
      | true => fastSlackNonneg q3E3Cert (canon5G5_3 ⟨idx % 317, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q3E3_canon_fast (i : Fin 317) :
    fastSlackNonneg q3E3Cert (canon5G5_3 i) = true := by
  have hchk := allRange2_spec q3E3_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 316 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 317, Nat.mod_lt _ (by omega)⟩ : Fin 317) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q3E3_canon_spec (i : Fin 317) :
    0 ≤ symmSlackG5 q3E3Cert (canon5G5_3 i) :=
  symmSlackG5_nonneg_of_fast q3E3Cert (by decide) q3E3_y12 q3E3_y23 (q3E3_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS independent-triple bound (`cert_flag5_q3_e3sum.json`, `|V| = 3*(s-1) + 2`):
`3 * totalIndep3 ≤ (21/100 + (41772291/800000) / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)`. -/
theorem flag5_q3_e3sum {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (3 : ℝ) * (totalIndep3 D V : ℝ) ≤
      ((21 : ℝ) / 100 + ((41772291 : ℝ) / 800000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(8510400 : ℤ) ≤ q3E3Cert.y729 c4 * ((3 : ℤ) + 4 - (2 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3E3_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3E3Cert (by decide) hn free reg hord 0 8510400
    (fun b => by fin_cases b <;> decide) q3E3_Q_spec q3E3_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3E3Cert free q3E3_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .e3sum 3 (2400000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_e3sum hn] at hm
  have hA : q3E3Cert.alphaS = (-504000 : ℤ) := by decide
  have hMsum : (q3E3Cert.Mdiag 0 + q3E3Cert.Mdiag 1 + q3E3Cert.Mdiag 2 + q3E3Cert.Mdiag 3 +
      q3E3Cert.Mdiag 4 + q3E3Cert.Mdiag 5 + 0 + 8510400 : ℤ) = (125316873 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-504000 : ℝ) * (fall5 V.card : ℝ) - (125316873 : ℝ) * (fall4 V.card : ℝ)) ≤
      -((3 : ℝ) * (2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalIndep3 D V : ℝ)) := by
    have hcast : (((-504000 : ℤ) * fall5 V.card - (125316873 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(3 * (2400000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalIndep3 D V : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (2400000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : (3 : ℝ) * (totalIndep3 D V : ℝ) * ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((21 : ℝ) / 100 + ((41772291 : ℝ) / 800000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((21 : ℝ) / 100 + ((41772291 : ℝ) / 800000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        (3 : ℝ) * (totalIndep3 D V : ℝ) * ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -((3 : ℝ) * (2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalIndep3 D V : ℝ)) -
        ((-504000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (125316873 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Exact rational 5-vertex Flag Algebra SOS independent-triple bound (`cert_flag5_q3_e3sum.json`, `|V| = 3*(s-1) + 3`):
`3 * totalIndep3 ≤ (21/100 + (133826473/2400000) / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)`. -/
theorem flag5_q3_e3sum_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 3) :
    (3 : ℝ) * (totalIndep3 D V : ℝ) ≤
      ((21 : ℝ) / 100 + ((133826473 : ℝ) / 2400000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(17020000 : ℤ) ≤ q3E3Cert.y729 c4 * ((3 : ℤ) + 4 - (3 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3E3_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3E3Cert (by decide) hn free reg hord 0 17020000
    (fun b => by fin_cases b <;> decide) q3E3_Q_spec q3E3_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3E3Cert free q3E3_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .e3sum 3 (2400000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_e3sum hn] at hm
  have hA : q3E3Cert.alphaS = (-504000 : ℤ) := by decide
  have hMsum : (q3E3Cert.Mdiag 0 + q3E3Cert.Mdiag 1 + q3E3Cert.Mdiag 2 + q3E3Cert.Mdiag 3 +
      q3E3Cert.Mdiag 4 + q3E3Cert.Mdiag 5 + 0 + 17020000 : ℤ) = (133826473 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-504000 : ℝ) * (fall5 V.card : ℝ) - (133826473 : ℝ) * (fall4 V.card : ℝ)) ≤
      -((3 : ℝ) * (2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalIndep3 D V : ℝ)) := by
    have hcast : (((-504000 : ℤ) * fall5 V.card - (133826473 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(3 * (2400000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalIndep3 D V : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (2400000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : (3 : ℝ) * (totalIndep3 D V : ℝ) * ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((21 : ℝ) / 100 + ((133826473 : ℝ) / 2400000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((21 : ℝ) / 100 + ((133826473 : ℝ) / 2400000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        (3 : ℝ) * (totalIndep3 D V : ℝ) * ((2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -((3 : ℝ) * (2400000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalIndep3 D V : ℝ)) -
        ((-504000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (133826473 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

-- Certificate `q3C4Opp` (`cert_flag5_q3_c4opp.json`, q=3, S=6000000, sm=3, M=20)
private def q3C4Opp_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 300253110201544710494743016048534735831832407951420036627326967777043461286382396255440454901300536750638296885756907129743711167758075632115133844026197551749254149733376779157036830295725495090659039742428288538986069904126647451586278255155153798140411669035742757251722244370043426322000 680479616153299878770817659576371838872090197608722974762156951186665145801009210501475119666697871374533357033991922143551514305877463473659863695481602499707142541284044012620681837844455284628688828130800077324052170362845360288600781465456914445991359663314391722288113091678077811907600) (brN (Nat.ble hi 2) 680479616158229412791497047500386428681086332725087549611743832149389860567423510990862380444111037049373340531285975167265165546764787810741578906036355619762657337570574627599391528389802657825657286399781323264745180645342365187979551600050358886552563999517164131865412058984822701251600 680479616153299878770817659576371169592361188716972220849356232579867528648399438864784238830617548156482650645006685071287772664544148329952121309963430462605331370405179175784967893277971028704066509961003653397327972515181227329638632380155971509421618518573880815636203690953340452035600)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 458958939643756485559401627388543075216127095536601378118640725993820236829861765519357014583864360940220319936933004913602527039148163806327583598535640664745432817068573104714629328970505777907169110055366412473733582917131138027587377273448943710778595668577001624023385459456578175326400 795544752184918782516464114377268138582065105103983021065493090149921091823935525572047342830998795485669358593462261122818386137474399319520636026732305842592118861709355661430171255320792526293940900354426569431505720035331967243528813590209837206943205488800142078179277498365368800861200) 680479616158229412791497047500386803270789872445802771798453902627101674316522274541530338972330733325353857005522671489193612597196121808768698790183392531077305024064405999455675206097677786391280669906230832821515617268782315480496041663604706999178086786523565322729355482043982642371600)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 795544752184918782516464114377269460746466602673926953754508532277591369128634890939416949717984010695053975410446219250541666789882631109957861285479797258504087107447672867199575702541346192929288121031026440717894861335631363441926904104031013229668158002013357823450562242067448927837200 1078114443179695029398554832555067952465795648240594677560950735630171511859661259893892346200161973674158565187974871793374861361394926800456800706344144887400269455976305827638461271309956367267312705497119268857666893491284873609173281397801728828590635951494722721254542112442014386576400) (brN (Nat.ble hi 9) 680479616155068828631588230332214162899990204031911992054597985329012711026655414271145861878418724626219658612407272749733248613980991515712995928622092830240332602461913213419672020916685833699974833961260197190360602525885380205147820700700751986503278876470900190862140618284896189635600 795544752184918782516555139172566373839129483572217559926733773443037683709176960404618837839255733726084681030844717814039982716847084437042778434213410298667488313205091568298141729272563218435953016103295629716107098521544007153119273778549997784427481994824057548946432393152401446493200)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 458958939645587813057321296764006686719524374641689043315872318497865845889388485301266988478998881655421871461074145714804815638309880073954720394657774916012313499746690660098787160940837995863294047385305139638647602905157754566342673299825961312580794203398487877129048467932289712478400 1078114443179233660063842275392232751471954952113356098256496581419339677594828519082838580654931994101363483218127332255639605111604997726215917765824450090509391462425842192065056987108193880618906271713501817187400128634867764010811485809777637726125252323603687012770407235889226729872400) 304370752955933705233314863496566457963187285479793821820367943402833405542390148726479051641553644495962823544038451417106535759549969980546450189555148987912330309830431116148897452980769134770159118456974575736807919056528585348219677044124469867674683848420180791399779327235255585168400))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 304370752955933705233262294358672241721115075410463986617380482152647485535686010436920003744143796713973479571235390642480731564871492621540075462739570992188780446224725659283906363667518960828058563152383877722824957140694619688133239007001701784233718901030367789519309226902131984784400 795544752191162527371072835129151095405177484564769639408498947187004459899105798038311534749016956302607805097319496533348917715477775453399942604691926822838536488887841717243487231477737791925554166464750485357088127859411260157141778322834299640925834116783905801606228894744231745117200) (brN (Nat.ble hi 16) 342417474637689482816581025061295831805701530209752100300690913336034364306169537705834697629843116437554669000617466982040017868445279516087894417345509795129337921369481062496210404415647205453547405857863760861380996498671720121829288535749711599145176097963645948770844869464826432387600 304370752956484314925430823487277875933826897413144111553928720919618355663590944943615502339755568265527532874150175567925454286779996143537279819474472425062634528743782832281532289787893826611115861463902681009456218514295554259509990575979533827580183793118221966002025332317784787344400)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 680479616155068828631588230332215206769422752644377968222338154242764518600473446280055910319251121716103244637321203728534363298504659467946912378862406238807049542781170276218706129090270523349644211555034149736473454031054335066188547418901332163981872740201327524413588992182926277827600 1078114443179233660063842275392232849170711786829081407184001235616808304803948885140291884511525247699770928024474603473535185175776280969093064700837517887495416288928977755900955956591338919127288427386779890131612779651399647084260634253911793045655607204948655931406739435894451620240400) 795544752191162527371072835129151095405177476478760262466756706658849065380042393397157263643485872030248928149752646392440715522699536984949242720456437376255301289374690472935546016225591898261138082412159725912070842771655837289952587955288865260467582267400985213906445984640213390941200)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 795544752184918782516555139172567696003530989228170869928732948140516793658259341014634923136947594539932646819522746019534352312389989386146313793012443023563021507695735170614116787963207136450147731031729855296969341678960879573227174284384997042613592404631308037470339914166435518045200 304370752955933705233314863496566574559324863570979625332306070830701188532811617772323991269031692125953715494297661850231017866532250410935626892882571826513235895216833504562502257256651553493307404529794747226634726847377423768283714217198276352493403103600939313422170318097343203728400) 342417474637689482816581025061295831805701530209752100300690913336034364306169537705834697629843116437554669000617466982040017868445279516087894417345509795129337921369481062496210404415647205453547405857863760861380996498671720121829288535749711599145176097963645948770844869464826432387600) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 458958939645587813057321296764007074518206371566764719239696037722091310927171104658288453973107055836749810361515550939387609900311128061569612077617867105528776650352186432503827847881248209935726194973268267537182273981523399611325497108177443969637610104002765262168717205043807535454400 304370752955933705233262294358672358317252642545727001198169632893489391191763090592547721412886332481378801281458649925859695030217386310857528628700350533031623601588592122142930967671644552151353680497264539629705678489559333174262564704913876179639553518491507197607355661714285545872400) 304370752956484314925430823487277875933826886457221322565606142900289554416900219376382652190508654416485452960163391520414276535006101960675215944828994396342859867134608021146722472573070398112587764930380676655017441965405935131480572060121654611122903015621641313347448358948869917072400)))) lo
private def q3C4Opp_y729N (c : Nat) : Nat := q3C4Opp_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q3C4Opp_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1001967333036760836101370323890159048301994815444186449831816061295159913895661266569324769447942683734684338358097387994035117152041678746794038355119370042762348358578835216758169767321580781906754987949309760558362853569741836857493475186395204758443537388907319119224179250881185439519548 15366716627398049709079988584763487741881744968914009560503773620478071848411225855604341040810874744843182251593902503695372826506747168332865004787479618937810441593667684603696313705524710365457149022268003842734538390323044447029231339091420464556686533093895640124191265167382) (brN (Nat.ble i 2) 216745480408236110943846621067292605825502723258808494600960263813235552518571877894149262300651611318396219978988539398401569613365472747553495091274632916745102220779481861455126353846677886109914135186816916267886567948761360709597132509704846355589639758345168828359 3254022052691599430485262601471054529899018995869972097509717008138438289382299291828043047622985766403962751847206640312330176280747105672312702784513041802599773012165342636963295130029540388054017911074162127150241076502901427832843857206449930240809135866)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 46663544247987453093956736214044142018461168707519108922170596188977430558328397202041757516381261245933722497274270135981130238159859924350642697532153333952776172907867589641843285442701858881833736099780251816469138805306839080853832313213035875 655434800934050497427156458115062252840328810149768959397390288640486825493442589330701652084299074677355871984598965253919218600182316459540501237057182761577551955076509095961309223778403822555026611276895000334737345329085514492586574) 9719272698984727054991381653843950148886310995094753611112279830861491629280553113078724033675295001539823412068349840724412865121984532009921143606205052521155945938970206294159906573651309795035245900100019671757998873988607)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 138793464721849141392139031415634711934568390807344308832172531998061497683346301499354133790601378262463889419709315966693114058283703080721453990643821599624682488834562339285096293821547698008292545566505495087398 1926327103612662809901864660093169427873330904971914742482754255103104676821132141201050779234591762983214508882965466703209232001429207614417544253665073646390446457003622291839146705931135407845002099007) (brN (Nat.ble i 9) 30898747942733745765918204921002694008583100019648284570187592886699107130674520105965972465078687147204933392913013807573648634368646854781556267809900796353351127599202002755904274296141936844 443094086940726807952218542933321334773607450632379197648545764197803546117183328197147228818132668690431583499239933003707816977826657952357065471371058363231747210283253603375269532)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 6223790663478299365026370144165343500098963543788574444082535701638263899312630016423740642837717391307092256017563809577014533523715266574556526680273918959674418072319025 93829487693755524169430686576985510854269678199456755350065994422890316545022876077446826120583429944668192966550587692824865252851008354812766460181044666582966) 1345508505562939667295697703423019264845118951169508456328878786988903295769850650196644794725562922229980260978772762059028144306750951349975856852152))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 18995848853811204998757513203934049100891476950493311641846026692949763139170297717401978453468389277949086407902260160198994657977654496099 279082332493048418675614632128300749211070130051927720543705557052183993350959037799620038469149985251427995392951781943843945348) (brN (Nat.ble i 16) 4022507499792554008383297699287825416552014220927570662285886752990811399249329676946473002031636720215286094851378839 59370884799712589632913122865606552071125174380138183350774127446335373566634246173545670394077225859416600)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 876337105274187482539443123316388965440651203856253395607300179287894765234346324348416826871800 12514523968257012782622173623365069140348856600495730494540779047835094627079452534366) 173689887659688558960006762587205633089008468752539252506915392873691268379)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 2650037305545357924936491637205582343878096928422822924503921105 38196174646894593306285040198863130918419313672237887) 563755577885753651200180149073438889470791) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 7788478794695851635647842532967 119380867038044240937) 1789449588)))) (Nat.sub j i)
private def q3C4Opp_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 877602016282867068347201465858476045988692966444428068343747030034925784409593886925895422651354997453759707352916240637721944694092338510474714771994627335739086535848520819392843678092061104054540991807079983007640050991725852834679997754089929620880273120689457886947927487322396561572092 12274250299327436715950708782527033621922001939084252400777013277373096009042304603520434385893691093917359386501136617433651117345316515863183315819127065899216117294370919952830177003312486172937396596398099438343809501193261340106193631889340995924245968251519105270229054941753) (brN (Nat.ble i 2) 295023574546686409757117197709435866636221698851764300411864410172926085682165305775023458614879549011394267259641624292456204833215302561096481819623657236293256375449909840283749588573762380735909805873279639733381946671085121982136616550426116653880503773670024088666 2229228870556346526716568611685416538513555263269582470683202342510069266667866326857816730420463979915797969365694014846196620214745445557183821018209737831070947035931959179065267722741617984260025481946744379504115541309800072660299014240459336506081449854)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 58854257659312159846806279499100167587429778846405294612196491087622858652588078026734782602101227549160170398992496956305838070165186708128745709759633875207970739122184052062743511716957946370160482708386910950058169300851619739846594183874018742 660912413384742216188645725894199777716157935882806656252454070158601315434587279230058147816351826910162793613311890379678692797855004604209470481046408530018460914961921636039538546555024582782280833807408135171480898559497044195440713) 10803520812469132231655473853275981095566875960078767956412186318374172828705017313629941353537321675262590025312151540249436526537571449518418050967865087781715607267187574244340818321209612969187457245384606517619083342663789)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 158412560621230330182043808581843520977094388431722125371065775042815553540724771031564249811040632466739805652517930007809539778553987843330775631776804291798086425558285590505154979463788060333916482778545478193574 1658897006870998065627668199863971362080484956865327155877781701178559110484720767563446867332512400462918385959425259779974800953898849009820571578973415007964101431402394044357084012082307662385413537334) (brN (Nat.ble i 9) 45496875933356245107188480729185032505378035078793876479521304920367485864942667967881567202967655067692264884746421336641636575290962184330591574665555858928127848980792951109652840011706082661 374645066663040823692680241201758960261541042103128478780628456609449402704126057602531300760424979043051281610343667943945974730128222960054565968481220603738528747810564311417668271)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 4655808903557920212718722015914541775683278342025163530280274234856513263247809621230531454746750096380435972727600685611374290404066279017137251841188533541068168809404677 134436930166509584861605047887477945799568971809871599088944962491926207684380990470658617316108167949549208760368747049146864845304824481679742516156816160443584) 2049591302171267983601916816740034037273817385259630999761686673761155861551430498953179124452869887163269517863527406784826887334478935405566940096163))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 19338612614161895030358702998825180716464052107678757869641574742932619276258167978887355699426791909358061470953903062545784592715995838537 328786244589653778235331062390005158010742118409555513252881463895772583678091792012686513635321885204556937276420072439753146071) (brN (Nat.ble i 16) 4197230310211966082256017438211253803777345172415305378561802421138712504297694258023442286373271222552433053998449507 43930504396599629623088087391554532930510181881929361044163239450910546987083260721023072483098555991129722)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 1166704861794433231807189851949310150560729430066646240080415120263415575503575554450190692463288 12863478735463006529018565645205294951734201335991795385190606272890248187745786347777) 255576225772426057961350282960149005585209506524798632825191092206110934803)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 3261402667806667391489759675309292256609300072874869383463877481 26209724653496107209562759631814217028712336056800461) 565857033801712654953114522847686169622601) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 7377654345511026445048645892028 93404914522189894710) 2732287443)))) (Nat.sub j i)
private def q3C4Opp_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1252035347743914609555979812016922472839683417194241161336726342977044224786216571110543024862591444655641960314510988708647790609864831202393632545365556159401910578547219032087996533061321869723680253330276223775554107887308669307715568490761093803083055030376031087298706200894294774561788 14107626422066009990467357794664002615355257413103710187577647302759903659374867147880481677956129572558398475321891619487453735957925811699986522439878338733033095172422383170892785395693394577108055903624116053715687261991714051826215881170373369558037843646447062560284423505432) (brN (Nat.ble i 2) 144367328820478952759675136624904070532294485822410682189820154958930506262404794793876796822489756829233764081698561560829091608209067396855315779400918883112947672380197596915085115223553091564369382617372149063847107388990018307824563526537994663840390399901914688064 3572658478004958796252542668401969518600232794728612445091522297779092320955190494247191778910543206000103194082602070602520629716868071139549420979418927040610336989908215154171696653529550869915477160994132446800217503935576613429214318155510511422269859820)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 38035657844372347001128747012330836126696716945168810690556411827339632855669146151989481118374196083206748184310573223711075520824619357285416180450115319407549583312508099852083038208361134417259522364177547993535305278140693055181512532179846454 660912413384742216188645725894199777716157935882806656252454070158601315434587279230058147816351826910162793613311890379678692797855004604209470481046408530018460914961921636039538546555024582782280833807408135171480898559497044195440713) 9395333653980021033713317583657988758237569399228034798655056841696682547916659059523748913695613229063998503955774579352898618410047638519378116292186542056473054564721882655001896533273327946546227688541011317847705807762757)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 116932579099232309767944593519135182739139361638062008482040066422918142356350512350128081060481300620794050019262649755820470542852863685567616159496180623202531533707454354582885701737816599090271233764996584904332 2381011371904837409537367841423834377037408011700327470496517042738730778825549188329496313289868171812194911964274069741086108423653035182596365503837413374900215381935573584347921440023467154775997976925) (brN (Nat.ble i 9) 33924521161154884170668716274940612093715793606709955777814579509995662200680557195123792930711682584059445827689779734548607698695985632227887405912610879313563422778317738211206563552441168943 361166901796469478427422160552227259402704025356234845097148957317872414619444700395778146895417653062769649775461887817122101095458454947602221241302595312382330573299962999138217586)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 6275738595308424887059966045303076665413241047536648779623509328741693698599328872746422830304130956324300305730044006616494577697926880894473791681292735006139683672324169 97197318448929957116495712330217296395146194950448051392140376334852162988202948953792917689556089592889199306918116727760593273394342210641531782136347968941319) 1741248337860147995903125292567753369693569416448778541078137924622648040739271468600245168340397418567072443827486682252720773991357000254127504636809))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 19338612614161895030358702998825180716464052107678757869641574742932619276258167978887355699426791909358061470953903062545784592715995838537 305173845225126250078470524662518936344995210451672817504787952012532501159113506656349660836690446726274514113177149237175543924) (brN (Nat.ble i 16) 4539450118498312707177586516779430190064583253073214127266192537359282995290382468602560078671897674036553990343816492 59591700986430586008506707544328210198466482754915295931226521282277564016380921007951097615342485235464265)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 847131226791032397324401623562967445689845680928611285067074879762739043476029211302668565495188 10543240288842159870900889360260687263533822078704189202450020479567342432057527172391) 214687397069031532490057178022147505132208301743508864266949649048389831122)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 2897801863960640944842243515386868411213031359318065102011800907 43104271240136686755495029047720377796217557139122620) 565857033801712654953114522847686169622601) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 8129247277121404818479976496713 161836210565844353670) 2356700187)))) (Nat.sub j i)
private def q3C4Opp_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1173463575778483390793316198341504250053435853443124969538417943796526558836814897842655998242349681059070600518566908093079141611160767981290495173637172680289875947350283012448454635078554844304459828726568260094702138513904303342459134604201649432714967183993558499299446051126590838093708 19511440704104091132213083869548657067371868157123190564746925262374281975362995638459898385043877261778402482669287377874813280378161804376063251855611350903816792127872141338743170691998195728436733549999038446859276660791875599161960699224183559748495578687728702964551535637909) (brN (Nat.ble i 2) 155982845357887295447625895990698534586843796959650926157883747650729829623508690110660768368604618753909194713538394463672755541968921208789261041969504689043779430711547007405880174840508281353577009359996848912792172190446497876940403096629646935439681839373055779102 3223450470241430686018788478178023645956192948379310920827082447437767509407264190336361272357033029118562310642510438608678890080644768021550399327095082604874783334411157380633309845325723457349420699816727596613901641362515721976748028542454645844392927151)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 40625964454676944696345736494734446015001910230891284531838821166138806446778995161182653727107387628163444942511239065761593603379695312410545890640304439893908489519445365599314373284381214458329713458165854257274659710671888140780594747949039791 459350567374626880180109992639584889861253961094008323161486310245147482138225708448476855092321682407211855888347792689180982359094916251558654738257251557559198732491638886475953977802114839059737908808473661289435157427510202309646794) 7445934093309677070945173739296274910862682664640746242754853488846566065705718147383440508080401889919553706819064262674236905237038199973924600812533387483602678201038276409973208054903517339135805635116778671461182582958118)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 139953647346557673757945742240041250853483405813414787280767651096997547414282803281377408165785901571330290889001006883843872401598888262569378571552430213131185042956038284467121476813424809623421960015685887096905 1579672626048134969399808454378533233300384896103543179993373301518236996651690497025970104596414568545013439031487389740150458362856270469540376879600419710744951344552685485940445953034180658662095825191) (brN (Nat.ble i 9) 30608620553235770894893010777072773914222265298459352366117220109890003253314652874106493892713412888269437394783382204886314811779871881922271307968389708042060460528346693045580960552279977948 385765872790807749691936070071702735111472235091761496043874993190852457454085079048797957869025258206981719811428541173561613286648404486897898960814760551562684905147410674332819088)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 4361896164596823566981762123256154747356033050039842272120602544230312097306305743337182927961970561635921981632298063984037782315643294279255795831002712909270266563610568 114547196892569611025344242375987542557981392957422887674777777104699250597947347901894615617215951896471363144905728638642774390070916340705224295725895289300723) 1112135629085848337440051984858761822218477649076701176531733039773664549945226988889029853134259366468601680552653458145773916463187337460222371892240))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 16245348761109747112521019316789380261765791141716527284959256481466489554199610439951227640019692431648958573313888537378741973948592390947 309567221095255737888256188418241244449452617917792722047184502354608269464814357001994572071264657871289538477729717904754678286) (brN (Nat.ble i 16) 4095110509595684906890423787192418129482035404552146868396476385203681949518439424120149123603192990810910042570520649 65634023935911752591988030225271950661332099125364815361481846843974255072348041498518358551306746545653572)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 671367446514008844467465434461961930406110598435567336580625278647800174284424114845862808115663 12619033529608324011057447503404448481225693120177189033700310071716426797737386604617) 142431654666390304832036095616100645878252275896509159421212603119432230765)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 2939496980458456703981903383075803914077871256828094563508413675 38885399270238758429007348623575310204809281062991945) 623229403937509952317615911321599131353666) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 6390643407258576026215777738149 119824887766410229833) 2377728975)))) (Nat.sub j i)
private def q3C4Opp_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 445489215799345073475948873247776555401040736198443347638227165394781894834695220906545298513043271774398320818318603304701171869703676952430061786243316500498086510736884009071659687115052792164494218259986209036171150750679542335163095093547615653028382389525998222017314704885533314431724 16240425320803735205073064686376106853086391081700575245076700943413947779448900114367200581059082517019934653836774252830970597688206895487055792713931596446718429579235969538058066521583333402217844054366656098917677176578368711052281582656036304159663364682943309907302120397758) (brN (Nat.ble i 2) 191129021795753297880964098807673083673281822328222042310904550671567983841075065880112528613183773843178095128084257859481679954446787255987251495418710719491599715301498506600234215879919880000391912076512998945886942055703838506080234222799357575202007206536774671437 4052465746070511309000835510923200793237460779581459476190886925043399063675537177074028276234391452565617901197766234741619585886651809701357455177129418456498799753851883095861990643714598586034703408286336680861346184064353472909269385802079202584205938878)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 53718206337130137300036006920683817822472941993925950014086109989861802075884184358798050244251933046700829691863001905698243554197633900921508043713784413634726133328029083498038462909257122703609373465467397458837065883411068462473156032757228403 660912413384742216188645725894199777716157935882806656252454070158601315434587279230058147816351826910162793613311890379678692797855004604209470481046408530018460914961921636039538546555024582782280833807408135171480898559497044195440713) 6390584809667810729597612302552344401661600207318723842862991755475131249300089370339786145171335057757823284758051697112614435926917252091389178655934617543878554961982929127768138349201653479495676009446559745759315035394367)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 189594427850203107390434641728185602597889750285534485265653183250316211842357260498118585831045382992025650466219624196249037160904950546584074926168253274411164604283108556172946122754355660749446546904271509243629 3167128207507061156005094663063874085820614757410318456868387878791785676182422311738914606887639341450472855376599805809426144200539884268497499599947082664639668035623577119423708450465849209292139015801) (brN (Nat.ble i 9) 29149204226485719604565665802172218037187381300134802882035401257544071550813965874653679324646230038478407061783888102297913692906014271532733650119728788541580313240461654928250427923525009935 588671863434783037859807293557908862258518114870717262054613191031793293487887700048034393085986721231401045816453126910063919845330746210638001386596101120670435971405047440423468464)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 2682670742219505508118388321465098225395288614253330158556812492177368126015627720678367495891404929130380628961760294494126166335394289885580010041401751515505185738417616 149684452647048850013808128757561111058629191416091047519444903534487646084578157038026315669713846928184395657266379112014050383504090358969550957088394038736012) 1607323976038982429735324095978537221177614136057486096777698320600179990111159991725777083626003144377360972215954977391364321448662554998379251464543))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 19338612614161895030358702998825180716464052107678757869641574742932619276258167978887355699426791909358061470953903062545784592715995838537 281413851395509773725042803545150392404525367713049605221626912577377796351475524408849824968300409227348594445413663380106803273) (brN (Nat.ble i 16) 4095110509595684906890423787192418129482035404552146868396476385203681949518439424120149123603192990810910042570520649 59591700986430586008506707544328210198466482754915295931226521282277564016380921007951097615342485235464265)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 329572262482807147197841055240391890908027583031173777074812734611737725728993203257642933021139 14667453325091148368297374864157865846726690618463955211186612231535619629966466701776) 231924541426074522746104886304600409402910196007711870046812688818390177992)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 3454609050145574227144558483049284136503862515803745300427531784 23639509756872297053674151200066310220363087540678060) 565857033801712654953114522847686169622601) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 6700939960567708355490640283376 76728312152009228247) 3080917497)))) (Nat.sub j i)
private def q3C4Opp_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1042329975514546003658383920121428985130781270015405523007142683230463295077962210048924315267199176748205320017485906009020040000972953086804452493201240436118539565218481509613761046972535880198173959610423066400980232621615091244720461232783192330934532191609840130935966564796280119203925 20131580879246258229230842457944846463851091175303382862181464164554843652961893145066714410959979284480873838139529888509273922636118997739155396344369924436877828323886355276355017391382520626302675908790834387511594295142010248464336971382788741778727279898366874432348727682774) (brN (Nat.ble i 2) 275718657185066261703973849503989048941712975904782959311149318526925025943807878125155147750554187067217164237595359412037953674912037597385944340842821459492908995209834215582304619661173576445362386456634740493299052400821182882714329452388972480276286784572984305318 4767096607803598219564458043259721644924405267343852509537323796939611872109155711393087217094649109977523025777844678415746698980911105176194106344227609422520623640690158571805275072390749562723711037511392933907439682347540044724855681858920538367273626324)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 48668439329434019772211082250672622472189886580618409462594106932918534382959002330322132311195076127662252005531643132989555989539522521246847849792949654585529470205026701158028261329260982932789693173683133277757332732562318021734054894415826274 660912413384742216188645725894199777716157935882806656252454070158601315434587279230058147816351826910162793613311890379678692797855004604209470481046408530018460914961921636039538546555024582782280833807408135171480898559497044195440713) 8083086280386257437528037672110312572710899848201783399251939729281192689446265480246108605888022177500528102596505541972767886998375335805686195648693293362665878313858624346047571275798603994419660291774996007665019415024318)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 99736907734928526530565501255306000450640309196381486121347232265304612887168053687758292412196351794053451741234242683007793121289539242310336016048014868122014313911142975708779203632051341724478851808145562233182 2105359687674623829761032898210322480728272419905775893755075774967530751231809553312895345591134572977717217585397437582353111580800116527911250357016060515752344237620493940315477630881714152525146574821) (brN (Nat.ble i 9) 40928424516241235888400846037443444209346198735593387121071442102084247236830284385958708435890420696953245451534255026974587805957935265832533775073536677182449558544162561044076696728328078476 524999021254595842827658264488114575533715492066782784775745851423906001079079332257906943689236583477441006206484291585868465050549036457618566034091046444628715521759899928043034863)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 6275738595308424887059966045303076665413241047536648779623509328741693698599328872746422830304130956324300305730044006616494577697926880894473791681292735006139683672324169 58219838936121371769834683863487619486181915333925154546926425561072609266811714922292216550299262083875631787190523484524002879334303867196605108728691578306790) 662520762437645084796334883444912540151567591608552369237014791160391681260571401923530452210903655387894894820378124994386662463934055896858903843787))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 19338612614161895030358702998825180716464052107678757869641574742932619276258167978887355699426791909358061470953903062545784592715995838537 281413851395509773725042803545150392404525367713049605221626912577377796351475524408849824968300409227348594445413663380106803273) (brN (Nat.ble i 16) 4095110509595684906890423787192418129482035404552146868396476385203681949518439424120149123603192990810910042570520649 59591700986430586008506707544328210198466482754915295931226521282277564016380921007951097615342485235464265)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 540928724286944598325764860358003069553654349229675443005009678347812593386993701567893033882059 18516063110775790202877214773920269563957962725411821887648842219489458612398402184282) 93557508177792205271633865646797863130378929391670572508224476066650894731)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 3893063262392784622587612282785313303868489511533275923559092430 21050218089276661181905507145849161585287249998531490) 565857033801712654953114522847686169622601) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 9475731972579224419163351798388 121096974135779561499) 2632445739)))) (Nat.sub j i)
private def q3C4Opp_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q3C4Opp_qB0 i j) (q3C4Opp_qB1 i j)) (q3C4Opp_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q3C4Opp_qB3 i j) (q3C4Opp_qB4 i j)) (q3C4Opp_qB5 i j)))
private def q3C4Opp_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 25701 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 19719 25270 20799 23940 28525 27695 23499 23465 23335 23476 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 2) (Vec27N.mk 20360 21707 20731 20955 21629 28020 23414 23448 23393 23419 23398 23400 23401 23419 23411 23401 23410 23396 23460 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 19719 25270 20799 30107 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 25402 29253 17288 25131 24629 24428 23366 23390 23410 23407 23423 23422 23489 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 24623 27201 30494 20071 25388 23438 23367 23384 23388 23414 23406 23380 23409 23405 23393 23413 23421 23423 23394 23405 23408 23462 23406 23406 23406 23406 23406)) (Vec27N.mk 20360 21707 20731 24807 24433 18171 23603 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 24623 27201 30494 24675 19967 22148 23227 23366 23450 23370 23420 23400 23409 23408 23385 23470 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 28069 19046 29134 21379 21973 22204 23321 23386 23436 23393 23406 23392 23393 23397 23405 23419 23414 23418 23399 23408 23415 23415 23412 23413 23459 23406 23406)) (brV (Nat.ble i 9) (Vec27N.mk 19719 30834 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 25402 28577 22680 28166 23810 28603 23202 23419 23410 23407 23493 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 24623 18862 20109 27594 26318 18700 23540 23410 23388 23414 23404 23419 23404 23404 23430 23388 23398 23423 23394 23462 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 25402 28577 22680 27417 29219 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 19905 22831 23676 23034 23140 23186 23478 23421 23391 23409 23396 23406 23398 23452 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 24953 24717 26787 25810 19491 16734 23347 23334 23470 23358 23413 23426 23408 23404 23394 23424 23399 23398 23397 23400 23413 23399 23460 23406 23406 23406 23406) (Vec27N.mk 24623 18862 20109 22955 23138 30327 23332 23497 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 16) (Vec27N.mk 24953 24717 26787 16334 24019 27310 23366 23404 23394 23423 23401 23387 23407 23407 23399 23398 23464 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23909 22068 18627 22330 22643 22769 23461 23398 23423 23403 23405 23426 23413 23401 23407 23392 23402 23400 23415 23408 23412 23398 23403 23402 23408 23454 23406))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 20360 25182 29517 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 24623 23015 20147 26453 21170 16015 23463 23342 23450 23370 23410 23475 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 28069 18473 23866 20124 22690 18548 23464 23367 23436 23393 23391 23420 23407 23397 23416 23399 23410 23418 23399 23415 23460 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 24623 23015 20147 17210 23411 28932 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 24953 16168 18802 25081 24590 24399 23464 23455 23394 23423 23402 23402 23402 23407 23468 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 23909 23777 25935 22804 21709 27527 23275 23426 23423 23403 23416 23390 23406 23402 23397 23421 23403 23400 23415 23398 23408 23408 23403 23455 23406 23406 23406)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 28069 18473 23866 19489 19026 23997 23307 23388 23489 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23909 23777 25935 24698 25593 19692 23464 23387 23399 23415 23405 23403 23406 23397 23407 23403 23406 23460 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 20686 25389 22479 24692 24316 24168 23432 23419 23387 23420 23404 23403 23405 23410 23408 23403 23407 23405 23406 23402 23404 23402 23408 23408 23404 23408 23450)))))
private def q3C4Opp_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 37829 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 8633 12896 23226 24286 23439 23395 23420 23404 23406 23469 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 2) (Vec27N.mk 17686 34336 21691 10200 23432 23415 23427 23427 23406 23410 23406 23394 23423 23413 23402 23409 23404 23402 23456 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 20748 12665 26157 37531 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 14092 29853 24079 12489 23453 23397 23443 23424 23406 23414 23406 23399 23466 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 15737 22461 33069 23130 23510 23346 23479 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 7088 21848 27689 28738 23470 23382 23422 23390 23406 23424 23406 23417 23416 23408 23393 23454 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 12362 13712 24488 34008 23423 23403 23394 23386 23406 23422 23406 23421 23395 23400 23389 23412 23414 23405 23404 23402 23397 23454 23406 23406 23406 23406 23406)) (brV (Nat.ble i 9) (Vec27N.mk 21402 41448 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23762 19400 21386 21614 23394 23416 23414 23385 23201 23356 37260 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 38223 17710 29878 29378 23417 23362 23406 23409 23406 23391 23406 23403 23395 23406 23428 23401 23390 23418 23405 23454 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 11078 33894 31100 26297 23510 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 18488 38805 28890 17231 23471 23385 23434 23427 23406 23402 23406 23404 23418 23461 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 25537 30104 19391 7158 23401 23425 23423 23467 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 16) (Vec27N.mk 10659 23792 10505 22746 23323 23484 23362 23388 23406 23421 23406 23414 23404 23397 23366 23410 23463 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 12219 13442 14638 28717 23346 23450 23375 23383 23406 23425 23406 23415 23394 23391 23378 23408 23425 23402 23403 23401 23392 23410 23455 23406 23406 23406 23406))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 33733 37138 29264 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 17504 21536 29163 39470 23437 23382 23390 23373 23407 23404 23406 23466 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 31356 37349 30488 18743 23457 23378 23430 23426 23406 23388 23406 23400 23414 23421 23422 23400 23388 23413 23408 23413 23456 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 23931 33572 12982 12579 23329 23495 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 38202 15441 26899 17495 23425 23365 23429 23432 23406 23393 23406 23387 23400 23406 23472 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 22383 20989 18589 26190 23354 23356 23406 23385 36813 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 38158 19999 27115 32708 23389 23392 23385 23392 23406 23387 23406 23411 23388 23405 23420 23404 23402 23454 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 18025 40049 28150 22367 23451 23394 23418 23405 23406 23400 23406 23415 23422 23418 23397 23410 23403 23403 23410 23409 23416 23404 23400 23456 23406 23406 23406)))))
private def q3C4Opp_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 37701 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 22519 12583 24219 15518 28256 23406 23406 23457 23424 23483 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 2) (Vec27N.mk 15622 23181 22677 23193 11443 23406 23406 23328 23369 23345 23431 23431 23421 23349 23403 23414 23404 23379 23459 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 26713 27606 22548 36636 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 11322 25965 22932 29722 22828 20042 23406 23394 23418 23387 23418 23416 23459 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 21702 22587 22071 23125 24180 23325 34436 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 11333 26453 22940 29365 22608 19808 23406 23395 23417 23390 23421 23406 23427 23392 23403 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 28187 27843 24363 15458 29461 31219 23406 23410 23426 23433 23397 23401 23385 23434 23409 23392 23405 23420 23400 23397 23460 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 9) (Vec27N.mk 26713 37313 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 11322 30217 23364 23931 22824 26770 23406 23358 23418 23387 23462 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 18822 28167 23530 26907 29062 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 34574 21764 24020 22241 32076 23406 23406 23470 23427 23449 23378 23386 23387 23474 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 28656 15053 22976 30188 24604 15700 23406 23488 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 16) (Vec27N.mk 34167 16167 23820 17448 23767 23994 23406 23439 23398 23429 23395 23400 23392 23413 23415 23398 23453 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 21702 22974 34569 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 11333 30024 23315 24502 22604 27003 23406 23357 23417 23390 23429 23460 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 28187 17127 23286 30056 29469 15593 23406 23494 23426 23433 23383 23385 23406 23429 23405 23409 23408 23420 23400 23461 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 28656 27362 24192 13421 24596 31113 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 34167 15526 23753 18321 23767 22819 23406 23446 23398 23429 23389 23395 23400 23412 23453 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 14523 28555 23474 27188 28457 23406 23406 23414 23469 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 33141 26359 23871 25602 33194 23406 23406 23466 23438 23449 23381 23386 23389 23452 23410 23400 23409 23466 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 33008 27170 23814 26194 32894 23406 23406 23458 23437 23443 23382 23385 23391 23452 23406 23398 23406 23428 23393 23414 23416 23457 23406 23406 23406 23406 23406)))))
private def q3C4Opp_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 32141 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 30403 26194 20432 26323 34280 27763 23534 23340 23385 23528 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 2) (Vec27N.mk 18389 22845 14470 22297 18329 14525 23163 23503 23385 23176 23491 23466 23385 23465 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23285 22251 22764 35140 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 24388 21417 23387 24271 24596 9117 23156 23518 23396 23276 23435 23485 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 10425 22357 25520 21733 17643 24530 23401 23412 23416 23350 23428 23410 23408 23415 23412 23416 23453 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 10246 23178 26501 22497 20789 27974 23508 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 11242 23858 22630 21923 19001 29807 23491 23367 23410 23385 23420 23396 23407 23412 23417 23404 23415 23412 23396 23455 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 9) (Vec27N.mk 23285 35214 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 24388 24461 12290 20900 14897 26051 23335 23425 23396 23276 23490 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 10425 21732 27801 22426 19637 21050 23369 23433 23416 23350 23417 23425 23408 23415 23455 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 31171 26050 15661 25904 32230 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 15262 21506 33412 21854 18410 27134 23504 23374 23439 23481 23365 23377 23461 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 16949 21118 33821 21448 16896 26524 23483 23389 23443 23482 23365 23377 23427 23399 23408 23412 23407 23454 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 32627 21401 27503 24230 24997 13293 23259 23499 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 16) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 29289 25964 10555 23328 23422 25648 23368 23407 23372 23322 23455 23419 23388 23414 23405 23395 23409 23403 23404 23406 23456 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 10246 22357 29495 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 11242 21930 29658 24057 25143 19083 23376 23426 23410 23385 23401 23423 23407 23412 23416 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 32627 24198 17304 21132 16084 28855 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 29289 23777 18529 25750 30390 13481 23241 23474 23372 23322 23435 23448 23388 23414 23406 23406 23405 23402 23458 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 18010 20599 31245 20734 13926 23087 23390 23426 23471 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 33958 25129 24955 25394 31151 28941 23561 23338 23402 23570 23353 23369 23413 23384 23394 23404 23396 23410 23401 23404 23401 23454 23406 23406 23406 23406 23406)))))
private def q3C4Opp_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 47967 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 8385 16039 41252 25591 23321 23581 23519 23336 23481 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 2) (Vec27N.mk 29167 10129 38324 36487 23290 23633 23538 23339 23466 23404 23450 23378 23405 23393 23386 23392 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 34765 20269 8508 38975 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 7148 34148 17903 9507 23492 23255 23323 23444 23364 23409 23363 23468 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 27284 37780 38071 17756 23352 23470 23493 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 4566 32110 15153 13190 23490 23271 23333 23437 23370 23406 23368 23432 23410 23416 23460 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 13584 9650 23936 41216 23343 23589 23488 23352 23456 23411 23448 23389 23411 23393 23395 23393 23412 23402 23406 23454 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 9) (Vec27N.mk 30595 46891 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 16702 4519 10826 29985 23453 23374 23358 23415 23394 23455 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 45552 24990 33568 26047 23339 23482 23465 23386 23426 23398 23423 23390 23396 23402 23394 23406 23416 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 0 19562 17324 25307 23470 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 1304 19361 29795 15821 23416 23410 23411 23398 23398 23405 23386 23412 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 43287 10345 29520 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 34799 38764 26046 38589 23313 23557 23502 23364 23450 23395 23486 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 730 19397 25853 15223 23441 23369 23387 23407 23395 23409 23381 23414 23414 23412 23408 23403 23410 23401 23457 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 17049 11329 21147 31475 23391 23490 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 19245 15765 21365 3821 23507 23204 23295 23462 23353 23416 23345 23424 23408 23463 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 43153 31341 11307 25383 23448 23311 23348 23478 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 34496 38813 15232 10140 23488 23206 23306 23466 23357 23407 23368 23426 23402 23415 23419 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 10150 27057 15375 37269 23383 23491 23441 23382 23430 23407 23436 23405 23410 23395 23408 23398 23403 23401 23408 23418 23459 23406 23406 23406 23406 23406 23406)))))
private def q3C4Opp_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 29552 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 13800 33695 24236 34928 23681 23553 23390 23330 23478 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 2) (Vec27N.mk 25868 34344 30573 23199 23299 23391 23425 23429 23411 23395 23420 23393 23402 23401 23398 23403 23458 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 26294 40816 24261 27824 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 26228 26635 6400 18497 23345 23337 23396 23428 23380 23423 23387 23469 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 6252 23259 23424 17291 23390 23329 23472 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 7396 14879 22135 24403 23583 23432 23405 23360 23422 23397 23407 23401 23413 23409 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 28719 21645 29936 28972 23471 23476 23390 23390 23423 23407 23416 23382 23399 23406 23409 23404 23407 23398 23454 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 9) (Vec27N.mk 14602 39349 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 40383 25882 20591 28828 23408 23473 23373 23408 23407 23465 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 9355 12458 19756 22369 23561 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 14095 9377 24684 16584 23375 23328 23428 23419 23397 23394 23403 23408 23456 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 24825 9827 35460 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 25186 39196 31080 27912 23389 23449 23416 23402 23425 23400 23460 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 20300 7919 16953 17039 23389 23340 23402 23419 23382 23409 23386 23419 23410 23412 23409 23409 23402 23453 23406 23406 23406 23406 23406 23406 23406 23406 23406))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 33429 35455 27924 31507 23440 23516 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 26692 8052 16893 16870 23334 23340 23402 23428 23377 23414 23386 23418 23414 23457 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 36456 28918 27713 19378 23180 23340 23426 23488 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406) (Vec27N.mk 37373 20397 18048 24563 23371 23421 23375 23417 23396 23430 23396 23415 23399 23412 23399 23456 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406 23406)) (Vec27N.mk 26159 38817 22302 30473 23477 23486 23389 23381 23428 23417 23411 23403 23398 23398 23408 23412 23407 23404 23408 23454 23406 23406 23406 23406 23406 23406 23406)))))
private def q3C4Opp_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q3C4Opp_uB0 i) (q3C4Opp_uB1 i)) (q3C4Opp_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q3C4Opp_uB3 i) (q3C4Opp_uB4 i)) (q3C4Opp_uB5 i)))

private def q3C4OppCert : Flag5Cert where
  q := 3
  kind := Obj5Kind.c4opp
  S := 6000000
  sm := 3
  alphaPos := 0
  alphaNeg := 0
  betaPos := 0
  betaNeg := 1200
  yOff := 589494800
  qOff := 1743681609
  uOff := 23406
  y729N := q3C4Opp_y729N
  QTabRaw := q3C4Opp_QTabRaw
  UN := q3C4Opp_UN
  Mdiag := fun b => match b.1 with
    | 0 => 243565371 | 1 => 988635324 | 2 => 613064259
    | 3 => 634121898 | 4 => 1809728163 | _ => 995133597

private def q3C4Opp_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 243565371 | 1 => 988635324 | 2 => 613064259
  | 3 => 634121898 | 4 => 1809728163 | _ => 995133597

private theorem q3C4Opp_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3C4OppCert.y729N (perm4_12N c)) (q3C4OppCert.y729N c)) = true := by decide +kernel

private theorem q3C4Opp_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3C4OppCert.y729N (perm4_23N c)) (q3C4OppCert.y729N c)) = true := by decide +kernel

private theorem q3C4Opp_y12 (c : Fin 729) : q3C4OppCert.y729N (perm4_12N c.1) = q3C4OppCert.y729N c.1 := by
  have h := allRange2_spec q3C4Opp_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3C4Opp_y23 (c : Fin 729) : q3C4OppCert.y729N (perm4_23N c.1) = q3C4OppCert.y729N c.1 := by
  have h := allRange2_spec q3C4Opp_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3C4Opp_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q3C4OppCert.UN b i
        let uj := q3C4OppCert.UN b j
        Nat.beq
          (Nat.add (q3C4OppCert.QTabRaw b i j)
            (Nat.mul q3C4OppCert.sm (Nat.mul q3C4OppCert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q3C4OppCert.qOff
            (Nat.mul q3C4OppCert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q3C4OppCert.uOff q3C4OppCert.uOff)))))) = true := by decide +kernel

private theorem q3C4Opp_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q3C4OppCert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q3C4OppCert.sm (Nat.mul q3C4OppCert.uOff (Nat.add (sum27N (q3C4OppCert.UN b.1 i.1)) (sum27N (q3C4OppCert.UN b.1 j.1))))) =
      Nat.add q3C4OppCert.qOff
        (Nat.mul q3C4OppCert.sm (Nat.add (dot27N (q3C4OppCert.UN b.1 i.1) (q3C4OppCert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q3C4OppCert.uOff q3C4OppCert.uOff)))) := by
  have h := allRange3_spec q3C4Opp_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q3C4Opp_Q_spec (b : Fin 6) (i j : Fin 27) :
    q3C4OppCert.QTab b i j = (q3C4OppCert.sm : ℤ) * dot27Z (q3C4OppCert.U b i) (q3C4OppCert.U b j) :=
  q3C4OppCert.Q_spec_of_nat q3C4Opp_QN_spec b i j

private theorem q3C4Opp_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q3C4OppCert.QTabRaw b i i) (Nat.add q3C4OppCert.qOff (q3C4Opp_MdiagN b))) = true := by decide +kernel

private theorem q3C4Opp_diag_spec (b : Fin 6) (i : Fin 27) :
    q3C4OppCert.QTab b i i ≤ q3C4OppCert.Mdiag b :=
  q3C4OppCert.diag_of_nat b i (q3C4Opp_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q3C4Opp_diagN_all b.1 i.1 b.2 i.2)

private theorem q3C4Opp_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3C4OppCert.y729N c4.1) (Nat.mul q3C4OppCert.q (outDeg0C4N c4.1))) (Nat.mul q3C4OppCert.yOff 5))
          (Nat.add 362944800 (Nat.add (Nat.mul (q3C4OppCert.y729N c4.1) 5) (Nat.mul q3C4OppCert.yOff (Nat.mul q3C4OppCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3C4Opp_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -362944800 ≤ q3C4OppCert.y729 c4 * (3 + 4 - 2 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3C4Opp_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3C4OppCert.lin_of_nat 5 362944800 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(362944800 : ℤ) ≤ q3C4OppCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (3 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q3C4Opp_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3C4OppCert.y729N c4.1) (Nat.mul q3C4OppCert.q (outDeg0C4N c4.1))) (Nat.mul q3C4OppCert.yOff 4))
          (Nat.add 725888800 (Nat.add (Nat.mul (q3C4OppCert.y729N c4.1) 4) (Nat.mul q3C4OppCert.yOff (Nat.mul q3C4OppCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3C4Opp_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -725888800 ≤ q3C4OppCert.y729 c4 * (3 + 4 - 3 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3C4Opp_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3C4OppCert.lin_of_nat 4 725888800 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(725888800 : ℤ) ≤ q3C4OppCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((4 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((4 : ℕ) : ℤ) = (3 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q3C4Opp_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 316 with
      | false => true
      | true => fastSlackNonneg q3C4OppCert (canon5G5_3 ⟨idx % 317, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q3C4Opp_canon_fast (i : Fin 317) :
    fastSlackNonneg q3C4OppCert (canon5G5_3 i) = true := by
  have hchk := allRange2_spec q3C4Opp_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 316 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 317, Nat.mod_lt _ (by omega)⟩ : Fin 317) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q3C4Opp_canon_spec (i : Fin 317) :
    0 ≤ symmSlackG5 q3C4OppCert (canon5G5_3 i) :=
  symmSlackG5_nonneg_of_fast q3C4OppCert (by decide) q3C4Opp_y12 q3C4Opp_y23 (q3C4Opp_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS `C_4` opposite-cover cap (`cert_flag5_q3_c4opp.json`, `|V| = 3*(s-1) + 2`):
`20 * totalC4OppCov ≤ (|V| - 4) * totalC4 + (470599651/50000000) * |V|*(|V|-1)*(|V|-2)*(|V|-3)` (universal `≤ 5%`!). -/
theorem flag5_q3_c4opp {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (20 : ℝ) * (totalC4OppCov D V : ℝ) ≤
      ((V.card : ℝ) - 4) * (totalC4 D V : ℝ) +
        ((470599651 : ℝ) / 50000000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(362944800 : ℤ) ≤ q3C4OppCert.y729 c4 * ((3 : ℤ) + 4 - (2 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3C4Opp_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3C4OppCert (by decide) hn free reg hord 2400 362944800
    (fun b => by fin_cases b <;> decide) q3C4Opp_Q_spec q3C4Opp_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3C4OppCert free q3C4Opp_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .c4opp 3 (6000000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_c4opp (by omega) hn free] at hm
  have hA : q3C4OppCert.alphaS = (0 : ℤ) := by decide
  have hMsum : (q3C4OppCert.Mdiag 0 + q3C4OppCert.Mdiag 1 + q3C4OppCert.Mdiag 2 + q3C4OppCert.Mdiag 3 +
      q3C4OppCert.Mdiag 4 + q3C4OppCert.Mdiag 5 + 2400 + 362944800 : ℤ) = (5647195812 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : -(((5647195812 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) ≤
      100 * (6000000 : ℝ) * ((V.card : ℝ) - 4) * (totalC4 D V : ℝ) - 2000 * (6000000 : ℝ) * (totalC4OppCov D V : ℝ) := by
    have hcast : (((0 : ℤ) * fall5 V.card - (5647195812 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((100 * (6000000 : ℤ) * ((V.card : ℤ) - 4) * (totalC4 D V : ℤ) -
          2000 * (6000000 : ℤ) * (totalC4OppCov D V : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm
    unfold fall5 fall4 at hcast; push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (100 * (6000000 : ℝ)) := by norm_num
  have hdiff :
      (((V.card : ℝ) - 4) * (totalC4 D V : ℝ) +
        ((470599651 : ℝ) / 50000000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) -
        (20 : ℝ) * (totalC4OppCov D V : ℝ)) * (100 * (6000000 : ℝ)) =
      (100 * (6000000 : ℝ) * ((V.card : ℝ) - 4) * (totalC4 D V : ℝ) - 2000 * (6000000 : ℝ) * (totalC4OppCov D V : ℝ)) -
      (-(((5647195812 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3)))) := by ring
  nlinarith

/-- Exact rational 5-vertex Flag Algebra SOS `C_4` opposite-cover cap (`cert_flag5_q3_c4opp.json`, `|V| = 3*(s-1) + 3`):
`20 * totalC4OppCov ≤ (|V| - 4) * totalC4 + (1502534653/150000000) * |V|*(|V|-1)*(|V|-2)*(|V|-3)` (universal `≤ 5%`!). -/
theorem flag5_q3_c4opp_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 3) :
    (20 : ℝ) * (totalC4OppCov D V : ℝ) ≤
      ((V.card : ℝ) - 4) * (totalC4 D V : ℝ) +
        ((1502534653 : ℝ) / 150000000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(725888800 : ℤ) ≤ q3C4OppCert.y729 c4 * ((3 : ℤ) + 4 - (3 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3C4Opp_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3C4OppCert (by decide) hn free reg hord 1200 725888800
    (fun b => by fin_cases b <;> decide) q3C4Opp_Q_spec q3C4Opp_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3C4OppCert free q3C4Opp_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .c4opp 3 (6000000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_c4opp (by omega) hn free] at hm
  have hA : q3C4OppCert.alphaS = (0 : ℤ) := by decide
  have hMsum : (q3C4OppCert.Mdiag 0 + q3C4OppCert.Mdiag 1 + q3C4OppCert.Mdiag 2 + q3C4OppCert.Mdiag 3 +
      q3C4OppCert.Mdiag 4 + q3C4OppCert.Mdiag 5 + 1200 + 725888800 : ℤ) = (6010138612 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : -(((6010138612 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) ≤
      100 * (6000000 : ℝ) * ((V.card : ℝ) - 4) * (totalC4 D V : ℝ) - 2000 * (6000000 : ℝ) * (totalC4OppCov D V : ℝ) := by
    have hcast : (((0 : ℤ) * fall5 V.card - (6010138612 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((100 * (6000000 : ℤ) * ((V.card : ℤ) - 4) * (totalC4 D V : ℤ) -
          2000 * (6000000 : ℤ) * (totalC4OppCov D V : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm
    unfold fall5 fall4 at hcast; push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (100 * (6000000 : ℝ)) := by norm_num
  have hdiff :
      (((V.card : ℝ) - 4) * (totalC4 D V : ℝ) +
        ((1502534653 : ℝ) / 150000000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) -
        (20 : ℝ) * (totalC4OppCov D V : ℝ)) * (100 * (6000000 : ℝ)) =
      (100 * (6000000 : ℝ) * ((V.card : ℝ) - 4) * (totalC4 D V : ℝ) - 2000 * (6000000 : ℝ) * (totalC4OppCov D V : ℝ)) -
      (-(((6010138612 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3)))) := by ring
  nlinarith

-- Certificate `q3P2Bad` (`cert_flag5_q3_p2bad.json`, q=3, S=1500000, sm=3, M=10)
private def q3P2Bad_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 24652649225844189894980752907553289670120044441996459341227710275725247862950739594765425845161238028597006877677439882311230946729197616274518716514590423104735127317683699506039732027431894389469679394777356620211758829796035459030529436731046395545435384627096813385018509111131254749800 26267688995722877401308042020776973141499197486139919648527204294698773034829878304378221125922156853179606759167598706171609360626854042442990641724418533707274493829181506178282682676798632935408059616527541884537845170356932644540170188385279294909697268058040961531878772760974180323200) (brN (Nat.ble hi 2) 26267688995787028417536959130247322739240173161122180009497697992354494176677278830366935904450783010601090854750783822862279901826819580237759535653649664104707561842899470792286213726568462401158851856135434997043147017788196384213095271938149035021250613493444995869175970197899821027200 26267688995722877401308042020776969589380145303007794527943388885638679471316151616935983687559459896109090971000091705976144216539707123217972024975971868468105684051632970976705742637166823337255482114836371498192166827445961532708293834289433466588968269822370047083049589620130168803200)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 57171850242554353557512935856578835499139161752954412776219279586192834750304820611427124025075239247363613716010766665311155584252218704105107409228509955418708382456949581195440990722276875301562416683050995797962566380706481945094927818499091034242090352283044954994258726412218106396900 37893837756099644416350351050399545348218162998912783768120258928808926375073383582424650332836076314535746868501228328344772510483859252409551554940983099703524227064175631429386834034814816291943912745944239725929282280306352234893776032604409818366934378142687749961758128593655220245800) 26267688995787028417536959130247332771627208952391558424361781484148752141019946344315799091775969459256691458322118941792100102605354990159542167467872723860995383051136770179604853948283413315263154329322675340989836400208776930989216211659599279952221410885655668381938662700360122339200)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 37893837756099644416350351050399604213337249188929036981060819900964806416008050286830182140656370304107012523108785860583605681217297039671117660402112832550473091874601034444990455361409655536710464870418118941573553768235281380875645190083924405087449456586877959650922155328988956693800 44081628779937353584357140118796364902697583547991158543929560467949110815641031414271394338902568183166507321052363655267646440868245172373281878691779141125890817732159884401964562607987935089480849047349986724953819557420477223495571957968564096308111477845440736427077491292888496969300) (brN (Nat.ble hi 9) 26267688995770254009585618400356458982804466718099941876622049207510240206805949766012674628080341471328861560289524350569511454501678712843078807538457124591117975944763854997273374028291763522838725407277663357049250991902279872710361612040803526256116893404837309321690467574628990947200 37893837756099644416352341007753149818113994491706147715598967407694209530483137126400573147631424953122010871464594006058198874958560077125805075462873715847129862701295037671410508323218321079632011309789469034329456863243274533328264104154670630895911987393422722653363467054500726805800)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 57171850242782594545656821667316196568685672530407175292633129980340582700772503375261036326766829868823386719697799579329202493231556623149788814398015992621466204803516805219203189789435057431056339554028937711919229157140357229387000777168265502015709532744538708745561241008990945820900 44081628779904831773016048140948355821937741530457390248537743756755749579030105339585728162569165180435406790447503609977071283324402200432486872557006515049509228566526510436397132272867060936423465962466422686761497319935415123659418716682999596678619669441823191100387064615737621321300) 34745544145181838088083013843776951966084112140295452368382734002747114400081007033434378646091242246167919834887930540778262512922962321376643635176164288850076253783507807805727659542982340619632003150799777561465303606757287506513629227209423405810386341704155458124136586650281913980200))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 34745544145181838088083795565732519213630423381179713559737195303460264973711914791655473055433385230752324913092503765276961888972945146050038000346567061968315651566871207910703210749487792126128878127223106992006637437320026731761585561711145665894603913180139447228261761859367808636200 37893837756377627081738784581316441083507768301401617309579214015351683400183676900130270853868531210288301397064641720274825124848780295818330900904980000778047513190387050100870018750385597728507081925707948408549292891303140021570512902135118240186922451345832058813350224847681538069800) (brN (Nat.ble hi 16) 16955768385762647691137238890066131165744516351268524648270549809320643899283321736514330136862845084249156337702256525314963154193814655726163626870880122563800288982592954093565591774677146856582578083290933374516860841341563735958752896552780374712121740323422372966810474260524462598500 34745544145585554851879949685204289060121822393410666410795178815985858145407851466722205480940518230544553294154896360464439441910167997957979936686346989009220513645687805606414788557589931899939166325210737225340643282286279470798907896584846085135273147358186609241215100781681520252200)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 26267688995770254009585618400356472567310554692501445425161246114845669786034097621497625706587463171930273301003482169200890444503864748412572244203898043602167803553091100645974236883681345442611368550998138781801967480932889029830557581988798128333229209736099821718552451783089962979200 44081628779904831773016048140948362708699168677808556169349773096434826684482073157402760656230070171208038641421051371069170936846359911274126018106741949861083918514786438441439948156125313824097239074891266265061930872860926026842878155601703901076526717598023287923635870148014504777300) 37893837756377627081738784581316441083507767860020736947566068985345306441565162127235430044539297906079797878778119636899523531592438545080093813876984791933967954327507689787103001548838245482379520805197008356947011867271098120698144482427872947162164563783174619105047150999961520149800)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 37893837756099644416352341007753208683233081123103281304114085720507605443777425651442287371483564880044984400370355144504070922903409322789692434354586205728562354331931986239622597338271082659716119847532852830730170313988524613245933612284988393909647129980346232785268436299453745173800 34745544145181838088083013843777037456434185478883080695597885653570754351847121075384086283201398382471549425013771759650027553346105477265642471682318028334932480789390789631536079765251215928050111397732508544888834088592542080469742470903857226537868019485292491437360618906651012732200) 16955768385762647691137238890066131165744516351268524648270549809320643899283321736514330136862845084249156337702256525314963154193814655726163626870880122563800288982592954093565591774677146856582578083290933374516860841341563735958752896552780374712121740323422372966810474260524462598500) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 57171850242782594545656821667316244900594891640988639651315480645355280605134020515053811271027060838328004774090867613477543870502919807579775265617675016765242513091008097448522202589352529487878223213383505863386774526930269275899629314679044960347677288095075743402479705191703478812900 34745544145181838088083795565732604703980496472344936025525240665031895424761634513892413500798582903417903996623233138553540516791782440429737017150813065509541231603960696959668492727899449872089673990548911076074804173985671702095704102930313150169024702176619612353341006571266453116200) 34745544145585554851879949685204289060121822145988260553400715529520697417574035201539594407482574680341771914838777310248210028807893303914246249956491286422088539088600741695990662699919796937608160348106121614591161883632994524558946547274503178276615389887663761151784777477534854780200)))) lo
private def q3P2Bad_y729N (c : Nat) : Nat := q3P2Bad_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q3P2Bad_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 62743721767901513506709451058606433045278947912631197448159839813789239385467865877038491285756250083721091604248729926985814179902589189220919295445293057469177868728569961109786743572825866068900458788445747290295684760008681407820261661667426267951744212943166411998385330928216855990043 1078966029513938433863604364002380713895478345676498238307231564569068325654203756229879511676549511080187490984714409569198545243570460108664606658987883093398862975508553104050673827070511783640657964868685431727317365907157243735042408625726606379132571992928381033126473964453) (brN (Nat.ble i 2) 13110787916670206736148623812971172501414863280805563361303298475357876908163564843572746490058718205620107954274644158858014254193526234743735663948109250804768723792914803937959598780300383878573208717802701578004148346365215232902929312558789297879283675349054652667 228480196372515445015631728654151360990646276441684994143977207725638866436232142606598613860147961322628394456492623636485252367020564037036231629647597968867454584327091874372769162860367158185697139879832272728810833432579527351380978245612465220525174748)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 4039757469774749992338835994187032496304586431906567505472557791970372778812774644588696626235349676252927135658682791092738249669938022491833332019920982408940206973275551482551441313106691038403987041759847116759424201436391966031801548536372121 46688876211455845444750886178282058511580858709599048002881147690299314675056113171126576155112475954285001622741740286356336092791601712854307742552257216477025727505114158840114524196925771385088901581302988595280315595904445053506113) 587908145894794425266556404731485653799222296288524895886883867589022405206001084087958066057923280669564897340458390737377078123795491014929594206380437966168355900561575533482606604973180771210640907407239423960198511594165)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 9887119624420545399599515748401278546800290398663181684674787741189117287562593764024921751930700413782763624793675080643435520207303744849598123891644984969578155727486234579905536582772410546761894778102998466778 153777391266871128720883689416627031542743959815970572175905032370734638757486712476239426437062953903525091945300813181877913919011478438251877475022162294420342274117809285726295929088422461985029899391) (brN (Nat.ble i 9) 2169543829348756891712705198475185160267540199667906822779598188668471345190933086620223092524610177723265281174847730154210143250638335515570052259990315615952304532076333790508005007898650350 38359942096891060095270300428550704231119399653223918579878892793255234474646514744780294757935568558751043316872371961190934215000679588168125720198659372844211337323684590382568539)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 443327788156799725282328618697478647918332156774749476235533420638659483103354307783122216591480958399609247478008041425222871460909228183854907277944860795193008954367944 8122914917912724564425522694925067223011539102108315534510309550199528999238534372953720821031499658105189049966268541946909952975745647782276181527336984329316) 86476798890947204600686679430703457101588665727444229020829996914716974762623016314698801136303589719111005400288314807448837037669878439427323200980))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 1230566030761506943935963587684104438364939070967149858400808081448253904183430973149789651463217283884267067630895970295372085073027887587 19879873530145463558206476269818741928674838511480926999156934167433749750299356839597230594683020566229926817567280958037127078) (brN (Nat.ble i 16) 260577518742766580090708485185264634850645057413238009680672937385621000804500332692667226824800481653378235159363386 5156065736181621671769983787096817812766567890818831233063501088058410623164434609965052038393629753573129)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 53009630058830103989307010776148801921974922308398715561145757821412137389527753638724787509661 891482549639387368974177644137325226553042614847840997610728538282728058623294534682) 13865344392986607734687994776986299581796323382367735569385174677404531631)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 188777016621712510778340479962792794271806606058856925618597675 2474313418640319342584594454796085183280468275591766) 48959855225290354661352107088456930914598) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 621740003992555675247830903056 10367781878513621475) 159995697)))) (Nat.sub j i)
private def q3P2Bad_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 31519494652692486119376298201851459072539366527046553999131338458399909151323613595224684499285079476218148551952768246714919105198095583404607035019780158310026615739126904236564873379053702198857314274232608226305018219400931870769532683876946307552672040762449052560261463834363003742402 1409395366932077026019661919381903574887333432787254828845097228723027070999374768471248958320343210116368547396248045345112967218259454966159130693340783362996376832255621290623142207137306611689187471585952826391480309641946462112535919598257917818080829434226048444299724347787) (brN (Nat.ble i 2) 15232363197932833635636919034707455824653409248734350704883264274555406653820660631524118655641795889489075960393432222983495756421888484318447985100395319123303734203914360060711697381581001342321348454429206346217085210861806606858713278307042744572555154780615931117 269116481282786987140543693784385227098385050398444417248525164172557159034970791457364767657168834052541682507484351908754856189328465597438292011524585932433795624186649961299489755367699592368802684735051255634530565178831850076845999816680156531140407821)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 5250414907162777455105168216111084000309796389561706850650920421734661584173121555811579086391333734552759880631625948631747504653286696207173400515932900141062815324997966804474950985337735863052511164361609842863404951825097791730109031717063552 47329053408061129301287560517006977070471004757342366134469150406027501067405983058065937249065581584990583128952149028273419472502322613751528011021365748967648925415505530227977122949100002905083078075344467486812943111193874731718031) 796155105043328394923663314681739418164749365429353254998322940681586508268930563778936325978773481991833418045747799808406448372589048663749351822389282519163254093510665208489052281309084107481869424749580413130954349533170)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 16503474047497266997307245874234729449596774114448554194657255508585104396706184232755837958952739260054698017895790025651274513282766730589925653857211994330574253089577081890879186620464830028241497421463973063331 212421937179915466436469008353680258192205220103183781813621164076520531469434279152192828407880959156003920583548259993143369751556856935258612597622506751595125719369449388206217485956587361418036703800) (brN (Nat.ble i 9) 2351441595477924681830830281334366390291387984885558736159490417750382743980314358937461346094748582277258417095490203835796185361136915684697118861717815174081699781228081947762166782198904047 41067291408018401396024050184169327951973742760483825940594146143458593700868971726400868055728515501695012934281433176101368404387441824767088169219485762011353304567046010294323909)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 276139538828463868012115350666964885792173879144639313776873590920293697569567474939181939314975891817767389657681939479809496411618022009398898387136022963607281987034612 10889359921814479814512537952427578986753799747137830287148840059066141349687998650534914091096960969030643595797940740063526670483628375302867081553460930868449) 155466937312887935629764693265749269144320385635945767684327699529213192632993486967891443656512838966671814633329419066792611755060672499647286683083))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 1384870688940524960195651756718936459044433884771646580535518150948015001936788347923012755931967716178544589253637624044938222001355576719 15689794157612206002485423231490933709073289092451041539746330060904450252901122485361616203421609202292599676694798780062033770) (brN (Nat.ble i 16) 346346171741530595881085651733354573310998055437606336384108442549086278753592834547531367291009041906092989938730190 4155318148152242099584640320743624496990326138925519407937231824258344106707311397506551888658718704333947)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 42345525910813040573077682190185817690263130598977152663249198053178401417765673118576616742982 1201774902721354951922336278272649625463622114816586633507168965527509998628311195857) 15750774151247372533571167487514227130938116797962760375790941981477759438)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 235591517233112287383789632943088060857457417391911572225989592 1175320143751330715080968713706430749511892110725369) 40521977241994688704416088175876372518287) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 760407615898061177622959021136 11538288628545944604) 208202127)))) (Nat.sub j i)
private def q3P2Bad_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 72531563301257180724273787581292425113648496945698777486350970109826943833259571805162702070405694089229619956511454989283084866086556487088794382259002152732379743412189043958655340713770774881425696654752225986649903658724724748637880316813803752326505108327555861305539468806122065976699 1055475594922018058533118214037389900389058931990418646246334113669993875102590414931945003085856138192559623757742171311975805848247529535521263523280667732264546139165583487841418257101823493483874523616128258740747305039107071992554574500110965649647531809928799210139374673899) (brN (Nat.ble i 2) 15359077358989923273791094112178006347102296985516437798699744781594630819926803849392315379334520075022360145483954347992229789186013076282354674647554965068137904410343658996012421692292928470048756532455368577310083230364955180406830003828431012610000620646609018922 223505135480175253514226237161304160425979788700000572247343169092542792357855362740581624350979184894404868233625244492513274330266687292764413926936959860183446599371117760432387546353972093894256005926163346994768582606270812159687531630568512173005430763)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 3252443490911779819387643542038574985038756204965223050805445205211748057159629762977577588022309651149155694554113001796538657523625611361459407065686281461761485996015270138541969933222299359304598579718054071645161867457033914642551933747945481 47329053408061129301287560517006977070471004757342366134469150406027501067405983058065937249065581584990583128952149028273419472502322613751528011021365748967648925415505530227977122949100002905083078075344467486812943111193874731718031) 688728373032952794183621306976521403273669489969941294613369251689109675752202500852085900974133715280776714337875441244591194445126495174940326411471552986297304238767618229437752204090065830752181908979320250899952124910971)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 10022319307645677408837588368629820427821459455967928686381929704939269516499367605073977803864473914957817400134812846155866422062527547511970305938611085330090523441169774847603843030344938035295847081502852603982 145844932575577852898057639393553468662596457853837259094413226936798235761003199320437540412445399474650574849923740787323929478663058747640767533677517854275930170469190314281186626871080452532768694281) (brN (Nat.ble i 9) 2122308155477226149176523852432761849649886487534290917872671221272492888459451225157002815771136134324711213234178972858903563154661809410145600844522786913100257505848577973191389879441907739 30883791571278664488770120716538374671548585453690813283368103051217588976008056287006309636183220600066356122819203098634393476643846684065813368508468003704277234790359575439695938)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 449416232978928137880119581008600181264237484481439209634400123595992587054869901706642069243289305739346404417341043141919341335197229174178998990408691437182070385890703 6539866924561329979085426717193421111500930152179805114947118833399247017732421834663003214280182213896294402647326551352655130018651801623578090433612004548569) 95167589091016697489792416904204485687966191134855271863524489995777853270974121817651349000298101470634545723554026308930446365379357914805308579195))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 1384870688940524960195651756718936459044433884771646580535518150948015001936788347923012755931967716178544589253637624044938222001355576719 20152565411522913561317152067798931172348586524893739184658156193637174566200131158398025497617354035962401340255922750676361153) (brN (Nat.ble i 16) 293257747122335538894604451458098403024948961260461399797439647021258411427919400336778769458359533915825891850674149 4267462286295581181638908604805469791178223865014427836854223785429954067307516441176836729407705753671055)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 62099749430425889755699734157030904187969628619822147256552471450849466306790657707851448933755 903670159148279940995988172466947823540840942686129043542634990108178826064993280006) 13150228542951178113668798566806484381882910370487927753453233774443716590)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 191360086895864504548962173538246302044180735029773069959913529 2784648737866797188473971902098113945213460617977904) 40521977241994688704416088175876372518287) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 589672377711317512212788108667 8580902860016934870) 124870701)))) (Nat.sub j i)
private def q3P2Bad_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 72495982936525970519692316965472118180054880066579916450114221223330162573048533240550868115722669105484387073682271503165174089284315665537400680090511482189823009131944691069940568608423626348956283894337563284339166068520918799948070424302945150339148307162273277372935062947122491731931 1055367315674916561958004822868796158125079462544304404392819552680919294843733866081208898951456916981856505173056457340412150914273226464307344555208246849079122689263672634222803931219046185904963618551510957665173466823562112385039550044729116240247027811699645715853900297181) (brN (Nat.ble i 2) 15365874513375183356462787304291656555124155003774567712179871998909579595106381920053219630209905116816188023740046072876328315642863179035648902504759257953979919657465064859533321656596920663735735173492102050579777106624483351698337606151584470346617555306223022256 223506843074821369454112984841815624417954491319104383591974528813904477933897248903708964513876684578650777406174091018861785279949257788876514430665531039541915635348466480404173974225937411450696274239868107246339517116003572736709518346381370420295693595)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 3252508347770911795312555773144004363865697575458638566256862485928396654178677894475928418767064070348771086326536365947453599922941495301404723121363744200488009547688566324480937384631974053709266798607264073334169108544509139611855888102242886 47319559775088019961273286049132730751005493481556207565649971898830507104221830051381880797317711528903692393132463160351104827845212460028997454035241814878501775909997622302176627390635200081103843339192855510213207574445802160697829) 688653680070005867071622517293347347490919026294429833830225903547444680794231677136552023754752165862707705204919742845610952471964641660698716559240240500406485758919735475845267088159222311185763891336131396283679222052039)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 10022316899746551559417585769210147602624339778703015975965088752696606035929326038634257579893655424250416608088932716703729157527071877483690716493169791447832601825468274611015690666537060034929627857917806990735 145815681564293938910423590070481950933799959716826366768305696620702840356073082205344535976955871007457380874176640706932243034685616596702925710560034750294395337032233504042775775065861556855027579303) (brN (Nat.ble i 9) 2122320596853569666531682215745447972123031493470593741622223716574873640679648000156044646553617973059883240816498743840572555995185705342650943728291632285073742663817316007249038062942483583 30884575855981732291271427956536002732227479929684906373522498831724437254491951501142535221841607366731977893593325435487428256994392231895398133044469246917460657322138814444778893)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 449324131215726249563771167151936874476674333284208413887059932581976511746482376075270113797125728925471500085326492498075907885833107255182564914799015387454016046543348 6539736826925009105474857652021179518333068267513309506629482637000654712118847695364443630834280383671786221234557139562314675295190255459482935412074535777074) 95170124749568187066490212006769568805806120049070588698248522349160924323277812052552385564381957319778262891689242296620368348680309410584122406477))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 1384339933416997577331973553369120947695518573850836642705704597817206539070388832258226821229841693627515658406131115703652275912414376319 20156112454511702797771306478208671820300252209228719602848836479491960380330505148039583455054026571317966205045945827510236671) (brN (Nat.ble i 16) 293257775304846562631234370220359699120422732921658978039054634846191584285887454237389144088603162598531410793944463 4268201406161594965996537105230441567793715050665200460613718592315421244776359803085498717807155902986654)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 62092616323246064185891353231036023662380274393734839100690847446728971126376009094987025004520 903670289414380236931898022260151689813496030107812072042033417541089384857196385679) 13147527282669878265571457141678387063772078498096572090316175746501751743)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 191395289850933754417380236408805888299657429057739706934802579 2784649072377975452658683351866261057682493355939215) 40528680172720503508457767675640948767434) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 589472479938097640130893099676 8580862452964611471) 125368563)))) (Nat.sub j i)
private def q3P2Bad_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 36149254998629904966620507495414889123013943953946704645153650132834274038417379305728258054462839782345135341186528883331144452459765377836548754609405362680163824869293997641652939071278044688123407025103718649641163059949820803179611554363645931606064466164885380963114704803777007603391 785265190213740908522165908269472758931060274592058546510200769856356051313681579815162260048275137950721112000468885505312910298029717538161110625743472653214471671329294969471707869380969616436649443454870494931359840097398100901800539485354667547256834730837180098895170778425) (brN (Nat.ble i 2) 8419855804746037434475961296814500101255608482855821990448843573117116215612771562573934274383406286448510436867493455933659142600046292348424764119735323226214213207259547192086452299699362638415937167029444278099374343442485756908271902328561130234853089852430998806 336567098072236863185016623682318696855862685895539921741072814980927999679243206701540352226588822379117199720754732424836075274390168638153880921195966063446729578913846547045247921057439661443742836606020097925305629506714565852941646594171963986684917882)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 3335355640117988275133732507636786251913298255620892533410939363705785757219977999746785287096402463337707368529044120723366418362988147186073189811958325963476915812058638724628447558656475328755314278703937061524582466544764577021237434065340759 47329053408061129301287560517006977070471004757342366134469150406027501067405983058065937249065581584990583128952149028273419472502322613751528011021365748967648925415505530227977122949100002905083078075344467486812943111193874731718031) 364982927423851581256204628602437833653044746927086375070167389122880252207643212772636354932259260797873804243920961194660519517766880127457763799381987031036955367634239215310268550545921925586206751702500013748903920535864)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 12519054018051301542207679780457605783347467537186743208120657063958460448056243067084677320142269203809013630917558737466028468898324091316502802033488375205419676220050925890843659898035055138921406034513090053028 210830844047373478352162408479759232730562477031890700683597679822266353804444554693371939998471177780875525089247132161721897174992080418845557913266727304963481329706535152273561726936749760764841824977) (brN (Nat.ble i 9) 2558800332367455616286102445810099884109414187264610382474619884304816757858140001923257197096295151854477972117181628518054070271326924488660606216257424441993999289337340901635345422450675114 44589306993787062136547335479971026536955382198076287605824248084716295412970478757699431455700707080215999366283687636751210328476396822781895385350003336038590043725347385823208819)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 298677682484601873183585163860013940065293124904840610498612155529284986040388358976521688165116821897801116894873917722755266551014440287573429929528262377880131738534169 8049693359893873650886710528507889674929645794529394668398269023037287974968648250443220127558894038397248525268388144450104038334412626107240494408367833084777) 70633423505192502966619980401361460603145621488122727410675385292183517849477161597001363316505605757491555029546052951858202831371564205357161761375))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 1384870688940524960195651756718936459044433884771646580535518150948015001936788347923012755931967716178544589253637624044938222001355576719 20152520867712518668786677251321619537257849657495485451880349878745837514533026084580527908575716954925804591819725814929380751) (brN (Nat.ble i 16) 293257775304846562631234370220359699120422732921658978039054634846191584285887454237389144088603162598531410793944463 4267462286295581181638908604805469791178223865014427836854223785429954067307516441176836729407705753671055)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 33844721147528690624023326394979050417974461587242500255821556048835887838126298384878701134200 1055631405514590972495539301335991900251637088221789399609951452289102323516781085968) 6849140856289478464286142143945904704733130581506304023817402449304225237)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 207357400202943264787239565191195970490730043818162356759558004 1545167610729121891035239021028568971621317586190887) 40521977241994688704416088175876372518287) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 616945191683679265715712174714 10126161312188467584) 256634676)))) (Nat.sub j i)
private def q3P2Bad_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 66248659539368630297269339723144452352127115386030714300257775476398009336246753376377338602179402219644423894801643776018805589988519533429636920279852517175556000701890701661376406446680152810400540893233778175889816263514435724244357771446332966274873445875920673612511858151009695593330 1060395859696176534351852756189015254223499058061224889498750873232762986678692321119672738316930886063827115101257372186975759736639111977585432281716131908578459007952840514666003689435040692937381823954814902222378633264112513950898511037565176329170455815194929153588100353969) (brN (Nat.ble i 2) 15893417827806994528319233992648847716858949901192695541285226413882547211424571197698288882936613981741227345071428727787995783561944899082700571325199890397019675546152078526464758780597314651406552860325637092836636835008375579811230857477508525871943307051408050705 256576572054803948504343303248603903922208977964316464782445451918060426663482194026825177267997189672597326282251092781972522560006685890062156501066417623253191348154649803623949123698468558074864973633940375172741246776418392200009311665367376568236141968)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 2938456354675247641700089417118399149687159884113315328528796430356972865670638728007420118089615291262077540291547235343326960669241954357670899063547486522727348918907961019379765403887282514372366066381487253526120177746255192900292061541456412 47329053408061129301287560517006977070471004757342366134469150406027501067405983058065937249065581584990583128952149028273419472502322613751528011021365748967648925415505530227977122949100002905083078075344467486812943111193874731718031) 650269522387766335532192573294047060582378231072504526595339200218061361626055176286331415500184066917126887627833259617930305343143500366849598870710701763885632191183846691013892926277521635687816324667157256573118472280073)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 11588592434304453938334234910712917637278888687663965638928498234064903043610129815556299544257277684878339111665244839780620106519327774126385187629336961067465583248464108717275284558796369519322593530718466885831 134401049059348248928376704935979018121128499537678541055576471933404491242590256048838135668855835598263810595858627009467363455228897181470819899713945222204144140356095765016294787209669113763909364134) (brN (Nat.ble i 9) 2343004812631206661038052188681555643094413628174183223010153580198591183943913251638469394852369813365951568536831166743906624849302934674465343752401224348455213821817867022539185652767422267 32432848092796531848127352603678687703221606245052939872076273007903599709453269784218099800375032395244453978453599213687568769581369540258870058485842046127966206623079891632410845)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 449416232978928137880119581008600181264237484481439209634400123595992587054869901706642069243289305739346404417341043141919341335197229174178998990408691437182070385890703 5779494319830986236798499984119502250558388701365363173521172375258084003825586294673752857956750399068980072299093296301422265078312009973582364902566471953973) 88944808633021086481874430704874257633819304724079412119173338159190640908982237105776949836942471504850254671911202718170506468333300181030396262743))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 1384870688940524960195651756718936459044433884771646580535518150948015001936788347923012755931967716178544589253637624044938222001355576719 20152520867712518668786677251321619537257849657495485451880349878745837514533026084580527908575716954925804591819725814929380751) (brN (Nat.ble i 16) 293257775304846562631234370220359699120422732921658978039054634846191584285887454237389144088603162598531410793944463 4267462286295581181638908604805469791178223865014427836854223785429954067307516441176836729407705753671055)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 70345985371038756225596732230863816870054948815667604537324955953183630811326826430143725586382 953173535244320219296018254625599314765911617825132072629455334056918412930621004747) 11238339071345543746226496049991667314686532793779960286501073749478493454)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 219453732318771126010622296509773329962003111696332492523467109 2483945868721462519592575803760210914973567708725576) 40521977241994688704416088175876372518287) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 531899101998427563028094929554 9362644494830827044) 145257126)))) (Nat.sub j i)
private def q3P2Bad_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q3P2Bad_qB0 i j) (q3P2Bad_qB1 i j)) (q3P2Bad_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q3P2Bad_qB3 i j) (q3P2Bad_qB4 i j)) (q3P2Bad_qB5 i j)))
private def q3P2Bad_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 7853 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 5793 5396 7320 4331 5820 5020 5685 5882 6089 6302 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 2) (Vec27N.mk 8047 5921 7471 5045 6082 5115 5480 5829 6090 6253 6089 6080 6095 6101 6100 6090 6100 6084 6121 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 5793 5396 7320 8240 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 3858 6241 7502 5818 8179 6376 6529 6223 6095 6093 6112 6100 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6321 6638 5386 5681 6932 6602 3111 5189 6092 6176 6075 6042 6094 6090 6098 6069 6099 6103 6099 6109 6095 6123 6095 6095 6095 6095 6095)) (Vec27N.mk 8047 5921 7471 7611 6181 5630 6226 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 6321 6638 5386 6742 6037 4631 8839 6960 6099 5961 6112 6132 6094 6094 6086 6133 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 5429 5416 5543 6114 6335 5963 6081 6102 6105 6075 6094 6091 6098 6091 6094 6092 6094 6096 6095 6097 6104 6092 6095 6096 8621 6095 6095)) (brV (Nat.ble i 9) (Vec27N.mk 5793 8662 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3858 6495 7157 5794 8293 5760 6688 6269 6095 6093 6127 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6321 5263 5290 6933 7210 5090 3504 5296 6092 6176 6075 6040 6095 6090 6104 6077 6093 6103 6099 6126 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3858 6495 7157 6098 8422 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6992 7052 7956 6489 5223 5136 5629 5875 6090 6255 6090 6093 6093 6128 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 7026 7247 5107 8414 4864 7032 6891 6411 6101 5907 6093 6117 6090 6097 6088 6104 6090 6104 6086 6094 6095 6095 6122 6095 6095 6095 6095) (Vec27N.mk 6321 5263 5290 6349 6464 3284 7524 6514 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 16) (Vec27N.mk 7026 7247 5107 3675 4727 6188 5251 5818 6092 6197 6083 6082 6089 6100 6092 6092 6124 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3736 4013 6908 5799 6659 6865 6470 6203 6095 6108 6105 6106 6098 6093 6101 6095 6089 6096 6092 6092 6095 6093 6089 6097 6095 6120 6095))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 8047 8066 6856 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6321 6150 7197 6134 5295 8656 7802 6650 6099 5961 6109 6149 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 5429 6033 5557 5570 6223 6569 5923 6061 6105 6075 6097 6090 6094 6091 6095 6093 6093 6096 6095 6093 8621 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 6321 6150 7197 4488 5444 8822 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 7026 3287 6137 6535 4934 5065 5549 5879 6092 6197 6082 6084 6091 6101 6125 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 3736 6803 5277 4301 6926 5417 6838 6328 6095 6108 6104 6102 6099 6093 6086 6102 6100 6096 6092 6091 6095 6093 6089 6120 6095 6095 6095)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 5429 6033 5557 6307 6169 6524 6615 6286 8622 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3736 6803 5277 7639 7415 6926 5723 6054 6099 5968 6100 6088 6099 6089 6089 6090 6087 6124 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 2900 6080 6323 5942 7252 6248 6331 6178 6095 6090 6106 6100 6100 6094 6092 6096 6092 6100 6091 6091 6095 6093 6092 6100 6095 6099 6120)))))
private def q3P2Bad_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 11366 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3989 3968 6411 6084 6107 6090 6104 6101 6077 9381 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 2) (Vec27N.mk 8184 6751 10888 5996 6126 6095 6096 6110 6095 6095 6095 6090 6104 6101 6097 6099 6106 6091 6120 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 4530 1949 3242 6173 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1663 6242 8942 6036 6133 6098 6099 6102 6095 6095 6095 6094 6124 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 7020 938 6665 6102 6115 6086 6124 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 2450 3448 8830 6047 6140 6095 6102 6102 6095 6095 6095 6097 6105 6105 6090 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 4384 1254 7284 6085 6130 6090 6108 6097 6095 6095 6095 6097 6101 6105 6092 6097 6094 6095 6092 6096 6094 6119 6095 6095 6095 6095 6095)) (brV (Nat.ble i 9) (Vec27N.mk 3331 10395 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 2856 5610 5331 6107 6094 6093 6096 6091 5584 6136 9231 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 10359 3193 5010 6129 6083 6086 6099 6098 6095 6095 6095 6092 6086 6095 6096 6095 6092 6095 6097 6117 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 1822 3877 8239 6056 6147 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 2735 3506 9223 6039 6141 6094 6102 6102 6095 6095 6095 6093 6107 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 10133 4993 9297 6032 6113 6093 6099 6125 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 16) (Vec27N.mk 4488 9817 9462 6013 6113 6103 6090 6104 6095 6095 6095 6095 6105 6097 6093 6095 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3473 9124 2671 6154 6064 6102 6088 6081 6095 6095 6095 6101 6090 6088 6096 6092 6094 6099 6094 6093 6092 6091 6119 6095 6095 6095 6095))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 10619 3666 7285 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 1466 7363 3918 6136 6087 6099 6094 6084 6095 6095 6095 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 5299 8749 10577 5994 6128 6103 6094 6106 6095 6095 6095 6090 6107 6101 6094 6097 6105 6090 6103 6092 6118 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2482 9926 6321 6079 6094 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 11309 5732 5419 6112 6073 6091 6094 6099 6095 6095 6095 6092 6088 6091 6118 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3746 5967 6721 6096 6114 6088 6088 6096 9704 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 1738 5511 3188 6155 6087 6098 6094 6083 6095 6095 6095 6099 6093 6094 6093 6092 6088 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 1630 4270 8218 6054 6134 6095 6103 6099 6095 6095 6095 6095 6106 6104 6091 6099 6095 6096 6093 6094 6095 6098 6092 6118 6095 6095 6095)))))
private def q3P2Bad_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6085 6095 6088 6090 6102 6095 6101 6095 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 2) (Vec27N.mk 6095 6105 6095 6102 6100 6092 6095 6092 6095 6088 6090 6098 6091 6095 6091 6097 6092 6092 6119 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6105 6095 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 6095 6102 6095 6100 6102 6094 6095 6094 6095 6097 6101 6095 6122 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 6095 6105 6095 6102 6104 6089 6095 6090 6095 6094 6096 6099 6099 6095 6091 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6098 6095 6097 6100 6095 6095 6095 6095 6098 6103 6094 6101 6095 6093 6094 6093 6101 6091 6098 6121 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 9) (Vec27N.mk 6095 6125 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6102 6095 6100 6102 6094 6095 6094 6095 6097 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6105 6095 6102 6122 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6082 6095 6089 6087 6100 6095 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 16) (Vec27N.mk 6095 6085 6095 6088 6086 6101 6095 6096 6095 6097 6090 6091 6091 6095 6099 6092 6118 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 6095 6095 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6105 6095 6102 6104 6089 6095 6090 6095 6094 6100 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6098 6095 6097 6100 6095 6095 6095 6095 6098 6103 6094 6101 6095 6093 6094 6093 6101 6091 6121 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 6095 6085 6095 6084 6087 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6085 6095 6088 6086 6097 6095 6101 6095 6097 6090 6091 6091 6095 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6105 6095 6102 6100 6092 6095 6092 6095 6096 6101 6097 6099 6095 6094 6096 6094 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6099 6095 6098 6095 6097 6102 6095 6101 6095 6096 6096 6096 6101 6091 6101 6100 6121 6095 6095 6095 6095 6095)))))
private def q3P2Bad_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 6593 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6372 6100 5788 6095 6102 5821 6058 6099 6088 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 2) (Vec27N.mk 5608 6094 6169 6095 6093 6162 6100 6100 6096 6084 6101 6101 6099 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6099 6091 6089 6503 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 5914 6094 6558 6095 6094 6124 6109 6098 6100 6087 6096 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6118 6088 6260 6095 6083 6560 6150 6081 6104 6088 6102 6097 6096 6090 6095 6095 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6054 6088 6147 6095 6082 6585 6156 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6112 6088 6245 6095 6082 6566 6150 6083 6105 6088 6101 6095 6095 6093 6095 6094 6099 6099 6090 6119 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 9) (Vec27N.mk 6099 6503 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 5914 6088 6174 6095 6083 6549 6144 6087 6100 6087 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6118 6093 6578 6095 6092 6208 6123 6092 6104 6088 6098 6102 6096 6090 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6119 6095 6083 6095 6502 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 5879 6090 6428 6095 6087 6392 6137 6088 6104 6082 6101 6101 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 6290 6090 6435 6095 6087 6398 6138 6087 6105 6095 6096 6096 6095 6089 6099 6098 6099 6118 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 5967 6101 6304 6095 6107 5664 6054 6124 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 16) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6029 6094 5624 6095 6091 6243 6097 6091 6090 6099 6097 6088 6097 6096 6092 6089 6096 6092 6091 6095 6118 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 6054 6094 6592 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6112 6093 6582 6095 6092 6192 6120 6094 6105 6088 6095 6101 6095 6093 6099 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 5967 6092 5686 6095 6088 6350 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6029 6102 6193 6095 6108 5614 6045 6109 6090 6099 6088 6097 6097 6096 6096 6096 6092 6091 6119 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 6239 6090 6449 6095 6087 6410 6140 6087 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6054 6096 6082 6096 6095 6084 6093 6097 6094 6098 6095 6095 6095 6094 6096 6092 6096 6091 6095 6093 6094 6501 6095 6095 6095 6095 6095)))))
private def q3P2Bad_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 12723 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 2218 1851 8975 4953 4963 6059 6154 6105 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 2) (Vec27N.mk 4567 0 6842 4273 5348 6088 6112 6092 6103 6093 6099 6090 6097 6098 6090 6093 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 8637 10118 5353 10647 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 6430 10947 5150 6493 1712 6061 6118 6107 6089 6093 6085 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 2714 4211 9615 3830 2717 6030 6185 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 2079 10236 9285 5463 5836 6051 6143 6111 6095 6095 6090 6097 6099 6091 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 5832 5984 9857 9995 9900 6094 6138 6111 6100 6111 6098 6087 6094 6090 6095 6090 6093 6091 6093 6119 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 9) (Vec27N.mk 7507 12570 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 7918 8259 8929 10561 8913 6098 6132 6114 6101 6127 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 5460 3466 2079 3848 2167 6099 6059 6081 6093 6084 6092 6099 6091 6103 6091 6098 6097 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6207 8401 9655 6118 11186 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 2116 4171 8911 2243 7366 6074 6113 6091 6098 6091 6099 6087 6123 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 12176 8116 7788 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 7092 3533 3590 5039 11476 6166 6002 6067 6091 6092 6126 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 7360 3798 4682 905 8942 6134 6018 6064 6087 6083 6105 6091 6105 6100 6097 6095 6096 6096 6123 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 10568 5219 7239 9018 9741 6138 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 4203 1449 4226 2947 3781 6093 6081 6082 6095 6085 6097 6093 6096 6122 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3080 8475 10598 7280 3361 6027 6196 6138 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 8458 9878 2281 7480 3345 6105 6061 6092 6087 6091 6090 6107 6088 6095 6093 6122 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 2945 8104 3825 10334 8710 6130 6062 6098 6090 6103 6099 6097 6089 6089 6095 6096 6091 6096 6091 6100 6124 6095 6095 6095 6095 6095 6095)))))
private def q3P2Bad_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 8702 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 4070 5086 5556 4923 6181 6112 6133 6068 6122 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 2) (Vec27N.mk 3643 5239 5943 5941 6108 6097 6111 6091 6102 6090 6095 6099 6100 6092 6096 6093 6117 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 3924 7478 6334 6431 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 5811 3903 6373 7443 5993 6073 6071 6135 6086 6092 6095 6130 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 4545 4175 5643 5390 6144 6101 6133 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 4136 7800 6284 6203 6096 6103 6091 6088 6096 6096 6095 6093 6094 6093 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 8536 6266 5817 5243 6154 6100 6105 6077 6097 6097 6095 6084 6094 6092 6094 6093 6093 6095 6120 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 9) (Vec27N.mk 3511 6441 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 7721 7957 6539 6789 6048 6090 6068 6108 6088 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 8525 5523 5806 5404 6149 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 4625 3983 5781 5820 6110 6097 6115 6096 6099 6088 6095 6099 6119 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 6235 8685 6350 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6829 7534 6372 6458 6070 6090 6082 6100 6093 6101 7714 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 8281 4692 6050 6302 6073 6085 6090 6108 6094 6095 6095 6100 6093 6099 6091 6092 6093 6116 6095 6095 6095 6095 6095 6095 6095 6095 6095))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 3893 7485 6216 6093 6102 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 7235 4651 6269 6938 6028 6076 6076 6122 6088 6095 6095 6108 6097 6121 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 8360 5508 6447 7183 6010 6074 6062 6137 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095) (Vec27N.mk 6990 8219 6691 7154 6023 6086 6061 6113 6086 6104 6095 6100 6091 6097 6097 6120 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095 6095)) (Vec27N.mk 4712 8276 6377 6311 6088 6101 6087 6089 6094 6098 6095 6091 6091 6090 6098 6096 6095 6093 6094 6117 6095 6095 6095 6095 6095 6095 6095)))))
private def q3P2Bad_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q3P2Bad_uB0 i) (q3P2Bad_uB1 i)) (q3P2Bad_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q3P2Bad_uB3 i) (q3P2Bad_uB4 i)) (q3P2Bad_uB5 i)))

private def q3P2BadCert : Flag5Cert where
  q := 3
  kind := Obj5Kind.p2bad
  S := 1500000
  sm := 3
  alphaPos := 0
  alphaNeg := 0
  betaPos := 0
  betaNeg := 0
  yOff := 29190500
  qOff := 124867983
  uOff := 6095
  y729N := q3P2Bad_y729N
  QTabRaw := q3P2Bad_QTabRaw
  UN := q3P2Bad_UN
  Mdiag := fun b => match b.1 with
    | 0 => 35142834 | 1 => 83352702 | 2 => 2751
    | 3 => 746811 | 4 => 131791152 | _ => 20390856

private def q3P2Bad_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 35142834 | 1 => 83352702 | 2 => 2751
  | 3 => 746811 | 4 => 131791152 | _ => 20390856

private theorem q3P2Bad_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3P2BadCert.y729N (perm4_12N c)) (q3P2BadCert.y729N c)) = true := by decide +kernel

private theorem q3P2Bad_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q3P2BadCert.y729N (perm4_23N c)) (q3P2BadCert.y729N c)) = true := by decide +kernel

private theorem q3P2Bad_y12 (c : Fin 729) : q3P2BadCert.y729N (perm4_12N c.1) = q3P2BadCert.y729N c.1 := by
  have h := allRange2_spec q3P2Bad_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3P2Bad_y23 (c : Fin 729) : q3P2BadCert.y729N (perm4_23N c.1) = q3P2BadCert.y729N c.1 := by
  have h := allRange2_spec q3P2Bad_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q3P2Bad_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q3P2BadCert.UN b i
        let uj := q3P2BadCert.UN b j
        Nat.beq
          (Nat.add (q3P2BadCert.QTabRaw b i j)
            (Nat.mul q3P2BadCert.sm (Nat.mul q3P2BadCert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q3P2BadCert.qOff
            (Nat.mul q3P2BadCert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q3P2BadCert.uOff q3P2BadCert.uOff)))))) = true := by decide +kernel

private theorem q3P2Bad_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q3P2BadCert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q3P2BadCert.sm (Nat.mul q3P2BadCert.uOff (Nat.add (sum27N (q3P2BadCert.UN b.1 i.1)) (sum27N (q3P2BadCert.UN b.1 j.1))))) =
      Nat.add q3P2BadCert.qOff
        (Nat.mul q3P2BadCert.sm (Nat.add (dot27N (q3P2BadCert.UN b.1 i.1) (q3P2BadCert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q3P2BadCert.uOff q3P2BadCert.uOff)))) := by
  have h := allRange3_spec q3P2Bad_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q3P2Bad_Q_spec (b : Fin 6) (i j : Fin 27) :
    q3P2BadCert.QTab b i j = (q3P2BadCert.sm : ℤ) * dot27Z (q3P2BadCert.U b i) (q3P2BadCert.U b j) :=
  q3P2BadCert.Q_spec_of_nat q3P2Bad_QN_spec b i j

private theorem q3P2Bad_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q3P2BadCert.QTabRaw b i i) (Nat.add q3P2BadCert.qOff (q3P2Bad_MdiagN b))) = true := by decide +kernel

private theorem q3P2Bad_diag_spec (b : Fin 6) (i : Fin 27) :
    q3P2BadCert.QTab b i i ≤ q3P2BadCert.Mdiag b :=
  q3P2BadCert.diag_of_nat b i (q3P2Bad_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q3P2Bad_diagN_all b.1 i.1 b.2 i.2)

private theorem q3P2Bad_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3P2BadCert.y729N c4.1) (Nat.mul q3P2BadCert.q (outDeg0C4N c4.1))) (Nat.mul q3P2BadCert.yOff 5))
          (Nat.add 20915600 (Nat.add (Nat.mul (q3P2BadCert.y729N c4.1) 5) (Nat.mul q3P2BadCert.yOff (Nat.mul q3P2BadCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3P2Bad_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -20915600 ≤ q3P2BadCert.y729 c4 * (3 + 4 - 2 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3P2Bad_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3P2BadCert.lin_of_nat 5 20915600 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(20915600 : ℤ) ≤ q3P2BadCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (3 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q3P2Bad_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q3P2BadCert.y729N c4.1) (Nat.mul q3P2BadCert.q (outDeg0C4N c4.1))) (Nat.mul q3P2BadCert.yOff 4))
          (Nat.add 41831200 (Nat.add (Nat.mul (q3P2BadCert.y729N c4.1) 4) (Nat.mul q3P2BadCert.yOff (Nat.mul q3P2BadCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q3P2Bad_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -41831200 ≤ q3P2BadCert.y729 c4 * (3 + 4 - 3 - 3 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q3P2Bad_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q3P2BadCert.lin_of_nat 4 41831200 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(41831200 : ℤ) ≤ q3P2BadCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((4 : ℕ) : ℤ) - (3 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((4 : ℕ) : ℤ) = (3 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q3P2Bad_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 316 with
      | false => true
      | true => fastSlackNonneg q3P2BadCert (canon5G5_3 ⟨idx % 317, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q3P2Bad_canon_fast (i : Fin 317) :
    fastSlackNonneg q3P2BadCert (canon5G5_3 i) = true := by
  have hchk := allRange2_spec q3P2Bad_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 316 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 317, Nat.mod_lt _ (by omega)⟩ : Fin 317) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q3P2Bad_canon_spec (i : Fin 317) :
    0 ≤ symmSlackG5 q3P2BadCert (canon5G5_3 i) :=
  symmSlackG5_nonneg_of_fast q3P2BadCert (by decide) q3P2Bad_y12 q3P2Bad_y23 (q3P2Bad_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS `P_2` bad-`YY` arc cap (`cert_flag5_q3_p2bad.json`, `|V| = 3*(s-1) + 2`):
`50 * totalP2BadYY ≤ (|V| - 3) * (|V| - 4) * totalP2 + (146171353/7500000) * |V|*(|V|-1)*(|V|-2)*(|V|-3)` (universal `≤ 2%`!). -/
theorem flag5_q3_p2bad {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 2) :
    (50 : ℝ) * (totalP2BadYY D V : ℝ) ≤
      ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) +
        ((146171353 : ℝ) / 7500000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(20915600 : ℤ) ≤ q3P2BadCert.y729 c4 * ((3 : ℤ) + 4 - (2 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3P2Bad_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3P2BadCert (by decide) hn free reg hord 0 20915600
    (fun b => by fin_cases b <;> decide) q3P2Bad_Q_spec q3P2Bad_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3P2BadCert free q3P2Bad_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .p2bad 3 (1500000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_p2bad (by omega) hn free] at hm
  have hA : q3P2BadCert.alphaS = (0 : ℤ) := by decide
  have hMsum : (q3P2BadCert.Mdiag 0 + q3P2BadCert.Mdiag 1 + q3P2BadCert.Mdiag 2 + q3P2BadCert.Mdiag 3 +
      q3P2BadCert.Mdiag 4 + q3P2BadCert.Mdiag 5 + 0 + 20915600 : ℤ) = (292342706 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : -(((292342706 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) ≤
      10 * (1500000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) -
        500 * (1500000 : ℝ) * (totalP2BadYY D V : ℝ) := by
    have hcast : (((0 : ℤ) * fall5 V.card - (292342706 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((10 * (1500000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalP2 D V : ℤ) -
          500 * (1500000 : ℤ) * (totalP2BadYY D V : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm
    unfold fall5 fall4 at hcast; push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (10 * (1500000 : ℝ)) := by norm_num
  have hdiff :
      (((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) +
        ((146171353 : ℝ) / 7500000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) -
        (50 : ℝ) * (totalP2BadYY D V : ℝ)) * (10 * (1500000 : ℝ)) =
      (10 * (1500000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) -
        500 * (1500000 : ℝ) * (totalP2BadYY D V : ℝ)) -
      (-(((292342706 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3)))) := by ring
  nlinarith

/-- Exact rational 5-vertex Flag Algebra SOS `P_2` bad-`YY` arc cap (`cert_flag5_q3_p2bad.json`, `|V| = 3*(s-1) + 3`):
`50 * totalP2BadYY ≤ (|V| - 3) * (|V| - 4) * totalP2 + (156629153/7500000) * |V|*(|V|-1)*(|V|-2)*(|V|-3)` (universal `≤ 2%`!). -/
theorem flag5_q3_p2bad_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 3) (reg : OutEq s D V)
    (order : V.card = 3 * (s - 1) + 3) :
    (50 : ℝ) * (totalP2BadYY D V : ℝ) ≤
      ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) +
        ((156629153 : ℝ) / 7500000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) := by
  have hord : (V.card : ℤ) = (3 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(41831200 : ℤ) ≤ q3P2BadCert.y729 c4 * ((3 : ℤ) + 4 - (3 : ℤ) - (3 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q3P2Bad_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q3P2BadCert (by decide) hn free reg hord 0 41831200
    (fun b => by fin_cases b <;> decide) q3P2Bad_Q_spec q3P2Bad_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon3 q3P2BadCert free q3P2Bad_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .p2bad 3 (1500000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_p2bad (by omega) hn free] at hm
  have hA : q3P2BadCert.alphaS = (0 : ℤ) := by decide
  have hMsum : (q3P2BadCert.Mdiag 0 + q3P2BadCert.Mdiag 1 + q3P2BadCert.Mdiag 2 + q3P2BadCert.Mdiag 3 +
      q3P2BadCert.Mdiag 4 + q3P2BadCert.Mdiag 5 + 0 + 41831200 : ℤ) = (313258306 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : -(((313258306 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) ≤
      10 * (1500000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) -
        500 * (1500000 : ℝ) * (totalP2BadYY D V : ℝ) := by
    have hcast : (((0 : ℤ) * fall5 V.card - (313258306 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((10 * (1500000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) * (totalP2 D V : ℤ) -
          500 * (1500000 : ℤ) * (totalP2BadYY D V : ℤ) : ℤ) : ℝ) := by exact_mod_cast hm
    unfold fall5 fall4 at hcast; push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (10 * (1500000 : ℝ)) := by norm_num
  have hdiff :
      (((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) +
        ((156629153 : ℝ) / 7500000) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) -
        (50 : ℝ) * (totalP2BadYY D V : ℝ)) * (10 * (1500000 : ℝ)) =
      (10 * (1500000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalP2 D V : ℝ) -
        500 * (1500000 : ℝ) * (totalP2BadYY D V : ℝ)) -
      (-(((313258306 : ℝ) * (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3)))) := by ring
  nlinarith

-- Certificate `q4EAR` (`cert_flag5_q4_eAR.json`, q=4, S=200000, sm=1, M=10)
private def q4EAR_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 1271718933050351248412442834142147188670217736291615827915877609021466100892622356672679465741573230654091989314751001525707398796148099587197811060154322624647409712493651805504048587857526398073479241898017635994183578944385073230274758454960622545749041252519115884224649477937012937375 1656716904504691703505281760923635800370444305986102955304347450934150608413775595254420334897249506430939233953546712420819186090861100630812244567959890981190231993243204768842510582466590701630178216414551555481636235312750149875993732526216496512520072289254623453509214162316480868025) (brN (Nat.ble hi 2) 1656716904514853765788305263285057618556694888286219280042411534830291041107100383413546095023121921302715460889631153612866363306582123036422901008368080786549498212541873754128017293171683097111763362834336846148673794705947244370321264808396727093314591996560773353566246904313729380025 1656716904504691703505281760923635629610979685382480716611425710364337932100667064235460639607488943948690300301559199963152733431181238339607885651410971063781076562482896550781885661121704227198555820442753485600442357247393473707169993861346132676037649156853288205111202210393149796025)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 1437817559989124302249288504917527292928933030481840296042647071085798699817890312952597280811623739347332675093453171521972645498057180545303614988908457219156437213948075603162384838344726884317497619229289967516273199131085709484553179099352886530569171893349451149859231008048337216425 1791986069567880660829159711524508238360804152078517425694429724128957490073946907295209382107880631698908109321366234512025741027289640528383095897841644647976087042605161555178297800840706972900962130152520709331840251803678349577165963267812099791385413134433794325509860170208484398125) 1656716904514853765788305263285059599697621730274415364406004517541486382939945876644568932061184549465550056263028794247303003850758081394859025393105670482264336285514352901688061743230341502152000209580363253926848259499591437443870465020716073528319869859130325724584607524835873124025)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 1791986069567880660829159711524510709853464028859327511336876036673073859246192171366750279002042414621081454503004044652803237545824829072074811274629399427592402139814113695584700808519504252664150157344771668879662969078571505280321705063390737114875295952059149221777120898156436526125 1936505525373314639823585497865933476934734944998903730022937407337620962411170463460653916357753950248567796352198017355915649184341881431794373274667877368262230948935873295802063996079383197139973397494348452732769877831351401214821585152063119393510409200401093926621225227401141294125) (brN (Nat.ble hi 9) 1656716904514047377015891390710243868351116241269271497284564620265685902816408993095585643374319596151353520275242799570814731311816583699501157865083768055682882886719895854434282601438106594302210934356355749316213980641120560640471287549785845839615560751180358617099097141494468964025 1791986069567880660829158730574341346349540823495122151985706008667344761198094234821555388132064605657326967517959197432810855804829880634466459279709918142107004931077987030025828626298694581339997608174554838305407119795417800638444660808815768232321453903895582312047541723160222766125)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 1437817559993872824812735753589355613552479786897888568711459070842457044482318543549392278254499657781125982622051220261844725633574898450390210782801152466820482156836594992912856062741577140813883802172598157403976484041944706288760892366847889867278015679393512339612008184997007680425 1936505525360565202244863517227333894216767576311076369015041169616742857304809145819015537306759531694336474373714532436210257176153248884332137380724797081161075147439266899343189116694476247859894346114346763741785126086331493415904263140723057363113656960663188772787313999913524270125) 1907868832552770395605835435101298856933701564169642775308273216353151658618486000811908642292808736385922962997442232850147533643160081366327117607018593368317395990322975497002508193789774163880097820852086768118014144093959547551969103202837374239198393390120093376059735760271993082925))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 1907868832552770395605765421705061247803784745402421484398487781776353504871107797425845523667795316590564227515120850429442656567587157959211540412873660967875372204839770234055661768786993125346975252476286198614709824364158148914292415185290379204872021368660720688730523233142860026925 1791986069579551954928640427798084049579231283257859572525768074283864114362726409812883868888395742356910478908821423162145313076729603708545285211224125589944128906384157774073862744699154093336100010234419031142585308584400691261424935996806151516546562223747048632190712332915678254125) (brN (Nat.ble hi 16) 459072905550705350593447810958754221872425442706233080716137862594040454589715532498953014351111767225954145444392384110225869883634284023459011267594879596623403620704262566382803525781391757230216201287299187037393605605702929364745426867236811621738497607821338686044928592177215049525 1907868832562201086939897338448448911702403067634178615917492507096232250537770079336549523313344867825031101276956402011442643991523053115674284142557542348480862883304041638440176298213086434272293610521826026929546257370859982356366869830024425371620353523935878379474842576853821690925)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 1656716904514047377015891390710246020251507703861089820482325893130643917222896390031803424024838462967957077900302429855775279974624771004470771790756768343033491889049621055915492136735198636739403242443432555765914587505207138864959095737635911213257945502057371882919457297630286180025 1936505525360565202244863517227336594015189638563518787393382703416402149456976039480553880883212029679601072354461786789531903756139010349965949375931605580428037830138694257005486786860120091231063002195603392916284438853701545714808671999936919911220354716510910198324721692419136558125) 1791986069579551954928640427798084049579231283022134843517407356938657806483585081975641616879253862859038313233301650361673097090199046701999398264656464026734160574091757567492839090683659770545479572191645426918985929321745652898849175388003843262500562906409969340162897955499121710125)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 1791986069567880660829158730574343817842200700511656966511403807766590167309736957176040671504404158826562137733663531858208093841591044341801169369483230877539352735463589326908149170732386211222982749776798072610925762578830303325478818552747990583388243751911244937919978423354760238125 1907868832552770395605835435101300853960270429326781261548401569569324844088031103592812050810676181907783941805749225995225262649112857838341484019785640709996707158979277695155298496826250943637827207727559364450745462445234039218799582914444081952292343462468714577468273397030349050925) 459072905550705350593447810958754221872425442706233080716137862594040454589715532498953014351111767225954145444392384110225869883634284023459011267594879596623403620704262566382803525781391757230216201287299187037393605605702929364745426867236811621738497607821338686044928592177215049525) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 1437817559993872824812735753589356619091245336834088609550572619594272904544474660701929100070790659670873664347338468710962655161506171794124306436024921598905570401758122650106027653960617284035461117525023756245365441604278260464941841831861355021098337725550672092017448652848812352425 1907868832552770395605765421705063244830353614545391644361678089381911483450653286100449425974856364360454486741998123404508153569523227466273532458384411451469292774859646897026976874417893576731661191334146548700693333858375370693726852440091097759317554221176868917614417463482935546925) 1907868832562201086939897338448448911702403071620010290040159200684916338717068255351759922980466778125466870765489943460911946548051110287437646227803774554048404137031192211944789873889140148124599733125892296543331247746223847145259982995106121374179850477611873448980425951047739642925)))) lo
private def q4EAR_y729N (c : Nat) : Nat := q4EAR_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q4EAR_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1738454041743817757206859156413964088393847628736579242302546193548642260625904826645926884532696829418800583170942311329041042038553538001451254232437753074347462065850452681720897525688849328770663045050490326339549577040093550821307733938590940755962772746073351829326289637624397414442 30896058878719372822905447508962187916307007968256674863589019189940329010729289208391926472197495287658919728663303926129731874231307462695102278759689848776539272493342263052736870719300769272935060014172370346333673965527196979923723791071338977557900874898149580876371787699) (brN (Nat.ble i 2) 424114019916252503035812805937701812606159749633599938807339097901185838408964049572066060233858022824705675892893672864720227417103241240669610186877455626107606712246236870761172266421629428932822028616153946237201304023544484818631090936304395587304750472812457151 6542262261564577922463873404834334501170086655883261959880190923282558446227683083604553887038637077937336431333907669362885959509163101237761057485546174581647171943281961183632428499649973108152759408538764886294201552347243477379094322803869569685191684)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 102054481835279415085325818446341620444259376619448126114747349355130975955990348452698783636746274546882288244144582830341317075285437563204745520592748373285019358308102524173086726135295389737296393167230443202802719271010221466780895190778071 1175664414148009717647414080038823704202112514111866071837066193621331743258421854067481207988270619308569273112359567456170551228593936995884485091518104793628603456252872632465596559438130330399283573395818104165072420591539964413198) 19017069952095622469999413369055997240573880034592952543378248555092404869442425694673245644824479086864707993416790136693744965342794702824943873229939026577974289362626673072767837999410939230867360047997961661652786637099)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 248971231345709812594582825689111533510452318575537806000551891737684812589711949344729357133908084905178969775444836504149835328032698580678351566715550076730362010520236569679584154011221640363841356779988254763 4250140170439604924826937741275388955507887872160460346870728669243813786248348534144722570024297820689963449976796046860879417717512397855173674684140350877622787648135605276462508758642400005082662620) (brN (Nat.ble i 9) 62122239568977523413217409129373574629954377043842830762621708969080947323945273682970338770646982522398871607458049814536029068703422144065545754604027981873348445109445726529917709880983527 969154284969835321691712640487085031211072150043337680137021743707491024993369241416570016611376312507112501456888817970658469930972724717439049219599622543103891970150983364576604)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 11163788245635286067348877732650186212533528922409252114054721040414923438400818749629716585071300879137522419826209838238480286565499752037322955153477505800089439633810 205241486369031504557864008302492773488123643669559296630075075735676017594123683693898483002383774444958009390401185120819289290421498914366304941435128709429) 3192148705485899094896925252362903150666263811218859237207936131538491804343395049437838533496682089211812462772315958988070856823279970284593806868))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 41065811208152819075441886488522850929187315287239520071271228889013512752106418921323957333222767287473907825057735747274311525868566539 500669523835372705850627744098453867482159390024766459066620214818438484268101994834817441438469989441525580935633084650159376) (brN (Nat.ble i 16) 8696784702524764132229655354267929890261986778773986264657247806209145148345361476295695330454892360831372910984154 123878567434481074994186390652634137553448333679673645909335953021974660280315016167904334810959247638377)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 1714696915323489845281781460879793500113759324718829018177253637292608169869051797368172341327 22447562974969079510036022596414934500786306386276645171539804960692326604333712392) 383221740657862008507735116259237770253453411776407053417864084083263455)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 4753959014846712414049462972024235489063065790644385637794337 82579258057966894530110236639267549133735617953008) 1176218471313251270646117080200923382714) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 17183813271312531800608295061 249052234239507611) 3953485)))) (Nat.sub j i)
private def q4EAR_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 51606218824807326888546827746939870746406869369695521456067055639268730947701352423368214314108875630494318347445495369538158296678743545564265392765828936856778840729611725811696294773551257403225848006531705972190829468864434015123717144328989527330057261327305720795321216023 34757934164905332318112626701957558366881166639879031757445058420653088815992249454986082672355793716324704036140974867558614948522417676120703360197929919756158323381819002539215224787314295145425447454251730703503174148209650573358974256170564135706787693655946321713047676470) (brN (Nat.ble i 2) 637599404018522782770207776537269231363264837470744783293238643774035302888409298477285052015322036931500868178004400590129185694773768577614763279874902687045669428984951101108882808086658415230359001241140769195008936298408659565556351188588221538775656744644126006 5084243133612658392519258380116016743048501004404880618720903165526766490339679295904965751384900133098500823272848675531605539872166570794257775395024658928774839222562392935823550527768554727718242759920786506384976442323248700218130290522414188881390452)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 156681590996885549947509375619544827232419476933728754076943313319714572055204635712162291108614788575537578542824009185550490200749475194631429373457148619345486533190656982773197845142991968891035169806113985243468946284244479038442391199715811 1326313628849181875692195968973679315432319930024984480064287239393254777728518449382518463660566836221648254127145896099150725119800824395273761451997099664708213679622657510267615330074070506652487029439034125318263300628058303980742) 24112556372873605259124821250538169359622484438242984531031608726862664176254147591174870836685750043023695332381959739972696839217593572351860854501772613187617145821289272554995394745590592526116528808673766009932373263298)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 513806665279096313411417302807694854415195527012626758516009403685367073131927050688443230063853716796479680271763519768521928177776259249429616079300617030389535147008788819341153177925574078556241698035157838092 7256353171068864053893164649558992131363567834291684102273758410717509137530296276634089891993150829742893940031893278720240863979073091906013356009963274283673130410318896938650397723068323734840290517) (brN (Nat.ble i 9) 60135987432459859464042612201587645461904418357667441437810785568072544249323429922641987637211930884137275984745915659630517366514474835148074083843097246539114205639477171843805863100689831 747341455669126117749284315044476575933215984542385323814798079039699593269252258441510183678339006404460513723185265186952592988701210954158698450525788167748692341836797726043447)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 2805889753978933858924431181196512575560270097417580507171557003505457960665837795275649952502044445085920254630032253731916429606355406921862270187785972275870987856364 344825618165818708673160130477520875404279571184904177019524751185461842440586570072342973848491167730822614325839510905458389004465457995610968216444821449891) 3417912249716306967367200491345536225748877653550786832945716212374168680351652148821176087024397260668545276023010252130975893227601602700574074937))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 38808569719307619342793306759999821340167217373858392062674451359610732103098208992310653193090153656588336963718428092842599179779138758 901689702091001024986917357763917644881822803248289691896951806163013533118579497775475828071912783556151616576402897540886844) (brN (Nat.ble i 16) 6733494696409920384521657201920051463679549759341099136685508200441681078127081492779153085508809999840178823111961 138590220863167152662797237332932545570274820451185224593974247208160990357021578401532204847789295675858)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 962049918636453853156155741367023457578912077454117896915907272657159600787097301050544763431 14114650406101117579934345868547675055998851795332516662328426204633778271690827973) 324227058611097540953136232722120879785069964462605063702152778032588493)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 7565882977924155574226292044630202554439552557171879466378861 48937268182712490039088227340054989798740151118622) 1135557270089413286051277069491509748934) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 15915229795960629560943194362 83841403757409251) 7221519)))) (Nat.sub j i)
private def q4EAR_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1437841375510317826482589407018144323332977125230534307565203315270446040068156358409138151741568429638774895694252208988218951840178513804500074945430085936203985442050182659581345920727472340954767640403016389029101860033859078764387250279349272315143999231672354956275462315744824824351 29616800011144781345688361975665367467955289596127952751100820526258008559529909695882355350260067100067448769336167109919578668585228108690942987395097567559516769698344834495904944874880714795644595108104267693238557216657589597181663940594705514267670251291120214999078180735) (brN (Nat.ble i 2) 334000431995209318911796521570839077950078194512845558410861033907129231398917710082503405240926398357852488064809395810496495807252226151080494734896807965210331495883701194213888335958941673772666708419839631919899938376301162338850771206688129632443909469244921680 8111693885571527220010228308527879980024671459010326416238583772964206880467023008778211552151885481721926331066718500537199921926820570992462489588017134277366372819454038772032298276296327433029563368436676576644999766111437987851808021105776002270140155)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 106147783148348992687992091894553574951568217220237746626906128363351016315053491117886848402031275240315804993812337803445333810905618380930106057745016544760074801329025964450105625350203543657807549668027645907966163795109003468054536724584500 1326313628849181875692195968973679315432319930024984480064287239393254777728518449382518463660566836221648254127145896099150725119800824395273761451997099664708213679622657510267615330074070506652487029439034125318263300628058303980742) 23781352485780922942729980815040183992459300023289176037021688019936460784425530731112074933794106606909537126313838595392266694786960534071082265289367843627132664149152616215230963149834312314319508287789666160720952595972)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 332596925846597658367144200543452434128866226621430371169468361060343069031217414160716637222334412882056980499195813266560034339902001400655164501014590646170952394689643026241590713909831480818156072205493375602 3845345839017521402549409573534396258471486058526848194920674198176503993857690553915080241294706894187930571868017845899007219809349212240175767341193440966580321054213519042788386381097551810418611489) (brN (Nat.ble i 9) 77027093411123648347778897747713599127456634163331744937133347673048342933163019724187779397637155287399129909266998313371794603456517464602508247982895753224478384623133345727849606853072907 1007999008503761035760800950596688024624893592823309473097343789609947308077876573118030262934789141621071038620115132844401258532826136424042545029714340983236638945262626543145163)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 12594100914861924322417714704199072438616289582593473708852578477926073624316676031127147849809773882380685002460448826249263678073266831815984393222977226509185495426246 229485736065343917575936844987865115918035820506242334485550076299579749582596460159034108983838856611982251253871696005686385577225309569465597975109545924618) 3487054864549299086095855614334788262489030016071999969910222741979185617541395645027523739634408535058955756736347336304585174791631314760625461003))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 38808569719307619342793306759999821340167217373858392062674451359610732103098208992310653193090153656588336963718428092842599179779138758 385869956835153706395819852968533696152764205696595492341502624433931647615621875463871835521646564224106961491342364374374420) (brN (Nat.ble i 16) 5573453224564056698029870656546546545406719347488802320950470319369376069923593561194740879411181227777806509183530 119588138434006861825244336840028309948031978844422240513705751099697092504864640730719852698860527117510)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 2144316555632612991676054729589189674595063215730174787726924548885317768329861472078849808283 29988747133824165506964987808081272458833382745128017652271340489888931576094822971) 346699121968829278127483824792389647956427829514903446377586057537819602)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 3664141668427444294845899691607435273179919455458899683350549 52919735259146324794071987027505902566253500207986) 1135557270089413286051277069491509748934) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 20066714117022758722251166457 311991578346820416) 4626365)))) (Nat.sub j i)
private def q4EAR_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1206723515114976723895039944212176493583224143513943796025952667402955846587544625314000514369647240198064857113669169427227843827857950307365469998049227154076901532281786564036673091194073814901404532056225374086441980469304289588368057347517971908995968972908612230063068519077973310442 26060287416740384256385354540986134464820649961262927659912133477473957495227385857363288837911214567981590822277542877078740215431637131251626592617881137995482445633049503976075366753069334377961645656214915324245440460580611046654080478565660321394145394440824006759376744726) (brN (Nat.ble i 2) 567708395921359026642057623556284510964220353048590620559321790713284954220335277230391865254253819341604821365745468627839626863011894013770721037774482839560927049503510517572291884056460566764264459132717693825594353689735528882347252879384351053521434228361524331 7470885880852619428468244439629945956968969793789461465552346956603989181169180377953304419422598456063870510210498284034697377304899756348185606984920411276448982027064844843944594214154908451298263729304792442602031192267504027954751958440503360931754335)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 127778353123730229538190528919637091589186864223842409784692384728299377364974487030850288440624573659461734512603022531111336698247039241703066094926543065344985973633171575314115989173210548206098616546405413133538632570548221532814427971909017 1686698713613756743113472895410283193454731675248708422062150243010627994931401885943997729408576181308021845266621776853204369121619515599075418914342480955138821584072448667135798587764225072793822446817790407711716086551877604077676) 22827933382455523278057470277465365002434266460603871958653336096110692435037340852636196136346476366375592523596673975795655354487535772052608179233007273351520837391676118879013063671285493593975037035320386653439597997770)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 280857835506917187058458152792736019064139968527210579842495688858596202523429190414209108583978315902400724271524766247613603964385931308926448001464063796505822691980934290646095972211631541262150149235558147270 5238062592133938348966248537980350692571748259739834904753364187749561403363003819490008014324178391624229728101104163001002534029935131803784354975723085012729406270413428220317535424509333994484789597) (brN (Nat.ble i 9) 70936920715738158705626290904373853274398134596083721609994074644483390857941874071363505501263673084653503295327472533137437732306539987427669109461195179162149816460267459401230242596778442 1213325287893582390192017458961345979215394505983444547049389997669259218065448870271812121706453845177658242432835926720223480221092292098656080080583476923994448880290750540805610)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 16016583000136501731334436796238949299070584885234339551125959778307350177780550898448403947802862485107842934600725995431456806086656952909405966658704297478916733136646 215379988882780656791900509815091529332499355231847163708394435488938107653471990339455817951126246896319623141997062855297299537704687485889741505563542155545) 3649644918673555791116908023516100348397370548462367851195423603425846513122416262909304915326089221665235903677634150851778278005749956634689139856))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 53872528530181112407919543280879222506615178634692110580873190350970530690541197553487564903885435208116076692661715002678761981655904938 360899761906931030877356065260248837098008754484839034812254002589297470416407842034461671020940037683707199791835417735329417) (brN (Nat.ble i 16) 8218034297017282012464244702994073199055180939183318320342599051845040765034885645523700958072692806960425586746566 83653351991243287370423229592028649755164417041974226691362615962109303115614736264001757283250760053044)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 2058226919463230868429337880518213580318560319773262817156506569644301534316467964882589578128 25323773338603025335593986097147547853844361284585149816682116078228677899190625478) 472313938474466290084069564085446815977662664485272653667015611770466779)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 3426650834480917193360377514586066273775974886143550213059857 78034901404305104950690047880012059541387217298630) 794319196027950755877448920208344083772) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 17161632315867250060377714663 240463605314970822) 4976581)))) (Nat.sub j i)
private def q4EAR_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1119454210310801976430004147266660309358680614242970055147859427221603659837358018998772576054029065527828849530661901104521793309451269858837428213813157203706223800929159312226627709515042571468882913548903179215437055141067967358673421545431703710691413212662985319788622635846618580311 19460654626860082904631826502485497677644143800345005623047294198904665726260892417522667956635918654250249244144138791925518506733494715169354593118313737866840929377483194885079442201242630848770718041913409471206595528465475679921552442666441319949087821920745769814724083862) (brN (Nat.ble i 2) 428133271032581339232651210204339419181569485493524874592943969433394650293438532935802416059377929129827691889136015520024316504818487223224003777780529274267437100203699995316254627601973922421634018395627655912814536626274115947268161302993474432718013622522381725 7191511583191966162040306543191933051050790970494613750986831358698821359477132693165605813183787442483310215569197446360463104714309368880443385882050719964635897465905979312892488994799941653669626088642476277806500570007074348746708009377245756835788532)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 87384771941931646313683470960558714091002989344730394732345980553291451234325532938127683826916276570303923580101703447543700510575858602688738794875793108471681027545162113277943329277665496188553569978942306257557830973621313460943032468014891 1326313628849181875692195968973679315432319930024984480064287239393254777728518449382518463660566836221648254127145896099150725119800824395273761451997099664708213679622657510267615330074070506652487029439034125318263300628058303980742) 22506227448543249794236636158432418046180920207911295904129638449160718278068376895262653673182252972682613713442989314179845325821548402487507405889116094722652170832394428562599275287731294663740618060525414877230020328983)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 333760021385831638731900068047252283256433401934908054686734060513759280042318182588612335285698186643831403964291413214687660059726842849377329855448483980058412983787562967196441626214258138743414864473834817227 5177537619879572627495336751655464726492142373980822439673577160341686993600735080508352899749881406512629290040818002850960096095539644332633631586234259712377044233595776942845625645677935765442954769) (brN (Nat.ble i 9) 44612328086027057420994154826653502594084748871068116785333797366904401352450042015067066973099717541062789554648410817733853054903637567938587786476413924696639786295321004155097911848763699 1032220322044587580127254583563559123882196387308355277663088929970006091246412516786554442236594051416166158719747732668449532466673676095007805042798225218786927705868618704519669)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 12594100914861924322417714704199072438616289582593473708852578477926073624316676031127147849809773882380685002460448826249263678073266831815984393222977226509185495426246 242160199748450591190911338763785665605409665686452520249217483439471174430356831137831844295742527919437725993213095879070138649938951742544260117090597765605) 3110164698719454598404141736616930059889939022820978917104691807633982912790235293931813483775633903702276133511394604366065472430924982701702677233))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 38808569719307619342793306759999821340167217373858392062674451359610732103098208992310653193090153656588336963718428092842599179779138758 564739016689529225445487925899212442748353603730478674154065831093040936729786466345986310524897324744791504981089792168387782) (brN (Nat.ble i 16) 8218034297017282012464244702994073199055180939183318320342599051845040765034885645523700958072692806960425586746566 119588138434006861825244336840028309948031978844422240513705751099697092504864640730719852698860527117510)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 1912154630436097548440100223418974378341553254256780636970014299268447447047409358833972575441 21278591175119410943362876104921864785909450126297752643958905012096539744842187680) 215192082746731437294014519255081182531075422539691135197704232247917584)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 6574243425836734838797081942915573507615798493881873537127614 73841603081750423908281308422341470861884709570060) 1135557270089413286051277069491509748934) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 20621370227506722874974437021 188341050443454992) 5670272)))) (Nat.sub j i)
private def q4EAR_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 1471121510961737655082602092786891740824268233773543146128590554471187386927113398285865701102590468299726878238980274379376852938351625327884235722167794413453337597429780498841757994131432379212306991442964760735307261483564257036797014454309812573800632569485685167948027756141636653599 24189938816766989216367588119222938825283027707224123247384845197235032097621891401647336635726264433385973419791074347828238756753049733999927527140159727079170780509899150021291979206880752374778778780893825642134770021597401743917221710817641292636539602690708712123839975062) (brN (Nat.ble i 2) 470684613715569373060224185743046321755466906218647303286935723014746385095658138816796368438347933542431037072646460316602848193867552822786053980452224189025801405113845134878644919638152279048840111309411252224849740960225288894294900027996581724987749159116641029 5243765408228866049075355885606424973500208506695483660124163266166368398081428386624220597374587930852229273474752022484150171250405103696873629320677072886715968085020458127400834976956863032876795669713678037269656553864076373199995215706535644849671306)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 90760558436541144565142326802963661680827958492349120756968880651627706558410731496295008136213261936991969727147054700989146074920870326086395686524091634816450281861405845090614639532307278725184986765855156200181491536024366596455304687685255 1326313628849181875692195968973679315432319930024984480064287239393254777728518449382518463660566836221648254127145896099150725119800824395273761451997099664708213679622657510267615330074070506652487029439034125318263300628058303980742) 18069194079428454881944689894913145809286760385598101094568086976336411283139657027477903613061756195891455434974611543061003312954727758461515125989000370936208351008737253165811460515572143939968509053054945343873273466704)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 229326787652024298454222354868471856417154684426754203260890054241766008126660569740111335498426530076253186732450045668427602055937150675526640478389213818086980140984118637838396282767005900695231512000789385455 3032843054118625977421154478470951304215118353570865323037798971376773139895939066445358435960872393573070573597142017179626389060539839139320840388929501356860024426620430231327063138591433113456775514) (brN (Nat.ble i 9) 77823137540155615311444204944960088941642435484687211378430313713716485184928449598899896902085226476316850154036864355422296198306060681343686449051619315171894216409273610539601502996435431 615850968364910267682014285686962971743903850861339372434396777120962700550632418084703670612118234523263361487083095507564910210503777995997017870630995259341952676251941743267847)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 12594100914861924322417714704199072438616289582593473708852578477926073624316676031127147849809773882380685002460448826249263678073266831815984393222977226509185495426246 173225107511269930325732915561657015613387036503179728699943681080205819919951738944531944303824657796039016817074206177132111968725915704676711024458327297763) 2014284625604015139660968522862159944410050179285659319279099594099735897197540982585448264491504581330471515072944172364832411701390863851372057007))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 38808569719307619342793306759999821340167217373858392062674451359610732103098208992310653193090153656588336963718428092842599179779138758 564739016689529225445487925899212442748353603730478674154065831093040936729786466345986310524897324744791504981089792168387782) (brN (Nat.ble i 16) 8218034297017282012464244702994073199055180939183318320342599051845040765034885645523700958072692806960425586746566 119588138434006861825244336840028309948031978844422240513705751099697092504864640730719852698860527117510)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 1320124140818214256421472034128396324562595807924565227118620810572137504280037731779853324319 29693730601422912462332514529696176785504838926660775626236712410230246407487786793) 480090619341901857580281021678101737834677157076973447373931098063408590)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 6702410625449379230187516780234387001866185570204024717087169 99717715254471886812661322957163318733116405092814) 1135557270089413286051277069491509748934) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 21021019380632420082075996394 314029385709948955) 4625038)))) (Nat.sub j i)
private def q4EAR_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q4EAR_qB0 i j) (q4EAR_qB1 i j)) (q4EAR_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q4EAR_qB3 i j) (q4EAR_qB4 i j)) (q4EAR_qB5 i j)))
private def q4EAR_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 2784 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1663 2428 779 1376 1536 2737 1858 1825 1791 1844 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 2) (Vec27N.mk 2256 1132 2113 1468 1445 2406 1959 1822 1798 1824 1817 1803 1821 1813 1821 1812 1818 1807 1832 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1663 2428 779 2874 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1239 1779 688 2134 1326 2149 2544 1832 1785 1835 1730 1784 1844 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2571 2658 2545 1575 1688 1166 2338 1815 1819 1794 1723 1802 1820 1802 1805 1827 1814 1815 1811 1808 1819 1833 1814 1814 1814 1814 1814)) (Vec27N.mk 2256 1132 2113 2575 1839 1775 2029 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 2571 2658 2545 1403 1683 1280 2357 1816 1819 1803 1721 1804 1823 1800 1804 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1246 1216 1770 1651 1918 1584 1738 1815 1828 1816 1814 1812 1807 1817 1819 1812 1814 1819 1813 1818 1817 1814 1813 1817 1828 1814 1814)) (brV (Nat.ble i 9) (Vec27N.mk 1663 3418 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1239 2739 1830 1241 1174 2386 1235 1808 1785 1835 1908 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 2571 1507 1455 2918 1564 1360 1264 1799 1819 1794 1901 1849 1808 1813 1815 1809 1810 1815 1811 1834 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1239 2739 1830 2693 2612 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 249 1957 1553 1693 1903 1648 1734 1812 1817 1827 1815 1804 1809 1837 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1467 1536 2815 2532 1871 879 1819 1803 1828 1803 1815 1812 1816 1815 1816 1815 1816 1818 1813 1818 1815 1820 1833 1814 1814 1814 1814) (Vec27N.mk 2571 1507 1455 1005 2197 2812 1845 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 16) (Vec27N.mk 1467 1536 2815 688 1819 2096 2027 1823 1809 1826 1784 1793 1819 1815 1817 1819 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 870 1285 1557 1535 2387 1580 875 1801 1848 1810 1924 1840 1789 1827 1824 1800 1814 1822 1808 1822 1817 1809 1814 1817 1812 1834 1814))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2256 1863 2900 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2571 1393 1339 2871 1556 1479 1253 1801 1819 1803 1903 1856 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1246 1506 2073 1340 1918 1584 1740 1807 1828 1816 1812 1813 1809 1818 1817 1809 1818 1819 1813 1814 1829 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2571 1393 1339 1130 2194 2818 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1467 317 1575 2027 1782 2154 1703 1813 1809 1826 1849 1813 1818 1822 1837 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 870 1593 1726 1055 2555 1318 2326 1817 1848 1810 1700 1787 1812 1817 1814 1816 1818 1822 1808 1808 1815 1820 1814 1835 1814 1814 1814)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1246 1506 2073 1779 1998 1313 1726 1808 1842 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 870 1593 1726 1522 1345 672 1623 1800 1832 1814 1812 1820 1810 1817 1815 1818 1816 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1292 1862 1977 2018 1680 2099 1919 1818 1797 1826 1817 1803 1823 1817 1817 1816 1817 1808 1815 1815 1815 1815 1817 1810 1816 1810 1832)))))
private def q4EAR_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 3743 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1807 1968 5 1858 2462 1836 1796 1825 1803 1834 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 2) (Vec27N.mk 1126 1443 390 2561 2536 1828 1810 1835 1800 1822 1815 1811 1813 1814 1818 1816 1813 1819 1830 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2606 1764 429 2897 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 863 1835 605 2519 1504 1799 1819 1808 1817 1816 1803 1819 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1169 1050 3030 2709 1299 1782 1849 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 197 2677 1738 2295 2165 1810 1818 1824 1810 1817 1812 1810 1819 1816 1812 1830 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 109 1120 2079 1617 2286 1826 1821 1826 1811 1816 1815 1812 1813 1819 1811 1817 1816 1809 1815 1809 1811 1831 1814 1814 1814 1814 1814)) (brV (Nat.ble i 9) (Vec27N.mk 1834 3743 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1927 2385 1120 556 2960 1867 1781 1827 1796 1820 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3539 1911 1725 2249 1081 1795 1821 1802 1822 1810 1810 1819 1814 1809 1818 1812 1811 1818 1810 1830 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 4 2262 1811 1766 2306 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 828 2516 2651 2359 2934 1828 1817 1855 1803 1818 1830 1803 1805 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 516 2352 2235 2972 2292 1803 1826 1848 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 16) (Vec27N.mk 1588 2002 2508 702 3196 1863 1796 1840 1797 1820 1830 1806 1802 1826 1810 1810 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1312 437 2058 591 1941 1835 1806 1807 1811 1813 1814 1818 1810 1814 1815 1814 1820 1813 1811 1808 1812 1819 1829 1814 1814 1814 1814))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2331 2932 3208 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2540 1445 2485 318 1208 1821 1807 1785 1821 1810 1810 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 2116 3400 1945 2777 1751 1795 1815 1820 1816 1816 1813 1810 1818 1815 1813 1813 1808 1816 1809 1818 1829 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 735 1026 2143 542 2269 1848 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2597 228 1969 1464 1147 1803 1819 1796 1823 1812 1810 1818 1810 1813 1831 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1743 1254 3226 2677 1000 1779 1840 1810 1839 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 3165 910 1919 2783 1454 1796 1827 1822 1819 1809 1815 1806 1810 1818 1816 1815 1813 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 0 1853 1333 1919 1382 1801 1821 1797 1823 1815 1805 1818 1825 1808 1815 1818 1811 1810 1819 1814 1813 1821 1813 1829 1814 1814 1814)))))
private def q4EAR_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 2875 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1563 1366 1195 1323 2295 1738 1792 1794 1794 1841 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 2) (Vec27N.mk 2168 1495 905 1932 1571 1826 1811 1817 1824 1817 1815 1806 1812 1816 1815 1811 1816 1814 1833 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 780 1692 1960 1961 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1336 1642 1938 1063 2330 1678 1812 1773 1802 1840 1858 1806 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1400 2121 2740 1868 1815 1816 1840 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1558 2093 2492 1616 2505 1834 1789 1821 1769 1802 1776 1843 1815 1814 1814 1837 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2254 1330 2546 1500 1644 1675 1865 1777 1847 1840 1901 1789 1820 1811 1812 1797 1814 1816 1805 1803 1853 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 9) (Vec27N.mk 780 2055 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1336 1518 1989 1114 2329 1677 1810 1779 1802 1840 1865 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1333 2118 2667 1715 2071 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 775 1912 1985 1884 1757 1810 1819 1813 1821 1816 1811 1814 1813 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2779 1748 1472 1989 1609 1853 1813 1837 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 16) (Vec27N.mk 2781 1670 1417 1845 1710 1824 1811 1817 1816 1811 1814 1808 1814 1812 1813 1809 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1400 2254 2687 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1558 1964 2544 1669 2505 1834 1784 1819 1769 1802 1777 1852 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 2254 2312 2150 1101 1643 1674 1840 1772 1847 1840 1896 1778 1835 1811 1814 1813 1812 1816 1805 1855 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2779 1746 1473 1990 1609 1860 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2781 1664 1419 1847 1710 1824 1813 1817 1816 1811 1815 1808 1810 1812 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1061 2053 1982 2237 1275 1857 1836 1825 1855 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1047 2120 2472 1913 1789 1825 1823 1817 1818 1811 1814 1818 1815 1814 1814 1815 1814 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 849 1959 2214 1774 1927 1802 1816 1811 1812 1814 1814 1818 1815 1817 1811 1815 1811 1816 1816 1815 1815 1832 1814 1814 1814 1814 1814)))))
private def q4EAR_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 3024 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2337 1132 1893 959 1778 1808 1811 1810 1808 1834 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 2) (Vec27N.mk 809 1838 1444 1240 1781 1800 1809 1805 1815 1811 1815 1815 1810 1827 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1048 2077 1040 2286 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 617 1919 1955 1935 1818 1809 1822 1809 1812 1814 1818 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 876 2435 1745 1360 1789 1804 1805 1810 1813 1811 1813 1819 1818 1814 1818 1813 1831 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1369 1049 1569 2609 1842 1818 1846 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1138 1488 2292 987 1777 1800 1818 1808 1810 1819 1820 1824 1813 1820 1813 1813 1816 1823 1812 1828 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 9) (Vec27N.mk 1048 2758 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 617 1788 1806 2026 1817 1808 1820 1811 1812 1814 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 876 1817 1042 1788 1799 1807 1816 1807 1813 1811 1819 1812 1818 1814 1831 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1182 2337 1897 2706 1861 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 637 2040 1610 1806 1807 1802 1816 1806 1817 1811 1817 1816 1829 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 759 1421 1884 1362 1789 1798 1820 1803 1809 1816 1819 1818 1815 1815 1816 1822 1816 1830 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2962 1751 2191 1934 1829 1822 1810 1834 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 16) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2720 1578 1509 1102 1785 1812 1806 1814 1811 1817 1812 1812 1810 1814 1818 1811 1816 1813 1816 1814 1830 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1369 2199 2878 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1138 918 1644 1381 1784 1805 1825 1803 1810 1819 1825 1818 1813 1820 1815 1831 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 2962 1548 1959 2075 1835 1836 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 2720 1643 1583 1058 1779 1812 1800 1813 1811 1817 1811 1812 1810 1814 1817 1813 1817 1812 1830 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1583 2388 1941 2851 1864 1823 1818 1820 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 639 1575 2010 1791 1809 1805 1824 1808 1812 1814 1820 1819 1817 1820 1812 1818 1813 1820 1817 1815 1817 1830 1814 1814 1814 1814 1814)))))
private def q4EAR_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 3135 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2547 1178 2146 2809 2026 2066 1699 1740 1839 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 2) (Vec27N.mk 1444 409 1576 1864 1833 1828 1806 1816 1811 1817 1819 1816 1814 1819 1812 1813 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1538 2419 1948 1871 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1698 437 1310 1732 1791 1800 1813 1822 1816 1815 1821 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1474 3128 2350 1628 1792 1760 1855 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1314 3027 2482 1766 1830 1792 1834 1815 1812 1811 1808 1811 1817 1808 1830 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 980 2801 2521 1805 1841 1800 1831 1813 1813 1815 1809 1812 1822 1811 1816 1816 1812 1814 1829 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 9) (Vec27N.mk 2920 2787 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 895 672 1670 1799 1817 1809 1816 1821 1809 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 475 1703 2414 1864 1863 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 663 1215 2482 1629 1835 1754 1848 1827 1801 1820 1813 1812 1842 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 1783 3213 2273 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2090 464 1300 1894 1818 1840 1798 1812 1814 1813 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 3147 1379 1403 1985 1829 1866 1784 1802 1817 1807 1813 1812 1811 1816 1813 1814 1814 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 890 1282 1946 1948 1854 1856 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2028 647 949 1708 1758 1800 1810 1827 1817 1816 1820 1816 1807 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1510 2159 1019 731 1565 1547 1927 1897 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2899 2164 1254 1682 1753 1788 1817 1824 1814 1809 1813 1816 1808 1816 1811 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 624 2268 1103 2002 1786 1872 1781 1811 1830 1818 1812 1815 1778 1824 1812 1821 1807 1802 1808 1842 1814 1814 1814 1814 1814 1814 1814)))))
private def q4EAR_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 2875 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2432 1383 1267 2292 1983 1798 1820 1817 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 2) (Vec27N.mk 1127 1537 2227 1227 1570 1852 1798 1806 1799 1816 1817 1815 1825 1816 1815 1811 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1949 793 1839 2065 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 2271 2528 2374 2094 1915 1765 1843 1823 1816 1818 1808 1838 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 2473 2441 2225 2145 1939 1768 1851 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 2661 2208 2271 1614 1756 1806 1815 1811 1810 1818 1812 1816 1814 1812 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2370 964 1515 1870 1801 1832 1796 1807 1820 1817 1817 1810 1819 1812 1813 1809 1814 1808 1832 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 9) (Vec27N.mk 805 2142 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 2856 1755 1966 1709 1778 1817 1808 1809 1812 1835 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1859 1223 1085 2279 1975 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 2156 919 1936 1425 1619 1855 1783 1803 1806 1819 1814 1811 1837 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2806 1958 2161 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 883 1463 1657 1509 1691 1850 1793 1811 1808 1810 1834 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 877 2257 1608 1728 1823 1819 1814 1819 1819 1812 1816 1810 1810 1814 1813 1816 1816 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 829 1910 1620 1499 1724 1849 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1154 2563 2165 1870 1849 1791 1835 1823 1812 1808 1814 1819 1814 1833 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1287 2692 1996 1993 1911 1782 1838 1839 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814) (Vec27N.mk 1104 2542 1871 2078 1939 1780 1840 1828 1817 1807 1809 1821 1807 1817 1811 1832 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814 1814)) (Vec27N.mk 903 2303 1781 2027 1908 1791 1835 1824 1817 1810 1813 1814 1809 1817 1810 1817 1814 1813 1810 1832 1814 1814 1814 1814 1814 1814 1814)))))
private def q4EAR_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q4EAR_uB0 i) (q4EAR_uB1 i)) (q4EAR_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q4EAR_uB3 i) (q4EAR_uB4 i)) (q4EAR_uB5 i)))

private def q4EARCert : Flag5Cert where
  q := 4
  kind := Obj5Kind.eAR
  S := 200000
  sm := 1
  alphaPos := 0
  alphaNeg := 70000
  betaPos := 0
  betaNeg := 178475
  yOff := 790325
  qOff := 3499206
  uOff := 1814
  y729N := q4EAR_y729N
  QTabRaw := q4EAR_QTabRaw
  UN := q4EAR_UN
  Mdiag := fun b => match b.1 with
    | 0 => 2597014 | 1 => 3723037 | 2 => 1127278
    | 3 => 1479107 | 4 => 2171493 | _ => 1125951

private def q4EAR_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 2597014 | 1 => 3723037 | 2 => 1127278
  | 3 => 1479107 | 4 => 2171493 | _ => 1125951

private theorem q4EAR_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q4EARCert.y729N (perm4_12N c)) (q4EARCert.y729N c)) = true := by decide +kernel

private theorem q4EAR_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q4EARCert.y729N (perm4_23N c)) (q4EARCert.y729N c)) = true := by decide +kernel

private theorem q4EAR_y12 (c : Fin 729) : q4EARCert.y729N (perm4_12N c.1) = q4EARCert.y729N c.1 := by
  have h := allRange2_spec q4EAR_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q4EAR_y23 (c : Fin 729) : q4EARCert.y729N (perm4_23N c.1) = q4EARCert.y729N c.1 := by
  have h := allRange2_spec q4EAR_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q4EAR_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q4EARCert.UN b i
        let uj := q4EARCert.UN b j
        Nat.beq
          (Nat.add (q4EARCert.QTabRaw b i j)
            (Nat.mul q4EARCert.sm (Nat.mul q4EARCert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q4EARCert.qOff
            (Nat.mul q4EARCert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q4EARCert.uOff q4EARCert.uOff)))))) = true := by decide +kernel

private theorem q4EAR_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q4EARCert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q4EARCert.sm (Nat.mul q4EARCert.uOff (Nat.add (sum27N (q4EARCert.UN b.1 i.1)) (sum27N (q4EARCert.UN b.1 j.1))))) =
      Nat.add q4EARCert.qOff
        (Nat.mul q4EARCert.sm (Nat.add (dot27N (q4EARCert.UN b.1 i.1) (q4EARCert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q4EARCert.uOff q4EARCert.uOff)))) := by
  have h := allRange3_spec q4EAR_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q4EAR_Q_spec (b : Fin 6) (i j : Fin 27) :
    q4EARCert.QTab b i j = (q4EARCert.sm : ℤ) * dot27Z (q4EARCert.U b i) (q4EARCert.U b j) :=
  q4EARCert.Q_spec_of_nat q4EAR_QN_spec b i j

private theorem q4EAR_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q4EARCert.QTabRaw b i i) (Nat.add q4EARCert.qOff (q4EAR_MdiagN b))) = true := by decide +kernel

private theorem q4EAR_diag_spec (b : Fin 6) (i : Fin 27) :
    q4EARCert.QTab b i i ≤ q4EARCert.Mdiag b :=
  q4EARCert.diag_of_nat b i (q4EAR_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q4EAR_diagN_all b.1 i.1 b.2 i.2)

private theorem q4EAR_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q4EARCert.y729N c4.1) (Nat.mul q4EARCert.q (outDeg0C4N c4.1))) (Nat.mul q4EARCert.yOff 6))
          (Nat.add 778850 (Nat.add (Nat.mul (q4EARCert.y729N c4.1) 6) (Nat.mul q4EARCert.yOff (Nat.mul q4EARCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q4EAR_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -778850 ≤ q4EARCert.y729 c4 * (4 + 4 - 2 - 4 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q4EAR_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q4EARCert.lin_of_nat 6 778850 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(778850 : ℤ) ≤ q4EARCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((6 : ℕ) : ℤ) - (4 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((6 : ℕ) : ℤ) = (4 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q4EAR_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q4EARCert.y729N c4.1) (Nat.mul q4EARCert.q (outDeg0C4N c4.1))) (Nat.mul q4EARCert.yOff 5))
          (Nat.add 1168275 (Nat.add (Nat.mul (q4EARCert.y729N c4.1) 5) (Nat.mul q4EARCert.yOff (Nat.mul q4EARCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q4EAR_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -1168275 ≤ q4EARCert.y729 c4 * (4 + 4 - 3 - 4 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q4EAR_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q4EARCert.lin_of_nat 5 1168275 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(1168275 : ℤ) ≤ q4EARCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (4 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (4 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q4EAR_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 302 with
      | false => true
      | true => fastSlackNonneg q4EARCert (canon5G5_4 ⟨idx % 303, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q4EAR_canon_fast (i : Fin 303) :
    fastSlackNonneg q4EARCert (canon5G5_4 i) = true := by
  have hchk := allRange2_spec q4EAR_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 302 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 303, Nat.mod_lt _ (by omega)⟩ : Fin 303) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q4EAR_canon_spec (i : Fin 303) :
    0 ≤ symmSlackG5 q4EARCert (canon5G5_4 i) :=
  symmSlackG5_nonneg_of_fast q4EARCert (by decide) q4EAR_y12 q4EAR_y23 (q4EAR_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS bound (`cert_flag5_q4_eAR.json`, `|V| = 4*(s-1) + 2`):
`16 * totalEAR ≤ (7/20 + (2707631/40000) / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)`. -/
theorem flag5_q4_eAR {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (16 : ℝ) * (totalEAR D V : ℝ) ≤
      ((7 : ℝ) / 20 + ((2707631 : ℝ) / 40000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (4 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(778850 : ℤ) ≤ q4EARCert.y729 c4 * ((4 : ℤ) + 4 - (2 : ℤ) - (4 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q4EAR_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q4EARCert (by decide) hn free reg hord 535425 778850
    (fun b => by fin_cases b <;> decide) q4EAR_Q_spec q4EAR_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon4 q4EARCert free q4EAR_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .eAR 4 (200000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_eAR (by omega) hn free] at hm
  have hA : q4EARCert.alphaS = (-70000 : ℤ) := by decide
  have hMsum : (q4EARCert.Mdiag 0 + q4EARCert.Mdiag 1 + q4EARCert.Mdiag 2 + q4EARCert.Mdiag 3 +
      q4EARCert.Mdiag 4 + q4EARCert.Mdiag 5 + 535425 + 778850 : ℤ) = (13538155 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-70000 : ℝ) * (fall5 V.card : ℝ) - (13538155 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((4 : ℝ) * 4 * (200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) := by
    have hcast : (((-70000 : ℤ) * fall5 V.card - (13538155 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((4 : ℤ) * 4 * (200000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalEAR D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (200000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : (16 : ℝ) * (totalEAR D V : ℝ) * ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((7 : ℝ) / 20 + ((2707631 : ℝ) / 40000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((7 : ℝ) / 20 + ((2707631 : ℝ) / 40000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        (16 : ℝ) * (totalEAR D V : ℝ) * ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((4 : ℝ) * 4 * (200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) -
        ((-70000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (13538155 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Exact rational 5-vertex Flag Algebra SOS bound (`cert_flag5_q4_eAR.json`, `|V| = 4*(s-1) + 3`):
`16 * totalEAR ≤ (7/20 + (2749821/40000) / (|V| - 4)) * |V| * (|V| - 1) * (|V| - 2)`. -/
theorem flag5_q4_eAR_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 3) :
    (16 : ℝ) * (totalEAR D V : ℝ) ≤
      ((7 : ℝ) / 20 + ((2749821 : ℝ) / 40000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (4 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(1168275 : ℤ) ≤ q4EARCert.y729 c4 * ((4 : ℤ) + 4 - (3 : ℤ) - (4 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q4EAR_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q4EARCert (by decide) hn free reg hord 356950 1168275
    (fun b => by fin_cases b <;> decide) q4EAR_Q_spec q4EAR_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon4 q4EARCert free q4EAR_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .eAR 4 (200000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_eAR (by omega) hn free] at hm
  have hA : q4EARCert.alphaS = (-70000 : ℤ) := by decide
  have hMsum : (q4EARCert.Mdiag 0 + q4EARCert.Mdiag 1 + q4EARCert.Mdiag 2 + q4EARCert.Mdiag 3 +
      q4EARCert.Mdiag 4 + q4EARCert.Mdiag 5 + 356950 + 1168275 : ℤ) = (13749105 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-70000 : ℝ) * (fall5 V.card : ℝ) - (13749105 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((4 : ℝ) * 4 * (200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) := by
    have hcast : (((-70000 : ℤ) * fall5 V.card - (13749105 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((4 : ℤ) * 4 * (200000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalEAR D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (200000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : (16 : ℝ) * (totalEAR D V : ℝ) * ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((7 : ℝ) / 20 + ((2749821 : ℝ) / 40000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((7 : ℝ) / 20 + ((2749821 : ℝ) / 40000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        (16 : ℝ) * (totalEAR D V : ℝ) * ((200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((4 : ℝ) * 4 * (200000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalEAR D V : ℝ))) -
        ((-70000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (13749105 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

-- Certificate `q4Var` (`cert_flag5_q4_var.json`, q=4, S=800000, sm=1, M=20)
private def q4Var_yGrid (hi lo : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble hi 13) (brN (Nat.ble hi 6) (brN (Nat.ble hi 3) (brN (Nat.ble hi 1) (brN (Nat.ble hi 0) 12032406426809466962823890380716008467165503647859518849364540403631088076341632220518661497769243679646428105196636831903097245624982366132674733430543073364408482531446334965609079575471183907430628287019715153039705901362759176483930471261005956213825778907595457394319837871503271333100 12716608464497253630688445636986435095436265848892087110097962471789136870451510969971009746581933158855992420829489021605147598288100121903146589766269358637094601159496645480880255960194201809208634510766707146510487424330097287444936805960007886109291115821012349070314735468882071607500) (brN (Nat.ble hi 2) 12716608464484724174951433192580630343864301350760850239971013037483708879170226917847141120899105802720368687401122098677633486185716469014639674851922757007982174251703605791811271894872502123657464636560085050143905021460907258563208082092901202397275937733422750233751655882363932727500 12716608464497253630688445636986442163338759676279923032696252048106423250517247246744570156720064410734096121182507141073468158226469492087027939151643329910820238862437167057045616649062486837982680458388546304493359898456023680563281804189999051489324596714980557539988434114937524279500)) (brN (Nat.ble hi 5) (brN (Nat.ble hi 4) 22585289116166840788389460579034529500647023440462804157485486847668776396604949144229166153983740180628301649905203320343989499818589652600478923856962027724736481463785281522536276788433832446261511084405443271750018585767953916731627474188189114005332056278222969713306727520248695607300 18227922968141024520586848515538646487982082040247582356942782225862560226047581553006801725522396564947353194135185666444775225700939058988876339527576145132368178105048688804003920066724709939247625582742484867496029204577167857747555880437447936888487496128568634242266534788660942852100) 12716608464484724174951433192580634758551340201571603864194104002896476715973525807844277733500253125364612841620751026630051348683699036066234025403049686759461545690281275465288374368022734211862561561042036327603119949956773780604482761504430382169136012630202672164132076153360257079500)) (brN (Nat.ble hi 10) (brN (Nat.ble hi 8) (brN (Nat.ble hi 7) 18227922968141024520586848515538646372889486996264571999550236725309744822459029556816971689263354525061240944423543228594523424577718782826186969591826758959572769460296311946230746547362325480975564231586410240579064070114019274308364978709953082484585887716172381388946489735692638212100 20967286929239277685165708711796713522789529183756600105095182619385182473632812041364697342155842422880819741715228264176661936044865982155933785480830195181779695601165508136198849132954993220809064089847560663748465320380374235818553791302290473525387358087736223629423909837730552124400) (brN (Nat.ble hi 9) 12716608464518101400792913672634311498229598742983595295259973701248852773183370099811010079465899027598805236809422963576428333443098099399688408098271052802866101010779724136899553218890980436889249450747835533259415197966634879294419679859769540660180711787241761674435533303424913463500 18227922968141024520587456040425078630029819495576434566943697967110388337737103134777891587083893019113298960445776808916509309842180728768051395013919620116047878593590115566766804295481929892936481163379008341445053029366557132674188346381281884118885756783408514336221397684231297028100)) (brN (Nat.ble hi 12) (brN (Nat.ble hi 11) 22585289116164919486837546768368182607038826134085328832008945238478633735241719504801744343345587626502372461293572746852195765020689465116532861932703692298233261450417837754297933281611684553661997409164855889004519007339085926488303113414829000765821967013589707805043112977281485623300 20967286929227440506585345051743693010358376674383354766888095748056556363044928729251548810076149983400891891002634313361505348881575756166092195481210113130916728657230445292754984696036694656268372073691833156543761067087727504146076101650950286008107904816250724290714853174942701884400) 29252701179554100596211549167647200346623981015923870678284418861818097438447797691030142795236847126842683045010964621831438677349076571642232771208244188676218188833617630567748746932302313327532899992436007168970290525606154206801233578566129967408503304840716536670078955948198604974600))) (brN (Nat.ble hi 20) (brN (Nat.ble hi 17) (brN (Nat.ble hi 15) (brN (Nat.ble hi 14) 29252701179554100596215435993566158016932999854562191936145757339270795223979952996858608906760475126634423780840546577247294663296713559173033113367523423697880666597111920839343295734764274301810690201780155810686300414864984676497263135155294387541448448119747376444016475176997761198600 18227922968140481011170002907095612569007700335517477378383491217275613324258783993571018114675431424232994314707539340803962555590719750161183907777900773612314591135409206468141129661699974722418153994654264704025476458362947666373198970844752169545567675925593468227044549848120645636100) (brN (Nat.ble hi 16) 7062633276196395428204363070743429390317206810839270909829977596189439887723953078225122463407203056143904423660238661208255219993208531407248190555066108296491493934038512880315353189220619489211087525020736222883321888892064375491179826265598260394640236249616414533113690907619425355600 29252701179484773138841729625954437231850040089614104534639943819485582862293715930857305803717554138630264019457883874039978616333748888563547109860857734770290818031189737487118711342739291720659161527389056480592824074808088500751492767115496700505916893705612258020557156298138857646600)) (brN (Nat.ble hi 19) (brN (Nat.ble hi 18) 12716608464518101400792913672634308845014143766406512997713909203358934033543411587987329085379597485659189787178886096921321782028360838890593340676463158871846780682766802506437060757948546492661816811601613208160021244208639917377087121988763684894925246796479477688499890348525785143500 20967286929227440506585345051743695516978442241714177030049090747356168702443744150076652342707427658319657338005790684572573314296186073608843858680523923012039078998795567955097813941870496948070144367884008716936387261175020105156782215408435546713639786111520406205133337614307105084400) 18227922968140481011170002907095612569007700413905717365009090018208372285878432030777907821636004041221160801532713304306092677022701624025833750406561735894350333345833396758075401158923114456643259625386411450591875389716084772767422055931700722052137941996424161618956577794365282308100)) (brN (Nat.ble hi 23) (brN (Nat.ble hi 22) (brN (Nat.ble hi 21) 18227922968141024520587456040425078514937224373205184223576959328082821388531459533149758715640435048320797551566012752938191047428547174833154538255414606084203072554967143923446651176568350297976470779219478910156952693374879787015368789721946182236088750146418700885595236563000973316100 29252701179554100596211549167647185665963846106677820278234640560803887627868066859426771257090882506752371155744834633036696658146382438633443012293616212955211928757088103314242379870462906121465755785892339493276785431199501525321016944895023583437695661432704402745982173047274090670600) 7062633276196395428204363070743429390317206810839270909829977596189439887723953078225122463407203056143904423660238661208255219993208531407248190555066108296491493934038512880315353189220619489211087525020736222883321888892064375491179826265598260394640236249616414533113690907619425355600) (brN (Nat.ble hi 25) (brN (Nat.ble hi 24) 22585289116164919486837546768368182200187397329372808349997652223011084679163770382696515429582647857860142441754800007049401223127907948347518467937879393913174086342782777250473402185674069734665737533565505522688120691973455329852847128535854107232685361902964600129032204881637051191300 29252701179554100596215435993566143336272864878370318504182906386464310752392607955737372378043691556049644817059231101627612898468076577304261648682976838521013671613134044415793620506713822017868276493835189606216747525431177233478221647671783587719498823495242724260094589137829507246600) 29252701179484773138841729625954437231850040022668281503903654107431103863140597795883797650574544837430626497588369524584325176795044501409724942128059043726536276974523389924471670577146241750414294731078104671782815673465596561369576633949294362974001121148617252961833516331996033198600)))) lo
private def q4Var_y729N (c : Nat) : Nat := q4Var_yGrid (Nat.div c 27) (Nat.mod c 27)
private def q4Var_qB0 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 25965392980012866144580133514797552948865075559097114829014310617240576800749110394598326149876006546584035196280518602098030372569878902729290443218974654606176572040906472448677196539057516659729956432716162987105721161732920565112479798299331689401048305955347390084265504416018231270386 388434149718589957121703748154437981111914647660285338982607603417886085452031456110922798838884977156720134173610552370141902858549754010254738907854199260741361944433274719559794438282440509190936006461627538470037450664616218407192766707124295618260657997168783849483729466021) (brN (Nat.ble i 2) 5503269429905412788960210393830362433397076367505356613021526732473972425479995945401205707163065205664639790275610332193751144316526899756024544427820396560540777799172570372454248910779363194919714045058239328054065248117213900149916297878295434210484394558401701963 82251247082973765175568161185954230792087890370456238904762868525728356533644773309991787051893206612149091372335693557523332068957557005827812163043336461864579189658827836944599284574483447364623394200033912990932723926951796459371074111986897648780145410)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1166359707720728860139241269094296600765784581964007760522039271057052923048714676311876561887645576938487893709737861588212891497349373799535348466440345043764998930022207448160006299376503310431858191166987308024387574687278147881695166573213090 16845875770789749810014126413802056756151506018979981384025713386082342624547478713430631949034871401915988940853890339564548597171523509799454514512347248554010423786363040718922236332552750972240248727592173044713287488447886700552768) 246774849214909710913369926552067928045176035168077828677899837030382875295662082892274321874874353234000414536860486920426016264909852187759218614958510204510950681772062773704669141191876413096486049776832636233979262038226)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3567329200942926437437696606408609571863378021203976412048475287305851638357979101905346779087958018033494135608793469826527566574273079601795368435170013487426794277824068006732996940347704295086706670820630962743 52847233512366726467739779229173602713210509632909818652299323040454314877567891672101962044732881348061408615457790985437848671140891784135169164964602755508496667293574502664579750081719007295653388024) (brN (Nat.ble i 9) 781027251803010088177005036077998813798838566680268839821414232943957873103855330538828529368568649648219469024825955628022974885136690791468225496559789663633097532043143117241578805309567542 11075421246528619210789133406860085017217371357194101724603340826962313202306709072929711729231719122811930793242562014470656226901932399141300836445998779679822288846122332844092947)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 159966873637403253809657769340302173416447504450336706699050130347106299453084327616373301066164070878778493829922687445997658227962773647666813774829717345967381893063472 2345247307182166706631756456220039799288617135872262633850635275324002743348518371267200273792107119146711783167368025030688049136442171374357730665012833447384) 34374968014544499663211620944641315501256262303746393807574640287498988772885519470766735423149068829843601463144098194464986442967776277771712622158))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 478270893637990815432886761959374705071559510800779736753380950667833411786401609450127401000466165843258610166549422453991895632782193452 7173210955657150398734412077739485532019065914051631985031021266248062220999949123393112622238429159017658523906665799970956842) (brN (Nat.ble i 16) 101281960424884557533199599484383401927172279919421741406640563392404652734819384450609516228023090400015261885427064 1511461746604423011180799499433291594411732824776355072037066423696116342771928951494079931711889444337704)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 22250242591949695739372887647875498941928877159214369592490236433093647319740993061650624047383 321647482598480648467471554663619779607180448889219700554360609863701706098839887703) 4764952577042404650329741746308798671358153837388099287544712746868776961)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 68111088484198477307690600403669378293392470469285782150422810 961688794770414612395738420105288994391382721460974) 14351742819588217428288428820643328456535) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 213670276450702269996712173831 3039197886097289301) 47210634)))) (Nat.sub j i)
private def q4Var_qB1 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 18611634321796591562408132582855388164710143311114824515354101047918260912812475286505517239276005272343336282805310388326226938833233676904740024345970356068379467138520454196990775598515828284265289790842451258033201237488796757345745851035188074840135718540736917804744790974760708267034 381379634206453609211554110568677068516507631623238408535026214554906382990779800312250378913051243209576552752898852238187578134674684477748275234786109324861454214835434855317115467964227016526188029292057664031792748196313440618841591108601482255729802837183535769775528145487) (brN (Nat.ble i 2) 8475721993061861107637372782720751798089375742651845819819970695476079354951784761228837170005694705672899713363450744856240381481614036942975527318631201923168482321239835004109699916868031864309819401299696742203809817452505050495588237950466305697362531685896969876 95109577962432389400305662108623204191125865724964690226996198728342808061213632298702678056778009696664070240936467455370943693500726185485658556352458763713603803534482123244196248613409740277530179406667675227562432788360325839192611418624831971141604715)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1737969670934547668242058244436703384102677400823059469692810720147917373154202033335471774648320830653856402924590480733326213352941842652691895176619855052023992118078944531676873622165642947622975236278527826123540930640670526436137982217672171 16985837020356755138444749081715567271806731338847948797576543154947258729740581506920385397817730095039486468853415472655979956712590266464403765434054684810055268992422506457489706901518772856988889906578037040048988912862197699038537) 188473191349712138123779157384530491780229031966553835512826185268779949760891951119027381455667949910131654297866212235455410601023801841307993398174974245003664434259046163094664592929808842551104285802343892782796076410403)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 4791917749671538253932308778788625685202413327637318705443653901449759099018085732004058532054153909848336146074026318765949266243940274225940693894120960112297554993244230067651510482614427878839527121320786743346 46987793663703092411613513553893431411068024640516450734292240063280268667402021137096394155839560640674663775990648955903534367735506178405031339185268120499351044102120851552464201704424291010539352086) (brN (Nat.ble i 9) 1204734146855961483855970189822554152724526522224146838267938498902777951223789346054777584049836841494542196756993304309961184028953872301657208903794723844774192796558558419740402434923344643 11439469832316261083278033998710408613133492448152270792975899214411861614387489180077715686236208884989526068710289843930941038589317825687384046606782389137373466732546567215162548)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 50021342184551623998003862691311312939702532538314840426607670600952881745262348083947603526307062441728411627953446633150766701232328614575732690908412386730915313471827 2186467384358528901845628312756545534586450903483513850903043960932591887691023876501964295687964685045873463182115021230867625305884169982907205448048309941575) 58163073802824096239263766429593177796279757457818244404172829337386348456042767346282466295401626412999579740114198590734354872876526927597111332910))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 497013697142872532166610135655204395969369211004168593313438066550399504406261913566786686085542213462478921640825850674971096057081744713 7403902381398668028643118785288229559782812640765841495372069290807005823282977225222708230174832916963023364413227497598657637) (brN (Nat.ble i 16) 120563800340782133862263094000014902964512097765693825787819830388243239771313059082647108215092247553556403258634960 219874711982092057963454892685998692195001981248082010672169153683262527460069564045007879358390550223444)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 22935810133248899394780442219678626462383859341398533750551693169663065316264630051720491367613 174332668811191903996473683219374577007823835646372701144582657073090741995285761837) 8613760776682706771431562764779651829171229441721477016843441753687102654)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 59484332403509984580700571226431671795089183811728667565604467 7515369090961284470493640916984036836438) 14542857961699598395102271253457090104649) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 206443147896514345006913263703 4337195826861029306) 89899915)))) (Nat.sub j i)
private def q4Var_qB2 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 9419965167513830874932482787363427530791817693533338057081000712369348467530340484894754491493516663853528443029633259803453710855870459034347594309855798247665240935808332857299560939263789173464429969710955625864016097465194390883265693360935935634460586377910323349647545071294743550282 459849367905547375131900955885997595857988364627830808513014226534468517833256974527611273339163667349969779773907316148164373910833870319883003220269018065791295130146958412779765809008174633744034336334363569249524037681188976935540795651462559130445542874385709334407124862102) (brN (Nat.ble i 2) 5489983736063961130010925870299178421811454731488557106083525263792025708390905606869646200250334539805766043962158507052786634569304845128137847247989717713613610082682237098813097977993233922240071602624117378477544351821078757465848059577856239093498485291908875330 114710768727545344035239113285830696004248943116673703580598723970746780207601664883196520663425411459498340780779593059391594417784081914848511117574535028878495616605540494176945242788014405861035435719602528491280774518731959420832412999194903416409139372)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1431761294484479220288726397709091225151426435205240606577842687103696090538322809497168501808347867130233728900203239871971150737891926941076281321047583050094169314815028361650113163880655151471682203196703824359539988704889837880174755095479749 16985837020356755138444749081715567271806731338847948797576543154947258729740581506920385397817730095039486468853415472655979956712590266464403765434054684810055268992422506457489706901518772856988889906578037040048988912862197699038537) 204654581738233598480096152856060086015098788234231397386056538058494166006747701786068624885284097593412216570491968559557890134693666921415684142884631736533600044939666296772527501954618521112751899892779047556965840426212)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 4201989206208442695305444733171662613147579419274432744318765307219057281829575948270143185134101588903252116236728038829381653241928939716052647127067058425415848748694324785075598914849148092140175343798600046513 85422088927320869894715782089655083680192934839652875588466587088604921452023410068768764340150810578910514048311730852183232193369470292050079932841564685860967388820344000877886999840009937218668821462) (brN (Nat.ble i 9) 1089271868717364618827181982113221040022080994272030801047967204708590239797340708525029511911033193223608713430824927453429095508193490416968734127852877203068876376292373228529430543341685547 13595928763104560264867208936554708776412937466724734602661354418538811337024018462860480375815237496625900506677763855855019929559679324494961256215122280710346961384050095742225467)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 161290166145232330178330660954055984356778348604335892122800993663735569709155845632476861635267293510637625516859159020190831572509578315254632810842612404059184281931081 3578274890034496023576108593849615953630654535693900173374423749244863510156195054465692804771829837553279235342659976303768403740638575205888261196934164743863) 54417591356531397996163335735703706432013808998320932859760492921164598232098289886343105410784571365415496399166936051640051680524716779911794094684))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 497013697142872532166610135655204395969369211004168593313438066550399504406261913566786686085542213462478921640825850674971096057081744713 4871003171779105236341215534845202444163880007512812822111694250460082239867163070455744599311398378574560527153691454969183934) (brN (Nat.ble i 16) 41922351715165467183949421708553610718488351478770407728576185195977451951912331769167437235179466256528750435859703 1531541699356907166189445390877845748963574524178780311532634863285322645267753531315520478194086536006985)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 18454701988315298543769525700906233349015669035560512887732238803042804402118150976874300287900 378883765605002124120585321117298044841665555091625906931293271239774319753443644981) 7702045202481367113424340124891271982320129290503405968356736227540432203)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 46257579471441589265234555044026352989489108220360713095321212 398087748047758328817033562949715340756785187222392) 14542857961699598395102271253457090104649) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 146352668339102062436369364327 6084716177338112266) 89105837)))) (Nat.sub j i)
private def q4Var_qB3 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 21646976219399562791206312642974214101087149542129484007917286108952108945245184198795193985385331405911869525719267789055486741105125548756573403227197712813624189719210701167735104808533832008207050175852299984373004685849567605053224522908006862572102118635281950538856223094394947837997 270937168921587855474746218326514271855555464330479620166924835867007082349663486608551199042965475362431671871082634598520842489345238904001925533385924344796163266340170012791578967773933605159332635470570868830402884140651637307451650115771826918640904702201952908928107776522) (brN (Nat.ble i 2) 4851767348215684465366775017023278278120253348057835401908394450666729378148468716149950913841766358544620964666795797301410471114797451315737940523302737692765238830429179273114346820245859568956781202859844177286860086507422085811481991329479757006302483141913585385 85518672160549722292234001388972011190934801636377339321437822002122632044569167901519586953627444501658363112555777315563239144479415736529908551217917073589716195999284042288172261322738601255548993071740110327652162707518729806277666371427854477400086632)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1023945688044811595792697554813020197013604522381287843112626251545427748332916637607443177572612267473129135287756170997932162568995903405174951952433050188789576363976750534897742038981885790729940822915936895277674181184779876297974284847762977 20240156385672750917980680228870207577071876677754383158573337461718757953909648112776704897987032291945193459029541079476895677707310639132192991333650758042709652596464477162315075650384787150448108175032903457349757664786139614218900) 345537583619688314767133424176972184811958104418387657983956202983685449215937395586656191743752022401177274498087713778847118945302261693956739464388228814297827852508821228981713328781297637979442110261313992837163794444344)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3596890898233496352477559101343796097203058214729202469492632998616494708756286377007529219775121156237951436881423213503141328283092767653259035376247648574479179713365594407875330274993250444357572453847737814345 34969224251345042711135498105382433369200291287773754334389908804714900354428632813678373600070520602165912580831647722421830380203144577511282127863608035341214859607898056722420605385708619703603813504) (brN (Nat.ble i 9) 812091074017168507739560558433796428774889514460527265820153950939846495646573897058047991764048324421952854743515963389599651584501331416600213889138203252967932455104809719411360764636304849 9723356464604984581499266385103225050750818540395334001683473794176772153399972476435692167918284280004526879946118424436850930769854463350172593687085950033853469921637015844901926)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 192195173724626038234601489508370628869402254731514757213437748723257341187986138768999744370534167695142003697317554887721046923940480835872689090415964494224819260425311 3347332992687938571391257180865143459296929492637835922028301530609046077241363997196939774019645406831271839597064536677414816662671497449339359147582202450182) 50150353148645701166137114865487838614166079869694712625767580004805908440185017670867872848711866188707257522668133605181872618963244045394239956244))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 714069837285935014930801077970915029192852886735144444852910073164982696123603549771878286883404340276051453895877533619285668655209778562 7154010798084712830865467090769223028620664867218408858932553238835706571737726031093592437655732828893435483899664136271442743) (brN (Nat.ble i 16) 105246744179170888167867278307172547563698855625705963123221733992318270051731369286218756976990125003902832085814601 851919632613425747332102036233822432519912231719818579258840048416494020589708722838007635923031527395942)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 31156387178612164922837566399765975128115068291640566655179727161961998329407002519225861026052 324316569862285163806650255719886549563672923652307905798060520315199473045874658633) 3152958074994652224314778065137079526549442076742822655078616609841604083)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 67934074521811489817761854551043044542282268089874304014622929 999377589373967930932773465742706063020682805759305) 8089654972037224447736116721051882882691) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 308517222204524782203846661427 3079569960199769417) 62561306)))) (Nat.sub j i)
private def q4Var_qB4 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 27312483920850295481520694590857730640250062356139515446262185762592757137933195283531055557802663405654618708936905748598216464702497315999040652886444283379039744173578655871086333632704645227722511314208340184368017588917241697958230201972609972737489450388824937689870642140349690216682 466190685799213734137449309069427692208716065538532829439999270081395266037706370872917842712941034102138435630440096511705309020832142032122543655595552207580125083989409408537915078484250706205110143166780422351430641111300933411148363333450395129264465271463213155055028507991) (brN (Nat.ble i 2) 4952267076605628344528862859576500693051630028776887502207186052782893383314243442339528892079936474124841384380364708578005994237497660965037473296308754745488051598154486919651300589203375816498224628002612629876873316580991672963196384584027201380323795172883850981 61707007641920823667009234482802590401003941160729689373667789119302602478230592139277945667013813444618232260877580165707361588675194250596933075272354621465772248677674046266382508730937990828473655443423619786663736976017120227689839744137604691449713950)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 897955013966760448859179156681687139529972573664413047718941936006827248272084251296996149984620664957956778360121220968048571543143666980746701274601487290667667704535004698629521292516972302213205973041912917234020175620794513409941861942531408 16985837020356755138444749081715567271806731338847948797576543154947258729740581506920385397817730095039486468853415472655979956712590266464403765434054684810055268992422506457489706901518772856988889906578037040048988912862197699038537) 240158305854029753327126383997176828853831065385207965913412860952693665316695387203485862802057017439037186937048275660356611132714888597238057712303976070906551700411120706835825856174288392004984429196990381232106257659364)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 4426743634182571352536412128569920124116908662851166416458240965034063363467520802693218974361868088069363811396831091917587529178616427559142396455355884794454683279828638099623923398560209986483726743265589433639 63972644949623552258010869884312101734962202607455393470636687503209516379503641036715700496508562565834553284289814966003434006775976567936966383793780476866274766277616295920642740255658094085418134800) (brN (Nat.ble i 9) 585943139437639875171074597137369195967028571495957938209648186305145983063396183705052324927099249417198788807825415541434630493721863652879701091110170698786874975674577268041529610843297098 9248768255071954687372839955784302287227517020661400245356574001045777987766968984954243347177119697014067648296852856317974541718587308293522867736834577732674254572151250981031545)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 161290166145232330178330660954055984356778348604335892122800993663735569709155845632476861635267293510637625516859159020190831572509578315254632810842612404059184281931081 2888585577598302872203027602739020242873722706386561402867700571742792296902644262880628721057465047463576107413824396813025833679128662757685386088636385695038) 26274580033579006932347618813203547950913578641407516798030589447378220612549699871598221808500723028038464549175239837592840277409904051676181534048))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 497013697142872532166610135655204395969369211004168593313438066550399504406261913566786686085542213462478921640825850674971096057081744713 7232501188160277265220213094365381344241456987280523656422709850454695761527719348185734795487110582507432578725650829073435977) (brN (Nat.ble i 16) 105246744179170888167867278307172547563698855625705963123221733992318270051731369286218756976990125003902832085814601 1531541699356907166189445390877845748963574524178780311532634863285322645267753531315520478194086536006985)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 27428750095044654958393645864756993774406394894685218372051927029759767597324699347632985314554 369364722293966130472901910341912212873792454446754649826959699437131424802963521808) 5808267022807877848874507950025889066923605608433615004084057234486170941)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 84521410872114495349366124685466651853095839531390820959229267 920990693009474415602755846118593979682563672641043) 14542857961699598395102271253457090104649) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 240887465669112201484500761499 2525418848586025477) 55153983)))) (Nat.sub j i)
private def q4Var_qB5 (i j : Nat) : Nat :=
  getPack 68719476736 (brN (Nat.ble i 13) (brN (Nat.ble i 6) (brN (Nat.ble i 3) (brN (Nat.ble i 1) (brN (Nat.ble i 0) 26672529930063323428074240819429797715646222452617087160776111716558606107905044855519006741610183664943468679018279565784835945752466433386501611610327377493993337434392922423028495369478809498643960550170779814924846149825408019783917501979650213399623486435091930962262120634859619137417 382473161621044153267602171958579811721863282162928713355211589679963046855424320687643893886639609238847428964732824241958938168537939462226625935369695761348477104243021147228942065950778740287201315931117695470335037687852612672493735675207746343736764231082863155391075599926) (brN (Nat.ble i 2) 5852785233954378861306048385636068999977236679582400767732399884057916921925827269361925960524206387406940923720180758462240794306977332235583169016412080991250456051988099253192223221635910887852873771951474086169542050965126589448233637362777947740734989578488556548 72461427983482798511305942169941759052898764569634061203921150317377799388277996132819131627090606474540771371128281606382633641239284206762172707399966298160708170803623256100768767510774920856690386409350540616156221933239922854259583728210026467783759474)) (brN (Nat.ble i 5) (brN (Nat.ble i 4) 1204457772840655853809112392760124077531416087281201854766858334536655835766148522655974341602592494568548659633774325703873885172272529536356870478429381116103413380585084097345113904748517522300824414648913383803400421467145519138382112509224274 16985837020356755138444749081715567271806731338847948797576543154947258729740581506920385397817730095039486468853415472655979956712590266464403765434054684810055268992422506457489706901518772856988889906578037040048988912862197699038537) 221206408849045355754866567248020063001720563637587410364662420470253387649427606340467754509620858749507323086525327983988295631335245602914957863769985986171153431958746985308331874066525275411689697971115039986205246510242)) (brN (Nat.ble i 10) (brN (Nat.ble i 8) (brN (Nat.ble i 7) 3461124796877883049281755284833966262956789601605362528819425220664143653967377977513526452775117752387793155994883031970588321810796680765960902327614456839326023094823429156050927911081574501742752918933945079569 50713131400745149887475476326999002949409180431295867844069505931429430583342282854703576640976774986245396203244463504233152148515185438840077123532016256422755279846140539952417705923279235111093904152) (brN (Nat.ble i 9) 835442670597395078536716011619369874469826863494624811612069280697662604850140900819520467844025026418508986390713852733805653578809294649687058257087418015573949164818059797477758157196251714 11056548947593147353728125992740709432129501998706825226706702109510401389549115767670495923968418264604927713990571018936845306981979891855254693476170051222072619866913075320740670)) (brN (Nat.ble i 12) (brN (Nat.ble i 11) 161290166145232330178330660954055984356778348604335892122800993663735569709155845632476861635267293510637625516859159020190831572509578315254632810842612404059184281931081 2109298222081265610301927118635041025438294554912437883060046341210287285991159826736822699084826819591734207062516667376736033478809897152352330468003159102928) 30823745059817745212478935035881696133941311322257400386887688627769264885716084492300538757057588289381033109724621491511008400757723201416551906561))) (brN (Nat.ble i 20) (brN (Nat.ble i 17) (brN (Nat.ble i 15) (brN (Nat.ble i 14) 497013697142872532166610135655204395969369211004168593313438066550399504406261913566786686085542213462478921640825850674971096057081744713 7232501188160277265220213094365381344241456987280523656422709850454695761527719348185734795487110582507432578725650829073435977) (brN (Nat.ble i 16) 105246744179170888167867278307172547563698855625705963123221733992318270051731369286218756976990125003902832085814601 1531541699356907166189445390877845748963574524178780311532634863285322645267753531315520478194086536006985)) (brN (Nat.ble i 19) (brN (Nat.ble i 18) 24027459005945885991943920696101156721404104279304093087405585857357587594946289121216548412214 328003230769937620733015596123447782280015161769554148141814718221759569086905208714) 4574833139398279852664835059490670446193409435702777384848053165022398681)) (brN (Nat.ble i 23) (brN (Nat.ble i 22) (brN (Nat.ble i 21) 75961554351654773039809581153500448754639012644462884799011860 896478650517096807245504648858026374361200794161272) 14542857961699598395102271253457090104649) (brN (Nat.ble i 25) (brN (Nat.ble i 24) 217911566015165191650889511028 3151886970264726928) 46595328)))) (Nat.sub j i)
private def q4Var_QTabRaw (b i j : Nat) : Nat :=
  (brN (Nat.ble b 2) (brN (Nat.ble b 1) (brN (Nat.ble b 0) (q4Var_qB0 i j) (q4Var_qB1 i j)) (q4Var_qB2 i j)) (brN (Nat.ble b 4) (brN (Nat.ble b 3) (q4Var_qB3 i j) (q4Var_qB4 i j)) (q4Var_qB5 i j)))
private def q4Var_uB0 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 7403 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6964 6438 6213 6292 5488 5903 6685 6594 6264 6945 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 2) (Vec27N.mk 4841 6271 6172 6085 5997 7255 6644 6656 6780 6479 6623 6609 6618 6638 6624 6598 6623 6632 6663 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6964 6438 6213 8088 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 7803 5293 5513 6910 6323 6415 6642 6508 6583 6660 6559 6591 6679 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6520 6741 7725 7382 6725 7164 6457 6409 6874 6397 6465 6523 6643 6618 6624 6653 6627 6641 6633 6623 6620 6667 6622 6622 6622 6622 6622)) (Vec27N.mk 4841 6271 6172 6847 7543 6178 6811 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 6520 6741 7725 5991 6363 5900 6579 6401 6482 6744 6478 6535 6655 6607 6621 6698 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6242 6207 5909 6781 6465 6535 6704 6686 6559 6679 6671 6648 6615 6632 6631 6602 6619 6615 6629 6620 6621 6616 6622 6616 6657 6622 6622)) (brV (Nat.ble i 9) (Vec27N.mk 6964 8155 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 7803 7354 7124 5465 5599 6754 6469 6716 6583 6660 6713 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6520 7040 6010 6629 7881 6585 6643 6844 6874 6397 6779 6717 6598 6632 6628 6582 6623 6641 6633 6667 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 7803 7354 7124 7619 7827 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 4473 6614 6634 6616 6621 6622 6707 6632 6649 6602 6616 6625 6608 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 5733 6694 7311 6899 8159 7320 6538 6647 7110 6193 6616 6629 6609 6616 6636 6621 6633 6650 6638 6640 6621 6640 6658 6622 6622 6622 6622) (Vec27N.mk 6520 7040 6010 5550 6440 7391 6704 6718 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 16) (Vec27N.mk 5733 6694 7311 4811 6609 6876 6632 6580 6661 6584 6558 6584 6626 6605 6632 6661 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6920 6056 4857 6075 7193 7057 6767 7022 6647 6590 6890 6791 6592 6635 6636 6551 6612 6611 6620 6646 6615 6604 6620 6608 6630 6662 6622))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 4841 6999 7768 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6520 5710 6394 6568 7066 5544 6681 6756 6482 6744 6773 6734 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6242 7014 6852 6301 5979 6775 6618 6570 6559 6679 6574 6586 6628 6627 6621 6625 6631 6615 6629 6616 6657 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 6520 5710 6394 6880 5987 7614 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 5733 4697 6500 6421 6826 6767 6663 6689 6661 6584 6682 6682 6620 6613 6663 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6920 6638 7689 6330 5450 7933 6492 6310 6647 6590 6358 6443 6658 6610 6615 6682 6637 6611 6620 6605 6632 6647 6620 6665 6622 6622 6622)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 6242 7014 6852 7146 7056 6324 6635 6609 6678 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6920 6638 7689 6939 7748 5209 6512 6540 6717 6554 6627 6631 6639 6616 6619 6656 6620 6674 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6478 7397 6079 7378 5864 6141 6690 6606 6400 6838 6615 6623 6604 6639 6611 6609 6613 6610 6614 6612 6634 6613 6614 6623 6635 6627 6648)))))
private def q4Var_uB1 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 12071 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6050 5745 8408 3972 6914 6394 6584 6476 6692 6691 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 2) (Vec27N.mk 6470 10513 6942 7225 6563 6638 6618 6630 6606 6618 6623 6614 6627 6635 6612 6618 6630 6626 6657 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 89 5450 7238 7433 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 0 7511 7073 6141 6709 6552 6610 6595 6634 6622 6622 6620 6661 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 5843 4614 6536 6729 6614 6624 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 3603 7496 7419 4741 6822 6479 6594 6541 6668 6652 6607 6619 6629 6627 6620 6654 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4158 4899 6594 6350 6663 6601 6626 6613 6625 6623 6625 6629 6619 6617 6623 6621 6616 6616 6615 6624 6618 6656 6622 6622 6622 6622 6622)) (brV (Nat.ble i 9) (Vec27N.mk 7095 11067 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6081 6965 8209 11784 6205 6800 6666 6707 6508 6569 6675 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 3799 984 5392 8558 6447 6779 6668 6713 6576 6579 6637 6622 6618 6615 6641 6611 6606 6610 6617 6662 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 666 3932 5523 5549 6738 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 1112 9796 7216 8688 6472 6683 6627 6666 6570 6599 6636 6607 6635 6666 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 8169 7905 3932 6234 6573 6757 6632 6730 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 16) (Vec27N.mk 12465 9861 6551 5957 6641 6612 6606 6605 6637 6630 6617 6620 6621 6622 6607 6628 6659 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 10389 2230 4985 7396 6500 6753 6664 6699 6605 6596 6633 6621 6610 6608 6645 6614 6613 6612 6620 6626 6615 6616 6653 6622 6622 6622 6622))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 10310 8132 7186 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 7877 2837 11769 8243 6620 6428 6624 6465 6601 6657 6635 6690 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 3820 11516 7390 7272 6588 6602 6603 6620 6610 6619 6636 6611 6633 6637 6611 6632 6626 6623 6626 6613 6657 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 13116 8252 6225 6918 6547 6694 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 8831 392 6019 7624 6518 6710 6667 6668 6602 6604 6623 6636 6605 6606 6668 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 3779 5381 4778 3769 6845 6575 6609 6610 6694 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 8020 9963 4416 1435 7012 6481 6573 6560 6730 6667 6590 6608 6625 6621 6612 6626 6629 6665 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 4278 12736 7894 5871 6719 6516 6588 6563 6637 6642 6613 6610 6638 6639 6601 6630 6631 6624 6630 6616 6626 6624 6615 6661 6622 6622 6622)))))
private def q4Var_uB2 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 13277 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 3060 4704 11413 7047 4798 7592 6660 6653 6643 6687 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 2) (Vec27N.mk 2524 6133 8495 7856 3722 4790 6514 6581 6652 6639 6644 6635 6636 6615 6615 6623 6616 6613 6662 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 2473 3419 3074 8679 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 1537 6887 4621 4176 5776 3860 6491 6587 6684 6620 6631 6653 6667 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 8117 830 4930 8216 5127 7548 6719 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 1587 7345 4938 5353 6382 2901 6395 6538 6682 6617 6652 6645 6630 6621 6620 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 2826 6027 3425 7146 4651 10494 6962 6754 6568 6631 6556 6624 6653 6637 6630 6626 6609 6631 6625 6590 6670 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 9) (Vec27N.mk 2473 11825 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 1537 6856 5365 5490 7501 2795 6346 6519 6684 6620 6677 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4732 7718 2463 3929 10490 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 3820 8983 1683 7752 8617 7713 6704 6638 6566 6602 6605 6613 6611 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 11399 2403 6697 5998 6531 8421 6756 6692 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 16) (Vec27N.mk 13128 6413 7503 7290 6239 7354 6679 6628 6606 6609 6611 6614 6617 6617 6629 6619 6656 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 8117 11971 10289 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 1587 6824 4563 5214 6030 3119 6421 6545 6682 6617 6647 6669 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 2826 9375 7040 10123 9662 7397 6557 6594 6568 6631 6637 6581 6566 6638 6612 6606 6633 6631 6625 6680 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 11399 8921 10123 5566 8066 7474 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 13128 6414 7481 7252 6190 7384 6685 6634 6606 6609 6612 6613 6617 6617 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 8844 5387 8151 4214 7077 5504 6547 6601 6691 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 1686 6880 5723 6126 9442 9909 6805 6701 6575 6654 6598 6598 6614 6640 6609 6611 6611 6671 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 2325 6900 5867 6455 9593 10654 6845 6719 6564 6656 6583 6593 6602 6634 6616 6614 6617 6651 6617 6622 6622 6659 6622 6622 6622 6622 6622)))))
private def q4Var_uB3 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 8456 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 9305 7337 4481 6001 6604 6744 6616 6630 6605 6666 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 2) (Vec27N.mk 7834 6747 6210 6427 6620 6647 6617 6624 6619 6619 6622 6622 6625 6655 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 5780 3147 3409 8017 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 8147 3042 6382 7407 6621 6525 6627 6627 6622 6610 6617 6663 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4630 4673 6748 6796 6637 6630 6629 6627 6634 6619 6616 6624 6618 6627 6621 6628 6654 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 2485 3921 6583 7425 6651 6599 6669 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 10268 8108 7611 6216 6598 6571 6605 6616 6616 6614 6636 6630 6614 6620 6629 6627 6626 6613 6632 6659 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 9) (Vec27N.mk 5780 11556 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 8147 9522 8858 6333 6608 6537 6605 6604 6622 6610 6663 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 4630 7962 8004 6251 6636 6631 6628 6618 6634 6619 6625 6616 6618 6627 6655 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 2276 5704 8914 6367 6680 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 1678 6424 7292 6973 6650 6629 6639 6623 6633 6627 6612 6611 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (brV (Nat.ble i 15) (brV (Nat.ble i 14) (Vec27N.mk 2349 5864 8968 7455 6647 6488 6632 6613 6636 6612 6621 6621 6622 6626 6630 6615 6631 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6085 3096 5087 3496 6673 7075 6635 6683 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 16) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 11056 6429 4378 6066 6591 6708 6607 6629 6611 6630 6626 6629 6626 6623 6615 6629 6613 6625 6619 6629 6654 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 2485 8777 8439 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 10268 4816 6353 6762 6604 6566 6616 6620 6616 6614 6628 6637 6614 6620 6626 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 6085 9221 7427 2481 6664 7086 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 11056 8061 5002 5795 6592 6708 6609 6625 6611 6630 6629 6627 6626 6623 6614 6627 6614 6624 6655 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 1967 6067 8298 7133 6659 6568 6633 6619 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 2507 6521 7188 7315 6641 6582 6636 6620 6629 6622 6613 6612 6625 6624 6617 6624 6617 6621 6625 6623 6625 6656 6622 6622 6622 6622 6622)))))
private def q4Var_uB4 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 7309 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 9834 6477 6646 6608 6632 6630 6621 6626 6660 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 2) (Vec27N.mk 5208 6691 6611 6629 6617 6618 6623 6620 6619 6624 6624 6624 6624 6627 6620 6626 6653 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 3410 6767 6598 6664 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 3410 6767 6598 6636 6612 6614 6623 6618 6616 6626 6618 6659 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6227 6646 6618 6624 6620 6621 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 9834 6477 6646 6608 6632 6630 6621 6626 6628 6618 6626 6618 6618 6622 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 9716 6487 6644 6609 6631 6629 6618 6626 6627 6621 6621 6628 6617 6620 6627 6626 6623 6616 6649 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 9) (Vec27N.mk 3410 6775 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4317 6724 6606 6632 6615 6617 6622 6620 6618 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 9834 6477 6646 6608 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 3410 6767 6598 6636 6612 6614 6623 6618 6616 6626 6618 6626 6659 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 9834 6477 6670 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 8556 6539 6635 6614 6628 6626 6626 6620 6626 6626 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 9834 6477 6646 6608 6632 6630 6621 6626 6628 6618 6626 6618 6618 6622 6625 6619 6620 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 9834 6477 6646 6608 6632 6661 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 5530 6671 6614 6627 6619 6619 6623 6623 6620 6630 6616 6622 6622 6656 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 8547 6536 6636 6614 6628 6627 6620 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4117 6739 6603 6633 6614 6616 6627 6621 6617 6623 6619 6626 6625 6620 6619 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 9834 6477 6646 6608 6632 6630 6621 6626 6628 6618 6626 6618 6618 6622 6625 6619 6620 6625 6614 6657 6622 6622 6622 6622 6622 6622 6622)))))
private def q4Var_uB5 (i : Nat) : Vec27N :=
  (brV (Nat.ble i 13) (brV (Nat.ble i 6) (brV (Nat.ble i 3) (brV (Nat.ble i 1) (brV (Nat.ble i 0) (Vec27N.mk 7542 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 5450 9779 7785 6653 6607 6432 6684 6642 6725 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 2) (Vec27N.mk 7367 9836 7449 6634 6597 6505 6664 6642 6686 6611 6603 6627 6630 6619 6613 6623 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4348 3870 6573 6668 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 5) (brV (Nat.ble i 4) (Vec27N.mk 7571 7119 6561 6621 6616 6639 6617 6620 6613 6626 6627 6657 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 3666 4628 6792 6640 6640 6569 6670 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 10) (brV (Nat.ble i 8) (brV (Nat.ble i 7) (Vec27N.mk 6862 3228 5559 6594 6642 6793 6568 6602 6540 6631 6644 6624 6611 6622 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 5783 5955 6756 6637 6623 6600 6629 6627 6636 6624 6613 6618 6621 6629 6623 6620 6628 6625 6652 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 9) (Vec27N.mk 8910 9363 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 8071 3444 5902 6617 6600 6779 6586 6627 6567 6678 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 12) (brV (Nat.ble i 11) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 4027 4176 6451 6629 6674 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 3375 5816 6604 6623 6669 6558 6627 6599 6622 6599 6645 6621 6662 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)))) (brV (Nat.ble i 20) (brV (Nat.ble i 17) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (brV (Nat.ble i 19) (brV (Nat.ble i 18) (Vec27N.mk 8434 8896 6851 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 7727 5262 3563 6470 6775 6968 6450 6475 6388 6543 6824 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 7128 3224 5670 6605 6627 6785 6574 6601 6548 6637 6625 6623 6613 6629 6631 6627 6621 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622))) (brV (Nat.ble i 23) (brV (Nat.ble i 22) (brV (Nat.ble i 21) (Vec27N.mk 9862 8106 6419 6599 6590 6711 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 3896 4317 6592 6633 6639 6599 6632 6617 6610 6622 6620 6619 6629 6658 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (brV (Nat.ble i 25) (brV (Nat.ble i 24) (Vec27N.mk 7371 7361 6796 6622 6602 6610 6628 6661 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622) (Vec27N.mk 7822 5961 5947 6588 6630 6727 6580 6603 6573 6628 6647 6628 6612 6616 6621 6654 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622 6622)) (Vec27N.mk 7823 7203 6633 6615 6614 6644 6618 6628 6621 6624 6616 6620 6622 6624 6622 6628 6624 6626 6619 6651 6622 6622 6622 6622 6622 6622 6622)))))
private def q4Var_UN (b i : Nat) : Vec27N :=
  (brV (Nat.ble b 2) (brV (Nat.ble b 1) (brV (Nat.ble b 0) (q4Var_uB0 i) (q4Var_uB1 i)) (q4Var_uB2 i)) (brV (Nat.ble b 4) (brV (Nat.ble b 3) (q4Var_uB3 i) (q4Var_uB4 i)) (q4Var_uB5 i)))

private def q4VarCert : Flag5Cert where
  q := 4
  kind := Obj5Kind.var
  S := 800000
  sm := 1
  alphaPos := 0
  alphaNeg := 1008000
  betaPos := 0
  betaNeg := 1152800
  yOff := 12158800
  qOff := 44813641
  uOff := 6622
  y729N := q4Var_y729N
  QTabRaw := q4Var_QTabRaw
  UN := q4Var_UN
  Mdiag := fun b => match b.1 with
    | 0 => 4631973 | 1 => 45090978 | 2 => 44293715
    | 3 => 25060846 | 4 => 10340375 | _ => 12750539

private def q4Var_MdiagN (b : Nat) : Nat :=
  match b with
  | 0 => 4631973 | 1 => 45090978 | 2 => 44293715
  | 3 => 25060846 | 4 => 10340375 | _ => 12750539

private theorem q4Var_y12_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q4VarCert.y729N (perm4_12N c)) (q4VarCert.y729N c)) = true := by decide +kernel

private theorem q4Var_y23_all :
    allRange2 27 27 (fun hi lo =>
      let c := Nat.add (Nat.mul 27 hi) lo
      Nat.beq (q4VarCert.y729N (perm4_23N c)) (q4VarCert.y729N c)) = true := by decide +kernel

private theorem q4Var_y12 (c : Fin 729) : q4VarCert.y729N (perm4_12N c.1) = q4VarCert.y729N c.1 := by
  have h := allRange2_spec q4Var_y12_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q4Var_y23 (c : Fin 729) : q4VarCert.y729N (perm4_23N c.1) = q4VarCert.y729N c.1 := by
  have h := allRange2_spec q4Var_y23_all (c.1 / 27) (c.1 % 27) (by omega) (by omega)
  have hc : Nat.add (Nat.mul 27 (c.1 / 27)) (c.1 % 27) = c.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  dsimp only at h; rw [hc] at h; exact Nat.beq_eq.mp h

private theorem q4Var_QN_all :
    allRange3 6 27 27 (fun b i j =>
      match Nat.ble i j with
      | false => true
      | true =>
        let ui := q4VarCert.UN b i
        let uj := q4VarCert.UN b j
        Nat.beq
          (Nat.add (q4VarCert.QTabRaw b i j)
            (Nat.mul q4VarCert.sm (Nat.mul q4VarCert.uOff (Nat.add (sum27N ui) (sum27N uj)))))
          (Nat.add q4VarCert.qOff
            (Nat.mul q4VarCert.sm (Nat.add (dot27N ui uj)
              (Nat.mul 27 (Nat.mul q4VarCert.uOff q4VarCert.uOff)))))) = true := by decide +kernel

private theorem q4Var_QN_spec (b : Fin 6) (i j : Fin 27) (hij : i.1 ≤ j.1) :
      Nat.add (q4VarCert.QTabRaw b.1 i.1 j.1)
        (Nat.mul q4VarCert.sm (Nat.mul q4VarCert.uOff (Nat.add (sum27N (q4VarCert.UN b.1 i.1)) (sum27N (q4VarCert.UN b.1 j.1))))) =
      Nat.add q4VarCert.qOff
        (Nat.mul q4VarCert.sm (Nat.add (dot27N (q4VarCert.UN b.1 i.1) (q4VarCert.UN b.1 j.1))
          (Nat.mul 27 (Nat.mul q4VarCert.uOff q4VarCert.uOff)))) := by
  have h := allRange3_spec q4Var_QN_all b.1 i.1 j.1 b.2 i.2 j.2
  dsimp only at h; rw [Nat.ble_eq.mpr hij] at h; exact Nat.beq_eq.mp h

private theorem q4Var_Q_spec (b : Fin 6) (i j : Fin 27) :
    q4VarCert.QTab b i j = (q4VarCert.sm : ℤ) * dot27Z (q4VarCert.U b i) (q4VarCert.U b j) :=
  q4VarCert.Q_spec_of_nat q4Var_QN_spec b i j

private theorem q4Var_diagN_all :
    allRange2 6 27 (fun b i =>
      Nat.ble (q4VarCert.QTabRaw b i i) (Nat.add q4VarCert.qOff (q4Var_MdiagN b))) = true := by decide +kernel

private theorem q4Var_diag_spec (b : Fin 6) (i : Fin 27) :
    q4VarCert.QTab b i i ≤ q4VarCert.Mdiag b :=
  q4VarCert.diag_of_nat b i (q4Var_MdiagN b.1) (by fin_cases b <;> rfl)
    (allRange2_spec q4Var_diagN_all b.1 i.1 b.2 i.2)

private theorem q4Var_lin2N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q4VarCert.y729N c4.1) (Nat.mul q4VarCert.q (outDeg0C4N c4.1))) (Nat.mul q4VarCert.yOff 6))
          (Nat.add 16403600 (Nat.add (Nat.mul (q4VarCert.y729N c4.1) 6) (Nat.mul q4VarCert.yOff (Nat.mul q4VarCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q4Var_lin2_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -16403600 ≤ q4VarCert.y729 c4 * (4 + 4 - 2 - 4 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q4Var_lin2N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q4VarCert.lin_of_nat 6 16403600 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(16403600 : ℤ) ≤ q4VarCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((6 : ℕ) : ℤ) - (4 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((6 : ℕ) : ℤ) = (4 : ℤ) + 4 - 2 by norm_num] using hlin

private theorem q4Var_lin3N_all :
    allRange2 27 27 (fun hi lo =>
      let c4 : Fin 729 := ⟨(27 * hi + lo) % 729, Nat.mod_lt _ (by omega)⟩
      match isQFree4_3 c4 with
      | false => true
      | true =>
        Nat.ble
          (Nat.add (Nat.mul (q4VarCert.y729N c4.1) (Nat.mul q4VarCert.q (outDeg0C4N c4.1))) (Nat.mul q4VarCert.yOff 5))
          (Nat.add 24605400 (Nat.add (Nat.mul (q4VarCert.y729N c4.1) 5) (Nat.mul q4VarCert.yOff (Nat.mul q4VarCert.q (outDeg0C4N c4.1)))))) = true := by
  decide +kernel

private theorem q4Var_lin3_spec (hi lo : Fin 27) :
    let c4 : Fin 729 := ⟨27 * hi.1 + lo.1, by omega⟩
    isQFree4_3 c4 = true →
      -24605400 ≤ q4VarCert.y729 c4 * (4 + 4 - 3 - 4 * outDeg0C4 c4) := fun h => by
  have hchk := allRange2_spec q4Var_lin3N_all hi.1 lo.1 hi.2 lo.2
  have hmod : (27 * hi.1 + lo.1) % 729 = 27 * hi.1 + lo.1 := Nat.mod_eq_of_lt (by omega)
  dsimp only at hchk
  simp only [hmod] at hchk
  rw [h] at hchk
  dsimp only at hchk
  have hlin := q4VarCert.lin_of_nat 5 24605400 ⟨27 * hi.1 + lo.1, by omega⟩ hchk
  change -(24605400 : ℤ) ≤ q4VarCert.y729 ⟨27 * hi.1 + lo.1, by omega⟩ *
    (((5 : ℕ) : ℤ) - (4 : ℤ) * outDeg0C4 ⟨27 * hi.1 + lo.1, by omega⟩) at hlin
  simpa only [show ((5 : ℕ) : ℤ) = (4 : ℤ) + 4 - 3 by norm_num] using hlin

private theorem q4Var_canon_all :
    allRange2 16 20 (fun hi lo =>
      let idx := Nat.add (Nat.mul 20 hi) lo
      match Nat.ble idx 302 with
      | false => true
      | true => fastSlackNonneg q4VarCert (canon5G5_4 ⟨idx % 303, Nat.mod_lt _ (by omega)⟩)) = true := by
  decide +kernel

private theorem q4Var_canon_fast (i : Fin 303) :
    fastSlackNonneg q4VarCert (canon5G5_4 i) = true := by
  have hchk := allRange2_spec q4Var_canon_all (i.1 / 20) (i.1 % 20) (by omega) (by omega)
  have hi_eq : Nat.add (Nat.mul 20 (i.1 / 20)) (i.1 % 20) = i.1 := by simp only [Nat.add_eq, Nat.mul_eq]; omega
  have hble : Nat.ble i.1 302 = true := Nat.ble_eq.mpr (by omega)
  have hfin : (⟨i.1 % 303, Nat.mod_lt _ (by omega)⟩ : Fin 303) = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  dsimp only at hchk; rw [hi_eq, hble] at hchk; dsimp only at hchk; rw [hfin] at hchk; exact hchk

private theorem q4Var_canon_spec (i : Fin 303) :
    0 ≤ symmSlackG5 q4VarCert (canon5G5_4 i) :=
  symmSlackG5_nonneg_of_fast q4VarCert (by decide) q4Var_y12 q4Var_y23 (q4Var_canon_fast i)

/-- Exact rational 5-vertex Flag Algebra SOS indegree-variance bound (`cert_flag5_q4_var.json`, `|V| = 4*(s-1) + 2`):
`16 * totalInPair - |V|*(|V|-1)*(|V|-2) ≤ (13/50 + (81015213/400000) / (|V| - 4)) * |V|*(|V|-1)*(|V|-2)`. -/
theorem flag5_q4_var {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 2) :
    (16 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) ≤
      ((13 : ℝ) / 50 + ((81015213 : ℝ) / 400000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (4 : ℤ) * ((s : ℤ) - 1) + (2 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(16403600 : ℤ) ≤ q4VarCert.y729 c4 * ((4 : ℤ) + 4 - (2 : ℤ) - (4 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q4Var_lin2_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q4VarCert (by decide) hn free reg hord 3458400 16403600
    (fun b => by fin_cases b <;> decide) q4Var_Q_spec q4Var_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon4 q4VarCert free q4Var_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .var 4 (800000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_var (by omega) hn free] at hm
  have hA : q4VarCert.alphaS = (-1008000 : ℤ) := by decide
  have hMsum : (q4VarCert.Mdiag 0 + q4VarCert.Mdiag 1 + q4VarCert.Mdiag 2 + q4VarCert.Mdiag 3 +
      q4VarCert.Mdiag 4 + q4VarCert.Mdiag 5 + 3458400 + 16403600 : ℤ) = (162030426 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-1008000 : ℝ) * (fall5 V.card : ℝ) - (162030426 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((4 : ℝ) * 4 * (800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) := by
    have hcast : (((-1008000 : ℤ) * fall5 V.card - (162030426 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((4 : ℤ) * 4 * (800000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalInPair D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (800000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : ((16 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
        ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((13 : ℝ) / 50 + ((81015213 : ℝ) / 400000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((13 : ℝ) / 50 + ((81015213 : ℝ) / 400000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        ((16 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
          ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((4 : ℝ) * 4 * (800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) -
        ((-1008000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (162030426 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)

/-- Exact rational 5-vertex Flag Algebra SOS indegree-variance bound (`cert_flag5_q4_var.json`, `|V| = 4*(s-1) + 3`):
`16 * totalInPair - |V|*(|V|-1)*(|V|-2) ≤ (13/50 + (84539713/400000) / (|V| - 4)) * |V|*(|V|-1)*(|V|-2)`. -/
theorem flag5_q4_var_missedParent {D : CH.Digraph} {V : Finset ℕ} {s : ℕ}
    (hs : 1 ≤ s) (hn : 5 ≤ V.card) (free : QFree D V 4) (reg : OutEq s D V)
    (order : V.card = 4 * (s - 1) + 3) :
    (16 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) ≤
      ((13 : ℝ) / 50 + ((84539713 : ℝ) / 400000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) := by
  have hord : (V.card : ℤ) = (4 : ℤ) * ((s : ℤ) - 1) + (3 : ℤ) := by omega
  have hlin : ∀ c4 : Fin 729, isQFree4_3 c4 = true →
      -(24605400 : ℤ) ≤ q4VarCert.y729 c4 * ((4 : ℤ) + 4 - (3 : ℤ) - (4 : ℤ) * outDeg0C4 c4) := fun c4 hq => by
    have hc : c4 = ⟨27 * (c4.1 / 27) + (c4.1 % 27), by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hc] at hq ⊢; exact q4Var_lin3_spec ⟨c4.1 / 27, by omega⟩ ⟨c4.1 % 27, by omega⟩ hq
  have hm := flag5_cert_master q4VarCert (by decide) hn free reg hord 2305600 24605400
    (fun b => by fin_cases b <;> decide) q4Var_Q_spec q4Var_diag_spec
    (by decide) (by decide) hlin (symmSlackG5_nonneg_of_canon4 q4VarCert free q4Var_canon_spec)
  change _ ≤ sum5Z V (fun a b c d e => obj5G5 .var 4 (800000 : ℤ) (g5Of D a b c d e)) at hm
  rw [sum5Z_obj_var (by omega) hn free] at hm
  have hA : q4VarCert.alphaS = (-1008000 : ℤ) := by decide
  have hMsum : (q4VarCert.Mdiag 0 + q4VarCert.Mdiag 1 + q4VarCert.Mdiag 2 + q4VarCert.Mdiag 3 +
      q4VarCert.Mdiag 4 + q4VarCert.Mdiag 5 + 2305600 + 24605400 : ℤ) = (169079426 : ℤ) := by decide
  rw [hA, hMsum] at hm
  have hmR : ((-1008000 : ℝ) * (fall5 V.card : ℝ) - (169079426 : ℝ) * (fall4 V.card : ℝ)) ≤
      -(((4 : ℝ) * 4 * (800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) := by
    have hcast : (((-1008000 : ℤ) * fall5 V.card - (169079426 : ℤ) * fall4 V.card : ℤ) : ℝ) ≤
        ((-(((4 : ℤ) * 4 * (800000 : ℤ) * ((V.card : ℤ) - 3) * ((V.card : ℤ) - 4) *
          (totalInPair D V : ℤ))) : ℤ) : ℝ) := by exact_mod_cast hm
    push_cast at hcast; linarith
  have hSpos : (0 : ℝ) < (800000 : ℝ) := by norm_num
  have hn3 : (0 : ℝ) < (V.card : ℝ) - 3 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  have hn4 : (0 : ℝ) < (V.card : ℝ) - 4 := by
    have : (5 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hn
    linarith
  unfold fall5 fall4 at hmR; push_cast at hmR
  have hmul : ((16 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
        ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) ≤
      ((13 : ℝ) / 50 + ((84539713 : ℝ) / 400000) / ((V.card : ℝ) - 4)) *
        (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
        ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) := by
    have h4ne : ((V.card : ℝ) - 4) ≠ 0 := ne_of_gt hn4
    have hdiff :
        ((13 : ℝ) / 50 + ((84539713 : ℝ) / 400000) / ((V.card : ℝ) - 4)) *
          (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) *
          ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
        ((16 : ℝ) * (totalInPair D V : ℝ) - (V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2)) *
          ((800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) =
        -(((4 : ℝ) * 4 * (800000 : ℝ) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4) * (totalInPair D V : ℝ))) -
        ((-1008000 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3) * ((V.card : ℝ) - 4)) -
          (169079426 : ℝ) * ((V.card : ℝ) * ((V.card : ℝ) - 1) * ((V.card : ℝ) - 2) * ((V.card : ℝ) - 3))) := by
      field_simp [h4ne]; ring
    linarith
  exact le_of_mul_le_mul_right hmul (by positivity)


/-! ### Section 8: Axiom Audits -/

ch_catalog_axioms flag5_q3_eAR
ch_catalog_axioms flag5_q3_eAR_missedParent
ch_catalog_axioms flag5_q3_var
ch_catalog_axioms flag5_q3_var_missedParent
ch_catalog_axioms flag5_q3_e3sum
ch_catalog_axioms flag5_q3_e3sum_missedParent
ch_catalog_axioms flag5_q3_c4opp
ch_catalog_axioms flag5_q3_c4opp_missedParent
ch_catalog_axioms flag5_q3_p2bad
ch_catalog_axioms flag5_q3_p2bad_missedParent
ch_catalog_axioms flag5_q4_eAR
ch_catalog_axioms flag5_q4_eAR_missedParent
ch_catalog_axioms flag5_q4_var
ch_catalog_axioms flag5_q4_var_missedParent

end

end LeanCH.BR.Closure.Flag5RationalSOSClosure

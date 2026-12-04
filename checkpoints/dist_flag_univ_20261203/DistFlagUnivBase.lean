import checkpoints.dist_flag_n4_20261203.DistFlagN4Base

/-!
# Universal Exact Finite-`n` Zero-Blowup Distance Flag-Algebra Engine (`N = 3` all `q`, `N = 4` `q = 3`)

Generalizes `DistFlagN4Base` with **universal type-subset expansion cuts**:
for any fixed root tuple `(r₀, …, rₘ₋₁)` and any bitmask-encoded subset `S` of valid
distance profiles containing at least one root, its exact 1-step forward image `Sn`
under `pairStepOk` satisfies the exact finite-`n` zero-blowup inequality
`qden * |Sn \ S| ≥ p * |V \ S|` directly via strong induction on `n` — with
**zero** blowup, **zero** `o(1)` error, and **zero** `native_decide`.

Provides two pure-kernel verified engines:
1. **`dist_flag_univ_n3`:** arbitrary `q ≥ 2`, `N = 3` zero-blowup triples with `t = 1` PSD block,
   2-root out-degree cuts, and universal 2-root bitmask subset cuts (`S₃` symmetry reduced).
2. **`dist_flag_univ_n4_q3`:** `q = 3`, `N = 4` zero-blowup quads (`NP = 7`, `3,516` symmetry-reduced
   quads) with all 5 PSD blocks (`t1`, `t2_(1,3)`, `t2_(2,2)`, `t2_(2,3)`, `t2_(3,3)`),
   2-root and 3-root out-degree cuts, universal 2-root and 3-root bitmask subset cuts,
   and `S₄`-collapsed `FastTablesQ3` evaluation.
-/

namespace LeanCH.DistFlagUniv

open Finset LeanCH.DistFlagN4

/-! ### 1. Universal 1-Step Transition and Subset-Cut Soundness (All `q ≥ 2`) -/

/-- Exact 1-step forward distance-pair transition `(d(r, y), d(y, r)) → (d(r, z), d(z, r))`
across any directed arc `y → z` in a loopless digraph. -/
@[inline] def pairStepOk (p1 p2 : ℕ × ℕ) : Bool :=
  (if p1.1 == 0 then p2.1 == 1 else Nat.ble p2.1 (p1.1 + 1)) &&
  (if p2.2 == 0 then p1.2 == 1 else Nat.ble p1.2 (p2.2 + 1))

lemma pairStepOk_of_edge {G : CH.Digraph} {n q : ℕ} (hq : 1 < q)
    (hloop : CH.Loopless G n) (r y z : Fin n) (he : G y.val z.val = true) :
    pairStepOk (distCap G n q r y, distCap G n q y r)
               (distCap G n q r z, distCap G n q z r) = true := by
  have hdyz : distCap G n q y z = 1 := (distCap_eq_one_iff hq hloop y z).mpr he
  have htri1 := distCap_triangle G n q r y z
  have htri2 := distCap_triangle G n q y z r
  unfold pairStepOk
  simp only [Bool.and_eq_true]
  constructor
  · by_cases h0 : distCap G n q r y = 0
    · have hry : r = y := (distCap_eq_zero_iff G (by omega) r y).mp h0
      subst hry
      have hrz : distCap G n q r z = 1 := hdyz
      simp [h0, hrz]
    · have hne : (distCap G n q r y == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
      omega
  · by_cases h0 : distCap G n q z r = 0
    · have hzr : z = r := (distCap_eq_zero_iff G (by omega) z r).mp h0
      subst hzr
      have hyz : distCap G n q y z = 1 := hdyz
      simp [h0, hyz]
    · have hne : (distCap G n q z r == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.ble_eq]
      omega

/-- Signed atom value for a subset-expansion cut (`0` inside `S`, `qden - p` in `Sn \ S`, `-p` outside). -/
@[inline] def subCutAtom (p qden : ℕ) (inS inSn : Bool) : ℤ :=
  if inS then 0 else if inSn then (qden : ℤ) - (p : ℤ) else -(p : ℤ)

private lemma subCutAtom_eq_union (p qden : ℕ) (inS inSn : Bool) :
    subCutAtom p qden inS inSn =
      (qden : ℤ) * ((if (inS || inSn) then (1 : ℤ) else 0) - (if inS then (1 : ℤ) else 0)) +
      (p : ℤ) * ((if inS then (1 : ℤ) else 0) - 1) := by
  unfold subCutAtom; cases inS <;> cases inSn <;> (simp; try ring)

/-- Exact finite-`n` zero-blowup nonnegativity of any subset-expansion cut `(S, Sn)`
where `S` is nonempty and every out-edge from `S` lands in `Sn` (without requiring `S ⊆ Sn`). -/
theorem finite_subset_cut_nonneg {G : CH.Digraph} {n r q p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    (inS inSn : Fin n → Bool)
    (hne : ∃ u : Fin n, inS u = true)
    (hstep : ∀ y : Fin n, inS y = true → ∀ z : Fin n, G y.val z.val = true → inSn z = true) :
    (0 : ℤ) ≤ ∑ x : Fin n, subCutAtom p qden (inS x) (inSn x) := by
  let S : Finset (Fin n) := Finset.univ.filter fun x => inS x = true
  let S_next : Finset (Fin n) := Finset.univ.filter fun x => (inS x || inSn x) = true
  have hSne : S.Nonempty := by
    rcases hne with ⟨u, hu⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hSsub : S ⊆ S_next := by
    intro x hx
    simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hx ⊢
    exact Or.inl hx
  have hstep' : ∀ x ∈ S, ∀ y : Fin n, G x.val y.val = true → y ∈ S_next := by
    intro x hx y hxy
    simp only [S, S_next, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true] at hx ⊢
    exact Or.inr (hstep x hx y hxy)
  have hge := finite_expansion_nonneg hloop hdeg hbound hnoq ih hSne hSsub hstep'
  have hsum_eq : ∑ x : Fin n, subCutAtom p qden (inS x) (inSn x) =
      (qden : ℤ) * ((S_next.card : ℤ) - (S.card : ℤ)) +
      (p : ℤ) * ((S.card : ℤ) - (n : ℤ)) := by
    simp_rw [subCutAtom_eq_union]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, S, S_next]
  rw [hsum_eq]; exact hge

/-! ### 2. Shared Algebraic & Kernel Helpers -/

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (init : ℤ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private lemma foldl_range_eq_fin_sum (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun acc r => acc + f r) 0 = ∑ r : Fin m, f r.val := by
  rw [foldl_add_eq_sum, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]; rfl

private lemma binTree_get_of_all {α : Type*} {P : α → Bool} :
    ∀ (t : BinTree α), t.all P = true → ∀ k, P (t.get k) = true
  | .leaf _, h, _ => h
  | .node l r, h, k => by
    simp only [BinTree.all, Bool.and_eq_true] at h
    unfold BinTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact binTree_get_of_all r h.2 _
    · exact binTree_get_of_all l h.1 _

@[inline] def isNegZ (z : ℤ) : Bool := decide (z < 0)

private lemma lt_zero_of_isNegZ {z : ℤ} (h : isNegZ z = true) : z < 0 :=
  of_decide_eq_true h

lemma sum_psd_nonneg {n nf rk : ℕ} {psdL psdQ : BinTree (BinTree ℤ)}
    (hchk : checkPsdBlock nf rk psdL psdQ = true)
    (f : Fin n → ℕ) (hf : ∀ w : Fin n, f w ≤ nf) :
    (0 : ℤ) ≤ ∑ w : Fin n, ∑ z : Fin n, (psdQ.get (f w)).get (f z) := by
  have hQ_eq : ∀ w z : Fin n,
      (psdQ.get (f w)).get (f z) =
      ∑ r : Fin rk, (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z) := by
    intro w z
    unfold checkPsdBlock at hchk; rw [List.all_eq_true] at hchk
    have h1 := hchk (f w) (List.mem_range.mpr (Nat.lt_succ_of_le (hf w)))
    unfold checkPsdRow at h1; rw [List.all_eq_true] at h1
    have h2 := h1 (f z) (List.mem_range.mpr (Nat.lt_succ_of_le (hf z)))
    rw [beq_iff_eq] at h2; rw [h2, foldl_range_eq_fin_sum]
  simp_rw [hQ_eq]
  have hswap : (∑ w : Fin n, ∑ z : Fin n, ∑ r : Fin rk,
      (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z)) =
      ∑ r : Fin rk,
        (∑ w : Fin n, (psdL.get r.val).get (f w)) *
        (∑ z : Fin n, (psdL.get r.val).get (f z)) := by
    calc ∑ w : Fin n, ∑ z : Fin n, ∑ r : Fin rk,
          (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z)
        = ∑ w : Fin n, ∑ r : Fin rk, ∑ z : Fin n,
          (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin rk, ∑ w : Fin n, ∑ z : Fin n,
          (psdL.get r.val).get (f w) * (psdL.get r.val).get (f z) :=
          Finset.sum_comm
      _ = ∑ r : Fin rk,
          (∑ w : Fin n, (psdL.get r.val).get (f w)) *
          (∑ z : Fin n, (psdL.get r.val).get (f z)) :=
          Finset.sum_congr rfl fun _ _ => (Finset.sum_mul_sum _ _ _ _).symm
  rw [hswap]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private lemma sum_degAtom_nonneg {G : CH.Digraph} {n r q p qden : ℕ} (hq : 1 < q)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (u : Fin n) :
    (0 : ℤ) ≤ ∑ w : Fin n,
      if distCap G n q u w == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ) := by
  have hsplit : ∀ w : Fin n,
      (if distCap G n q u w == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)) =
      (if G u.val w.val = true then (qden : ℤ) else 0) - (p : ℤ) := by
    intro w
    have hiff : distCap G n q u w = 1 ↔ G u.val w.val = true :=
      distCap_eq_one_iff hq hloop u w
    by_cases hg : G u.val w.val = true
    · have h1 : distCap G n q u w = 1 := hiff.mpr hg
      simp [hg, h1]
    · have h1 : (distCap G n q u w == 1) = false := beq_false_of_ne (mt hiff.mp hg)
      simp [hg, h1]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
  have hr : r ≤ outDegIn G Finset.univ u := outDeg_ge_of_minOutdegree hdeg u
  unfold outDegIn at hr
  have hmul : p * n ≤ qden * (Finset.univ.filter fun w : Fin n => G u.val w.val = true).card :=
    le_trans hbound (Nat.mul_le_mul_left qden hr)
  have hmulZ : (p : ℤ) * (n : ℤ) ≤
      (qden : ℤ) * ((Finset.univ.filter fun w : Fin n => G u.val w.val = true).card : ℤ) := by
    exact_mod_cast hmul
  linarith

private lemma validTriple_of_distCap {G : CH.Digraph} {n q : ℕ} (a b c : Fin n) :
    validTripleBool
      (distCap G n q a b, distCap G n q b a)
      (distCap G n q a c, distCap G n q c a)
      (distCap G n q b c, distCap G n q c b) = true := by
  unfold validTripleBool
  simp only [Bool.and_eq_true, Nat.ble_eq]
  exact ⟨⟨⟨⟨⟨distCap_triangle G n q a c b, distCap_triangle G n q b c a⟩,
    distCap_triangle G n q a b c⟩, distCap_triangle G n q c b a⟩,
    distCap_triangle G n q b a c⟩, distCap_triangle G n q c a b⟩

/-- Bitmask-encoded universal subset-expansion cut. -/
structure SubCut where
  wt : ℕ
  maskS : ℕ
  maskSn : ℕ

/-! ### 3. Generic `N = 3` Universal Distance-Flag Engine (Arbitrary `q ≥ 2`) -/

/-- Valid pair encoding specification for an arbitrary girth cutoff `q ≥ 2`. -/
structure DistSpec (q : ℕ) where
  np : ℕ
  pairs : List (ℕ × ℕ)
  halfPairs : List (ℕ × ℕ)
  pairId : ℕ × ℕ → ℕ
  pairCode : ℕ × ℕ → ℕ
  hpair_mem : ∀ a b : ℕ, a ≤ q → b ≤ q →
    ((a = 0 ∧ b = 0) ∨ (1 ≤ a ∧ 1 ≤ b ∧ q + 1 ≤ a + b)) → (a, b) ∈ pairs
  hpair_half : ∀ p ∈ pairs, p.1 ≤ p.2 → p ∈ halfPairs
  hpairId_lt : ∀ p ∈ pairs, pairId p < np
  hpairCode_le : ∀ p, pairCode p ≤ pairCode (revPair p) → p.1 ≤ p.2

/-- Pure-integer zero-blowup `N = 3` certificate for arbitrary `q`. -/
structure DistCert3 (p qden : ℕ) where
  rk1 : ℕ
  psdL1 : BinTree (BinTree ℤ)
  psdQ1 : BinTree (BinTree ℤ)
  outY0 : BinTree ℕ
  outY1 : BinTree ℕ
  subCuts : BinTree (List SubCut)

/-- Valid 2-root profiles `(p02, p12)` for a fixed root pair `p01`. -/
def validProfs2 {q : ℕ} (spec : DistSpec q) (p01 : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  spec.pairs.flatMap fun p02 =>
    (spec.pairs.filter fun p12 => validTripleBool p01 p02 p12).map fun p12 => (p02, p12)

/-- Fast kernel-decidable validity check for a 2-root `SubCut`:
root nonemptiness witness (`u ∈ S ∨ v ∈ S`) and exact 1-step closure (`S → Sn`) via pre-filtering. -/
def checkSubCut2 {q : ℕ} (spec : DistSpec q) (p01 : ℕ × ℕ)
    (profs : List ((ℕ × ℕ) × (ℕ × ℕ))) (c : SubCut) : Bool :=
  let id0 := spec.pairId (0, 0)
  let id01 := spec.pairId p01
  let id10 := spec.pairId (revPair p01)
  let wit := c.maskS.testBit (id0 * spec.np + id10) || c.maskS.testBit (id01 * spec.np + id0)
  if !wit then false
  else
    let listS := profs.filter fun pr => c.maskS.testBit (spec.pairId pr.1 * spec.np + spec.pairId pr.2)
    let listNotSn := profs.filter fun pr => !(c.maskSn.testBit (spec.pairId pr.1 * spec.np + spec.pairId pr.2))
    listS.all fun pr1 =>
      listNotSn.all fun pr2 =>
        !(pairStepOk pr1.1 pr2.1 && pairStepOk pr1.2 pr2.2)

def checkSubCutsAt2 {q : ℕ} (spec : DistSpec q) (cuts : BinTree (List SubCut)) (p01 : ℕ × ℕ) : Bool :=
  let cs := cuts.get (spec.pairId p01)
  if cs.isEmpty then true
  else
    let profs := validProfs2 spec p01
    cs.all (checkSubCut2 spec p01 profs)

def checkAllCuts3 {q p qden : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden) : Bool :=
  spec.pairs.all (checkSubCutsAt2 spec cert.subCuts)

@[inline] def evalSubCutList2 (p qden : ℕ) (idx : ℕ) (cs : List SubCut) : ℤ :=
  cs.foldl (fun acc c => acc + (c.wt : ℤ) * subCutAtom p qden (c.maskS.testBit idx) (c.maskSn.testBit idx)) 0

/-- Raw ordered 3-vertex evaluator `rawVal3(p01, p02, p12)`. -/
def rawVal3 {q p qden : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden)
    (p01 p02 p12 : ℕ × ℕ) : ℤ :=
  let i01 := spec.pairId p01
  let i02 := spec.pairId p02
  let i12 := spec.pairId p12
  let t1Term : ℤ := (cert.psdQ1.get i01).get i02
  let deg0 : ℤ := if p02.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)
  let deg1 : ℤ := if p12.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)
  let out0 : ℤ := (cert.outY0.get i01 : ℤ) * deg0
  let out1 : ℤ := (cert.outY1.get i01 : ℤ) * deg1
  let subTerm : ℤ := evalSubCutList2 p qden (i02 * spec.np + i12) (cert.subCuts.get i01)
  t1Term + out0 + out1 + subTerm

/-- Lookup distance pair `(P a b)` for `a, b ∈ Fin 3`. -/
@[inline] def pairAt3 (p01 p02 p12 : ℕ × ℕ) (a b : Fin 3) : ℕ × ℕ :=
  match a.val, b.val with
  | 0, 1 => p01 | 1, 0 => revPair p01
  | 0, 2 => p02 | 2, 0 => revPair p02
  | 1, 2 => p12 | 2, 1 => revPair p12
  | _, _ => (0, 0)

def perms3List : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

/-- Exact `S₃`-symmetrized certificate value on `(p01, p02, p12)`. -/
def symVal3 {q p qden : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden)
    (p01 p02 p12 : ℕ × ℕ) : ℤ :=
  let g := pairAt3 p01 p02 p12
  perms3List.foldl (fun acc ⟨a, b, c⟩ => acc + rawVal3 spec cert (g a b) (g a c) (g b c)) 0

/-- Symmetry-reduced check for a fixed `p01 ∈ spec.halfPairs`. -/
def checkTripleSlice3 {q p qden : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden)
    (p01 : ℕ × ℕ) : Bool :=
  let c01 := spec.pairCode p01
  spec.pairs.all fun p02 =>
    if !(Nat.ble c01 (spec.pairCode p02) && Nat.ble c01 (spec.pairCode (revPair p02))) then true
    else
      spec.pairs.all fun p12 =>
        if !(validTripleBool p01 p02 p12 &&
             Nat.ble c01 (spec.pairCode p12) && Nat.ble c01 (spec.pairCode (revPair p12))) then true
        else isNegZ (symVal3 spec cert p01 p02 p12)

def checkAllTriples3 {q p qden : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden) : Bool :=
  spec.halfPairs.all (checkTripleSlice3 spec cert)

private lemma sum_subCut2_nonneg {G : CH.Digraph} {n r q p qden : ℕ}
    (spec : DistSpec q) (hq : 1 < q)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n q)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m q)
    (u v : Fin n) (c : SubCut)
    (hchk : checkSubCut2 spec (distCap G n q u v, distCap G n q v u)
              (validProfs2 spec (distCap G n q u v, distCap G n q v u)) c = true) :
    (0 : ℤ) ≤ ∑ w : Fin n,
      (c.wt : ℤ) * subCutAtom p qden
        (c.maskS.testBit (spec.pairId (distCap G n q u w, distCap G n q w u) * spec.np +
                          spec.pairId (distCap G n q v w, distCap G n q w v)))
        (c.maskSn.testBit (spec.pairId (distCap G n q u w, distCap G n q w u) * spec.np +
                           spec.pairId (distCap G n q v w, distCap G n q w v))) := by
  let P : Fin n → Fin n → ℕ × ℕ := fun a b => (distCap G n q a b, distCap G n q b a)
  have hP_mem : ∀ a b : Fin n, P a b ∈ spec.pairs := by
    intro a b
    refine spec.hpair_mem _ _ (distCap_le_q G n q a b) (distCap_le_q G n q b a) ?_
    by_cases hab : a = b
    · subst hab
      exact Or.inl ⟨(distCap_eq_zero_iff G (q := q) (by omega) a a).mpr rfl,
                    (distCap_eq_zero_iff G (q := q) (by omega) a a).mpr rfl⟩
    · have h1 := mt (distCap_eq_zero_iff G (q := q) (by omega) a b).mp hab
      have h2 := mt (distCap_eq_zero_iff G (q := q) (by omega) b a).mp (Ne.symm hab)
      have hg := distCap_girth (q := q) (by omega) hloop hnoq hab
      exact Or.inr ⟨by omega, by omega, hg⟩
  have hprof_mem : ∀ w : Fin n, (P u w, P v w) ∈ validProfs2 spec (P u v) := by
    intro w
    unfold validProfs2
    rw [List.mem_flatMap]
    refine ⟨P u w, hP_mem u w, List.mem_map.mpr ⟨P v w, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨hP_mem v w, validTriple_of_distCap u v w⟩
  have hPuu : P u u = (0, 0) := by
    have h0 := (distCap_eq_zero_iff G (q := q) (by omega) u u).mpr rfl; simp [P, h0]
  have hPvv : P v v = (0, 0) := by
    have h0 := (distCap_eq_zero_iff G (q := q) (by omega) v v).mpr rfl; simp [P, h0]
  have hPvu : P v u = revPair (P u v) := rfl
  rw [← Finset.mul_sum]
  refine mul_nonneg (Nat.cast_nonneg c.wt) ?_
  change checkSubCut2 spec (P u v) (validProfs2 spec (P u v)) c = true at hchk
  dsimp only [checkSubCut2] at hchk
  by_cases hwit : (c.maskS.testBit (spec.pairId (0, 0) * spec.np + spec.pairId (revPair (P u v))) ||
      c.maskS.testBit (spec.pairId (P u v) * spec.np + spec.pairId (0, 0))) = true
  · simp only [hwit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hwit' : c.maskS.testBit (spec.pairId (0, 0) * spec.np + spec.pairId (revPair (P u v))) = true ∨
                 c.maskS.testBit (spec.pairId (P u v) * spec.np + spec.pairId (0, 0)) = true :=
      Bool.or_eq_true _ _ |>.mp hwit
    refine finite_subset_cut_nonneg hloop hdeg hbound hnoq ih
      (fun w => c.maskS.testBit (spec.pairId (P u w) * spec.np + spec.pairId (P v w)))
      (fun w => c.maskSn.testBit (spec.pairId (P u w) * spec.np + spec.pairId (P v w))) ?_ ?_
    · rcases hwit' with hU | hV
      · exact ⟨u, by rw [hPuu, hPvu]; exact hU⟩
      · exact ⟨v, by rw [hPvv]; exact hV⟩
    · intro y hy z hyz
      by_contra hnotSn
      have hnotSnB : c.maskSn.testBit (spec.pairId (P u z) * spec.np + spec.pairId (P v z)) = false := by
        cases h : c.maskSn.testBit (spec.pairId (P u z) * spec.np + spec.pairId (P v z))
        · rfl
        · exact (hnotSn h).elim
      rw [List.all_eq_true] at hchk
      have hy_in : (P u y, P v y) ∈ (validProfs2 spec (P u v)).filter
          (fun pr => c.maskS.testBit (spec.pairId pr.1 * spec.np + spec.pairId pr.2)) :=
        List.mem_filter.mpr ⟨hprof_mem y, hy⟩
      have h1 := hchk (P u y, P v y) hy_in
      rw [List.all_eq_true] at h1
      have hz_in : (P u z, P v z) ∈ (validProfs2 spec (P u v)).filter
          (fun pr => !(c.maskSn.testBit (spec.pairId pr.1 * spec.np + spec.pairId pr.2))) :=
        List.mem_filter.mpr ⟨hprof_mem z, by simp [hnotSnB]⟩
      have h2 := h1 (P u z, P v z) hz_in
      have hst1 := pairStepOk_of_edge hq hloop u y z hyz
      have hst2 := pairStepOk_of_edge hq hloop v y z hyz
      simp [P, hst1, hst2] at h2
  · simp only [Bool.not_eq_true] at hwit
    simp only [hwit, Bool.not_false, ↓reduceIte] at hchk
    exact Bool.noConfusion hchk

private lemma sum3_nested_eq {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, F a b c) =
    ∑ t : Fin 3 → Fin n, F (t 0) (t 1) (t 2) := by
  let e : (Fin n × Fin n × Fin n) ≃ (Fin 3 → Fin n) :=
    { toFun := fun ⟨a, b, c⟩ i => match i.val with | 0 => a | 1 => b | _ => c
      invFun := fun t => (t 0, t 1, t 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun t => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => F x.1 x.2.1 x.2.2) (fun t => F (t 0) (t 1) (t 2)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private noncomputable def permOf3 (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (fun i : Fin 3 => match i.val with | 0 => a | 1 => b | _ => c)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [hab.symm, hac.symm, hbc.symm])

private lemma sum_perm3_eq {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin 3)) :
    (∑ t : Fin 3 → Fin n, F (t (σ 0)) (t (σ 1)) (t (σ 2))) =
    ∑ t : Fin 3 → Fin n, F (t 0) (t 1) (t 2) :=
  Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n)))
    (fun t => F (t 0) (t 1) (t 2))
    (fun t => F (t (σ 0)) (t (σ 1)) (t (σ 2)))
    (fun t => by simp [Equiv.arrowCongr]) |>.symm

private lemma sum_perms3List_eq {n : ℕ} (F : Fin n → Fin n → Fin n → ℤ) :
    (∑ t : Fin 3 → Fin n, (perms3List.map fun ⟨a, b, c⟩ => F (t a) (t b) (t c)).sum) =
    6 * ∑ t : Fin 3 → Fin n, F (t 0) (t 1) (t 2) := by
  have h6 : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      (∑ t : Fin 3 → Fin n, F (t a) (t b) (t c)) =
      ∑ t : Fin 3 → Fin n, F (t 0) (t 1) (t 2) := fun a b c h1 h2 h3 =>
    sum_perm3_eq F (permOf3 a b c h1 h2 h3)
  unfold perms3List
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_add_distrib]
  rw [h6 0 2 1 (by decide) (by decide) (by decide),
      h6 1 0 2 (by decide) (by decide) (by decide),
      h6 1 2 0 (by decide) (by decide) (by decide),
      h6 2 0 1 (by decide) (by decide) (by decide),
      h6 2 1 0 (by decide) (by decide) (by decide)]
  ring

private lemma symVal3_perm_eq {q p qden n : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden)
    (P : Fin n → Fin n → ℕ × ℕ) (hdiag : ∀ u, P u u = (0, 0))
    (hrev : ∀ u v, revPair (P u v) = P v u) (t : Fin 3 → Fin n) (σ : Equiv.Perm (Fin 3)) :
    symVal3 spec cert (P (t (σ 0)) (t (σ 1))) (P (t (σ 0)) (t (σ 2))) (P (t (σ 1)) (t (σ 2))) =
    symVal3 spec cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2)) := by
  have hAt : ∀ (s : Fin 3 → Fin n) (x y : Fin 3),
      pairAt3 (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 1) (s 2)) x y = P (s x) (s y) := by
    intro s x y; fin_cases x <;> fin_cases y <;> (simp only [pairAt3, hdiag, hrev]; try rfl)
  let F : Equiv.Perm (Fin 3) → ℤ := fun τ =>
    rawVal3 spec cert (P (t (τ 0)) (t (τ 1))) (P (t (τ 0)) (t (τ 2))) (P (t (τ 1)) (t (τ 2)))
  have hsum : ∀ (s : Fin 3 → Fin n),
      symVal3 spec cert (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 1) (s 2)) =
      ∑ τ : Equiv.Perm (Fin 3),
        rawVal3 spec cert (P (s (τ 0)) (s (τ 1))) (P (s (τ 0)) (s (τ 2))) (P (s (τ 1)) (s (τ 2))) := by
    intro s
    unfold symVal3
    rw [foldl_add_eq_sum, zero_add]
    have hmap : (perms3List.map fun ⟨a, b, c⟩ =>
        rawVal3 spec cert
          (pairAt3 (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 1) (s 2)) a b)
          (pairAt3 (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 1) (s 2)) a c)
          (pairAt3 (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 1) (s 2)) b c)).sum =
        (perms3List.map fun ⟨a, b, c⟩ =>
          rawVal3 spec cert (P (s a) (s b)) (P (s a) (s c)) (P (s b) (s c))).sum := by
      congr 1; apply List.map_congr_left; intro ⟨a, b, c⟩ _; simp only [hAt]
    rw [hmap]
    let g : Fin 3 × Fin 3 × Fin 3 → ℤ := fun ⟨a, b, c⟩ =>
      rawVal3 spec cert (P (s a) (s b)) (P (s a) (s c)) (P (s b) (s c))
    change (perms3List.map g).sum = ∑ τ : Equiv.Perm (Fin 3), g (τ 0, τ 1, τ 2)
    have hnodup : perms3List.Nodup := by decide
    rw [← List.sum_toFinset _ hnodup]
    refine Finset.sum_bij (fun (x : Fin 3 × Fin 3 × Fin 3) hx =>
      permOf3 x.1 x.2.1 x.2.2
        (by rw [List.mem_toFinset] at hx; revert x hx; decide)
        (by rw [List.mem_toFinset] at hx; revert x hx; decide)
        (by rw [List.mem_toFinset] at hx; revert x hx; decide)) ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro x _ y _ hxy
      have h0 := Equiv.congr_fun hxy 0; have h1 := Equiv.congr_fun hxy 1; have h2 := Equiv.congr_fun hxy 2
      rcases x with ⟨x0, x1, x2⟩; rcases y with ⟨y0, y1, y2⟩
      simp only [permOf3, Equiv.ofBijective_apply] at h0 h1 h2
      subst h0; subst h1; subst h2; rfl
    · intro τ _
      have hmem : (τ 0, τ 1, τ 2) ∈ perms3List.toFinset := by
        rw [List.mem_toFinset]
        have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
        have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
        have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
        generalize τ 0 = a at h01 h02; generalize τ 1 = b at h01 h12; generalize τ 2 = c at h02 h12
        fin_cases a <;> fin_cases b <;> fin_cases c <;> first | exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h12 rfl).elim | decide
      refine ⟨(τ 0, τ 1, τ 2), hmem, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro x _; rfl
  have h1 := hsum (t ∘ σ)
  simp only [Function.comp_apply] at h1
  rw [h1, hsum t]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) (fun τ => F (σ * τ)) F (fun τ => by simp [F])

/-- **Master Exact Finite-`n` Zero-Blowup `N = 3` Universal Soundness Theorem (Arbitrary `q ≥ 2`).** -/
theorem dist_flag_univ_n3 {q p qden : ℕ} (spec : DistSpec q) (cert : DistCert3 p qden)
    (hq : 1 < q)
    (hpsd : checkPsdBlock spec.np cert.rk1 cert.psdL1 cert.psdQ1 = true)
    (hcuts : checkAllCuts3 spec cert = true)
    (htris : checkAllTriples3 spec cert = true) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → p * n ≤ qden * r →
      CH.HasDirectedCycleAtMost G n q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r G hn hloop hdeg hbound
    by_contra hnoq
    let P : Fin n → Fin n → ℕ × ℕ := fun u v => (distCap G n q u v, distCap G n q v u)
    have hPdiag : ∀ u : Fin n, P u u = (0, 0) := fun u => by
      have h0 := (distCap_eq_zero_iff G (q := q) (by omega) u u).mpr rfl; simp [P, h0]
    have hPrev : ∀ u v : Fin n, revPair (P u v) = P v u := fun _ _ => rfl
    have hP_mem : ∀ u v : Fin n, P u v ∈ spec.pairs := by
      intro u v
      refine spec.hpair_mem _ _ (distCap_le_q G n q u v) (distCap_le_q G n q v u) ?_
      by_cases huv : u = v
      · subst huv; exact Or.inl ⟨(distCap_eq_zero_iff G (q := q) (by omega) u u).mpr rfl,
                                 (distCap_eq_zero_iff G (q := q) (by omega) u u).mpr rfl⟩
      · have h1 := mt (distCap_eq_zero_iff G (q := q) (by omega) u v).mp huv
        have h2 := mt (distCap_eq_zero_iff G (q := q) (by omega) v u).mp (Ne.symm huv)
        exact Or.inr ⟨by omega, by omega, distCap_girth (q := q) (by omega) hloop hnoq huv⟩
    -- 1. Triple sum of rawVal3 ≥ 0
    have hraw_nonneg : (0 : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        rawVal3 spec cert (P u v) (P u w) (P v w) := by
      unfold rawVal3
      simp only [Finset.sum_add_distrib]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · -- t1 PSD block
        refine Finset.sum_nonneg fun u _ => ?_
        exact sum_psd_nonneg hpsd (fun x => spec.pairId (P u x))
          (fun x => Nat.le_of_lt (spec.hpairId_lt _ (hP_mem u x)))
      · -- outY0
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        rw [← Finset.mul_sum]
        exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg hq hloop hdeg hbound u)
      · -- outY1
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        rw [← Finset.mul_sum]
        exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg hq hloop hdeg hbound v)
      · -- universal 2-root subCuts
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        unfold checkAllCuts3 at hcuts; rw [List.all_eq_true] at hcuts
        have hcat := hcuts (P u v) (hP_mem u v)
        unfold checkSubCutsAt2 at hcat
        have hfold : ∀ w : Fin n,
            evalSubCutList2 p qden
              (spec.pairId (P u w) * spec.np + spec.pairId (P v w))
              (cert.subCuts.get (spec.pairId (P u v))) =
            ((cert.subCuts.get (spec.pairId (P u v))).map fun c =>
              (c.wt : ℤ) * subCutAtom p qden
                (c.maskS.testBit (spec.pairId (P u w) * spec.np + spec.pairId (P v w)))
                (c.maskSn.testBit (spec.pairId (P u w) * spec.np + spec.pairId (P v w)))).sum := by
          intro w; unfold evalSubCutList2; rw [foldl_add_eq_sum, zero_add]
        simp_rw [hfold]
        generalize hcs : cert.subCuts.get (spec.pairId (P u v)) = cs
        rw [hcs] at hcat
        cases cs with
        | nil => simp
        | cons c0 cs' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hcat
          have hgen : ∀ l : List SubCut, (∀ c ∈ l, checkSubCut2 spec (P u v) (validProfs2 spec (P u v)) c = true) →
              (0 : ℤ) ≤ ∑ w : Fin n, (l.map fun c =>
                (c.wt : ℤ) * subCutAtom p qden
                  (c.maskS.testBit (spec.pairId (P u w) * spec.np + spec.pairId (P v w)))
                  (c.maskSn.testBit (spec.pairId (P u w) * spec.np + spec.pairId (P v w)))).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons c cs0 ihl =>
              intro hall
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
              refine add_nonneg ?_ (ihl fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
              exact sum_subCut2_nonneg spec hq hloop hdeg hbound hnoq
                (fun m hm hmpos H r' hl hd hb => ih m hm r' H hmpos hl hd hb) u v c
                (hall c (List.Mem.head _))
          exact hgen (c0 :: cs') hcat
    -- 2. Sum of symVal3 equals 6 * sum of rawVal3 ≥ 0
    let Fraw : Fin n → Fin n → Fin n → ℤ := fun a b c => rawVal3 spec cert (P a b) (P a c) (P b c)
    have hsym_sum : (∑ t : Fin 3 → Fin n, symVal3 spec cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2))) =
        6 * ∑ t : Fin 3 → Fin n, Fraw (t 0) (t 1) (t 2) := by
      have hAt : ∀ (t : Fin 3 → Fin n) (a b : Fin 3),
          pairAt3 (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2)) a b = P (t a) (t b) := by
        intro t a b; fin_cases a <;> fin_cases b <;> (simp only [pairAt3, hPdiag, hPrev]; try rfl)
      have hrew : ∀ t : Fin 3 → Fin n,
          symVal3 spec cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2)) =
          (perms3List.map fun ⟨a, b, c⟩ => Fraw (t a) (t b) (t c)).sum := by
        intro t; unfold symVal3; rw [foldl_add_eq_sum, zero_add]
        refine congrArg List.sum (List.map_congr_left fun ⟨a, b, c⟩ _ => ?_)
        simp only [hAt, Fraw]
      simp_rw [hrew]; exact sum_perms3List_eq Fraw
    rw [sum3_nested_eq Fraw] at hraw_nonneg
    -- 3. Every triple has symVal3 < 0 via S3 reduction
    have hterm_neg : ∀ t : Fin 3 → Fin n,
        symVal3 spec cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2)) < 0 := by
      intro t
      let edges : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun x => x.1 ≠ x.2
      have hedges_ne : edges.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image edges (fun x => spec.pairCode (P (t x.1) (t x.2))) hedges_ne
      have hab_ne : a ≠ b := (Finset.mem_filter.mp hab_mem).2
      have hrem : ∃ c : Fin 3, a ≠ c ∧ b ≠ c := by
        fin_cases a <;> fin_cases b <;> first | exact (hab_ne rfl).elim | decide
      obtain ⟨c, hac, hbc⟩ := hrem
      let σ : Equiv.Perm (Fin 3) := permOf3 a b c hab_ne hac hbc
      rw [← symVal3_perm_eq spec cert P hPdiag hPrev t σ]
      have hle : ∀ x y : Fin 3, x ≠ y →
          spec.pairCode (P (t a) (t b)) ≤ spec.pairCode (P (t x) (t y)) := fun x y hxy =>
        hab_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      have h01_half : P (t a) (t b) ∈ spec.halfPairs :=
        spec.hpair_half _ (hP_mem _ _) (spec.hpairCode_le _ (by rw [hPrev]; exact hle b a hab_ne.symm))
      unfold checkAllTriples3 at htris; rw [List.all_eq_true] at htris
      have h1 := htris (P (t a) (t b)) h01_half
      unfold checkTripleSlice3 at h1; rw [List.all_eq_true] at h1
      have h2 := h1 (P (t a) (t c)) (hP_mem _ _)
      have hcond1 : (Nat.ble (spec.pairCode (P (t a) (t b))) (spec.pairCode (P (t a) (t c))) &&
          Nat.ble (spec.pairCode (P (t a) (t b))) (spec.pairCode (revPair (P (t a) (t c))))) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, hPrev]; exact ⟨hle a c hac, hle c a hac.symm⟩
      simp only [hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2
      have h3 := h2 (P (t b) (t c)) (hP_mem _ _)
      have hcond2 : (validTripleBool (P (t a) (t b)) (P (t a) (t c)) (P (t b) (t c)) &&
          Nat.ble (spec.pairCode (P (t a) (t b))) (spec.pairCode (P (t b) (t c))) &&
          Nat.ble (spec.pairCode (P (t a) (t b))) (spec.pairCode (revPair (P (t b) (t c))))) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, hPrev]
        exact ⟨⟨validTriple_of_distCap (t a) (t b) (t c), hle b c hbc⟩, hle c b hbc.symm⟩
      simp only [hcond2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h3
      exact lt_zero_of_isNegZ h3
    have hne3 : (Finset.univ : Finset (Fin 3 → Fin n)).Nonempty :=
      ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_neg : ∑ t : Fin 3 → Fin n,
        symVal3 spec cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2)) < 0 := by
      have := Finset.sum_lt_sum_of_nonempty hne3
        (f := fun t : Fin 3 → Fin n => symVal3 spec cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 1) (t 2)))
        (g := fun _ => (0 : ℤ)) (fun t _ => hterm_neg t)
      simpa using this
    linarith

/-! ### 4. Concrete `DistSpec` Instances for `q = 3`, `q = 5`, and `q = 6` -/

def pairId3 (p : ℕ × ℕ) : ℕ :=
  match p.1, p.2 with
  | 0, 0 => 0 | 1, 3 => 1 | 2, 2 => 2 | 2, 3 => 3 | 3, 1 => 4 | 3, 2 => 5 | 3, 3 => 6 | _, _ => 7

def idToPair3 : ℕ → ℕ × ℕ
  | 0 => (0, 0) | 1 => (1, 3) | 2 => (2, 2) | 3 => (2, 3) | 4 => (3, 1) | 5 => (3, 2) | _ => (3, 3)

def revId3 : ℕ → ℕ
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 5 | 4 => 1 | 5 => 3 | _ => 6

def validPairs3 : List (ℕ × ℕ) := [(0, 0), (1, 3), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
def halfValidPairs3 : List (ℕ × ℕ) := [(0, 0), (1, 3), (2, 2), (2, 3), (3, 3)]
@[inline] def pairCode3 (p : ℕ × ℕ) : ℕ := p.1 * 4 + p.2

def spec3 : DistSpec 3 where
  np := 7
  pairs := validPairs3
  halfPairs := halfValidPairs3
  pairId := pairId3
  pairCode := pairCode3
  hpair_mem := by
    intro a b ha hb h; rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, hsum⟩
    · decide
    · interval_cases a <;> interval_cases b <;> first | omega | decide
  hpair_half := by
    rintro ⟨a, b⟩ hp hle
    simp only [validPairs3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h <;> cases h <;> first | omega | decide
  hpairId_lt := by
    rintro ⟨a, b⟩ hp
    simp only [validPairs3, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h <;> cases h <;> decide
  hpairCode_le := by rintro ⟨a, b⟩ h; simp only [pairCode3, revPair] at h; omega

def pairId5 (p : ℕ × ℕ) : ℕ :=
  match p.1, p.2 with
  | 0, 0 => 0  | 1, 5 => 1  | 2, 4 => 2  | 2, 5 => 3
  | 3, 3 => 4  | 3, 4 => 5  | 3, 5 => 6  | 4, 2 => 7
  | 4, 3 => 8  | 4, 4 => 9  | 4, 5 => 10 | 5, 1 => 11
  | 5, 2 => 12 | 5, 3 => 13 | 5, 4 => 14 | 5, 5 => 15 | _, _ => 16

def validPairs5 : List (ℕ × ℕ) :=
  [(0,0),(1,5),(2,4),(2,5),(3,3),(3,4),(3,5),(4,2),(4,3),(4,4),(4,5),(5,1),(5,2),(5,3),(5,4),(5,5)]

def halfValidPairs5 : List (ℕ × ℕ) :=
  [(0,0),(1,5),(2,4),(2,5),(3,3),(3,4),(3,5),(4,4),(4,5),(5,5)]

@[inline] def pairCode5 (p : ℕ × ℕ) : ℕ := p.1 * 6 + p.2

def spec5 : DistSpec 5 where
  np := 16
  pairs := validPairs5
  halfPairs := halfValidPairs5
  pairId := pairId5
  pairCode := pairCode5
  hpair_mem := by
    intro a b ha hb h; rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, hsum⟩
    · decide
    · interval_cases a <;> interval_cases b <;> first | omega | decide
  hpair_half := by
    rintro ⟨a, b⟩ hp hle
    simp only [validPairs5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> first | omega | decide
  hpairId_lt := by
    rintro ⟨a, b⟩ hp
    simp only [validPairs5, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> decide
  hpairCode_le := by rintro ⟨a, b⟩ h; simp only [pairCode5, revPair] at h; omega

def pairId6 (p : ℕ × ℕ) : ℕ :=
  match p.1, p.2 with
  | 0, 0 => 0  | 1, 6 => 1  | 2, 5 => 2  | 2, 6 => 3
  | 3, 4 => 4  | 3, 5 => 5  | 3, 6 => 6  | 4, 3 => 7
  | 4, 4 => 8  | 4, 5 => 9  | 4, 6 => 10 | 5, 2 => 11
  | 5, 3 => 12 | 5, 4 => 13 | 5, 5 => 14 | 5, 6 => 15
  | 6, 1 => 16 | 6, 2 => 17 | 6, 3 => 18 | 6, 4 => 19
  | 6, 5 => 20 | 6, 6 => 21 | _, _ => 22

def validPairs6 : List (ℕ × ℕ) :=
  [(0,0),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,3),(4,4),(4,5),(4,6),
   (5,2),(5,3),(5,4),(5,5),(5,6),(6,1),(6,2),(6,3),(6,4),(6,5),(6,6)]

def halfValidPairs6 : List (ℕ × ℕ) :=
  [(0,0),(1,6),(2,5),(2,6),(3,4),(3,5),(3,6),(4,4),(4,5),(4,6),(5,5),(5,6),(6,6)]

@[inline] def pairCode6 (p : ℕ × ℕ) : ℕ := p.1 * 7 + p.2

def spec6 : DistSpec 6 where
  np := 22
  pairs := validPairs6
  halfPairs := halfValidPairs6
  pairId := pairId6
  pairCode := pairCode6
  hpair_mem := by
    intro a b ha hb h; rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, hsum⟩
    · decide
    · interval_cases a <;> interval_cases b <;> first | omega | decide
  hpair_half := by
    rintro ⟨a, b⟩ hp hle
    simp only [validPairs6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> first | omega | decide
  hpairId_lt := by
    rintro ⟨a, b⟩ hp
    simp only [validPairs6, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      cases h <;> decide
  hpairCode_le := by rintro ⟨a, b⟩ h; simp only [pairCode6, revPair] at h; omega

/-! ### 5. Exact `q = 3`, `N = 4` Universal Distance-Flag Engine (`3,516` Quads!) -/

/-- Complete pure-integer zero-blowup `N = 4` universal certificate for `q = 3`. -/
structure DistCert4Q3 (p qden : ℕ) where
  -- t = 1 SOS block (7 x 7)
  rk1 : ℕ
  psdL1 : BinTree (BinTree ℤ)
  psdQ1 : BinTree (BinTree ℤ)
  -- Four t = 2 SOS blocks on (1,3), (2,2), (2,3), (3,3) (flagMap over 0..48)
  nf13 : ℕ
  rk13 : ℕ
  flagMap13 : BinTree ℕ
  psdL13 : BinTree (BinTree ℤ)
  psdQ13 : BinTree (BinTree ℤ)
  nf22 : ℕ
  rk22 : ℕ
  flagMap22 : BinTree ℕ
  psdL22 : BinTree (BinTree ℤ)
  psdQ22 : BinTree (BinTree ℤ)
  nf23 : ℕ
  rk23 : ℕ
  flagMap23 : BinTree ℕ
  psdL23 : BinTree (BinTree ℤ)
  psdQ23 : BinTree (BinTree ℤ)
  nf33 : ℕ
  rk33 : ℕ
  flagMap33 : BinTree ℕ
  psdL33 : BinTree (BinTree ℤ)
  psdQ33 : BinTree (BinTree ℤ)
  -- 2-root cuts (indexed by pairId3 p01 ∈ 0..6)
  out2_0 : BinTree ℕ
  out2_1 : BinTree ℕ
  sub2 : BinTree (List SubCut)
  -- 3-root cuts (indexed by (i01 * 7 + i02) * 7 + i12 ∈ 0..342)
  out3_0 : BinTree ℕ
  out3_1 : BinTree ℕ
  out3_2 : BinTree ℕ
  sub3 : BinTree (List SubCut)

def checkAllPsdQ3 {p qden : ℕ} (cert : DistCert4Q3 p qden) : Bool :=
  checkPsdBlock 7 cert.rk1 cert.psdL1 cert.psdQ1 &&
  checkPsdBlock cert.nf13 cert.rk13 cert.psdL13 cert.psdQ13 &&
  checkPsdBlock cert.nf22 cert.rk22 cert.psdL22 cert.psdQ22 &&
  checkPsdBlock cert.nf23 cert.rk23 cert.psdL23 cert.psdQ23 &&
  checkPsdBlock cert.nf33 cert.rk33 cert.psdL33 cert.psdQ33 &&
  cert.flagMap13.all (fun v => Nat.ble v cert.nf13) &&
  cert.flagMap22.all (fun v => Nat.ble v cert.nf22) &&
  cert.flagMap23.all (fun v => Nat.ble v cert.nf23) &&
  cert.flagMap33.all (fun v => Nat.ble v cert.nf33)

/-- Valid 3-root profiles `(p03, p13, p23)` for `(p01, p02, p12)` at `q = 3`. -/
def validProfs3Q3 (p01 p02 p12 : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) :=
  validPairs3.flatMap fun p03 =>
    (validPairs3.filter fun p13 => validTripleBool p01 p03 p13).flatMap fun p13 =>
      (validPairs3.filter fun p23 => validTripleBool p02 p03 p23 && validTripleBool p12 p13 p23).map
        fun p23 => (p03, p13, p23)

def checkSubCut3Q3 (p01 p02 p12 : ℕ × ℕ)
    (profs : List ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ))) (c : SubCut) : Bool :=
  let idx (a b d : ℕ × ℕ) : ℕ := (pairId3 a * 7 + pairId3 b) * 7 + pairId3 d
  let wit := c.maskS.testBit (idx (0, 0) (revPair p01) (revPair p02)) ||
             c.maskS.testBit (idx p01 (0, 0) (revPair p12)) ||
             c.maskS.testBit (idx p02 p12 (0, 0))
  if !wit then false
  else
    let listS := profs.filter fun ⟨a, b, d⟩ => c.maskS.testBit (idx a b d)
    let listNotSn := profs.filter fun ⟨a, b, d⟩ => !(c.maskSn.testBit (idx a b d))
    listS.all fun ⟨a1, b1, d1⟩ =>
      listNotSn.all fun ⟨a2, b2, d2⟩ =>
        !(pairStepOk a1 a2 && pairStepOk b1 b2 && pairStepOk d1 d2)

def checkSubCutsAt3Q3 (cuts : BinTree (List SubCut)) (p01 p02 p12 : ℕ × ℕ) : Bool :=
  let tc := (pairId3 p01 * 7 + pairId3 p02) * 7 + pairId3 p12
  let cs := cuts.get tc
  if cs.isEmpty then true
  else
    let profs := validProfs3Q3 p01 p02 p12
    cs.all (checkSubCut3Q3 p01 p02 p12 profs)

def checkAllCuts3Q3 {p qden : ℕ} (cert : DistCert4Q3 p qden) : Bool :=
  validPairs3.all (checkSubCutsAt2 spec3 cert.sub2) &&
  validPairs3.all fun p01 =>
    validPairs3.all fun p02 =>
      validPairs3.all fun p12 =>
        if validTripleBool p01 p02 p12 then checkSubCutsAt3Q3 cert.sub3 p01 p02 p12 else true

@[inline] def evalSubCutList3Q3 (p qden : ℕ) (idx : ℕ) (cs : List SubCut) : ℤ :=
  cs.foldl (fun acc c => acc + (c.wt : ℤ) * subCutAtom p qden (c.maskS.testBit idx) (c.maskSn.testBit idx)) 0

def rawVal4Q3 {p qden : ℕ} (cert : DistCert4Q3 p qden)
    (p01 p02 p03 p12 p13 p23 : ℕ × ℕ) : ℤ :=
  let i01 := pairId3 p01; let i02 := pairId3 p02; let i03 := pairId3 p03
  let i12 := pairId3 p12; let i13 := pairId3 p13; let i23 := pairId3 p23
  let t1Term : ℤ := (cert.psdQ1.get i02).get i03
  let t2Term : ℤ :=
    if i01 == 1 then
      (cert.psdQ13.get (cert.flagMap13.get (i02 * 7 + i12))).get (cert.flagMap13.get (i03 * 7 + i13))
    else if i01 == 2 then
      (cert.psdQ22.get (cert.flagMap22.get (i02 * 7 + i12))).get (cert.flagMap22.get (i03 * 7 + i13))
    else if i01 == 3 then
      (cert.psdQ23.get (cert.flagMap23.get (i02 * 7 + i12))).get (cert.flagMap23.get (i03 * 7 + i13))
    else if i01 == 6 then
      (cert.psdQ33.get (cert.flagMap33.get (i02 * 7 + i12))).get (cert.flagMap33.get (i03 * 7 + i13))
    else 0
  let deg0 : ℤ := if p03.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)
  let deg1 : ℤ := if p13.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)
  let deg2 : ℤ := if p23.1 == 1 then (qden : ℤ) - (p : ℤ) else -(p : ℤ)
  let p2Term : ℤ :=
    (cert.out2_0.get i01 : ℤ) * deg0 + (cert.out2_1.get i01 : ℤ) * deg1 +
    evalSubCutList2 p qden (i03 * 7 + i13) (cert.sub2.get i01)
  let tc := (i01 * 7 + i02) * 7 + i12
  let p3Term : ℤ :=
    (cert.out3_0.get tc : ℤ) * deg0 + (cert.out3_1.get tc : ℤ) * deg1 + (cert.out3_2.get tc : ℤ) * deg2 +
    evalSubCutList3Q3 p qden ((i03 * 7 + i13) * 7 + i23) (cert.sub3.get tc)
  t1Term + t2Term + p2Term + p3Term

def symVal4Q3 {p qden : ℕ} (cert : DistCert4Q3 p qden)
    (p01 p02 p03 p12 p13 p23 : ℕ × ℕ) : ℤ :=
  let g := pairAt p01 p02 p03 p12 p13 p23
  perms4List.foldl (fun acc ⟨a, b, c, d⟩ =>
    acc + rawVal4Q3 cert (g a b) (g a c) (g a d) (g b c) (g b d) (g c d)) 0

def validFlagsFor3 (p01 : ℕ × ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  validPairs3.flatMap fun p02 =>
    (validPairs3.filter fun p12 => validTripleBool p01 p02 p12).map fun p12 => (p02, p12)

def checkFlagSliceQ3 {p qden : ℕ} (cert : DistCert4Q3 p qden) (p01 p02 p12 : ℕ × ℕ) : Bool :=
  let c01 := pairCode3 p01
  if !(Nat.ble c01 (pairCode3 p02) && Nat.ble c01 (pairCode3 (revPair p02)) &&
       Nat.ble c01 (pairCode3 p12) && Nat.ble c01 (pairCode3 (revPair p12))) then true
  else
    let kL := pairId3 p02 * 7 + pairId3 p12
    (validFlagsFor3 p01).all fun ⟨p03, p13⟩ =>
      if !(Nat.ble kL (pairId3 p03 * 7 + pairId3 p13) &&
           Nat.ble c01 (pairCode3 p03) && Nat.ble c01 (pairCode3 (revPair p03)) &&
           Nat.ble c01 (pairCode3 p13) && Nat.ble c01 (pairCode3 (revPair p13))) then true
      else
        validPairs3.all fun p23 =>
          if !(validTripleBool p02 p03 p23 && validTripleBool p12 p13 p23 &&
               Nat.ble c01 (pairCode3 p23) && Nat.ble c01 (pairCode3 (revPair p23))) then true
          else isNegZ (symVal4Q3 cert p01 p02 p03 p12 p13 p23)

def checkAllQuadsQ3 {p qden : ℕ} (cert : DistCert4Q3 p qden) : Bool :=
  halfValidPairs3.all fun p01 =>
    (validFlagsFor3 p01).all fun ⟨p02, p12⟩ => checkFlagSliceQ3 cert p01 p02 p12

private lemma sum_subCut3Q3_nonneg {G : CH.Digraph} {n r p qden : ℕ}
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ qden * r) (hnoq : ¬ CH.HasDirectedCycleAtMost G n 3)
    (ih : ∀ m, m < n → 0 < m → ∀ (H : CH.Digraph) (r' : ℕ),
      CH.Loopless H m → CH.MinOutdegreeAtLeast H m r' → p * m ≤ qden * r' →
      CH.HasDirectedCycleAtMost H m 3)
    (u v w : Fin n) (c : SubCut)
    (hchk : checkSubCut3Q3
              (distCap G n 3 u v, distCap G n 3 v u)
              (distCap G n 3 u w, distCap G n 3 w u)
              (distCap G n 3 v w, distCap G n 3 w v)
              (validProfs3Q3
                (distCap G n 3 u v, distCap G n 3 v u)
                (distCap G n 3 u w, distCap G n 3 w u)
                (distCap G n 3 v w, distCap G n 3 w v)) c = true) :
    (0 : ℤ) ≤ ∑ z : Fin n,
      (c.wt : ℤ) * subCutAtom p qden
        (c.maskS.testBit ((pairId3 (distCap G n 3 u z, distCap G n 3 z u) * 7 +
                           pairId3 (distCap G n 3 v z, distCap G n 3 z v)) * 7 +
                          pairId3 (distCap G n 3 w z, distCap G n 3 z w)))
        (c.maskSn.testBit ((pairId3 (distCap G n 3 u z, distCap G n 3 z u) * 7 +
                            pairId3 (distCap G n 3 v z, distCap G n 3 z v)) * 7 +
                           pairId3 (distCap G n 3 w z, distCap G n 3 z w))) := by
  let P : Fin n → Fin n → ℕ × ℕ := fun a b => (distCap G n 3 a b, distCap G n 3 b a)
  have hP_mem : ∀ a b : Fin n, P a b ∈ validPairs3 := by
    intro a b
    refine spec3.hpair_mem _ _ (distCap_le_q G n 3 a b) (distCap_le_q G n 3 b a) ?_
    by_cases hab : a = b
    · subst hab; exact Or.inl ⟨(distCap_eq_zero_iff G (q := 3) (by omega) a a).mpr rfl,
                               (distCap_eq_zero_iff G (q := 3) (by omega) a a).mpr rfl⟩
    · have h1 := mt (distCap_eq_zero_iff G (q := 3) (by omega) a b).mp hab
      have h2 := mt (distCap_eq_zero_iff G (q := 3) (by omega) b a).mp (Ne.symm hab)
      exact Or.inr ⟨by omega, by omega, distCap_girth (q := 3) (by omega) hloop hnoq hab⟩
  have hprof_mem : ∀ z : Fin n, (P u z, P v z, P w z) ∈ validProfs3Q3 (P u v) (P u w) (P v w) := by
    intro z
    unfold validProfs3Q3
    rw [List.mem_flatMap]
    refine ⟨P u z, hP_mem u z, List.mem_flatMap.mpr ⟨P v z, List.mem_filter.mpr ⟨hP_mem v z,
      validTriple_of_distCap u v z⟩, List.mem_map.mpr ⟨P w z, List.mem_filter.mpr ⟨hP_mem w z, ?_⟩, rfl⟩⟩⟩
    simp only [Bool.and_eq_true]
    exact ⟨validTriple_of_distCap u w z, validTriple_of_distCap v w z⟩
  have hdiag : ∀ x : Fin n, P x x = (0, 0) := fun x => by
    have h0 := (distCap_eq_zero_iff G (q := 3) (by omega) x x).mpr rfl; simp [P, h0]
  have hrev : ∀ x y : Fin n, P y x = revPair (P x y) := fun _ _ => rfl
  rw [← Finset.mul_sum]
  refine mul_nonneg (Nat.cast_nonneg c.wt) ?_
  change checkSubCut3Q3 (P u v) (P u w) (P v w) (validProfs3Q3 (P u v) (P u w) (P v w)) c = true at hchk
  dsimp only [checkSubCut3Q3] at hchk
  by_cases hwit :
      (c.maskS.testBit ((pairId3 (0, 0) * 7 + pairId3 (revPair (P u v))) * 7 + pairId3 (revPair (P u w))) ||
       c.maskS.testBit ((pairId3 (P u v) * 7 + pairId3 (0, 0)) * 7 + pairId3 (revPair (P v w))) ||
       c.maskS.testBit ((pairId3 (P u w) * 7 + pairId3 (P v w)) * 7 + pairId3 (0, 0))) = true
  · simp only [hwit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    have hwit' :
        c.maskS.testBit ((pairId3 (0, 0) * 7 + pairId3 (revPair (P u v))) * 7 + pairId3 (revPair (P u w))) = true ∨
        c.maskS.testBit ((pairId3 (P u v) * 7 + pairId3 (0, 0)) * 7 + pairId3 (revPair (P v w))) = true ∨
        c.maskS.testBit ((pairId3 (P u w) * 7 + pairId3 (P v w)) * 7 + pairId3 (0, 0)) = true := by
      simp only [Bool.or_eq_true] at hwit
      rcases hwit with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    refine finite_subset_cut_nonneg hloop hdeg hbound hnoq ih
      (fun z => c.maskS.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z)))
      (fun z => c.maskSn.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z))) ?_ ?_
    · rcases hwit' with hU | hV | hW
      · exact ⟨u, by rw [hdiag u, hrev u v, hrev u w]; exact hU⟩
      · exact ⟨v, by rw [hdiag v, hrev v w]; exact hV⟩
      · exact ⟨w, by rw [hdiag w]; exact hW⟩
    · intro y hy z hyz
      by_contra hnotSn
      have hnotSnB : c.maskSn.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z)) = false := by
        cases h : c.maskSn.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z))
        · rfl
        · exact (hnotSn h).elim
      rw [List.all_eq_true] at hchk
      have hy_in : (P u y, P v y, P w y) ∈ (validProfs3Q3 (P u v) (P u w) (P v w)).filter
          (fun ⟨a, b, d⟩ => c.maskS.testBit ((pairId3 a * 7 + pairId3 b) * 7 + pairId3 d)) :=
        List.mem_filter.mpr ⟨hprof_mem y, hy⟩
      have h1 := hchk (P u y, P v y, P w y) hy_in
      rw [List.all_eq_true] at h1
      have hz_in : (P u z, P v z, P w z) ∈ (validProfs3Q3 (P u v) (P u w) (P v w)).filter
          (fun ⟨a, b, d⟩ => !(c.maskSn.testBit ((pairId3 a * 7 + pairId3 b) * 7 + pairId3 d))) :=
        List.mem_filter.mpr ⟨hprof_mem z, by simp [hnotSnB]⟩
      have h2 := h1 (P u z, P v z, P w z) hz_in
      have hst1 := pairStepOk_of_edge (q := 3) (by omega) hloop u y z hyz
      have hst2 := pairStepOk_of_edge (q := 3) (by omega) hloop v y z hyz
      have hst3 := pairStepOk_of_edge (q := 3) (by omega) hloop w y z hyz
      simp [P, hst1, hst2, hst3] at h2
  · simp only [Bool.not_eq_true] at hwit
    simp only [hwit, Bool.not_false, ↓reduceIte] at hchk
    exact Bool.noConfusion hchk

private lemma sum4_nested_eq {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, F a b c d) =
    ∑ t : Fin 4 → Fin n, F (t 0) (t 1) (t 2) (t 3) := by
  let e : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun ⟨a, b, c, d⟩ i => match i.val with | 0 => a | 1 => b | 2 => c | _ => d
      invFun := fun t => (t 0, t 1, t 2, t 3)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun t => by funext i; fin_cases i <;> rfl }
  rw [← Fintype.sum_equiv e (fun x => F x.1 x.2.1 x.2.2.1 x.2.2.2) (fun t => F (t 0) (t 1) (t 2) (t 3)) (fun _ => rfl)]
  simp only [Fintype.sum_prod_type]

private noncomputable def permOf4 (a b c d : Fin 4)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Equiv.Perm (Fin 4) :=
  Equiv.ofBijective (fun i : Fin 4 => match i.val with | 0 => a | 1 => b | 2 => c | _ => d)
    ((Finite.injective_iff_bijective).mp fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        simp_all [hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm])

private lemma sum_perm4_eq {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℤ) (σ : Equiv.Perm (Fin 4)) :
    (∑ t : Fin 4 → Fin n, F (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3))) =
    ∑ t : Fin 4 → Fin n, F (t 0) (t 1) (t 2) (t 3) :=
  Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin n)))
    (fun t => F (t 0) (t 1) (t 2) (t 3))
    (fun t => F (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)))
    (fun t => by simp [Equiv.arrowCongr]) |>.symm

private lemma sum_perms4List_eq {n : ℕ} (F : Fin n → Fin n → Fin n → Fin n → ℤ) :
    (∑ t : Fin 4 → Fin n, (perms4List.map fun ⟨a, b, c, d⟩ => F (t a) (t b) (t c) (t d)).sum) =
    24 * ∑ t : Fin 4 → Fin n, F (t 0) (t 1) (t 2) (t 3) := by
  have h24 : ∀ (a b c d : Fin 4),
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (∑ t : Fin 4 → Fin n, F (t a) (t b) (t c) (t d)) =
      ∑ t : Fin 4 → Fin n, F (t 0) (t 1) (t 2) (t 3) := fun a b c d h1 h2 h3 h4 h5 h6 =>
    sum_perm4_eq F (permOf4 a b c d h1 h2 h3 h4 h5 h6)
  unfold perms4List
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Finset.sum_add_distrib]
  rw [h24 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 1 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 2 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 2 1 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 2 1 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 2 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 3 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 3 1 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 3 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 3 2 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      h24 3 2 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  ring

private lemma symVal4Q3_perm_eq {p qden n : ℕ} (cert : DistCert4Q3 p qden)
    (P : Fin n → Fin n → ℕ × ℕ) (hdiag : ∀ u, P u u = (0, 0))
    (hrev : ∀ u v, revPair (P u v) = P v u) (t : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    symVal4Q3 cert (P (t (σ 0)) (t (σ 1))) (P (t (σ 0)) (t (σ 2))) (P (t (σ 0)) (t (σ 3)))
                   (P (t (σ 1)) (t (σ 2))) (P (t (σ 1)) (t (σ 3))) (P (t (σ 2)) (t (σ 3))) =
    symVal4Q3 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                   (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) := by
  have hAt : ∀ (s : Fin 4 → Fin n) (x y : Fin 4),
      pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
             (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) x y = P (s x) (s y) := by
    intro s x y; fin_cases x <;> fin_cases y <;> (simp only [pairAt, hdiag, hrev]; try rfl)
  let F : Equiv.Perm (Fin 4) → ℤ := fun τ =>
    rawVal4Q3 cert (P (t (τ 0)) (t (τ 1))) (P (t (τ 0)) (t (τ 2))) (P (t (τ 0)) (t (τ 3)))
                   (P (t (τ 1)) (t (τ 2))) (P (t (τ 1)) (t (τ 3))) (P (t (τ 2)) (t (τ 3)))
  have hsum : ∀ (s : Fin 4 → Fin n),
      symVal4Q3 cert (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3))
                     (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) =
      ∑ τ : Equiv.Perm (Fin 4),
        rawVal4Q3 cert (P (s (τ 0)) (s (τ 1))) (P (s (τ 0)) (s (τ 2))) (P (s (τ 0)) (s (τ 3)))
                       (P (s (τ 1)) (s (τ 2))) (P (s (τ 1)) (s (τ 3))) (P (s (τ 2)) (s (τ 3))) := by
    intro s; unfold symVal4Q3; rw [foldl_add_eq_sum, zero_add]
    have hmap : (perms4List.map fun ⟨a, b, c, d⟩ =>
        rawVal4Q3 cert
          (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a b)
          (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a c)
          (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) a d)
          (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) b c)
          (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) b d)
          (pairAt (P (s 0) (s 1)) (P (s 0) (s 2)) (P (s 0) (s 3)) (P (s 1) (s 2)) (P (s 1) (s 3)) (P (s 2) (s 3)) c d)).sum =
        (perms4List.map fun ⟨a, b, c, d⟩ =>
          rawVal4Q3 cert (P (s a) (s b)) (P (s a) (s c)) (P (s a) (s d))
                         (P (s b) (s c)) (P (s b) (s d)) (P (s c) (s d))).sum := by
      congr 1; apply List.map_congr_left; intro ⟨a, b, c, d⟩ _; simp only [hAt]
    rw [hmap]
    let g : Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℤ := fun ⟨a, b, c, d⟩ =>
      rawVal4Q3 cert (P (s a) (s b)) (P (s a) (s c)) (P (s a) (s d))
                     (P (s b) (s c)) (P (s b) (s d)) (P (s c) (s d))
    change (perms4List.map g).sum = ∑ τ : Equiv.Perm (Fin 4), g (τ 0, τ 1, τ 2, τ 3)
    have hne4_all : perms4List.all (fun x =>
        (x.1 != x.2.1) && (x.1 != x.2.2.1) && (x.1 != x.2.2.2) &&
        (x.2.1 != x.2.2.1) && (x.2.1 != x.2.2.2) && (x.2.2.1 != x.2.2.2)) = true := by decide
    have hne4 : ∀ x ∈ perms4List,
        x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧
        x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2 ∧ x.2.2.1 ≠ x.2.2.2 := by
      intro x hx
      have h := List.all_eq_true.mp hne4_all x hx
      simp only [Bool.and_eq_true, bne_iff_ne] at h
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    have hnodup : perms4List.Nodup := by decide
    rw [← List.sum_toFinset _ hnodup]
    refine Finset.sum_bij (fun (x : Fin 4 × Fin 4 × Fin 4 × Fin 4) hx =>
      permOf4 x.1 x.2.1 x.2.2.1 x.2.2.2
        (hne4 x (List.mem_toFinset.mp hx)).1
        (hne4 x (List.mem_toFinset.mp hx)).2.1
        (hne4 x (List.mem_toFinset.mp hx)).2.2.1
        (hne4 x (List.mem_toFinset.mp hx)).2.2.2.1
        (hne4 x (List.mem_toFinset.mp hx)).2.2.2.2.1
        (hne4 x (List.mem_toFinset.mp hx)).2.2.2.2.2) ?_ ?_ ?_ ?_
    · intros; exact Finset.mem_univ _
    · intro x _ y _ hxy
      have h0 := Equiv.congr_fun hxy 0; have h1 := Equiv.congr_fun hxy 1
      have h2 := Equiv.congr_fun hxy 2; have h3 := Equiv.congr_fun hxy 3
      rcases x with ⟨x0, x1, x2, x3⟩; rcases y with ⟨y0, y1, y2, y3⟩
      simp only [permOf4, Equiv.ofBijective_apply] at h0 h1 h2 h3
      subst h0; subst h1; subst h2; subst h3; rfl
    · intro τ _
      have hmem : (τ 0, τ 1, τ 2, τ 3) ∈ perms4List.toFinset := by
        rw [List.mem_toFinset]
        have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
        have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
        have h03 : τ 0 ≠ τ 3 := τ.injective.ne (by decide)
        have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
        have h13 : τ 1 ≠ τ 3 := τ.injective.ne (by decide)
        have h23 : τ 2 ≠ τ 3 := τ.injective.ne (by decide)
        generalize τ 0 = a at h01 h02 h03; generalize τ 1 = b at h01 h12 h13
        generalize τ 2 = c at h02 h12 h23; generalize τ 3 = d at h03 h13 h23
        fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
          first | exact (h01 rfl).elim | exact (h02 rfl).elim | exact (h03 rfl).elim
                | exact (h12 rfl).elim | exact (h13 rfl).elim | exact (h23 rfl).elim | decide
      refine ⟨(τ 0, τ 1, τ 2, τ 3), hmem, ?_⟩
      ext i; fin_cases i <;> rfl
    · intro x _; rfl
  have h1 := hsum (t ∘ σ)
  simp only [Function.comp_apply] at h1
  rw [h1, hsum t]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) (fun τ => F (σ * τ)) F (fun τ => by simp [F])

/-- A certificate may add a globally nonnegative indegree moment to its one-root Gram block. -/
theorem dist_flag_univ_n4_q3_of_root {p qden : ℕ} (cert : DistCert4Q3 p qden)
    (gram : BinTree (BinTree ℤ))
    (hpsd : checkAllPsdQ3 (p := p) (qden := qden) { cert with psdQ1 := gram } = true)
    (hroot : ∀ {n r : ℕ} (G : CH.Digraph), 0 < n → CH.Loopless G n →
      CH.MinOutdegreeAtLeast G n r → p * n ≤ qden * r → ¬CH.HasDirectedCycleAtMost G n 3 →
      let f := fun u w : Fin n => pairId3 (distCap G n 3 u w, distCap G n 3 w u)
      (0 : ℤ) ≤ ∑ u : Fin n, ∑ _v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        (cert.psdQ1.get (f u w)).get (f u z))
    (hcuts : checkAllCuts3Q3 cert = true)
    (hquads : checkAllQuadsQ3 cert = true) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → p * n ≤ qden * r →
      CH.HasDirectedCycleAtMost G n 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r G hn hloop hdeg hbound
    by_contra hnoq
    let P : Fin n → Fin n → ℕ × ℕ := fun u v => (distCap G n 3 u v, distCap G n 3 v u)
    have hPdiag : ∀ u : Fin n, P u u = (0, 0) := fun u => by
      have h0 := (distCap_eq_zero_iff G (q := 3) (by omega) u u).mpr rfl; simp [P, h0]
    have hPrev : ∀ u v : Fin n, revPair (P u v) = P v u := fun _ _ => rfl
    have hP_mem : ∀ u v : Fin n, P u v ∈ validPairs3 := by
      intro u v
      refine spec3.hpair_mem _ _ (distCap_le_q G n 3 u v) (distCap_le_q G n 3 v u) ?_
      by_cases huv : u = v
      · subst huv; exact Or.inl ⟨(distCap_eq_zero_iff G (q := 3) (by omega) u u).mpr rfl,
                                 (distCap_eq_zero_iff G (q := 3) (by omega) u u).mpr rfl⟩
      · have h1 := mt (distCap_eq_zero_iff G (q := 3) (by omega) u v).mp huv
        have h2 := mt (distCap_eq_zero_iff G (q := 3) (by omega) v u).mp (Ne.symm huv)
        exact Or.inr ⟨by omega, by omega, distCap_girth (q := 3) (by omega) hloop hnoq huv⟩
    unfold checkAllPsdQ3 at hpsd
    simp only [Bool.and_eq_true] at hpsd
    rcases hpsd with ⟨⟨⟨⟨⟨⟨⟨⟨hP1, hP13⟩, hP22⟩, hP23⟩, hP33⟩, hM13⟩, hM22⟩, hM23⟩, hM33⟩
    unfold checkAllCuts3Q3 at hcuts
    simp only [Bool.and_eq_true] at hcuts
    rcases hcuts with ⟨hcuts2, hcuts3⟩
    -- 1. 4-fold sum of rawVal4Q3 ≥ 0
    have hraw_nonneg : (0 : ℤ) ≤ ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, ∑ z : Fin n,
        rawVal4Q3 cert (P u v) (P u w) (P u z) (P v w) (P v z) (P w z) := by
      unfold rawVal4Q3
      simp only [Finset.sum_add_distrib]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) (add_nonneg (add_nonneg ?_ ?_) ?_))
        (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_)
      · exact hroot G hn hloop hdeg hbound hnoq
      · -- four t2 PSD blocks
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => ?_
        split_ifs
        · exact sum_psd_nonneg hP13 (fun x => cert.flagMap13.get (pairId3 (P u x) * 7 + pairId3 (P v x)))
            (fun x => Nat.ble_eq.mp (binTree_get_of_all cert.flagMap13 hM13 _))
        · exact sum_psd_nonneg hP22 (fun x => cert.flagMap22.get (pairId3 (P u x) * 7 + pairId3 (P v x)))
            (fun x => Nat.ble_eq.mp (binTree_get_of_all cert.flagMap22 hM22 _))
        · exact sum_psd_nonneg hP23 (fun x => cert.flagMap23.get (pairId3 (P u x) * 7 + pairId3 (P v x)))
            (fun x => Nat.ble_eq.mp (binTree_get_of_all cert.flagMap23 hM23 _))
        · exact sum_psd_nonneg hP33 (fun x => cert.flagMap33.get (pairId3 (P u x) * 7 + pairId3 (P v x)))
            (fun x => Nat.ble_eq.mp (binTree_get_of_all cert.flagMap33 hM33 _))
        · simp
      · -- out2_0
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => ?_
        rw [← Finset.mul_sum]; exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg (by omega) hloop hdeg hbound u)
      · -- out2_1
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => ?_
        rw [← Finset.mul_sum]; exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg (by omega) hloop hdeg hbound v)
      · -- sub2
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun _ _ => ?_
        rw [List.all_eq_true] at hcuts2
        have hcat := hcuts2 (P u v) (hP_mem u v)
        dsimp only [checkSubCutsAt2, spec3] at hcat
        have hfold : ∀ z : Fin n,
            evalSubCutList2 p qden (pairId3 (P u z) * 7 + pairId3 (P v z)) (cert.sub2.get (pairId3 (P u v))) =
            ((cert.sub2.get (pairId3 (P u v))).map fun c =>
              (c.wt : ℤ) * subCutAtom p qden
                (c.maskS.testBit (pairId3 (P u z) * 7 + pairId3 (P v z)))
                (c.maskSn.testBit (pairId3 (P u z) * 7 + pairId3 (P v z)))).sum := by
          intro z; unfold evalSubCutList2; rw [foldl_add_eq_sum, zero_add]
        simp_rw [hfold]
        generalize hcs : cert.sub2.get (pairId3 (P u v)) = cs
        rw [hcs] at hcat
        cases cs with
        | nil => simp
        | cons c0 cs' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hcat
          have hgen : ∀ l : List SubCut, (∀ c ∈ l, checkSubCut2 spec3 (P u v) (validProfs2 spec3 (P u v)) c = true) →
              (0 : ℤ) ≤ ∑ z : Fin n, (l.map fun c =>
                (c.wt : ℤ) * subCutAtom p qden
                  (c.maskS.testBit (pairId3 (P u z) * 7 + pairId3 (P v z)))
                  (c.maskSn.testBit (pairId3 (P u z) * 7 + pairId3 (P v z)))).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons c cs0 ihl =>
              intro hall
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
              refine add_nonneg ?_ (ihl fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
              exact sum_subCut2_nonneg spec3 (by omega) hloop hdeg hbound hnoq
                (fun m hm hmpos H r' hl hd hb => ih m hm r' H hmpos hl hd hb) u v c
                (hall c (List.Mem.head _))
          exact hgen (c0 :: cs') hcat
      · -- out3_0
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        rw [← Finset.mul_sum]; exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg (by omega) hloop hdeg hbound u)
      · -- out3_1
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        rw [← Finset.mul_sum]; exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg (by omega) hloop hdeg hbound v)
      · -- out3_2
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        rw [← Finset.mul_sum]; exact mul_nonneg (Nat.cast_nonneg _) (sum_degAtom_nonneg (by omega) hloop hdeg hbound w)
      · -- sub3
        refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun w _ => ?_
        rw [List.all_eq_true] at hcuts3
        have h1 := hcuts3 (P u v) (hP_mem u v); rw [List.all_eq_true] at h1
        have h2 := h1 (P u w) (hP_mem u w); rw [List.all_eq_true] at h2
        have hcat := h2 (P v w) (hP_mem v w)
        have htri : validTripleBool (P u v) (P u w) (P v w) = true := validTriple_of_distCap u v w
        simp only [htri, ↓reduceIte] at hcat
        dsimp only [checkSubCutsAt3Q3] at hcat
        have hfold : ∀ z : Fin n,
            evalSubCutList3Q3 p qden ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z))
              (cert.sub3.get ((pairId3 (P u v) * 7 + pairId3 (P u w)) * 7 + pairId3 (P v w))) =
            ((cert.sub3.get ((pairId3 (P u v) * 7 + pairId3 (P u w)) * 7 + pairId3 (P v w))).map fun c =>
              (c.wt : ℤ) * subCutAtom p qden
                (c.maskS.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z)))
                (c.maskSn.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z)))).sum := by
          intro z; unfold evalSubCutList3Q3; rw [foldl_add_eq_sum, zero_add]
        simp_rw [hfold]
        generalize hcs : cert.sub3.get ((pairId3 (P u v) * 7 + pairId3 (P u w)) * 7 + pairId3 (P v w)) = cs
        rw [hcs] at hcat
        cases cs with
        | nil => simp
        | cons c0 cs' =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hcat
          have hgen : ∀ l : List SubCut,
              (∀ c ∈ l, checkSubCut3Q3 (P u v) (P u w) (P v w) (validProfs3Q3 (P u v) (P u w) (P v w)) c = true) →
              (0 : ℤ) ≤ ∑ z : Fin n, (l.map fun c =>
                (c.wt : ℤ) * subCutAtom p qden
                  (c.maskS.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z)))
                  (c.maskSn.testBit ((pairId3 (P u z) * 7 + pairId3 (P v z)) * 7 + pairId3 (P w z)))).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons c cs0 ihl =>
              intro hall
              simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
              refine add_nonneg ?_ (ihl fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
              exact sum_subCut3Q3_nonneg hloop hdeg hbound hnoq
                (fun m hm hmpos H r' hl hd hb => ih m hm r' H hmpos hl hd hb) u v w c
                (hall c (List.Mem.head _))
          exact hgen (c0 :: cs') hcat
    -- 2. Sum of symVal4Q3 = 24 * sum of rawVal4Q3 ≥ 0
    let Fraw : Fin n → Fin n → Fin n → Fin n → ℤ :=
      fun a b c d => rawVal4Q3 cert (P a b) (P a c) (P a d) (P b c) (P b d) (P c d)
    have hsym_sum : (∑ t : Fin 4 → Fin n,
        symVal4Q3 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                       (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3))) =
        24 * ∑ t : Fin 4 → Fin n, Fraw (t 0) (t 1) (t 2) (t 3) := by
      have hAt : ∀ (t : Fin 4 → Fin n) (a b : Fin 4),
          pairAt (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                 (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) a b = P (t a) (t b) := by
        intro t a b; fin_cases a <;> fin_cases b <;> (simp only [pairAt, hPdiag, hPrev]; try rfl)
      have hrew : ∀ t : Fin 4 → Fin n,
          symVal4Q3 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                         (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) =
          (perms4List.map fun ⟨a, b, c, d⟩ => Fraw (t a) (t b) (t c) (t d)).sum := by
        intro t; unfold symVal4Q3; rw [foldl_add_eq_sum, zero_add]
        refine congrArg List.sum (List.map_congr_left fun ⟨a, b, c, d⟩ _ => ?_)
        simp only [hAt, Fraw]
      simp_rw [hrew]; exact sum_perms4List_eq Fraw
    rw [sum4_nested_eq Fraw] at hraw_nonneg
    -- 3. Every quad has symVal4Q3 < 0 via S4 reduction
    have hterm_neg : ∀ t : Fin 4 → Fin n,
        symVal4Q3 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                       (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) < 0 := by
      intro t
      let edges : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun x => x.1 ≠ x.2
      have hedges_ne : edges.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩⟩
      obtain ⟨⟨a, b⟩, hab_mem, hab_min⟩ :=
        Finset.exists_min_image edges (fun x => pairCode3 (P (t x.1) (t x.2))) hedges_ne
      have hab_ne : a ≠ b := (Finset.mem_filter.mp hab_mem).2
      have hrem : ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
        fin_cases a <;> fin_cases b <;> first | exact (hab_ne rfl).elim | decide
      obtain ⟨c0, d0, hac0, had0, hbc0, hbd0, hcd0⟩ := hrem
      have hpick : ∃ c d : Fin 4, a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          pairId3 (P (t a) (t c)) * 7 + pairId3 (P (t b) (t c)) ≤
          pairId3 (P (t a) (t d)) * 7 + pairId3 (P (t b) (t d)) := by
        by_cases hle : pairId3 (P (t a) (t c0)) * 7 + pairId3 (P (t b) (t c0)) ≤
                       pairId3 (P (t a) (t d0)) * 7 + pairId3 (P (t b) (t d0))
        · exact ⟨c0, d0, hac0, had0, hbc0, hbd0, hcd0, hle⟩
        · exact ⟨d0, c0, had0, hac0, hbd0, hbc0, hcd0.symm, by omega⟩
      obtain ⟨c, d, hac, had, hbc, hbd, hcd, hfl_le⟩ := hpick
      let σ : Equiv.Perm (Fin 4) := permOf4 a b c d hab_ne hac had hbc hbd hcd
      rw [← symVal4Q3_perm_eq cert P hPdiag hPrev t σ]
      have hle : ∀ x y : Fin 4, x ≠ y →
          pairCode3 (P (t a) (t b)) ≤ pairCode3 (P (t x) (t y)) := fun x y hxy =>
        hab_min (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      have h01_half : P (t a) (t b) ∈ halfValidPairs3 :=
        spec3.hpair_half _ (hP_mem _ _) (spec3.hpairCode_le _ (by rw [hPrev]; exact hle b a hab_ne.symm))
      have hf1 : (P (t a) (t c), P (t b) (t c)) ∈ validFlagsFor3 (P (t a) (t b)) := by
        unfold validFlagsFor3; rw [List.mem_flatMap]
        exact ⟨P (t a) (t c), hP_mem _ _, List.mem_map.mpr ⟨P (t b) (t c),
          List.mem_filter.mpr ⟨hP_mem _ _, validTriple_of_distCap (t a) (t b) (t c)⟩, rfl⟩⟩
      have hf2 : (P (t a) (t d), P (t b) (t d)) ∈ validFlagsFor3 (P (t a) (t b)) := by
        unfold validFlagsFor3; rw [List.mem_flatMap]
        exact ⟨P (t a) (t d), hP_mem _ _, List.mem_map.mpr ⟨P (t b) (t d),
          List.mem_filter.mpr ⟨hP_mem _ _, validTriple_of_distCap (t a) (t b) (t d)⟩, rfl⟩⟩
      unfold checkAllQuadsQ3 at hquads; rw [List.all_eq_true] at hquads
      have h1 := hquads (P (t a) (t b)) h01_half; rw [List.all_eq_true] at h1
      have h2 := h1 (P (t a) (t c), P (t b) (t c)) hf1
      unfold checkFlagSliceQ3 at h2
      have hc1 : (Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (P (t a) (t c))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (revPair (P (t a) (t c)))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (P (t b) (t c))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (revPair (P (t b) (t c))))) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, hPrev]
        exact ⟨⟨⟨hle a c hac, hle c a hac.symm⟩, hle b c hbc⟩, hle c b hbc.symm⟩
      simp only [hc1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h2
      have h3 := h2 (P (t a) (t d), P (t b) (t d)) hf2
      have hc2 : (Nat.ble (pairId3 (P (t a) (t c)) * 7 + pairId3 (P (t b) (t c)))
            (pairId3 (P (t a) (t d)) * 7 + pairId3 (P (t b) (t d))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (P (t a) (t d))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (revPair (P (t a) (t d)))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (P (t b) (t d))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (revPair (P (t b) (t d))))) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, hPrev]
        exact ⟨⟨⟨⟨hfl_le, hle a d had⟩, hle d a had.symm⟩, hle b d hbd⟩, hle d b hbd.symm⟩
      simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h3
      have h4 := h3 (P (t c) (t d)) (hP_mem _ _)
      have hc3 : (validTripleBool (P (t a) (t c)) (P (t a) (t d)) (P (t c) (t d)) &&
          validTripleBool (P (t b) (t c)) (P (t b) (t d)) (P (t c) (t d)) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (P (t c) (t d))) &&
          Nat.ble (pairCode3 (P (t a) (t b))) (pairCode3 (revPair (P (t c) (t d))))) = true := by
        simp only [Bool.and_eq_true, Nat.ble_eq, hPrev]
        exact ⟨⟨⟨validTriple_of_distCap (t a) (t c) (t d), validTriple_of_distCap (t b) (t c) (t d)⟩,
          hle c d hcd⟩, hle d c hcd.symm⟩
      simp only [hc3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h4
      exact lt_zero_of_isNegZ h4
    have hne4 : (Finset.univ : Finset (Fin 4 → Fin n)).Nonempty :=
      ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
    have hsum_neg : ∑ t : Fin 4 → Fin n,
        symVal4Q3 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                       (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)) < 0 := by
      have := Finset.sum_lt_sum_of_nonempty hne4
        (f := fun t : Fin 4 → Fin n =>
          symVal4Q3 cert (P (t 0) (t 1)) (P (t 0) (t 2)) (P (t 0) (t 3))
                         (P (t 1) (t 2)) (P (t 1) (t 3)) (P (t 2) (t 3)))
        (g := fun _ => (0 : ℤ)) (fun t _ => hterm_neg t)
      simpa using this
    linarith

/-- **Master Exact Finite-`n` Zero-Blowup `N = 4` Universal Soundness Theorem (`q = 3`).** -/
theorem dist_flag_univ_n4_q3 {p qden : ℕ} (cert : DistCert4Q3 p qden)
    (hpsd : checkAllPsdQ3 cert = true)
    (hcuts : checkAllCuts3Q3 cert = true)
    (hquads : checkAllQuadsQ3 cert = true) :
    ∀ (n r : ℕ) (G : CH.Digraph),
      0 < n → CH.Loopless G n → CH.MinOutdegreeAtLeast G n r → p * n ≤ qden * r →
      CH.HasDirectedCycleAtMost G n 3 := by
  apply dist_flag_univ_n4_q3_of_root cert cert.psdQ1 hpsd _ hcuts hquads
  intro n r G _ _ _ _ _
  dsimp only
  simp only [checkAllPsdQ3, Bool.and_eq_true] at hpsd
  refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun _ _ => ?_
  apply sum_psd_nonneg hpsd.1.1.1.1.1.1.1.1
  intro w
  unfold pairId3
  split <;> decide

/-! ### 6. Guarded Axiom Verification -/

/-- info: 'LeanCH.DistFlagUniv.dist_flag_univ_n4_q3_of_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_flag_univ_n4_q3_of_root

/-- info: 'LeanCH.DistFlagUniv.dist_flag_univ_n3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_flag_univ_n3

/-- info: 'LeanCH.DistFlagUniv.dist_flag_univ_n4_q3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dist_flag_univ_n4_q3

end LeanCH.DistFlagUniv

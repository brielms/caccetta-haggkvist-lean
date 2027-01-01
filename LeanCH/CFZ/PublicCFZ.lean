import LeanCH.CFZ.MainBase
import LeanCH.CFZ.DeformationTheoremA
import LeanCH.CFZ.FrobeniusRingTheoremB

set_option linter.style.header false

/-!
# Public Entry Point & Axiom-Guarded Headline Theorems for CFZ and `k`-Relation `CH(q)`

This file collects and re-exports every headline theorem proved in `LeanCH.CFZ.*` with clean,
self-contained statements and verifies via `#guard_msgs in #print axioms` that every proof depends
strictly on standard Lean axioms within `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero `native_decide`, zero custom axioms).

### Attribution
- **Published theorems formalized here** — Chang–Feng–Zhao (`arXiv:2612.38920`):
  * `public_cfz_two_relation_inequality` — CFZ Theorem 1.3
  * `public_cfz_weighted_two_relation_inequality` — CFZ Theorem 1.5
  * `public_seymour_second_neighborhood` — CFZ Corollary 1.4 (Seymour's Second Neighborhood Conjecture)
  * `public_sullivan_conjecture` — CFZ Theorem 1.2 (Sullivan's Conjecture)
  * `public_weighted_sullivan_conjecture` — CFZ Corollary 1.6 (Weighted Sullivan's Conjecture)
- **Original generalizations formalized here** (`MainBase`, Theorem A, Theorem B):
  * `public_kRelIneq_of_lemma53` — general-`k` (`k ≥ 1`) reduction `Lemma53Hyp k → KRelIneq k`
  * `public_weighted_snc_q_of_lemma53` — `Lemma53Hyp (q - 1) → Weighted SNC_q` (all `q ≥ 2`)
  * `public_caccetta_haggkvist_of_lemma53` — `Lemma53Hyp (q - 1) → Full Unrestricted CH(q)` (all `q ≥ 2`)
  * `public_theoremA_deformation_lemma53` — Theorem A: polynomial/Cramer deformation proof of `Lemma 5.3(k)` for all `d = 0` systems
  * `public_theoremA_ch_q_of_d0` — Direct corollary: `d = 0` surjectivity on `(q - 1)`-relation minimal counterexamples implies full `CH(q)`
  * `public_theoremA_concrete_instance` — Non-trivial positive-kernel witness (`V = Fin 2`, `k = 2`, `r = 1` over `ℂ`, `X ≠ 0`)
  * `public_digraph_nestedCompatFamily` — Every `C_q`-free digraph defines a `NestedCompatFamily` connecting `CH(q)` to Theorem B
  * `public_theoremB_frobenius_lemma53` — Theorem B: Frobenius-ring `Lemma 5.3` over `R_k = K[ε]/(ε^k)` for all nested compatible families
  * `public_theoremB_frobenius_one_row_nilpotent` — Exact `R_k`-trace vanishing and one-row nilpotency
  * `public_theoremB_frobenius_contradiction` — Section 5.4 contradiction over `R_k`
  * `public_theoremB_concrete_instance` — Non-trivial positive-kernel witness (`V = Fin 2`, `k = 2`, `r = 1` over `TruncPoly ℚ 2`, `X ≠ 0`)
-/

namespace LeanCH.CFZ.Public

/-! ### Published Base Theorems (Chang–Feng–Zhao, `arXiv:2612.38920`) -/

/-- **CFZ Theorem 1.3 (Unconditional):** For any finite nonempty set `V` and compatible reflexive
relations `A, B` on `V`, there exists `i ∈ V` with `|A(i)| + |B(i)| ≤ |C(i)| + 1`. -/
theorem public_cfz_two_relation_inequality : TwoRelIneq :=
  cfz_two_relation_inequality

/-- **CFZ Theorem 1.5 (Unconditional):** Weighted two-relation inequality for any nonnegative
real weights `w : V → ℝ`. -/
theorem public_cfz_weighted_two_relation_inequality : WeightedKRelIneq 1 :=
  cfz_weighted_two_relation_inequality

/-- **CFZ Corollary 1.4 (Unconditional — Seymour's Second Neighborhood Conjecture):** Every finite
nonempty oriented graph has a vertex `v` with `|N^+(v)| ≤ |N^{++}(v)|`. -/
theorem public_seymour_second_neighborhood {V : Type} [Fintype V] [Nonempty V]
    (D : OrientedGraph V) :
    ∃ v : V, (D.outNbr v).card ≤ (D.secondOutNbr v).card :=
  seymour_second_neighborhood D

/-- **CFZ Theorem 1.2 (Unconditional — Sullivan's Conjecture):** Every finite nonempty oriented
graph has a vertex `v` with `|N^-(v)| ≤ |N^{++}(v)|`. -/
theorem public_sullivan_conjecture {V : Type} [Fintype V] [Nonempty V]
    (D : OrientedGraph V) :
    ∃ v : V, (D.inNbr v).card ≤ (D.secondOutNbr v).card :=
  sullivan_conjecture D

/-- **CFZ Corollary 1.6 (Unconditional — Weighted Sullivan's Conjecture):** Every finite nonempty
oriented graph with nonnegative real weights `w : V → ℝ` has a vertex `v` with
`∑_{u ∈ N^-(v)} w u ≤ ∑_{u ∈ N^{++}(v)} w u`. -/
theorem public_weighted_sullivan_conjecture {V : Type} [Fintype V] [Nonempty V]
    (D : OrientedGraph V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ v : V, ∑ u ∈ D.inNbr v, w u ≤ ∑ u ∈ D.secondOutNbr v, w u :=
  weighted_sullivan_conjecture D w hw

/-! ### Original General-`k` Reductions to `CH(q)` and Weighted `SNC_q` -/

/-- **Unconditional `k`-relation reduction (all `k ≥ 1`):** `Lemma53Hyp k → KRelIneq k`. -/
theorem public_kRelIneq_of_lemma53 {k : ℕ} (hk : 0 < k) (hL : Lemma53Hyp k) : KRelIneq k :=
  kRelIneq_of_lemma53 hk hL

/-- **Unconditional Weighted `SNC_q` reduction (all `q ≥ 2`):** `Lemma53Hyp (q - 1)` implies
weighted `SNC_q` for every `C_q`-free digraph and nonnegative real weights `w : V → ℝ`. -/
theorem public_weighted_snc_q_of_lemma53 {q : ℕ} (hq : 2 ≤ q) (hL : Lemma53Hyp (q - 1))
    {V : Type} [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ v : V,
      (q : ℝ) * (∑ j ∈ relSet D.closedAdj v, w j) ≤
      (∑ j ∈ relSet (RelPow D.closedAdj q) v, w j) + ((q - 1 : ℕ) : ℝ) * w v :=
  weighted_snc_q_of_lemma53 hq hL D hg w hw

/-- **Unconditional Full Caccetta–Häggkvist `CH(q)` reduction (all `q ≥ 2`):** `Lemma53Hyp (q - 1)`
implies every `C_q`-free digraph on `n ≥ 1` vertices has a vertex `v` with `q * d^+(v) < n`. -/
theorem public_caccetta_haggkvist_of_lemma53 {q : ℕ} (hq : 2 ≤ q) (hL : Lemma53Hyp (q - 1))
    {V : Type} [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q) :
    ∃ v : V, q * (D.outNbr v).card < Fintype.card V :=
  caccetta_haggkvist_of_lemma53 hq hL D hg

/-! ### Original Theorem A (`d = 0` Polynomial / Cramer Deformation) & Corollary -/

/-- **Theorem A (`d = 0` Deformation Proof of `Lemma 5.3(k)`):** Polynomial/Cramer deformation
proves `X * P⁻¹ ∈ (SuppZ)⊥` for every `k ≥ 1` compatible family with surjective ambient big map. -/
theorem public_theoremA_deformation_lemma53 {V : Type*} [Fintype V] [DecidableEq V] {k r : ℕ}
    {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hAB : CompatFamily A B)
    {E F : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B))
    (hdiag_inv : ∀ i t, IsUnit (diagBlockE E i t).det)
    (hBigSurj : Function.Surjective
      (phiBig hk hAB E F
        (fun α β h => hE α β (fun h' => h h'.2))
        (fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩))))
    {P Q : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hP : P ∈ matSub ℂ (SuppAP A)) (hQ : Q ∈ matSub ℂ (SuppB B))
    (hPQ : P * F = Q * E) (hP_inv : IsUnit P.det)
    {X Y : Matrix (Idx V k r) (Idx V k r) ℂ}
    (hX : X ∈ matSub ℂ (SuppX A)) (hY : Y ∈ matSub ℂ (SuppY B))
    (hker : X * F - Y * E = 0) :
    X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu (r := r) A B)) ∧
    X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ (r := r) A B)) :=
  theoremA_deformation_lemma53 hk hAB hE hF hdiag_inv hBigSurj hP hQ hPQ hP_inv hX hY hker

/-- **Corollary of Theorem A (`d = 0` → `CH(q)`):** For any `q ≥ 2`, if every `(q - 1)`-relation
minimal counterexample has surjective ambient big map `Φ^{big}_{E, F}` (`d = 0`) at generic
`(E, F)`, then full unrestricted `CH(q)` holds (`∃ v, q * d^+(v) < n`). -/
theorem public_theoremA_ch_q_of_d0 {q : ℕ} (hq : 2 ≤ q)
    (hD0 : ∀ (V : Type) [Fintype V] [DecidableEq V]
      (A : V → V → Prop) (B : Fin (q - 1) → V → V → Prop) (hM : MinimalCounterexample A B)
      (r : ℕ) (_hr : 0 < r)
      (E F : Matrix (Idx V (q - 1) r) (Idx V (q - 1) r) ℂ)
      (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B)),
      IsUnit E.det →
      (∀ i t, IsUnit (diagBlockE E i t).det) →
      Function.Surjective (phiMap hM.compat E F hE hF) →
      Function.Surjective (phiBig (by omega : 0 < q - 1) hM.compat E F
        (fun α β h => hE α β (fun h' => h h'.2))
        (fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩))))
    {V : Type} [Fintype V] [Nonempty V] (D : SimpleDigraph V) (hg : D.IsGirthGt q) :
    ∃ v : V, q * (D.outNbr v).card < Fintype.card V := by
  refine caccetta_haggkvist_of_lemma53 hq ?_ D hg
  intro W _ _ A B hM r hr E F hE hF hE_inv hdiag_inv hPhi_surj _hE4 P Q hPQ X Y hX hY hker
  have hBig := hD0 W A B hM r hr E F hE hF hE_inv hdiag_inv hPhi_surj
  exact (theoremA_deformation_lemma53 (by omega : 0 < q - 1) hM.compat
    hE hF hdiag_inv hBig hPQ.P_supp hPQ.Q_supp hPQ.comm hPQ.P_inv hX hY hker).2

/-- **Positive-Kernel Witness for Theorem A:** Concrete `V = Fin 2`, `k = 2`, `r = 1` witness
over `ℂ` with `X ≠ 0` satisfying every hypothesis and invoking `theoremA_deformation_lemma53`. -/
theorem public_theoremA_concrete_instance :
    let A : Fin 2 → Fin 2 → Prop := fun i j => i ≤ j
    let B : Fin 2 → Fin 2 → Fin 2 → Prop := fun t i j => if t = 0 then i = j else i ≤ j
    let hAB : CompatFamily A B :=
      ⟨fun _ => le_rfl,
       fun t i => by dsimp only [B]; split_ifs <;> simp,
       fun t i j hA hB => by
         dsimp only [B] at hB
         split_ifs at hB
         · exact hB.symm
         · exact le_antisymm hA hB⟩
    ∃ (E F P Q X Y : Matrix (Idx (Fin 2) 2 1) (Idx (Fin 2) 2 1) ℂ)
      (hE : E ∈ matSub ℂ (SuppAE A)) (hF : F ∈ matSub ℂ (SuppB B)),
      (∀ i t, IsUnit (diagBlockE E i t).det) ∧
      Function.Surjective (phiBig (r := 1) (by omega : 0 < 2) hAB E F
        (fun α β h => hE α β (fun h' => h h'.2))
        (fun α β h => hF α β (fun h' => h ⟨β.2.1, h'⟩))) ∧
      P ∈ matSub ℂ (SuppAP A) ∧ Q ∈ matSub ℂ (SuppB B) ∧
      P * F = Q * E ∧ IsUnit P.det ∧
      X ∈ matSub ℂ (SuppX A) ∧ Y ∈ matSub ℂ (SuppY B) ∧
      X * F - Y * E = 0 ∧ X ≠ 0 ∧
      X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZu (r := 1) A B)) ∧
      X * P⁻¹ ∈ traceOrth ℂ (matSub ℂ (SuppZ (r := 1) A B)) :=
  theoremA_concrete_instance

/-! ### Original Theorem B (Nested Families & Frobenius Ring `R_k = K[ε]/(ε^k)`) -/

/-- **Bridge from `C_q`-free digraphs to Theorem B:** Every `C_q`-free digraph (`q ≥ 2`) gives a
`NestedCompatFamily` `(A, A¹, A², ..., A^{q-1})` to which Theorem B applies over `R_{q-1}`. -/
theorem public_digraph_nestedCompatFamily {V : Type} {q : ℕ} (hq : 2 ≤ q)
    (D : SimpleDigraph V) (hg : D.IsGirthGt q) :
    NestedCompatFamily D.closedAdj (fun t : Fin (q - 1) => RelPow D.closedAdj (t.val + 1)) where
  toCompatFamily := D.compatFamily_relPow hq hg
  mono _ _ hle _ _ hB :=
    relPow_mono (A := D.closedAdj) (fun _ => Or.inl rfl)
      (Nat.add_le_add_right (Fin.le_iff_val_le_val.mp hle) 1) hB

/-- **Theorem B (Frobenius-Ring CFZ Lemma 5.3 over `R_k = K[ε]/(ε^k)`):** Holds unconditionally
for every nested compatible family `B_0 ⊆ ... ⊆ B_{k-1}` satisfying `(E2)` and `(E4)` over `R_k`. -/
theorem public_theoremB_frobenius_lemma53 {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] {k r : ℕ}
    {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hN : NestedCompatFamily A B)
    {E F P Q : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hE : E ∈ matSubA_R K A k r) (hF : F ∈ matSubB_R K B r)
    (hP : P ∈ matSubA_R K A k r) (hQ : Q ∈ matSubB_R K B r)
    (hPQ : P * F = Q * E) (hP_inv : IsUnit P.det)
    (hPhi_dim :
      let Xsub := (matSubX_R K A k r).prod (matSubY_R K B r)
      let kerPhi : Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) ×
                                Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p).1 * F - (c • p).2 * E = 0
            rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
              hp.2, smul_zero]⟩ }
      Module.finrank K kerPhi + Module.finrank K (matSubZ_R K A B r) = Module.finrank K Xsub)
    (hRank_le :
      let Rsub := frobTraceOrth K hk (matSubZ_R K A B r)
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) ≤
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk E F Rsub)))
    {X Y : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hX : X ∈ matSubX_R K A k r) (hY : Y ∈ matSubY_R K B r)
    (hker : X * F - Y * E = 0) :
    X * P⁻¹ ∈ frobTraceOrth K hk (matSubZ_R K A B r) ∧
    ∃ R ∈ frobTraceOrth K hk (matSubZ_R K A B r), X = R * P ∧ Y = R * Q :=
  frobenius_lemma53 hk hN hE hF hP hQ hPQ hP_inv hPhi_dim hRank_le hX hY hker

/-- **Theorem B One-Row Nilpotency:** Over `R_k`, any one-row `X ∈ X_R` with
`X * P⁻¹ ∈ frobTraceOrth Z_R` satisfies exact `R_k`-trace vanishing, `(X * P⁻¹)² = 0`, and
`IsUnit (P + lam • X).det` for every `lam ∈ R_k`. -/
theorem public_theoremB_frobenius_one_row_nilpotent {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] {k r : ℕ}
    {A : V → V → Prop} {B : Fin k → V → V → Prop}
    (hk : 0 < k) (hN : NestedCompatFamily A B)
    {P X : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hP : P ∈ matSubA_R K A k r) (hP_inv : IsUnit P.det)
    (hP_diag : ∀ i u v, P (i, u) (i, v) = if u = v then 1 else 0)
    (hX : X ∈ matSubX_R K A k r)
    (α : RIdx V r) (hX_row : ∀ β γ, β ≠ α → X β γ = 0)
    (hR_orth : X * P⁻¹ ∈ frobTraceOrth K hk (matSubZ_R K A B r)) :
    (X * P⁻¹).trace = 0 ∧ (X * P⁻¹) α α = 0 ∧ (X * P⁻¹) * (X * P⁻¹) = 0 ∧
    ∀ lam : TruncPoly K k, IsUnit (P + lam • X).det :=
  frobenius_one_row_nilpotent hk hN hP hP_inv hP_diag hX α hX_row hR_orth

/-- **Theorem B Section 5.4 Contradiction over `R_k`:** Over an infinite field `K`, a nested
compatible family satisfying `(E2)` and `(E4)` over `R_k` with a normalised solution `(P₀, Q₀)`
cannot admit a degree-0-nonzero one-row kernel solution in every row. -/
theorem public_theoremB_frobenius_contradiction {V : Type*} [Fintype V] [DecidableEq V]
    {K : Type*} [Field K] [Infinite K] [Nonempty V] {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    {A : V → V → Prop} {B : Fin k → V → V → Prop} (hN : NestedCompatFamily A B)
    {E F P₀ Q₀ : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)}
    (hE : E ∈ matSubA_R K A k r) (hF : F ∈ matSubB_R K B r)
    (hP₀ : P₀ ∈ matSubA_R K A k r) (hQ₀ : Q₀ ∈ matSubB_R K B r)
    (hPQ₀ : P₀ * F = Q₀ * E) (hP₀_inv : IsUnit P₀.det)
    (hP₀_diag : ∀ i u v, P₀ (i, u) (i, v) = if u = v then 1 else 0)
    (hPhi_dim :
      let Xsub := (matSubX_R K A k r).prod (matSubY_R K B r)
      let kerPhi : Submodule K (Matrix (RIdx V r) (RIdx V r) (TruncPoly K k) ×
                                Matrix (RIdx V r) (RIdx V r) (TruncPoly K k)) :=
        { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
          add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
            change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
            rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
          zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
          smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
            change (c • p).1 * F - (c • p).2 * E = 0
            rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
              hp.2, smul_zero]⟩ }
      Module.finrank K kerPhi + Module.finrank K (matSubZ_R K A B r) = Module.finrank K Xsub)
    (hE4 : ∀ P Q : Matrix (RIdx V r) (RIdx V r) (TruncPoly K k),
      P ∈ matSubA_R K A k r → Q ∈ matSubB_R K B r →
      let Rsub := frobTraceOrth K hk (matSubZ_R K A B r)
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk P Q Rsub)) ≤
      Module.finrank K (LinearMap.range (frobeniusOmegaForm hk E F Rsub)))
    (Xr Yr : RIdx V r → Matrix (RIdx V r) (RIdx V r) (TruncPoly K k))
    (hXr_supp : ∀ α, Xr α ∈ matSubX_R K A k r)
    (hYr_supp : ∀ α, Yr α ∈ matSubY_R K B r)
    (hXYr_ker : ∀ α, Xr α * F - Yr α * E = 0)
    (hXr_row : ∀ α β γ, β ≠ α → Xr α β γ = 0)
    (hXr_deg0 : ∀ α, ∃ γ : RIdx V r, (Xr α α γ).coeff ⟨0, hk⟩ ≠ 0) :
    False :=
  frobenius_contradiction hk hr hN hE hF hP₀ hQ₀ hPQ₀ hP₀_inv hP₀_diag hPhi_dim hE4
    Xr Yr hXr_supp hYr_supp hXYr_ker hXr_row hXr_deg0

/-- **Positive-Kernel Witness for Theorem B:** Concrete `V = Fin 2`, `k = 2`, `r = 1` witness
over `TruncPoly ℚ 2` with `X ≠ 0` satisfying every hypothesis (including `hPhi_dim` and
`hRank_le`) and directly invoking `frobenius_lemma53`. -/
theorem public_theoremB_concrete_instance :
    let A : Fin 2 → Fin 2 → Prop := fun i j => i ≤ j
    let B : Fin 2 → Fin 2 → Fin 2 → Prop := fun t i j => if t = 0 then i = j else i ≤ j
    NestedCompatFamily A B ∧
    ∃ (E F P Q X Y : Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)),
      E ∈ matSubA_R ℚ A 2 1 ∧ F ∈ matSubB_R ℚ B 1 ∧
      P ∈ matSubA_R ℚ A 2 1 ∧ Q ∈ matSubB_R ℚ B 1 ∧
      P * F = Q * E ∧ IsUnit P.det ∧
      (let Xsub : Submodule ℚ (Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) ×
                               Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) :=
         (matSubX_R ℚ A 2 1).prod (matSubY_R ℚ B 1)
       let kerPhi : Submodule ℚ (Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2) ×
                                 Matrix (RIdx (Fin 2) 1) (RIdx (Fin 2) 1) (TruncPoly ℚ 2)) :=
         { carrier := {p | p ∈ Xsub ∧ p.1 * F - p.2 * E = 0}
           add_mem' := fun {a b} ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by
             change (a.1 + b.1) * F - (a.2 + b.2) * E = 0
             rw [add_mul, add_mul, add_sub_add_comm, ha.2, hb.2, add_zero]⟩
           zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
           smul_mem' := fun c p hp => ⟨Submodule.smul_mem _ c hp.1, by
             change (c • p).1 * F - (c • p).2 * E = 0
             rw [Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.smul_mul, ← smul_sub,
               hp.2, smul_zero]⟩ }
       Module.finrank ℚ kerPhi + Module.finrank ℚ (matSubZ_R ℚ A B 1) = Module.finrank ℚ Xsub) ∧
      (let Rsub := frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1)
       Module.finrank ℚ (LinearMap.range (frobeniusOmegaForm (by omega : 0 < 2) P Q Rsub)) ≤
       Module.finrank ℚ (LinearMap.range (frobeniusOmegaForm (by omega : 0 < 2) E F Rsub))) ∧
      X ∈ matSubX_R ℚ A 2 1 ∧ Y ∈ matSubY_R ℚ B 1 ∧
      X * F - Y * E = 0 ∧ X ≠ 0 ∧
      X * P⁻¹ ∈ frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1) ∧
      ∃ R ∈ frobTraceOrth ℚ (by omega : 0 < 2) (matSubZ_R ℚ A B 1), X = R * P ∧ Y = R * Q :=
  frobenius_concrete_instance

/-! ### Axiom Verification Guards -/

/-- info: 'LeanCH.CFZ.Public.public_cfz_two_relation_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_cfz_two_relation_inequality

/--
info: 'LeanCH.CFZ.Public.public_cfz_weighted_two_relation_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms public_cfz_weighted_two_relation_inequality

/-- info: 'LeanCH.CFZ.Public.public_seymour_second_neighborhood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_seymour_second_neighborhood

/-- info: 'LeanCH.CFZ.Public.public_sullivan_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_sullivan_conjecture

/-- info: 'LeanCH.CFZ.Public.public_weighted_sullivan_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_weighted_sullivan_conjecture

/-- info: 'LeanCH.CFZ.Public.public_kRelIneq_of_lemma53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_kRelIneq_of_lemma53

/-- info: 'LeanCH.CFZ.Public.public_weighted_snc_q_of_lemma53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_weighted_snc_q_of_lemma53

/-- info: 'LeanCH.CFZ.Public.public_caccetta_haggkvist_of_lemma53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_caccetta_haggkvist_of_lemma53

/-- info: 'LeanCH.CFZ.Public.public_theoremA_deformation_lemma53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_theoremA_deformation_lemma53

/-- info: 'LeanCH.CFZ.Public.public_theoremA_ch_q_of_d0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_theoremA_ch_q_of_d0

/-- info: 'LeanCH.CFZ.Public.public_theoremA_concrete_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_theoremA_concrete_instance

/-- info: 'LeanCH.CFZ.Public.public_digraph_nestedCompatFamily' does not depend on any axioms -/
#guard_msgs in
#print axioms public_digraph_nestedCompatFamily

/-- info: 'LeanCH.CFZ.Public.public_theoremB_frobenius_lemma53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_theoremB_frobenius_lemma53

/--
info: 'LeanCH.CFZ.Public.public_theoremB_frobenius_one_row_nilpotent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms public_theoremB_frobenius_one_row_nilpotent

/-- info: 'LeanCH.CFZ.Public.public_theoremB_frobenius_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_theoremB_frobenius_contradiction

/-- info: 'LeanCH.CFZ.Public.public_theoremB_concrete_instance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms public_theoremB_concrete_instance

end LeanCH.CFZ.Public

import checkpoints.flag_sos_20261202.FlagSOSBase

/-!
# Exact Finite-`n` Minimal-Counterexample & Witnessed Flag-Algebra Engine

Provides the zero-blowup, zero-`o(1)` exact finite-`n` foundation for witnessed
flag-algebra proofs (`w1`, `w2_dbl`, `w3`, `D(5)`, `D(4)×D(4)`, `w2_n7`, `w4_n7`,
`D(6)`, `D(5)×D(5)`) over arbitrary finite loopless triangle-free digraphs:

1. `exists_minimal_counterexample`: any counterexample to `p * n ≤ q * r ⇒ C_3`
   yields a minimum-order, exact-`r*`-out-regular counterexample `(n*, r*, G*)`
   where every nonempty proper subset `A ⊊ Fin n*` contains a vertex with
   `q * d^+_A(y) < p * |A|`.
2. `witness_sum_nonneg`: for every root tuple `u : Fin k → Fin n*` (repeats allowed)
   and every monotone Boolean formula `f` witnessed by some `w : Fin k`,
   `∑ z, ((q - p) * (1 - A(z)) - q * B(z)) ≥ 0` holds identically in finite `n*`.
3. `sum_witnessed_cut_nonneg`, `sum_witnessed_prod_nonneg`,
   `sum_witnessed_sos_nonneg`, `sum_double_witnessed_sos_nonneg`: exact finite-`n*`
   nonnegativity of witnessed degree cuts, witnessed products, single-witnessed
   flag squares, and double-witnessed flag squares.
4. `false_of_minimal_interval`: exact pure-integer two-endpoint contradiction
   eliminating out-regularity multipliers `rf5`/`rf6` uniformly across every
   ratio `r*/n* ∈ [p0/q0, p1/q1]` with zero blow-up and zero `o(1)` error.
-/

namespace LeanCH.FlagSOS

open Finset

/-- A minimum-order, exact-`r`-out-regular loopless triangle-free counterexample
to `p * n ≤ q * r ⇒ C_3`. -/
structure MinCounterexample (p q n r : ℕ) (G : CH.Digraph) : Prop where
  hn : 0 < n
  hloop : CH.Loopless G n
  hno3 : ¬ CH.HasDirectedCycleAtMost G n 3
  hbound : p * n ≤ q * r
  hreg : ∀ v : Fin n, outDeg G n v = r
  hmin : ∀ (A : Finset (Fin n)), 0 < A.card → A.card < n →
    ∃ y ∈ A, q * (A.filter (fun z => G y.val z.val = true)).card < p * A.card

private lemma outDeg_ge_of_minOutdegree {G : CH.Digraph} {n r : ℕ}
    (hdeg : CH.MinOutdegreeAtLeast G n r) (v : Fin n) :
    r ≤ outDeg G n v := by
  obtain ⟨l, hlen, hnodup, hin⟩ := hdeg v.val v.isLt
  let f : { w // w ∈ l.toFinset } → Fin n := fun w =>
    ⟨w.1, (hin w.1 (List.mem_toFinset.mp w.2)).1⟩
  let S : Finset (Fin n) := l.toFinset.attach.image f
  have hsub : S ⊆ Finset.univ.filter (fun w : Fin n => G v.val w.val = true) := by
    intro w hw
    simp only [S, f, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
    rcases hw with ⟨x, hx, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hin x (List.mem_toFinset.mp hx)).2⟩
  have hinj : ∀ a ∈ l.toFinset.attach, ∀ b ∈ l.toFinset.attach, f a = f b → a = b := by
    intro a _ b _ hab
    exact Subtype.ext (congrArg Fin.val hab)
  have hcard : S.card = r := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_attach, List.toFinset_card_of_nodup hnodup, hlen]
  calc r = S.card := hcard.symm
    _ ≤ outDeg G n v := Finset.card_le_card hsub

/-- Existence of a minimum-order, exact-out-regular counterexample to `p * n ≤ q * r ⇒ C_3`. -/
theorem exists_minimal_counterexample {p q n r : ℕ} {G : CH.Digraph}
    (hq : 0 < q) (hn : 0 < n) (hloop : CH.Loopless G n)
    (hno3 : ¬ CH.HasDirectedCycleAtMost G n 3)
    (hdeg : CH.MinOutdegreeAtLeast G n r)
    (hbound : p * n ≤ q * r) :
    ∃ n' r' G', MinCounterexample p q n' r' G' := by
  classical
  let HasCE (m : ℕ) : Prop :=
    0 < m ∧ ∃ G0 : CH.Digraph,
      CH.Loopless G0 m ∧ ¬ CH.HasDirectedCycleAtMost G0 m 3 ∧
      ∀ v : Fin m, p * m ≤ q * outDeg G0 m v
  have hEx : ∃ m, HasCE m := by
    refine ⟨n, hn, G, hloop, hno3, fun v => ?_⟩
    exact le_trans hbound (Nat.mul_le_mul_left q (outDeg_ge_of_minOutdegree hdeg v))
  let n' := Nat.find hEx
  obtain ⟨hn', G0, hloop0, hno30, hdeg0⟩ := Nat.find_spec hEx
  let r' := (p * n' + q - 1) / q
  have hbound' : p * n' ≤ q * r' := by
    have hdiv := Nat.div_add_mod (p * n' + q - 1) q
    have hmod := Nat.mod_lt (p * n' + q - 1) hq
    dsimp only [r']
    omega
  have hr_le : ∀ v : Fin n', r' ≤ outDeg G0 n' v := by
    intro v
    have hv : p * n' ≤ q * outDeg G0 n' v := hdeg0 v
    dsimp only [r']
    have hlt : p * n' + q - 1 < q * (outDeg G0 n' v + 1) := by
      have hmul : q * (outDeg G0 n' v + 1) = q * outDeg G0 n' v + q := Nat.mul_succ q _
      omega
    have hdiv := Nat.div_add_mod (p * n' + q - 1) q
    have h1 : q * ((p * n' + q - 1) / q) < q * (outDeg G0 n' v + 1) := by omega
    have h2 : (p * n' + q - 1) / q < outDeg G0 n' v + 1 := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hpick : ∀ u : Fin n',
      ∃ S : Finset (Fin n'),
        S ⊆ Finset.univ.filter (fun w : Fin n' => G0 u.val w.val = true) ∧
        S.card = r' := by
    intro u
    exact Finset.exists_subset_card_eq (hr_le u)
  choose S hSsub hScard using hpick
  let G' : CH.Digraph := fun u w =>
    if hu : u < n' then
      if hw : w < n' then decide (⟨w, hw⟩ ∈ S ⟨u, hu⟩) else false
    else false
  have hsub_edge : ∀ u w, G' u w = true → G0 u w = true := by
    intro u w h
    dsimp only [G'] at h
    split_ifs at h with hu hw
    · have hmem : ⟨w, hw⟩ ∈ S ⟨u, hu⟩ := of_decide_eq_true h
      exact (Finset.mem_filter.mp (hSsub ⟨u, hu⟩ hmem)).2
  have hloop' : CH.Loopless G' n' := by
    intro u hu
    cases h : G' u u with
    | false => rfl
    | true =>
      have hb := hsub_edge u u h
      rw [hloop0 u hu] at hb
      exact Bool.noConfusion hb
  have hno3' : ¬ CH.HasDirectedCycleAtMost G' n' 3 := by
    intro ⟨verts, hc, hlen⟩
    apply hno30
    refine ⟨verts, ?_, hlen⟩
    cases verts with
    | nil => exact hc
    | cons a rest =>
      rcases hc with ⟨hne, hnd, hlt, hedges, hlast⟩
      refine ⟨hne, hnd, hlt, ?_, hsub_edge _ _ hlast⟩
      have hwalk : ∀ prev l, CH.EdgesFrom G' prev l → CH.EdgesFrom G0 prev l := by
        intro prev l
        induction l generalizing prev with
        | nil => intro _; trivial
        | cons x xs ih =>
          intro ⟨h1, h2⟩
          exact ⟨hsub_edge _ _ h1, ih x h2⟩
      exact hwalk a rest hedges
  have hreg' : ∀ v : Fin n', outDeg G' n' v = r' := by
    intro v
    unfold outDeg
    have hset : Finset.univ.filter (fun w : Fin n' => G' v.val w.val = true) = S v := by
      ext w
      simp [G', v.isLt]
    rw [hset, hScard v]
  have hmin' : ∀ (A : Finset (Fin n')), 0 < A.card → A.card < n' →
      ∃ y ∈ A, q * (A.filter (fun z => G' y.val z.val = true)).card < p * A.card := by
    intro A hApos hAlt
    by_contra hno
    push Not at hno
    let e : { x // x ∈ A } ≃ Fin A.card := A.equivFin
    let emb : Fin A.card → Fin n' := fun i => (e.symm i).1
    have hemb_mem : ∀ i : Fin A.card, emb i ∈ A := fun i => (e.symm i).2
    have hemb_inj : Function.Injective emb := by
      intro i j hij
      apply e.symm.injective
      exact Subtype.ext hij
    let G_A : CH.Digraph := fun u w =>
      if hu : u < A.card then
        if hw : w < A.card then G' (emb ⟨u, hu⟩).val (emb ⟨w, hw⟩).val else false
      else false
    have hloopA : CH.Loopless G_A A.card := by
      intro u hu
      simp only [G_A, hu, ↓reduceDIte]
      exact hloop' (emb ⟨u, hu⟩).val (emb ⟨u, hu⟩).isLt
    have hno3A : ¬ CH.HasDirectedCycleAtMost G_A A.card 3 := by
      intro ⟨verts, hcyc, hlen⟩
      have hmap_edge : ∀ u w, G_A u w = true →
          ∃ (hu : u < A.card) (hw : w < A.card), G' (emb ⟨u, hu⟩).val (emb ⟨w, hw⟩).val = true := by
        intro u w h
        dsimp only [G_A] at h
        split_ifs at h with hu hw
        exact ⟨hu, hw, h⟩
      cases verts with
      | nil => exact hcyc
      | cons a rest =>
        cases rest with
        | nil => exact hcyc.1 rfl
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            rcases hcyc with ⟨_, hnd, hlt, ⟨hab, _⟩, hba⟩
            dsimp [List.getLastD] at hba
            obtain ⟨ha, hb, hab'⟩ := hmap_edge a b hab
            obtain ⟨_, _, hba'⟩ := hmap_edge b a hba
            have hne_ab : a ≠ b := by simp at hnd; exact hnd
            have hne_emb : (emb ⟨a, ha⟩).val ≠ (emb ⟨b, hb⟩).val := by
              intro hval
              have := hemb_inj (Fin.ext hval)
              exact hne_ab (congrArg Fin.val this)
            apply hno3'
            refine ⟨[(emb ⟨a, ha⟩).val, (emb ⟨b, hb⟩).val], ?_, by simp⟩
            refine ⟨by simp, by simp [hne_emb], ?_, ⟨hab', trivial⟩, hba'⟩
            intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl <;> exact (emb _).isLt
          | cons c rest3 =>
            cases rest3 with
            | nil =>
              rcases hcyc with ⟨_, hnd, hlt, ⟨hab, hbc, _⟩, hca⟩
              dsimp [List.getLastD] at hca
              obtain ⟨ha, hb, hab'⟩ := hmap_edge a b hab
              obtain ⟨_, hc, hbc'⟩ := hmap_edge b c hbc
              obtain ⟨_, _, hca'⟩ := hmap_edge c a hca
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                not_or, List.nodup_nil, and_true] at hnd
              have hne_ab : (emb ⟨a, ha⟩).val ≠ (emb ⟨b, hb⟩).val := fun hv =>
                hnd.1.1 (congrArg Fin.val (hemb_inj (Fin.ext hv)))
              have hne_ac : (emb ⟨a, ha⟩).val ≠ (emb ⟨c, hc⟩).val := fun hv =>
                hnd.1.2 (congrArg Fin.val (hemb_inj (Fin.ext hv)))
              have hne_bc : (emb ⟨b, hb⟩).val ≠ (emb ⟨c, hc⟩).val := fun hv =>
                hnd.2.1 (congrArg Fin.val (hemb_inj (Fin.ext hv)))
              apply hno3'
              refine ⟨[(emb ⟨a, ha⟩).val, (emb ⟨b, hb⟩).val, (emb ⟨c, hc⟩).val], ?_, by simp⟩
              refine ⟨by simp, by simp [hne_ab, hne_ac, hne_bc], ?_, ⟨hab', hbc', trivial⟩, hca'⟩
              intro v hv
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl | rfl <;> exact (emb _).isLt
            | cons d rest4 =>
              simp at hlen
    have hdegA : ∀ i : Fin A.card, p * A.card ≤ q * outDeg G_A A.card i := by
      intro i
      have hcard_eq : outDeg G_A A.card i = (A.filter (fun z => G' (emb i).val z.val = true)).card := by
        unfold outDeg
        refine Finset.card_bij (fun (j : Fin A.card) _ => emb j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_A, i.isLt, j.isLt, ↓reduceDIte] at hj ⊢
          exact ⟨hemb_mem j, hj⟩
        · intro j1 _ j2 _ h12
          exact hemb_inj h12
        · intro z hz
          simp only [Finset.mem_filter] at hz
          refine ⟨e ⟨z, hz.1⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, G_A, i.isLt, (e ⟨z, hz.1⟩).isLt,
              ↓reduceDIte]
            have hfin_i : (⟨i.val, i.isLt⟩ : Fin A.card) = i := Fin.eta i i.isLt
            have hfin_z : (⟨(e ⟨z, hz.1⟩).val, (e ⟨z, hz.1⟩).isLt⟩ : Fin A.card) = e ⟨z, hz.1⟩ :=
              Fin.eta _ _
            rw [hfin_i, hfin_z]
            have hez : emb (e ⟨z, hz.1⟩) = z := by simp [emb]
            rw [hez]
            exact hz.2
          · simp [emb]
      rw [hcard_eq]
      exact hno (emb i) (hemb_mem i)
    exact Nat.find_min hEx hAlt ⟨hApos, G_A, hloopA, hno3A, hdegA⟩
  exact ⟨n', r', G', ⟨hn', hloop', hno3', hbound', hreg', hmin'⟩⟩

/-! ### Exact Finite-`n` Witnessed Weight Nonnegativity -/

/-- Monotonicity of a Boolean formula on `k` bits. -/
def IsMonotoneBool {k : ℕ} (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ a b : Fin k → Bool, (∀ i, a i = true → b i = true) → f a = true → f b = true

/-- Exact integer witnessed weight for vertex `z` relative to root tuple `u` and formula `f`
at rational threshold `p / q`: `(q - p) * (1 - SV(f, im(z))) - q * FV(f, om(z))`. -/
def witWeight {k n : ℕ} (p q : ℤ) (G : CH.Digraph) (u : Fin k → Fin n)
    (f : (Fin k → Bool) → Bool) (z : Fin n) : ℤ :=
  (q - p) * (if f (fun i => G (u i).val z.val) = true then 0 else 1) -
  q * (if Bool.not (f (fun i => Bool.not (G z.val (u i).val))) = true then 1 else 0)

/-- Exact finite-`n` witnessed inequality on any minimal counterexample `(n, r, G)` and
ANY root tuple `u : Fin k → Fin n` (repeats allowed): whenever `f` is monotone and
witnessed by some `w : Fin k`, the vertex sum of `witWeight` is non-negative. -/
theorem witness_sum_nonneg {p q n r k : ℕ} {G : CH.Digraph}
    (hM : MinCounterexample p q n r G)
    (u : Fin k → Fin n)
    (f : (Fin k → Bool) → Bool)
    (hf : IsMonotoneBool f)
    (w : Fin k)
    (hw : f (fun i => decide (i = w) || G (u i).val (u w).val) = true) :
    0 ≤ ∑ z : Fin n, witWeight (p : ℤ) (q : ℤ) G u f z := by
  have htf : ∀ a b : Fin n, G a.val b.val = true → G b.val a.val = false := by
    intro a b hab
    have htri := induced_triFree hM.hloop hM.hno3 (fun i : Fin 2 => if i.val = 0 then a else b)
    exact htri.2.1 ⟨0, by omega⟩ ⟨1, by omega⟩ hab
  have htri3 : ∀ a b c : Fin n, G a.val b.val = true → G b.val c.val = true → G c.val a.val = false := by
    intro a b c hab hbc
    have htri := induced_triFree hM.hloop hM.hno3
      (fun i : Fin 3 => if i.val = 0 then a else if i.val = 1 then b else c)
    exact htri.2.2 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ hab hbc
  let SA : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => f (fun i => G (u i).val z.val) = true)
  let SB : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => Bool.not (f (fun i => Bool.not (G z.val (u i).val))) = true)
  -- Fact 1: SA and SB are disjoint (no 2-cycles).
  have hdisj : Disjoint SA SB := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hzA hzB
    have hmono : ∀ i : Fin k, G (u i).val z.val = true → Bool.not (G z.val (u i).val) = true := by
      intro i hi
      rw [htf (u i) z hi]; rfl
    have h1 := hf _ _ hmono hzA
    rw [hzB] at h1
    exact Bool.noConfusion h1
  -- Fact 2: No edges from SA to SB (no triangles).
  have hnoAB : ∀ a ∈ SA, ∀ b ∈ SB, G a.val b.val = false := by
    intro a ha b hb
    cases hab : G a.val b.val with
    | false => rfl
    | true =>
      exfalso
      simp only [SA, SB, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at ha hb
      have hmono : ∀ i : Fin k, G (u i).val a.val = true → Bool.not (G b.val (u i).val) = true := by
        intro i hi
        rw [htri3 (u i) a b hi hab]; rfl
      have h1 := hf _ _ hmono ha
      rw [hb] at h1
      exact Bool.noConfusion h1
  -- Fact 3: No edges from u w to SB (witness property + no 2-cycles / triangles).
  have hnowB : ∀ b ∈ SB, G (u w).val b.val = false := by
    intro b hb
    cases hwb : G (u w).val b.val with
    | false => rfl
    | true =>
      exfalso
      simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hb
      have hmono : ∀ i : Fin k, (decide (i = w) || G (u i).val (u w).val) = true → Bool.not (G b.val (u i).val) = true := by
        intro i hi
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
        rcases hi with rfl | hiu
        · rw [htf (u i) b hwb]; rfl
        · rw [htri3 (u i) (u w) b hiu hwb]; rfl
      have h1 := hf _ _ hmono hw
      rw [hb] at h1
      exact Bool.noConfusion h1
  -- Rewrite the sum in terms of SA.card and SB.card.
  have hsum_eq :
      (∑ z : Fin n, witWeight (p : ℤ) (q : ℤ) G u f z) =
      ((q : ℤ) - (p : ℤ)) * ((n : ℤ) - (SA.card : ℤ)) - (q : ℤ) * (SB.card : ℤ) := by
    unfold witWeight
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hA : (∑ z : Fin n, (if f (fun i => G (u i).val z.val) = true then (0 : ℤ) else 1)) =
        (n : ℤ) - (SA.card : ℤ) := by
      have h1 : ∀ z : Fin n,
          (if f (fun i => G (u i).val z.val) = true then (0 : ℤ) else 1) =
          1 - (if f (fun i => G (u i).val z.val) = true then (1 : ℤ) else 0) := by
        intro z; split_ifs <;> ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Finset.sum_boole]
      rfl
    have hB : (∑ z : Fin n, (if Bool.not (f (fun i => Bool.not (G z.val (u i).val))) = true then (1 : ℤ) else 0)) =
        (SB.card : ℤ) := by
      rw [Finset.sum_boole]
    rw [hA, hB]
  rw [hsum_eq]
  -- Three-way case split on SA.card: 0, n, or 0 < SA.card < n.
  have hSA_le : SA.card ≤ n := by
    have := Finset.card_le_univ SA
    simpa [Fintype.card_fin] using this
  by_cases hA0 : SA.card = 0
  · -- Case SA = ∅: N^+(u w) is disjoint from SB, so SB.card + r ≤ n.
    let Nw : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => G (u w).val z.val = true)
    have hdisj_w : Disjoint Nw SB := by
      rw [Finset.disjoint_left]
      intro b hbN hbB
      simp only [Nw, Finset.mem_filter, Finset.mem_univ, true_and] at hbN
      rw [hnowB b hbB] at hbN
      exact Bool.noConfusion hbN
    have hcard_union : Nw.card + SB.card ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj_w]
      have := Finset.card_le_univ (Nw ∪ SB)
      simpa [Fintype.card_fin] using this
    have hNw_eq : Nw.card = r := hM.hreg (u w)
    have h1 : SB.card + r ≤ n := by omega
    have h2 : (p : ℤ) * (n : ℤ) ≤ (q : ℤ) * (r : ℤ) := by exact_mod_cast hM.hbound
    have h3 : (SB.card : ℤ) + (r : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
    have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
    rw [hA0]; push_cast
    nlinarith
  · by_cases hAn : SA.card = n
    · -- Case SA = univ: SB is disjoint from SA = univ, so SB = ∅.
      have hcard_union : SA.card + SB.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        have := Finset.card_le_univ (SA ∪ SB)
        simpa [Fintype.card_fin] using this
      have hB0 : SB.card = 0 := by omega
      rw [hAn, hB0]; push_cast; ring_nf; linarith
    · -- Case 0 < SA.card < n: apply minimality of G to SA!
      have hpos : 0 < SA.card := Nat.pos_of_ne_zero hA0
      have hlt : SA.card < n := lt_of_le_of_ne hSA_le hAn
      obtain ⟨y, hyA, hy_min⟩ := hM.hmin SA hpos hlt
      let Ny : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => G y.val z.val = true)
      let NyA : Finset (Fin n) := SA.filter (fun z : Fin n => G y.val z.val = true)
      have hNy_eq : Ny.card = r := hM.hreg y
      have hNy_sub : Ny ⊆ NyA ∪ (Finset.univ \ (SA ∪ SB)) := by
        intro z hz
        simp only [Ny, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        by_cases hzA : z ∈ SA
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzA, hz⟩)
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩)
          intro hzU
          rcases Finset.mem_union.mp hzU with hzA' | hzB'
          · exact hzA hzA'
          · rw [hnoAB y hyA z hzB'] at hz
            exact Bool.noConfusion hz
      have hcard_sdiff : (Finset.univ \ (SA ∪ SB)).card = n - (SA.card + SB.card) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint hdisj]
      have hcard_le : SA.card + SB.card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        have := Finset.card_le_univ (SA ∪ SB)
        simpa [Fintype.card_fin] using this
      have hr_bound : r ≤ NyA.card + (n - (SA.card + SB.card)) := by
        calc r = Ny.card := hNy_eq.symm
          _ ≤ (NyA ∪ (Finset.univ \ (SA ∪ SB))).card := Finset.card_le_card hNy_sub
          _ ≤ NyA.card + (Finset.univ \ (SA ∪ SB)).card := Finset.card_union_le _ _
          _ = NyA.card + (n - (SA.card + SB.card)) := by rw [hcard_sdiff]
      have h1 : (p : ℤ) * (n : ℤ) ≤ (q : ℤ) * (r : ℤ) := by exact_mod_cast hM.hbound
      have h2 : (q : ℤ) * (NyA.card : ℤ) < (p : ℤ) * (SA.card : ℤ) := by exact_mod_cast hy_min
      have h3 : (r : ℤ) + (SA.card : ℤ) + (SB.card : ℤ) ≤ (NyA.card : ℤ) + (n : ℤ) := by
        have : r + SA.card + SB.card ≤ NyA.card + n := by omega
        exact_mod_cast this
      have hq_nn : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
      nlinarith

/-! ### Exact Finite-`n` Witnessed Flag-Algebra Operator Nonnegativity -/

/-- Split `Fin N → Fin n` into `(Fin k → Fin n) × (Fin 1 → Fin n)` when `k + 1 = N`. -/
def splitRoot1Equiv {k N n : ℕ} (hN : k + 1 = N) :
    (Fin N → Fin n) ≃ (Fin k → Fin n) × Fin n where
  toFun τ := (fun i => τ ⟨i.val, by omega⟩, τ ⟨k, by omega⟩)
  invFun p := fun i => if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
  left_inv τ := by
    funext i
    by_cases h : i.val < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, z⟩
    refine Prod.ext ?_ ?_
    · funext i; simp [i.isLt]
    · simp

/-- Split `Fin N → Fin n` into `(Fin k → Fin n) × Fin n × Fin n` when `k + 2 = N`. -/
def splitRoot2Equiv {k N n : ℕ} (hN : k + 2 = N) :
    (Fin N → Fin n) ≃ (Fin k → Fin n) × Fin n × Fin n where
  toFun τ := (fun i => τ ⟨i.val, by omega⟩, τ ⟨k, by omega⟩, τ ⟨k + 1, by omega⟩)
  invFun p := fun i =>
    if h1 : i.val < k then p.1 ⟨i.val, h1⟩
    else if h2 : i.val = k then p.2.1
    else p.2.2
  left_inv τ := by
    funext i
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val = k
      · dsimp only; split_ifs; congr 1; apply Fin.ext; dsimp; omega
      · simp only [h1, ↓reduceDIte, h2]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, z1, z2⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i; simp [i.isLt]
    · simp
    · have h1 : ¬ (k + 1 < k) := by omega
      simp [h1]

/-- Split `Fin N → Fin n` into `(Fin k → Fin n) × Fin n × (Fin m → Fin n) × (Fin m → Fin n)`
when `k + 1 + m + m = N` (single-witnessed flag squares: `w1`, `w3`, `w2_n7`, `w4_n7`). -/
def splitWitSOSEquiv {k m N n : ℕ} (hN : k + 1 + m + m = N) :
    (Fin N → Fin n) ≃ (Fin k → Fin n) × Fin n × (Fin m → Fin n) × (Fin m → Fin n) where
  toFun τ :=
    (fun i => τ ⟨i.val, by omega⟩,
     τ ⟨k, by omega⟩,
     fun j => τ ⟨k + 1 + j.val, by omega⟩,
     fun j => τ ⟨k + 1 + m + j.val, by omega⟩)
  invFun p := fun i =>
    if h1 : i.val < k then p.1 ⟨i.val, h1⟩
    else if h2 : i.val = k then p.2.1
    else if h3 : i.val < k + 1 + m then p.2.2.1 ⟨i.val - (k + 1), by omega⟩
    else p.2.2.2 ⟨i.val - (k + 1 + m), by omega⟩
  left_inv τ := by
    funext i
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val = k
      · dsimp only; split_ifs; congr 1; apply Fin.ext; dsimp; omega
      · by_cases h3 : i.val < k + 1 + m
        · simp only [h1, ↓reduceDIte, h2, h3]; congr 1; apply Fin.ext; dsimp; omega
        · simp only [h1, ↓reduceDIte, h2, h3]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, z, x, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · funext i; simp [i.isLt]
    · simp
    · funext j
      have h1 : ¬ (k + 1 + j.val < k) := by omega
      have h2 : ¬ (k + 1 + j.val = k) := by omega
      have h3 : k + 1 + j.val < k + 1 + m := by omega
      simp only [h1, ↓reduceDIte, h2, h3]; congr 1; apply Fin.ext; dsimp; omega
    · funext j
      have h1 : ¬ (k + 1 + m + j.val < k) := by omega
      have h2 : ¬ (k + 1 + m + j.val = k) := by omega
      have h3 : ¬ (k + 1 + m + j.val < k + 1 + m) := by omega
      simp only [h1, ↓reduceDIte, h2, h3]; congr 1; apply Fin.ext; dsimp; omega

/-- Split `Fin N → Fin n` into `(Fin k → Fin n) × Fin n × Fin n × (Fin m → Fin n) × (Fin m → Fin n)`
when `k + 2 + m + m = N` (double-witnessed flag squares: `w2_dbl`). -/
def splitDblWitSOSEquiv {k m N n : ℕ} (hN : k + 2 + m + m = N) :
    (Fin N → Fin n) ≃ (Fin k → Fin n) × Fin n × Fin n × (Fin m → Fin n) × (Fin m → Fin n) where
  toFun τ :=
    (fun i => τ ⟨i.val, by omega⟩,
     τ ⟨k, by omega⟩,
     τ ⟨k + 1, by omega⟩,
     fun j => τ ⟨k + 2 + j.val, by omega⟩,
     fun j => τ ⟨k + 2 + m + j.val, by omega⟩)
  invFun p := fun i =>
    if h1 : i.val < k then p.1 ⟨i.val, h1⟩
    else if h2 : i.val = k then p.2.1
    else if h3 : i.val = k + 1 then p.2.2.1
    else if h4 : i.val < k + 2 + m then p.2.2.2.1 ⟨i.val - (k + 2), by omega⟩
    else p.2.2.2.2 ⟨i.val - (k + 2 + m), by omega⟩
  left_inv τ := by
    funext i
    by_cases h1 : i.val < k
    · simp [h1]
    · by_cases h2 : i.val = k
      · dsimp only; split_ifs; congr 1; apply Fin.ext; dsimp; omega
      · by_cases h3 : i.val = k + 1
        · dsimp only; split_ifs; congr 1; apply Fin.ext; dsimp; omega
        · by_cases h4 : i.val < k + 2 + m
          · simp only [h1, ↓reduceDIte, h2, h3, h4]; congr 1; apply Fin.ext; dsimp; omega
          · simp only [h1, ↓reduceDIte, h2, h3, h4]; congr 1; apply Fin.ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨u, z1, z2, x, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
    · funext i; simp [i.isLt]
    · simp
    · have h1 : ¬ (k + 1 < k) := by omega
      simp [h1]
    · funext j
      have h1 : ¬ (k + 2 + j.val < k) := by omega
      have h2 : ¬ (k + 2 + j.val = k) := by omega
      have h3 : ¬ (k + 2 + j.val = k + 1) := by omega
      have h4 : k + 2 + j.val < k + 2 + m := by omega
      simp only [h1, ↓reduceDIte, h2, h3, h4]; congr 1; apply Fin.ext; dsimp; omega
    · funext j
      have h1 : ¬ (k + 2 + m + j.val < k) := by omega
      have h2 : ¬ (k + 2 + m + j.val = k) := by omega
      have h3 : ¬ (k + 2 + m + j.val = k + 1) := by omega
      have h4 : ¬ (k + 2 + m + j.val < k + 2 + m) := by omega
      simp only [h1, ↓reduceDIte, h2, h3, h4]; congr 1; apply Fin.ext; dsimp; omega

/-- Root-conditional witnessed degree cut (`D(5)` on `N = 6`, `D(6)` on `N = 7`):
`∑ τ, c(u) * witWeight(u, z) ≥ 0` whenever `c(u) ≥ 0` and `c(u) > 0` implies `f` is witnessed on `u`. -/
theorem sum_witnessed_cut_nonneg {p q n r k N : ℕ} {G : CH.Digraph}
    (hN : k + 1 = N) (hM : MinCounterexample p q n r G)
    (c : FinDigraph k → ℤ) (hc : ∀ H, 0 ≤ c H)
    (f : (Fin k → Bool) → Bool) (hf : IsMonotoneBool f)
    (hwit : ∀ u : Fin k → Fin n, c (induced G u) ≠ 0 →
      ∃ w : Fin k, f (fun i => decide (i = w) || G (u i).val (u w).val) = true) :
    0 ≤ ∑ τ : Fin N → Fin n,
      c (induced G (fun i : Fin k => τ ⟨i.val, by omega⟩)) *
      witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f (τ ⟨k, by omega⟩) := by
  have heq :
      (∑ τ : Fin N → Fin n,
        c (induced G (fun i : Fin k => τ ⟨i.val, by omega⟩)) *
        witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f (τ ⟨k, by omega⟩)) =
      ∑ pair : (Fin k → Fin n) × Fin n,
        c (induced G pair.1) * witWeight (p : ℤ) (q : ℤ) G pair.1 f pair.2 :=
    Fintype.sum_equiv (splitRoot1Equiv hN) _ _ (fun _ => rfl)
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_nonneg (fun u _ => ?_)
  dsimp only
  rw [← Finset.mul_sum]
  by_cases hcz : c (induced G u) = 0
  · rw [hcz, zero_mul]
  · obtain ⟨w, hw⟩ := hwit u hcz
    exact mul_nonneg (hc _) (witness_sum_nonneg hM u f hf w hw)

/-- Root-conditional witnessed product (`D(4)×D(4)` on `N = 6`, `D(5)×D(5)` on `N = 7`):
`∑ τ, c(u) * W1(u, z1) * W2(u, z2) ≥ 0`. -/
theorem sum_witnessed_prod_nonneg {p q n r k N : ℕ} {G : CH.Digraph}
    (hN : k + 2 = N) (hM : MinCounterexample p q n r G)
    (c : FinDigraph k → ℤ) (hc : ∀ H, 0 ≤ c H)
    (f1 f2 : (Fin k → Bool) → Bool)
    (hf1 : IsMonotoneBool f1) (hf2 : IsMonotoneBool f2)
    (hwit : ∀ u : Fin k → Fin n, c (induced G u) ≠ 0 →
      (∃ w1 : Fin k, f1 (fun i => decide (i = w1) || G (u i).val (u w1).val) = true) ∧
      (∃ w2 : Fin k, f2 (fun i => decide (i = w2) || G (u i).val (u w2).val) = true)) :
    0 ≤ ∑ τ : Fin N → Fin n,
      c (induced G (fun i : Fin k => τ ⟨i.val, by omega⟩)) *
      witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f1 (τ ⟨k, by omega⟩) *
      witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f2 (τ ⟨k + 1, by omega⟩) := by
  have heq :
      (∑ τ : Fin N → Fin n,
        c (induced G (fun i : Fin k => τ ⟨i.val, by omega⟩)) *
        witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f1 (τ ⟨k, by omega⟩) *
        witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f2 (τ ⟨k + 1, by omega⟩)) =
      ∑ p3 : (Fin k → Fin n) × Fin n × Fin n,
        c (induced G p3.1) *
        (witWeight (p : ℤ) (q : ℤ) G p3.1 f1 p3.2.1 * witWeight (p : ℤ) (q : ℤ) G p3.1 f2 p3.2.2) := by
    refine Fintype.sum_equiv (splitRoot2Equiv hN) _ _ (fun τ => ?_)
    dsimp [splitRoot2Equiv]; ring
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_nonneg (fun u _ => ?_)
  dsimp only
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum]
  by_cases hcz : c (induced G u) = 0
  · rw [hcz, zero_mul]
  · obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := hwit u hcz
    exact mul_nonneg (hc _) (mul_nonneg (witness_sum_nonneg hM u f1 hf1 w1 hw1)
      (witness_sum_nonneg hM u f2 hf2 w2 hw2))

/-- Single-witnessed flag square (`w1`, `w3`, `w2_n7`, `w4_n7`):
`∑ τ, W(u, z) * g(u, x) * g(u, y) = ∑ u, (∑ z, W(u, z)) * (∑ x, g(u, x))^2 ≥ 0`. -/
theorem sum_witnessed_sos_nonneg {p q n r k m N : ℕ} {G : CH.Digraph}
    (hN : k + 1 + m + m = N) (hM : MinCounterexample p q n r G)
    (f : (Fin k → Bool) → Bool) (hf : IsMonotoneBool f)
    (g : FinDigraph (k + m) → ℤ)
    (hwit : ∀ u : Fin k → Fin n, (∃ x : Fin m → Fin n, g (induced G (glueTuple u x)) ≠ 0) →
      ∃ w : Fin k, f (fun i => decide (i = w) || G (u i).val (u w).val) = true) :
    0 ≤ ∑ τ : Fin N → Fin n,
      witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f (τ ⟨k, by omega⟩) *
      g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
        (fun j : Fin m => τ ⟨k + 1 + j.val, by omega⟩))) *
      g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
        (fun j : Fin m => τ ⟨k + 1 + m + j.val, by omega⟩))) := by
  have heq :
      (∑ τ : Fin N → Fin n,
        witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f (τ ⟨k, by omega⟩) *
        g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
          (fun j : Fin m => τ ⟨k + 1 + j.val, by omega⟩))) *
        g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
          (fun j : Fin m => τ ⟨k + 1 + m + j.val, by omega⟩)))) =
      ∑ p4 : (Fin k → Fin n) × Fin n × (Fin m → Fin n) × (Fin m → Fin n),
        witWeight (p : ℤ) (q : ℤ) G p4.1 f p4.2.1 *
        (g (induced G (glueTuple p4.1 p4.2.2.1)) * g (induced G (glueTuple p4.1 p4.2.2.2))) := by
    refine Fintype.sum_equiv (splitWitSOSEquiv hN) _ _ (fun τ => ?_)
    dsimp [splitWitSOSEquiv]; ring
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_nonneg (fun u _ => ?_)
  dsimp only
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, ← sq]
  by_cases hgz : ∀ x : Fin m → Fin n, g (induced G (glueTuple u x)) = 0
  · simp [hgz]
  · push Not at hgz
    obtain ⟨w, hw⟩ := hwit u hgz
    exact mul_nonneg (witness_sum_nonneg hM u f hf w hw) (sq_nonneg _)

/-- Double-witnessed flag square (`w2_dbl` on `N = 6`):
`∑ τ, W1(u, z1) * W2(u, z2) * g(u, x) * g(u, y) ≥ 0`. -/
theorem sum_double_witnessed_sos_nonneg {p q n r k m N : ℕ} {G : CH.Digraph}
    (hN : k + 2 + m + m = N) (hM : MinCounterexample p q n r G)
    (f1 f2 : (Fin k → Bool) → Bool)
    (hf1 : IsMonotoneBool f1) (hf2 : IsMonotoneBool f2)
    (g : FinDigraph (k + m) → ℤ)
    (hwit : ∀ u : Fin k → Fin n, (∃ x : Fin m → Fin n, g (induced G (glueTuple u x)) ≠ 0) →
      (∃ w1 : Fin k, f1 (fun i => decide (i = w1) || G (u i).val (u w1).val) = true) ∧
      (∃ w2 : Fin k, f2 (fun i => decide (i = w2) || G (u i).val (u w2).val) = true)) :
    0 ≤ ∑ τ : Fin N → Fin n,
      witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f1 (τ ⟨k, by omega⟩) *
      witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f2 (τ ⟨k + 1, by omega⟩) *
      g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
        (fun j : Fin m => τ ⟨k + 2 + j.val, by omega⟩))) *
      g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
        (fun j : Fin m => τ ⟨k + 2 + m + j.val, by omega⟩))) := by
  have heq :
      (∑ τ : Fin N → Fin n,
        witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f1 (τ ⟨k, by omega⟩) *
        witWeight (p : ℤ) (q : ℤ) G (fun i : Fin k => τ ⟨i.val, by omega⟩) f2 (τ ⟨k + 1, by omega⟩) *
        g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
          (fun j : Fin m => τ ⟨k + 2 + j.val, by omega⟩))) *
        g (induced G (glueTuple (fun i : Fin k => τ ⟨i.val, by omega⟩)
          (fun j : Fin m => τ ⟨k + 2 + m + j.val, by omega⟩)))) =
      ∑ p5 : (Fin k → Fin n) × Fin n × Fin n × (Fin m → Fin n) × (Fin m → Fin n),
        witWeight (p : ℤ) (q : ℤ) G p5.1 f1 p5.2.1 *
        (witWeight (p : ℤ) (q : ℤ) G p5.1 f2 p5.2.2.1 *
          (g (induced G (glueTuple p5.1 p5.2.2.2.1)) * g (induced G (glueTuple p5.1 p5.2.2.2.2)))) := by
    refine Fintype.sum_equiv (splitDblWitSOSEquiv hN) _ _ (fun τ => ?_)
    dsimp [splitDblWitSOSEquiv]; ring
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_nonneg (fun u _ => ?_)
  dsimp only
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, Fintype.sum_prod_type]
  dsimp only
  rw [← Finset.sum_mul_sum, ← sq]
  by_cases hgz : ∀ x : Fin m → Fin n, g (induced G (glueTuple u x)) = 0
  · simp [hgz]
  · push Not at hgz
    obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := hwit u hgz
    exact mul_nonneg (witness_sum_nonneg hM u f1 hf1 w1 hw1)
      (mul_nonneg (witness_sum_nonneg hM u f2 hf2 w2 hw2) (sq_nonneg _))

/-! ### Exact Pure-Integer Two-Endpoint Interval Contradiction -/

/-- Exact linear-interval elimination for out-regular minimal counterexamples:
If `r / n ∈ [p0 / q0, p1 / q1]` (`p0/q0 < p1/q1`), `F_const` has non-negative tuple sum,
`n * F_edge - r * F_one` has zero tuple sum (exact out-regularity for `rf5`/`rf6`), and
BOTH integer endpoints `q0 * F_const + q0 * F_edge - p0 * F_one` and
`q1 * F_const + q1 * F_edge - p1 * F_one` have strictly negative `S_N`-symmetrization on
every triangle-free `FinDigraph N`, then `False`. -/
theorem false_of_minimal_interval {N n r p0 q0 p1 q1 : ℕ} {G : CH.Digraph}
    (hM : MinCounterexample p0 q0 n r G)
    (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hlt : p0 * q1 < p1 * q0)
    (hupper : q1 * r ≤ p1 * n)
    (F_const F_edge F_one : FinDigraph N → ℤ)
    (hconst : 0 ≤ ∑ τ : Fin N → Fin n, F_const (induced G τ))
    (hreg_sum : ∑ τ : Fin N → Fin n,
      ((n : ℤ) * F_edge (induced G τ) - (r : ℤ) * F_one (induced G τ)) = 0)
    (hneg0 : ∀ H : FinDigraph N, H.TriFree →
      symmetrize (fun H => (q0 : ℤ) * F_const H + (q0 : ℤ) * F_edge H - (p0 : ℤ) * F_one H) H < 0)
    (hneg1 : ∀ H : FinDigraph N, H.TriFree →
      symmetrize (fun H => (q1 : ℤ) * F_const H + (q1 : ℤ) * F_edge H - (p1 : ℤ) * F_one H) H < 0) :
    False := by
  let w0 : ℤ := (p1 : ℤ) * (n : ℤ) - (q1 : ℤ) * (r : ℤ)
  let w1 : ℤ := (q0 : ℤ) * (r : ℤ) - (p0 : ℤ) * (n : ℤ)
  let D : ℤ := (p1 : ℤ) * (q0 : ℤ) - (p0 : ℤ) * (q1 : ℤ)
  have hw0 : 0 ≤ w0 := by
    have : (q1 : ℤ) * (r : ℤ) ≤ (p1 : ℤ) * (n : ℤ) := by exact_mod_cast hupper
    dsimp only [w0]; linarith
  have hw1 : 0 ≤ w1 := by
    have : (p0 : ℤ) * (n : ℤ) ≤ (q0 : ℤ) * (r : ℤ) := by exact_mod_cast hM.hbound
    dsimp only [w1]; linarith
  have hD : 0 < D := by
    have : (p0 : ℤ) * (q1 : ℤ) < (p1 : ℤ) * (q0 : ℤ) := by exact_mod_cast hlt
    dsimp only [D]; linarith
  have hn_pos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hM.hn
  let E0 (H : FinDigraph N) : ℤ := (q0 : ℤ) * F_const H + (q0 : ℤ) * F_edge H - (p0 : ℤ) * F_one H
  let E1 (H : FinDigraph N) : ℤ := (q1 : ℤ) * F_const H + (q1 : ℤ) * F_edge H - (p1 : ℤ) * F_one H
  let F_comb (H : FinDigraph N) : ℤ := w0 * E0 H + w1 * E1 H
  have hcomb_eq : ∀ H : FinDigraph N,
      F_comb H = D * ((n : ℤ) * F_const H + ((n : ℤ) * F_edge H - (r : ℤ) * F_one H)) := by
    intro H; dsimp only [F_comb, E0, E1, w0, w1, D]; ring
  have hnonneg : 0 ≤ ∑ τ : Fin N → Fin n, F_comb (induced G τ) := by
    simp_rw [hcomb_eq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hreg_sum, add_zero]
    exact mul_nonneg (le_of_lt hD) (mul_nonneg (le_of_lt hn_pos) hconst)
  have hneg : ∀ H : FinDigraph N, H.TriFree → symmetrize F_comb H < 0 := by
    intro H hH
    have hsym : symmetrize F_comb H = w0 * symmetrize E0 H + w1 * symmetrize E1 H := by
      unfold symmetrize F_comb
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsym]
    have h0 := hneg0 H hH
    have h1 := hneg1 H hH
    have hpos_w : 0 < w0 * (q0 : ℤ) + w1 * (q1 : ℤ) := by
      have hid : w0 * (q0 : ℤ) + w1 * (q1 : ℤ) = D * (n : ℤ) := by dsimp only [w0, w1, D]; ring
      rw [hid]; exact mul_pos hD hn_pos
    have hq0_pos : (0 : ℤ) < (q0 : ℤ) := by exact_mod_cast hq0
    have hq1_pos : (0 : ℤ) < (q1 : ℤ) := by exact_mod_cast hq1
    have hne : w0 ≠ 0 ∨ w1 ≠ 0 := by
      by_contra hboth; push Not at hboth
      rw [hboth.1, hboth.2] at hpos_w; norm_num at hpos_w
    rcases hne with hw0_ne | hw1_ne
    · have hw0_pos : 0 < w0 := lt_of_le_of_ne hw0 (Ne.symm hw0_ne)
      nlinarith
    · have hw1_pos : 0 < w1 := lt_of_le_of_ne hw1 (Ne.symm hw1_ne)
      nlinarith
  exact false_of_sum_nonneg_of_symmetrize_neg hM.hn hM.hloop hM.hno3 F_comb hnonneg hneg

end LeanCH.FlagSOS

/-- info: 'LeanCH.FlagSOS.exists_minimal_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.FlagSOS.exists_minimal_counterexample

/-- info: 'LeanCH.FlagSOS.witness_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.FlagSOS.witness_sum_nonneg

/-- info: 'LeanCH.FlagSOS.false_of_minimal_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.FlagSOS.false_of_minimal_interval

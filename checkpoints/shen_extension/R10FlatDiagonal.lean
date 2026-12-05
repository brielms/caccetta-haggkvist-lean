import checkpoints.shen_extension.R10FlatClean

/-! Flat-prefix lemmas extracted from the R10 worker source claude_Diag2.lean.
Original SHA-256 6e2f8bb6f070fb4d6aa00f3a176cfa3d4c4494b4a0970ae9010bbb9bbf7ff9d6. -/

namespace LeanCH.BR.ClaudeTsmall

open Finset BRq2 BRq3

namespace Flat

variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {h : ℕ → ℕ → ℕ} {r t : ℕ}

end Flat

section Cycle

variable {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}

end Cycle

/-- **Rigid reach, one step short.** Flat forward-closed block `L j … L (k-1)`, `1 ≤ r ≤ q`,
`j + 2 ≤ k`, `k - j + 2 ≤ r`. If `x ∈ L j` reaches `p ∈ L (k-1)` by no walk of length `≤ r - 2`,
then every other vertex of `L (k-1)` is reached within `r - 2` steps, and all but at most one
(`p₂`) within `r - 3` steps. -/
theorem rigid_reach2 {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (kj : k - j + 2 ≤ r)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    {x p : ℕ} (xm : x ∈ L j) (pm : p ∈ L (k - 1))
    (far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V x p n) :
    ∃ p₂, ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V x a n) ∧
      (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V x a n) := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h hh using ranks
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  set i0 := t - 1 with hi0
  have i0t : i0 < t := by omega
  have Lk1 : j + (i0 + 1) = k - 1 := by omega
  have hA : (L (k-1)).card = r := size (k-1) (by omega) le_rfl
  have nxt : ∀ w ∈ L (j + i0),
      r ≤ (outN D V w ∩ L (j + i0)).card + (outN D V w ∩ L (k-1)).card := by
    intro w wm
    have sp := F.split i0t wm
    rw [Lk1] at sp
    omega
  have nop : ∀ w n, Near D V x n w → n + 1 ≤ r - 2 → p ∉ outN D V w := by
    intro w n nw hn pw
    obtain ⟨m, hm, wk⟩ := nw.next pw
    exact far ⟨m, by omega, wk⟩
  have miss : ∀ w n, Near D V x n w → n + 1 ≤ r - 2 →
      outN D V w ∩ L (k-1) ⊆ (L (k-1)).erase p := by
    intro w n nw hn z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl
    exact nop w n nw hn (mem_inter.mp zm).1
  have hin1 : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 2 →
      1 ≤ (outN D V w ∩ L (j + i0)).card := by
    intro w wm n nw hn
    have c := nxt w wm
    have := card_le_card (miss w n nw hn)
    rw [card_erase_of_mem pm, hA] at this
    omega
  have chain : ∀ c, ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + c + 3 = r →
      (outN D V w ∩ L (j + i0)).card + c ≤ (above (h i0) (L (j + i0)) w).card := by
    intro c
    induction c with
    | zero =>
      intro w wm n nw hn
      have := F.in_le i0t wm
      omega
    | succ c ih =>
      intro w wm n nw hn
      have h1 := hin1 w wm n nw (by omega)
      obtain ⟨w', wm', nw', le⟩ := F.descend i0t wm nw (card_pos.mp (by omega))
      have h2 := hin1 w' wm' (n+1) nw' (by omega)
      have := ih w' wm' (n+1) nw' (by omega)
      omega
  -- a vertex with one in-layer head, reached within `n`, reaches `L (k-1) \ {p}` within `n + 1`
  have full : ∀ w ∈ L (j + i0), ∀ n, Near D V x n w → n + 1 ≤ r - 2 →
      (outN D V w ∩ L (j + i0)).card ≤ 1 → ∀ a ∈ L (k-1), a ≠ p → Near D V x (n+1) a := by
    intro w wm n nw hn c1 a am ap
    have c2 := nxt w wm
    have eq : outN D V w ∩ L (k-1) = (L (k-1)).erase p := by
      refine eq_of_subset_of_card_le (miss w n nw hn) ?_
      rw [card_erase_of_mem pm, hA]
      omega
    have : a ∈ (L (k-1)).erase p := mem_erase.mpr ⟨ap, am⟩
    rw [← eq] at this
    exact nw.next (mem_inter.mp this).1
  rcases inv i0 i0t with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · try dsimp only at vm cv
    have c1 := chain (r - 3 - i0) v vm i0 nv (by omega)
    have h1 := hin1 v vm i0 nv (by omega)
    by_cases one : (outN D V v ∩ L (j + i0)).card ≤ 1
    · refine ⟨p, fun a am ap => ⟨?_, fun _ => ?_⟩⟩
      · obtain ⟨m, hm, wk⟩ := full v vm i0 nv (by omega) one a am ap
        exact ⟨m, by omega, wk⟩
      · obtain ⟨m, hm, wk⟩ := full v vm i0 nv (by omega) one a am ap
        exact ⟨m, by omega, wk⟩
    · -- two in-layer heads: step to the top one, which has a single in-layer head
      obtain ⟨v', vm', nv', le⟩ := F.descend i0t vm nv (card_pos.mp (by omega))
      have c1' := chain (r - 4 - i0) v' vm' (i0+1) nv' (by omega)
      have h1' := hin1 v' vm' (i0+1) nv' (by omega)
      have far2 := full v' vm' (i0+1) nv' (by omega) (by omega)
      -- the vertices of `L (k-1) \ {p}` missed by `v`: at most one
      have c2 := nxt v vm
      have Ssm : ((L (k-1)).erase p \ (outN D V v ∩ L (k-1))).card ≤ 1 := by
        rw [card_sdiff_of_subset (miss v i0 nv (by omega)), card_erase_of_mem pm, hA]
        omega
      obtain ⟨p₂, hp₂⟩ := Finset.card_le_one_iff_subset_singleton.mp Ssm
      refine ⟨p₂, fun a am ap => ⟨?_, fun ap2 => ?_⟩⟩
      · obtain ⟨m, hm, wk⟩ := far2 a am ap
        exact ⟨m, by omega, wk⟩
      · have ao : a ∈ outN D V v := by
          by_contra hno
          have : a ∈ (L (k-1)).erase p \ (outN D V v ∩ L (k-1)) :=
            mem_sdiff.mpr ⟨mem_erase.mpr ⟨ap, am⟩, fun h' => hno (mem_inter.mp h').1⟩
          exact ap2 (mem_singleton.mp (hp₂ this))
        obtain ⟨m, hm, wk⟩ := nv.next ao
        exact ⟨m, by omega, wk⟩
  · try dsimp only at vm cv
    have := F.in_le i0t vm
    have h1 := hin1 v vm (i0+1) nv (by omega)
    omega

/-- **Blocked sink, with allowed targets.** As `block_sink`, but vertices of `A \ Q` are only
forbidden to point into `P ⊆ Q`, and `|Q \ P| + |B| ≤ r + 1`. -/
theorem block_sink2 {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} {A B Q P : Finset ℕ}
    (free : QFree D V q) (AV : A ⊆ V) (hA : A.card = r) (rq : r ≤ q)
    (quotaA : ∀ a ∈ A, r ≤ (outN D V a).card) (keepA : ∀ a ∈ A, outN D V a ⊆ A ∪ B)
    (QA : Q ⊆ A) (hQ : Q.card + 1 ≤ r) (_PQ : P ⊆ Q) (hB : (Q \ P).card + B.card ≤ r + 1)
    {s1 s2 : ℕ} (s1B : s1 ∈ B) (s2B : s2 ∈ B) (ne : s1 ≠ s2)
    (bad : ∀ a ∈ A \ Q, ¬ D a s1 = true ∧ ¬ D a s2 = true ∧ ∀ c ∈ P, ¬ D a c = true) :
    False := by
  classical
  have hne : (A \ Q).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset QA]; omega
  obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set (sdiff_subset.trans AV)) hne
    ((card_le_card sdiff_subset).trans (hA.le.trans rq))
  obtain ⟨b1, b2, b3⟩ := bad a am
  have aA := (mem_sdiff.mp am).1
  have sub1 : outN D V a ⊆ (Q \ P) ∪ (B.erase s1).erase s2 := by
    intro z zm
    have zD := (mem_outN.mp zm).2
    rcases mem_union.mp (keepA a aA zm) with zA | zB
    · by_cases zQ : z ∈ Q
      · refine mem_union_left _ (mem_sdiff.mpr ⟨zQ, fun zP => b3 z zP zD⟩)
      · exact absurd zD (ha z (mem_sdiff.mpr ⟨zA, zQ⟩))
    · refine mem_union_right _ (mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zB⟩⟩)
      · rintro rfl; exact b2 zD
      · rintro rfl; exact b1 zD
  have c := (card_le_card sub1).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, s2B⟩), card_erase_of_mem s1B] at c
  have := quotaA a aA
  have := card_le_card (sdiff_subset : Q \ P ⊆ Q)
  omega

/-- **Forced heads.** If `|B| ≤ r`, `a` has `≥ r` heads, all in `A ∪ B`, none in `A \ {p}`, and
`a ↛ s ∈ B`, then `a → p` and `a → z` for every `z ∈ B \ {s}`. -/
theorem forced_heads {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} {A B : Finset ℕ} {p s a : ℕ}
    (hB : B.card ≤ r) (sB : s ∈ B) (quota : r ≤ (outN D V a).card)
    (keepa : outN D V a ⊆ A ∪ B) (sinkA : ∀ z ∈ A.erase p, ¬ D a z = true)
    (as : ¬ D a s = true) :
    D a p = true ∧ ∀ z ∈ B, z ≠ s → D a z = true := by
  classical
  have sub1 : outN D V a ⊆ insert p (B.erase s) := by
    intro z zm
    have zD := (mem_outN.mp zm).2
    rcases mem_union.mp (keepa zm) with zA | zB
    · by_cases zp : z = p
      · rw [zp]; exact mem_insert_self _ _
      · exact absurd zD (sinkA z (mem_erase.mpr ⟨zp, zA⟩))
    · refine mem_insert_of_mem (mem_erase.mpr ⟨?_, zB⟩)
      rintro rfl; exact as zD
  have eq : outN D V a = insert p (B.erase s) := by
    refine eq_of_subset_of_card_le sub1 ?_
    have := card_insert_le p (B.erase s)
    rw [card_erase_of_mem sB] at this
    have := card_pos.mpr ⟨s, sB⟩
    omega
  refine ⟨?_, fun z zB zs => ?_⟩
  · have : p ∈ outN D V a := by rw [eq]; exact mem_insert_self _ _
    exact (mem_outN.mp this).2
  · have : z ∈ outN D V a := by rw [eq]; exact mem_insert_of_mem (mem_erase.mpr ⟨zs, zB⟩)
    exact (mem_outN.mp this).2

/-- **Tsmall on the diagonal.** Forward-closed flat `L 1 … L (k-1)` (no back arcs), `3 ≤ r ≤ q`,
`2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r`, BFS predecessors on `L k`: every closed set of non-clean
vertices of `L k` has at most one element. -/
theorem tsmall_diag {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) : T.card ≤ 1 := by
  classical
  -- at a sink of `G[T]`
  have pack : ∀ s ∈ T, (∀ z ∈ T, ¬ D s z = true) → ∃ y p p₂, y ∈ V ∧ D s y = true ∧
      p ∈ L (k-1) ∧ D p s = true ∧
      ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V y a n) ∧
        (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V y a n) := by
    intro s sm ss
    have sk := Tsub sm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc s sm)
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sk y ym
    have yW := Tcl s sm y ym
    have jlow : j + 2 ≤ k := by
      by_contra hc
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · by_cases yT : y ∈ T
        · exact ss y yT (mem_outN.mp ym).2
        · exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, yT⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨p, pm, ps⟩ := pred s sk
    have far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V y p n := by
      rintro ⟨n, hn, w⟩
      exact deep_rigid free (sub k sk) (mem_outN.mp ym).1 ps (mem_outN.mp ym).2
        ⟨n, by omega, w⟩
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have e := walk_zero (depth 0 (by omega) y yj)
      exact far ⟨k-1, by omega, e ▸ depth (k-1) (by omega) p pm⟩
    · obtain ⟨p₂, hp₂⟩ := rigid_reach2 L free sub (by omega) rq jlow (by omega)
        (fun i a b => size i (by omega) (by omega))
        (fun i a b => quota i (by omega) (by omega))
        (fun i a b => keep i (by omega) (by omega)) yj pm far
      exact ⟨y, p, p₂, (mem_outN.mp ym).1, (mem_outN.mp ym).2, pm, ps, hp₂⟩
  -- short cycles
  have noS : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 2 ∧ Walk D V y a n) →
      ¬ D a s = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ as
    exact free y (n+1+1) (by omega) (by omega) ((w.snoc sV as).snoc yV sy)
  have noT : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 3 ∧ Walk D V y a n) →
      ∀ t ∈ V, D t s = true → ¬ D a t = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ t tV ts hat
    exact free y (n+1+1+1) (by omega) (by omega) (((w.snoc tV hat).snoc sV ts).snoc yV sy)
  have keepA : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
    intro a am
    have := keep (k-1) (by omega) (by omega) a am
    rwa [show k - 1 + 1 = k by omega] at this
  have hA := size (k-1) (by omega) (by omega)
  have quotaA := quota (k-1) (by omega) (by omega)
  have AV := sub (k-1)
  by_contra hT
  push Not at hT
  have Tne : T.Nonempty := card_pos.mp (by omega)
  have Tq : T.card ≤ q := (card_le_card Tsub).trans (by omega)
  have Tfree := free.mono_set (Tsub.trans (sub k))
  obtain ⟨s, sm, ss⟩ := exists_sink Tfree Tne Tq
  obtain ⟨y, p, p₂, yV, sy, pm, ps, reach⟩ := pack s sm ss
  have sV := sub k (Tsub sm)
  by_cases two : ∃ s' ∈ T, s' ≠ s ∧ ∀ z ∈ T, ¬ D s' z = true
  · -- two sinks: their predecessors point at each other
    obtain ⟨s', sm', ne, ss'⟩ := two
    obtain ⟨y', p', p₂', yV', sy', pm', ps', reach'⟩ := pack s' sm' ss'
    have sV' := sub k (Tsub sm')
    have half : ∀ s1 ∈ T, ∀ s2 ∈ T, s1 ≠ s2 → ∀ p1 p2, p1 ∈ L (k-1) →
        (∀ a ∈ L (k-1), a ≠ p1 → ¬ D a s1 = true) →
        (∀ a ∈ L (k-1), a ≠ p2 → ¬ D a s2 = true) → p1 ≠ p2 ∧ D p2 p1 = true := by
      intro s1 s1m s2 s2m n12 p1 p2 p1m h1 h2
      have ne1 : ((L (k-1)).erase p1).Nonempty := by
        rw [← card_pos, card_erase_of_mem p1m, hA]; omega
      obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans AV)) ne1
        ((card_le_card (erase_subset _ _)).trans (hA.le.trans rq))
      obtain ⟨ap1, aA⟩ := mem_erase.mp am
      obtain ⟨ap, az⟩ := forced_heads narrow (Tsub s1m) (quotaA a aA) (keepA a aA) ha
        (h1 a aA ap1)
      have as2 := az s2 (Tsub s2m) n12.symm
      have e : a = p2 := by
        by_contra h'; exact h2 a aA h' as2
      subst e
      exact ⟨fun h' => ap1 h'.symm, ap⟩
    obtain ⟨-, a1⟩ := half s sm s' sm' ne.symm p p' pm
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
    obtain ⟨-, a2⟩ := half s' sm' s sm ne p' p pm'
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
    exact free p (1+1) (by omega) (by omega)
      (.step (sub _ pm') a2 (.step (sub _ pm) a1 (.refl p)))
  · -- a unique sink `s`: some `t ∈ T` has `t → s`; `Q = {p, p₂}`, `P = {p}`
    push Not at two
    have Ene : (T.erase s).Nonempty := by
      rw [← card_pos, card_erase_of_mem sm]; omega
    obtain ⟨t, tm, ts⟩ := exists_sink (Tfree.mono_set (erase_subset _ _)) Ene
      ((card_le_card (erase_subset _ _)).trans Tq)
    obtain ⟨tne, tT⟩ := mem_erase.mp tm
    obtain ⟨z, zT, tz⟩ := two t tT tne
    have zs : z = s := by
      by_contra hz
      exact ts z (mem_erase.mpr ⟨hz, zT⟩) tz
    rw [zs] at tz
    have Qsub : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)) ⊆ L (k-1) := filter_subset _ _
    have Qc : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)).card ≤ 2 := by
      refine (card_le_card (?_ : _ ⊆ ({p, p₂} : Finset ℕ))).trans card_le_two
      intro c cm
      rcases (mem_filter.mp cm).2 with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    refine block_sink2 free AV hA rq quotaA keepA (B := L k)
      (Q := (L (k-1)).filter (fun a => a = p ∨ a = p₂)) (P := {p}) Qsub (by omega) ?_ ?_
      (Tsub sm) (Tsub tT) tne.symm ?_
    · intro c cm
      rw [mem_singleton.mp cm]
      exact mem_filter.mpr ⟨pm, Or.inl rfl⟩
    · have : ((L (k-1)).filter (fun a => a = p ∨ a = p₂) \ {p}).card ≤ 1 := by
        refine (card_le_card (?_ : _ ⊆ ({p₂} : Finset ℕ))).trans (card_singleton _).le
        intro c cm
        obtain ⟨cQ, cp⟩ := mem_sdiff.mp cm
        rcases (mem_filter.mp cQ).2 with rfl | rfl
        · exact absurd (mem_singleton_self _) cp
        · exact mem_singleton_self _
      omega
    · intro a am
      obtain ⟨aA, aQ⟩ := mem_sdiff.mp am
      have ap : a ≠ p := fun e => aQ (mem_filter.mpr ⟨aA, Or.inl e⟩)
      have ap2 : a ≠ p₂ := fun e => aQ (mem_filter.mpr ⟨aA, Or.inr e⟩)
      obtain ⟨r2, r3'⟩ := reach a aA ap
      refine ⟨noS s y sV yV sy a r2,
        noT s y sV yV sy a (r3' ap2) t (sub k (Tsub tT)) tz, ?_⟩
      intro c cm
      have e : c = p := mem_singleton.mp cm
      rw [e]
      exact noT s y sV yV sy a (r3' ap2) p (sub _ pm) ps

/-- **CV via closed tail sets, forward-closed prefix, `r ≤ q`.** -/
theorem cv_closed_k {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) →
      ∑ a ∈ L (k - 1), (outN D V a ∩ T).card + 1 ≤ r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  let P : Finset ℕ → Prop := fun T => (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) ∧
    (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T))
  have hne : ((L k).powerset.filter P).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩⟩
  obtain ⟨T, Tm, Tmax⟩ := exists_max_image ((L k).powerset.filter P) Finset.card hne
  obtain ⟨Tp, TP⟩ := mem_filter.mp Tm
  have Tsub : T ⊆ L k := mem_powerset.mp Tp
  have Bsub : L k \ T ⊆ L k := sdiff_subset
  have H2 : ∀ z ∈ L k \ T, ∃ y ∈ outN D V z, y ∈ L (k-1) ∪ (L k \ T) := by
    intro z zm
    obtain ⟨zk, zT⟩ := mem_sdiff.mp zm
    by_contra h
    push Not at h
    have PT' : P (insert z T) := by
      refine ⟨?_, ?_⟩
      · intro t tm
        rcases mem_insert.mp tm with rfl | tm
        · exact hno t zk
        · exact TP.1 t tm
      · intro t tm y ym yW
        rcases mem_union.mp yW with h1 | h1
        · rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_left _ h1)
          · exact TP.2 t tm y ym (mem_union_left _ h1)
        · obtain ⟨yk, yzT⟩ := mem_sdiff.mp h1
          have yT : y ∉ T := fun h' => yzT (mem_insert_of_mem h')
          rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
          · exact TP.2 t tm y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
    have := Tmax (insert z T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zk Tsub), PT'⟩)
    rw [card_insert_of_notMem zT] at this
    omega
  have hdef := H1 T Tsub TP.1 TP.2
  have degA : ∀ a ∈ L (k-1),
      r ≤ (outN D (L (k-1) ∪ (L k \ T)) a).card + (outN D V a ∩ T).card := by
    intro a am
    have ka := keep (k-1) (by omega) (by omega) a am
    rw [show k - 1 + 1 = k by omega] at ka
    have sp : outN D V a ⊆ outN D (L (k-1) ∪ (L k \ T)) a ∪ (outN D V a ∩ T) := by
      intro y ym
      by_cases yT : y ∈ T
      · exact mem_union_right _ (mem_inter.mpr ⟨ym, yT⟩)
      · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
        rcases mem_union.mp (ka ym) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yT⟩)
    exact (quota (k-1) (by omega) (by omega) a am).trans
      ((card_le_card sp).trans (card_union_le _ _))
  have disj' : Disjoint (L (k-1)) (L k \ T) := disjoint_of_subset_right Bsub disj
  have Wsub : L (k-1) ∪ (L k \ T) ⊆ V := union_subset (sub _) (Bsub.trans (sub _))
  have degB : ∀ z ∈ L k \ T, (outN D (L (k-1) ∪ (L k \ T)) z).Nonempty := by
    intro z zm
    obtain ⟨y, ym, yW⟩ := H2 z zm
    exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine local_cv disj' (free.mono_set Wsub) r3 rq (size (k-1) (by omega) (by omega))
      ((card_le_card Bsub).trans narrow) ?_ degB
    intro a am
    have := degA a am
    simpa using this
  · have hB : (L k \ T).card + 1 ≤ q := by
      have := card_sdiff_add_card_eq_card Tsub
      have := card_pos.mpr hTne
      omega
    exact local_cvb disj' (free.mono_set Wsub) (size (k-1) (by omega) (by omega)) hB
      (fun a => (outN D V a ∩ T).card) hdef degA degB

/-- **CV, small closed sets, forward-closed prefix, `r ≤ q`, `k + 1 ≤ q`.** -/
theorem cv_s1_k {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kq : k + 1 ≤ q)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) → T.card ≤ 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  refine cv_closed_k L free sub r3 rq k2 size narrow disj quota keep ?_
  intro T Tsub Tnc Tcl
  rcases Finset.card_le_one_iff_subset_singleton.mp (Tsmall T Tsub Tnc Tcl) with ⟨t, hTt⟩
  rcases (subset_singleton_iff.mp hTt) with hT | hT
  · subst hT; simp; omega
  · subst hT
    have tk := Tsub (mem_singleton_self t)
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc t (mem_singleton_self t))
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl t tk y ym
    have yW := Tcl t (mem_singleton_self t) y ym
    have jlow : j + 2 ≤ k := by
      by_contra h
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · have : y ≠ t := by
          rintro rfl
          exact free y 1 le_rfl (by omega) (.step (mem_outN.mp ym).1 (mem_outN.mp ym).2 (.refl y))
        exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, by simpa using this⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨a0, a0m, n, hn, w⟩ : ∃ a0 ∈ L (k-1), ∃ n, n + 2 ≤ q ∧ Walk D V y a0 n := by
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · have := walk_zero (depth 0 (by omega) y yj)
        subst this
        obtain ⟨a0, a0m⟩ := card_pos.mp (by rw [size (k-1) (by omega) (by omega)]; omega :
          0 < (L (k-1)).card)
        exact ⟨a0, a0m, k-1, by omega, depth (k-1) (by omega) a0 a0m⟩
      · obtain ⟨a0, a0m, w⟩ := forward_walk L free (by omega) (by omega) size quota keep jpos (k-1-j)
          (by omega) y yj
        rw [show j + (k - 1 - j) = k - 1 by omega] at a0m
        exact ⟨a0, a0m, k-1-j, by omega, w⟩
    have na0 : ¬ D a0 t = true := fun h =>
      deep_rigid free (sub k tk) (mem_outN.mp ym).1 h (mem_outN.mp ym).2 ⟨n, hn, w⟩
    have f1 : ∀ a ∈ (L (k-1)).erase a0, (outN D V a ∩ {t}).card ≤ 1 :=
      fun a _ => (card_le_card inter_subset_right).trans (card_singleton t).le
    have f0 : (outN D V a0 ∩ {t}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z zm
      obtain ⟨zo, zt⟩ := mem_inter.mp zm
      rw [mem_singleton.mp zt] at zo
      exact na0 (mem_outN.mp zo).2
    rw [← sum_erase_add _ _ a0m, f0]
    have := sum_le_card_nsmul _ _ _ f1
    rw [smul_eq_mul, mul_one, card_erase_of_mem a0m, size (k-1) (by omega) (by omega)] at this
    omega

/-- **CV on the diagonal.** Forward-closed flat `L 1 … L (k-1)` (no back arcs), `3 ≤ r ≤ q`,
`2 ≤ k`, `k + 1 ≤ r`, `|L k| ≤ r`, `L (k-1)`, `L k` disjoint, BFS predecessors on `L k`:
some `z ∈ L k` is clean. In particular at `q = r`. -/
theorem cv_diag {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) :=
  cv_s1_k L free sub r3 rq k2 (by omega) depth size (by omega) disj quota keep step
    (fun T Tsub Tnc Tcl =>
      tsmall_diag L free sub r3 rq k2 kr depth size narrow quota keep step pred T Tsub Tnc Tcl)

/-- A rank that is also injective on `W`. -/
theorem exists_rank_inj {D : CH.Digraph} {q : ℕ} : ∀ (W : Finset ℕ), QFree D W q → W.card ≤ q →
    ∃ h : ℕ → ℕ, (∀ x ∈ W, ∀ w ∈ W, D x w = true → h x < h w) ∧
      ∀ x ∈ W, ∀ w ∈ W, h x = h w → x = w := by
  classical
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro free small
    rcases W.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp, by simp⟩
    obtain ⟨s, sm, stop⟩ := exists_sink free ne small
    obtain ⟨h', hh', inj'⟩ := ih (W.erase s) (erase_ssubset sm)
      (free.mono_set (erase_subset _ _)) ((card_le_card (erase_subset _ _)).trans small)
    refine ⟨fun x => if x = s then (W.erase s).sup h' + 1 else h' x, ?_, ?_⟩
    · intro x xm w wm arc
      have xs : x ≠ s := by rintro rfl; exact stop w wm arc
      by_cases ws : w = s
      · simp only [xs, ws, ite_true, ite_false]
        have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
        omega
      · simp only [xs, ws, ite_false]
        exact hh' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) arc
    · intro x xm w wm e
      by_cases xs : x = s
      · by_cases ws : w = s
        · rw [xs, ws]
        · simp only [xs, ws, ite_true, ite_false] at e
          have := le_sup (f := h') (mem_erase.mpr ⟨ws, wm⟩)
          omega
      · by_cases ws : w = s
        · simp only [xs, ws, ite_true, ite_false] at e
          have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
          omega
        · simp only [xs, ws, ite_false] at e
          exact inj' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) e

section Top

variable {D : CH.Digraph} {V : Finset ℕ} {r : ℕ} {Y A : Finset ℕ} {h0 : ℕ → ℕ}

theorem Y_in_pos (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v a : ℕ} (vm : v ∈ Y) (aA : a ∈ A) (nd : ¬ D v a = true) :
    1 ≤ (outN D V v ∩ Y).card := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ A.erase a := by
    intro z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl; exact nd (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have c2 := card_le_card s2
  rw [card_erase_of_mem aA, hA] at c2
  have := qY v vm
  have := card_pos.mpr ⟨a, aA⟩
  omega

theorem Y_fan (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v s : ℕ} (vm : v ∈ Y) (sA : s ∈ A) (nd : ¬ D v s = true)
    (one : (outN D V v ∩ Y).card ≤ 1) : ∀ a ∈ A, a ≠ s → D v a = true := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ A.erase s := by
    intro z zm
    refine mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩
    rintro rfl; exact nd (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have := qY v vm
  have eq : outN D V v ∩ A = A.erase s := by
    refine eq_of_subset_of_card_le s2 ?_
    rw [card_erase_of_mem sA, hA]; omega
  intro a aA as
  have : a ∈ A.erase s := mem_erase.mpr ⟨as, aA⟩
  rw [← eq] at this
  exact (mem_outN.mp (mem_inter.mp this).1).2

theorem Y_fan0 (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v : ℕ} (vm : v ∈ Y) (zero : (outN D V v ∩ Y).card = 0) :
    ∀ a ∈ A, D v a = true := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have := qY v vm
  have eq : outN D V v ∩ A = A :=
    eq_of_subset_of_card_le inter_subset_right (by rw [hA]; omega)
  intro a aA
  rw [← eq] at aA
  exact (mem_outN.mp (mem_inter.mp aA).1).2

theorem Y_in_le (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {v : ℕ} (vm : v ∈ Y) :
    (outN D V v ∩ Y).card ≤ (above h0 Y v).card := by
  apply card_le_card
  intro w wm
  obtain ⟨wo, wl⟩ := mem_inter.mp wm
  exact mem_filter.mpr ⟨wl, hr v vm w wl (mem_outN.mp wo).2⟩

theorem Y_descend (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {v x n : ℕ}
    (vm : v ∈ Y) (nv : Near D V x n v) (ne : (outN D V v ∩ Y).Nonempty) :
    ∃ v' ∈ Y, Near D V x (n+1) v' ∧ D v v' = true ∧
      (above h0 Y v').card + (outN D V v ∩ Y).card ≤ (above h0 Y v).card := by
  obtain ⟨w, wm, le⟩ := exists_head h0 (X := Y) (x := v) inter_subset_right ne
    (fun w wm => hr v vm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2)
  exact ⟨w, (mem_inter.mp wm).2, nv.next (mem_inter.mp wm).1,
    (mem_outN.mp (mem_inter.mp wm).1).2, le⟩

/-- The chain law. -/
theorem Y_chain (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) {x a N : ℕ}
    (aA : a ∈ A) (nop : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 1 ≤ N → ¬ D v a = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 1 = N →
      (outN D V v ∩ Y).card + c ≤ (above h0 Y v).card := by
  intro c
  induction c with
  | zero => intro v vm n nv hn; have := Y_in_le hr (V := V) vm; omega
  | succ c ih =>
    intro v vm n nv hn
    have i1 := Y_in_pos hY qY hA vm aA (nop v vm n nv (by omega))
    obtain ⟨v', vm', nv', -, le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    have i2 := Y_in_pos hY qY hA vm' aA (nop v' vm' (n+1) nv' (by omega))
    have := ih v' vm' (n+1) nv' (by omega)
    omega

/-- Everything ranked at or above a tight vertex points to all of `A \ {s}`. -/
theorem Y_upfan (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w)
    (inj : ∀ x ∈ Y, ∀ w ∈ Y, h0 x = h0 w → x = w) {x s : ℕ} (sA : s ∈ A)
    (nop : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 2 ≤ r → ¬ D v s = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 2 = r → (above h0 Y v).card ≤ c + 1 →
      ∀ y ∈ Y, h0 v ≤ h0 y → ∀ a ∈ A, a ≠ s → D y a = true := by
  classical
  have nop' : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 1 ≤ r - 1 → ¬ D v s = true :=
    fun v vm n nv hn => nop v vm n nv (by omega)
  have chain := Y_chain hY qY hA hr sA nop'
  intro c
  induction c with
  | zero =>
    intro v vm n nv hn hab y ym hy a aA as
    have ns := nop v vm n nv (by omega)
    have i1 := Y_in_pos hY qY hA vm sA ns
    have il := Y_in_le hr (V := V) vm
    by_cases hyv : h0 y = h0 v
    · obtain rfl := inj y ym v vm hyv
      exact Y_fan hY qY hA ym sA ns (by omega) a aA as
    · obtain ⟨v', vm', nv', vv', le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
      have yab : y ∈ above h0 Y v := mem_filter.mpr ⟨ym, by omega⟩
      have v'ab : v' ∈ above h0 Y v := mem_filter.mpr ⟨vm', hr v vm v' vm' vv'⟩
      obtain rfl := Finset.card_le_one.mp hab y yab v' v'ab
      have := Y_in_le hr (V := V) vm'
      exact Y_fan0 hY qY hA vm' (by omega) a aA
  | succ c ih =>
    intro v vm n nv hn hab y ym hy a aA as
    have ns := nop v vm n nv (by omega)
    have i1 := Y_in_pos hY qY hA vm sA ns
    have ch := chain (c+1) v vm n nv (by omega)
    by_cases hyv : h0 y = h0 v
    · obtain rfl := inj y ym v vm hyv
      exact Y_fan hY qY hA ym sA ns (by omega) a aA as
    obtain ⟨v', vm', nv', vv', le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    have i2 := Y_in_pos hY qY hA vm' sA (nop v' vm' (n+1) nv' (by omega))
    have ch' := chain c v' vm' (n+1) nv' (by omega)
    by_cases hv' : h0 v' ≤ h0 y
    · exact ih v' vm' (n+1) nv' (by omega) (by omega) y ym hv' a aA as
    · exfalso
      have vv := hr v vm v' vm' vv'
      have sub1 : insert v' (above h0 Y v') ⊆ above h0 Y v := by
        intro z zm
        rcases mem_insert.mp zm with rfl | zm
        · exact mem_filter.mpr ⟨vm', vv⟩
        · obtain ⟨zY, zl⟩ := mem_filter.mp zm
          exact mem_filter.mpr ⟨zY, by omega⟩
      have nin : v' ∉ above h0 Y v' := fun h => by have := (mem_filter.mp h).2; omega
      have eq := eq_of_subset_of_card_le sub1 (by rw [card_insert_of_notMem nin]; omega)
      have yab : y ∈ above h0 Y v := mem_filter.mpr ⟨ym, by omega⟩
      rw [← eq] at yab
      rcases mem_insert.mp yab with rfl | yab
      · omega
      · have := (mem_filter.mp yab).2; omega

end Top

/-- **Climb.** Flat forward-closed block `L j … L (k-1)` with a prescribed rank `h0` on
`L (k-2)`: the FL invariant (slack `0`) at `L (k-2)`. -/
theorem climb {D : CH.Digraph} {V : Finset ℕ} {q r k j : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r1 : 1 ≤ r) (rq : r ≤ q) (jk : j + 2 ≤ k)
    (size : ∀ i, j ≤ i → i ≤ k - 1 → (L i).card = r)
    (quota : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keep : ∀ i, j ≤ i → i < k - 1 → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (h0 : ℕ → ℕ) (hr : ∀ x ∈ L (k - 2), ∀ w ∈ L (k - 2), D x w = true → h0 x < h0 w)
    {x : ℕ} (xm : x ∈ L j) :
    (∃ v ∈ L (k-2), Near D V x (k-2-j) v ∧ (above h0 (L (k-2)) v).card + (k-1-j) ≤ r) ∨
    (∃ v ∈ L (k-2), Near D V x (k-1-j) v ∧ (above h0 (L (k-2)) v).card = 0) := by
  classical
  set t := k - 1 - j with ht
  have t1 : 1 ≤ t := by omega
  have ranks : ∀ l, ∃ h : ℕ → ℕ, l < t →
      ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h a < h w := by
    intro l
    by_cases hl : l < t
    · obtain ⟨h, hh⟩ := exists_rank (L (j + l)) (free.mono_set (sub _))
        (by rw [size (j+l) (by omega) (by omega)]; exact rq)
      exact ⟨h, fun _ => hh⟩
    · exact ⟨fun _ => 0, fun hl' => absurd hl' hl⟩
  choose h1 hh using ranks
  have Lk2 : j + (t - 1) = k - 2 := by omega
  let h : ℕ → ℕ → ℕ := Function.update h1 (t-1) h0
  have e0 : h (t-1) = h0 := Function.update_self _ _ _
  have hh' : ∀ l, l < t → ∀ a ∈ L (j + l), ∀ w ∈ L (j + l), D a w = true → h l a < h l w := by
    intro l hl a am w wm arc
    by_cases e : l = t - 1
    · subst e
      rw [e0]
      rw [Lk2] at am wm
      exact hr a am w wm arc
    · have : h l = h1 l := Function.update_of_ne e _ _
      rw [this]
      exact hh l hl a am w wm arc
  have F : Flat D V (fun l => L (j + l)) h r t (fun _ => 0) (fun _ => 0) := by
    refine ⟨fun i hi => ?_, fun i hi a am w wm arc => hh' i hi a am w wm arc,
      fun i hi v vm => ?_, fun i hi v vm => ?_⟩
    · show (L (j + i)).card ≤ r + 0
      rw [size (j+i) (by omega) (by omega)]; omega
    · show r ≤ _ + 0
      have := quota (j+i) (by omega) (by omega) v vm
      omega
    · show outN D V v ⊆ L (j + i) ∪ L (j + (i + 1))
      rw [show j + (i + 1) = j + i + 1 by omega]
      exact keep (j+i) (by omega) (by omega) v vm
  have inv : ∀ i, i < t → Good D V (fun l => L (j + l)) h r x i 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inr (Or.inl ⟨x, by simpa using xm, ⟨0, le_rfl, .refl x⟩, ?_⟩)
      have := above_card_lt (h := h 0) (X := L (j + 0)) (by simpa using xm)
      rw [size (j+0) (by omega) (by omega)] at this
      omega
    | succ i ih =>
      intro hi
      exact (F.good_step (by omega) (ih (by omega))).mono (by simp)
  rcases inv (t-1) (by omega) with g | ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · exact absurd g (by omega)
  · left
    have vm' : v ∈ L (j + (t-1)) := vm
    have cv' : (above (h (t-1)) (L (j + (t-1))) v).card + (t-1) + 1 ≤ r + 0 := cv
    rw [Lk2] at vm' cv'
    rw [e0] at cv'
    exact ⟨v, vm', nv.mono (by omega), by omega⟩
  · right
    have vm' : v ∈ L (j + (t-1)) := vm
    have cv' : (above (h (t-1)) (L (j + (t-1))) v).card ≤ 0 := cv
    rw [Lk2] at vm' cv'
    rw [e0] at cv'
    exact ⟨v, vm', nv.mono (by omega), by omega⟩

/-- Reach invariant at a layer `X` with rank `h`: a vertex reached within `d` with at most
`r - d - 2` vertices above it, or all of `X` reached within `d + 1`. -/
def RInv (D : CH.Digraph) (V : Finset ℕ) (r y : ℕ) (X : Finset ℕ) (h : ℕ → ℕ) (d : ℕ) : Prop :=
  (∃ x ∈ X, Near D V y d x ∧ (above h X x).card + d + 2 ≤ r) ∨ (∀ z ∈ X, Near D V y (d+1) z)

/-- A vertex with no head in `X`, at least `r` heads, all in `X ∪ X'`, `|X'| ≤ r`: it points to
all of `X'`. -/
theorem all_next {D : CH.Digraph} {V X X' : Finset ℕ} {r v : ℕ}
    (hv : outN D V v ⊆ X ∪ X') (qv : r ≤ (outN D V v).card) (hX' : X'.card ≤ r)
    (zero : ∀ w ∈ X, ¬ D v w = true) : ∀ z ∈ X', D v z = true := by
  classical
  have s1 : outN D V v ⊆ X' := by
    intro z zm
    rcases mem_union.mp (hv zm) with h | h
    · exact absurd (mem_outN.mp zm).2 (zero z h)
    · exact h
  have eq := eq_of_subset_of_card_le s1 (hX'.trans qv)
  intro z zm
  rw [← eq] at zm
  exact (mem_outN.mp zm).2

/-- The top of a rank has no head in its set. -/
theorem top_sink {D : CH.Digraph} {X : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) (ne : X.Nonempty) :
    ∃ x0 ∈ X, ∀ w ∈ X, ¬ D x0 w = true := by
  obtain ⟨x0, xm, hx⟩ := exists_max_image X h ne
  exact ⟨x0, xm, fun w wm arc => by have := hr x0 xm w wm arc; have := hx w wm; omega⟩

/-- Descent along top in-layer heads reaches a vertex with no head in `X`. -/
theorem descend_sink {D : CH.Digraph} {V X : Finset ℕ} {h : ℕ → ℕ} {y : ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) :
    ∀ c, ∀ x ∈ X, ∀ n, Near D V y n x → (above h X x).card ≤ c →
      ∃ x0 ∈ X, Near D V y (n + c) x0 ∧ ∀ w ∈ X, ¬ D x0 w = true := by
  classical
  intro c
  induction c with
  | zero =>
    intro x xm n nx hc
    refine ⟨x, xm, nx, fun w wm arc => ?_⟩
    have : w ∈ above h X x := mem_filter.mpr ⟨wm, hr x xm w wm arc⟩
    have := card_pos.mpr ⟨w, this⟩
    omega
  | succ c ih =>
    intro x xm n nx hc
    by_cases hs : ∀ w ∈ X, ¬ D x w = true
    · exact ⟨x, xm, nx.mono (by omega), hs⟩
    push Not at hs
    obtain ⟨w, wm, arc⟩ := hs
    have ne : (outN D V x ∩ X).Nonempty := ⟨w, mem_inter.mpr ⟨mem_outN.mpr ⟨XV wm, arc⟩, wm⟩⟩
    obtain ⟨w', wm', le⟩ := exists_head h (X := X) (x := x) inter_subset_right ne
      (fun z zm => hr x xm z (mem_inter.mp zm).2 (mem_outN.mp (mem_inter.mp zm).1).2)
    have pos := card_pos.mpr ne
    obtain ⟨x0, x0m, n0, s0⟩ := ih w' (mem_inter.mp wm').2 (n+1)
      (nx.next (mem_inter.mp wm').1) (by omega)
    exact ⟨x0, x0m, n0.mono (by omega), s0⟩

/-- Forward step of the reach invariant. -/
theorem rinv_fwd {D : CH.Digraph} {V X X' : Finset ℕ} {r y d : ℕ} {h h' : ℕ → ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w)
    (ne : X.Nonempty) (hX' : X'.card ≤ r) (X'V : X' ⊆ V)
    (fwd : ∀ v ∈ X, r ≤ (outN D V v).card ∧ outN D V v ⊆ X ∪ X')
    (g : RInv D V r y X h d) : RInv D V r y X' h' (d+1) := by
  classical
  have allz : ∀ x0 ∈ X, ∀ n, Near D V y n x0 → (∀ w ∈ X, ¬ D x0 w = true) →
      ∀ z ∈ X', Near D V y (n+1) z := by
    intro x0 x0m n n0 s0 z zm
    have all := all_next (fwd x0 x0m).2 (fwd x0 x0m).1 hX' s0
    exact n0.next (mem_outN.mpr ⟨X'V zm, all z zm⟩)
  rcases g with ⟨x, xm, nx, cx⟩ | full
  · have dle : (outN D V x ∩ X).card ≤ (above h X x).card := by
      apply card_le_card; intro w wm
      exact mem_filter.mpr ⟨(mem_inter.mp wm).2,
        hr x xm w (mem_inter.mp wm).2 (mem_outN.mp (mem_inter.mp wm).1).2⟩
    have sp : outN D V x ⊆ (outN D V x ∩ X) ∪ (outN D V x ∩ X') := by
      intro z zm
      rcases mem_union.mp ((fwd x xm).2 zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨zm, h1⟩)
    have c1 := (card_le_card sp).trans (card_union_le _ _)
    have q1 := (fwd x xm).1
    by_cases lt : (outN D V x ∩ X).card < (above h X x).card
    · left
      have ne' : (outN D V x ∩ X').Nonempty := card_pos.mp (by omega)
      obtain ⟨z, zm, le⟩ := exists_top h' (X := X') inter_subset_right ne'
      exact ⟨z, (mem_inter.mp zm).2, nx.next (mem_inter.mp zm).1, by omega⟩
    · right
      by_cases z0 : (outN D V x ∩ X).card = 0
      · have s0 : ∀ w ∈ X, ¬ D x w = true := by
          intro w wm arc
          have : w ∈ outN D V x ∩ X := mem_inter.mpr ⟨mem_outN.mpr ⟨XV wm, arc⟩, wm⟩
          rw [card_eq_zero] at z0; rw [z0] at this; simp at this
        intro z zm
        exact (allz x xm d nx s0 z zm).mono (by omega)
      · obtain ⟨w', wm', le⟩ := exists_head h (X := X) (H := outN D V x ∩ X) (x := x) inter_subset_right
          (card_pos.mp (by omega))
          (fun z zm => hr x xm z (mem_inter.mp zm).2 (mem_outN.mp (mem_inter.mp zm).1).2)
        have s0 : ∀ w ∈ X, ¬ D w' w = true := by
          intro w wm arc
          have : w ∈ above h X w' := mem_filter.mpr ⟨wm, hr w' (mem_inter.mp wm').2 w wm arc⟩
          have := card_pos.mpr ⟨w, this⟩
          omega
        exact allz w' (mem_inter.mp wm').2 (d+1) (nx.next (mem_inter.mp wm').1) s0
  · right
    obtain ⟨x0, x0m, s0⟩ := top_sink hr ne
    exact allz x0 x0m (d+1) (full x0 x0m) s0

/-- Fan step of the reach invariant: every vertex of `X` points to all of `X'`. -/
theorem rinv_fan {D : CH.Digraph} {V X X' : Finset ℕ} {r y d : ℕ} {h h' : ℕ → ℕ}
    (X'V : X' ⊆ V) (ne : X.Nonempty) (fan : ∀ v ∈ X, ∀ z ∈ X', D v z = true)
    (g : RInv D V r y X h d) : RInv D V r y X' h' (d+1) := by
  right
  intro z zm
  rcases g with ⟨x, xm, nx, -⟩ | full
  · exact (nx.next (mem_outN.mpr ⟨X'V zm, fan x xm z zm⟩)).mono (by omega)
  · obtain ⟨x, xm⟩ := ne
    exact (full x xm).next (mem_outN.mpr ⟨X'V zm, fan x xm z zm⟩)

/-- From the reach invariant, a vertex of `X` with no head in `X`, reached within `r - 2`. -/
theorem rinv_sink {D : CH.Digraph} {V X : Finset ℕ} {r y d : ℕ} {h : ℕ → ℕ}
    (XV : X ⊆ V) (hr : ∀ x ∈ X, ∀ w ∈ X, D x w = true → h x < h w) (ne : X.Nonempty)
    (hd : d + 1 ≤ r - 2) (g : RInv D V r y X h d) :
    ∃ x0 ∈ X, Near D V y (r-2) x0 ∧ ∀ w ∈ X, ¬ D x0 w = true := by
  rcases g with ⟨x, xm, nx, cx⟩ | full
  · obtain ⟨x0, x0m, n0, s0⟩ := descend_sink XV hr _ x xm d nx le_rfl
    exact ⟨x0, x0m, n0.mono (by omega), s0⟩
  · obtain ⟨x0, x0m, s0⟩ := top_sink hr ne
    exact ⟨x0, x0m, (full x0 x0m).mono (by omega), s0⟩

/-- **Reach up.** Layers `M a … M m`, each step either forward (out-degree `≥ r`, heads in the
layer and the next, next layer of size `≤ r`) or a full fan. From the reach invariant at `M a`
with offset `d0`, `m - a + d0 + 1 ≤ r - 2`: a vertex of `M m` with no head in `M m`, reached
within `r - 2`. -/
theorem reach_up {D : CH.Digraph} {V : Finset ℕ} {r y : ℕ} (M : ℕ → Finset ℕ) (h : ℕ → ℕ → ℕ)
    (a m d0 : ℕ) (am : a ≤ m) (MV : ∀ l, M l ⊆ V)
    (rank : ∀ l, a ≤ l → l ≤ m → ∀ x ∈ M l, ∀ w ∈ M l, D x w = true → h l x < h l w)
    (ne : ∀ l, a ≤ l → l ≤ m → (M l).Nonempty)
    (sz : ∀ l, a < l → l ≤ m → (M l).card ≤ r)
    (stp : ∀ l, a ≤ l → l < m →
      (∀ v ∈ M l, r ≤ (outN D V v).card ∧ outN D V v ⊆ M l ∪ M (l + 1)) ∨
      (∀ v ∈ M l, ∀ z ∈ M (l + 1), D v z = true))
    (start : RInv D V r y (M a) (h a) d0) (fin : m - a + d0 + 1 ≤ r - 2) :
    ∃ x0 ∈ M m, Near D V y (r-2) x0 ∧ ∀ w ∈ M m, ¬ D x0 w = true := by
  have inv : ∀ t, a + t ≤ m → RInv D V r y (M (a+t)) (h (a+t)) (d0 + t) := by
    intro t
    induction t with
    | zero => intro _; simpa using start
    | succ t ih =>
      intro ht
      have g := ih (by omega)
      rw [show a + (t+1) = a + t + 1 by omega, show d0 + (t+1) = d0 + t + 1 by omega]
      rcases stp (a+t) (by omega) (by omega) with fwd | fan
      · exact rinv_fwd (MV _) (rank (a+t) (by omega) (by omega)) (ne _ (by omega) (by omega))
          (sz _ (by omega) (by omega)) (MV _) fwd g
      · exact rinv_fan (MV _) (ne _ (by omega) (by omega)) fan g
  have g := inv (m - a) (by omega)
  rw [show a + (m - a) = m by omega] at g
  exact rinv_sink (MV m) (rank m am le_rfl) (ne m am le_rfl) (by omega) g

/-- The diagonal hypotheses with no forward-closed (`keep`) assumption. -/
structure DiagH (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  rq : r ≤ q
  kr : k + 1 ≤ r
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  size : ∀ i, 1 ≤ i → i < k → (L i).card = r
  quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j

/-- `v` is a non-tail of layer `i`: all its heads lie in `L i ∪ L (i+1)`. -/
def NT (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (i v : ℕ) : Prop :=
  outN D V v ⊆ L i ∪ L (i+1)

/-- **Tail facts** for a tail `s` of `L i`: `i ≥ 2`, `L (i-1)` has no tail, every vertex of
`L (i-1)` points to every vertex of `L i \ {s}`, `s` is the only tail of `L i`, no vertex of
`L i` points to `s`, and `s` has a head in `L (i-1)`. -/
def TF (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (i s : ℕ) : Prop :=
  2 ≤ i ∧ (∀ v ∈ L (i-1), NT D V L (i-1) v) ∧
  (∀ v ∈ L (i-1), ∀ a ∈ L i, a ≠ s → D v a = true) ∧
  (∀ a ∈ L i, a ≠ s → NT D V L i a) ∧
  (∀ a ∈ L i, a ≠ s → ¬ D a s = true) ∧
  (∃ w ∈ L (i-1), D s w = true)

/-- Two forbidden heads force two in-layer heads. -/
theorem Y_in_pos2 {D : CH.Digraph} {V Y A : Finset ℕ} {r : ℕ}
    (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) {v a0 a1 : ℕ} (vm : v ∈ Y) (a0A : a0 ∈ A) (a1A : a1 ∈ A) (ne : a0 ≠ a1)
    (n0 : ¬ D v a0 = true) (n1 : ¬ D v a1 = true) (r2 : 2 ≤ r) :
    2 ≤ (outN D V v ∩ Y).card := by
  classical
  have sp : outN D V v ⊆ (outN D V v ∩ Y) ∪ (outN D V v ∩ A) := by
    intro z zm
    rcases mem_union.mp (hY v vm zm) with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨zm, h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨zm, h⟩)
  have s2 : outN D V v ∩ A ⊆ (A.erase a0).erase a1 := by
    intro z zm
    refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, (mem_inter.mp zm).2⟩⟩
    · rintro rfl; exact n1 (mem_outN.mp (mem_inter.mp zm).1).2
    · rintro rfl; exact n0 (mem_outN.mp (mem_inter.mp zm).1).2
  have c1 := (card_le_card sp).trans (card_union_le _ _)
  have c2 := card_le_card s2
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, a1A⟩), card_erase_of_mem a0A, hA] at c2
  have := qY v vm
  omega

/-- **Two-target chain.** If vertices reached within `n` miss `a0` while `n + 3 ≤ r` and miss
`a1` while `n + 4 ≤ r`, then a vertex reached within `n` has at least `2c + 1` vertices above
it, `n + c + 3 = r`. -/
theorem Y_chain2 {D : CH.Digraph} {V Y A : Finset ℕ} {r : ℕ} {h0 : ℕ → ℕ}
    (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w) (r2 : 2 ≤ r)
    {x a0 a1 : ℕ} (a0A : a0 ∈ A) (a1A : a1 ∈ A) (ne : a0 ≠ a1)
    (nop0 : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 3 ≤ r → ¬ D v a0 = true)
    (nop1 : ∀ v ∈ Y, ∀ n, Near D V x n v → n + 4 ≤ r → ¬ D v a1 = true) :
    ∀ c, ∀ v ∈ Y, ∀ n, Near D V x n v → n + c + 3 = r → 2 * c + 1 ≤ (above h0 Y v).card := by
  intro c
  induction c with
  | zero =>
    intro v vm n nv hn
    have i1 := Y_in_pos hY qY hA vm a0A (nop0 v vm n nv (by omega))
    have := Y_in_le hr (V := V) vm
    omega
  | succ c ih =>
    intro v vm n nv hn
    have i2 := Y_in_pos2 hY qY hA vm a0A a1A ne (nop0 v vm n nv (by omega))
      (nop1 v vm n nv (by omega)) r2
    obtain ⟨v', vm', nv', -, le⟩ := Y_descend hr vm nv (card_pos.mp (by omega))
    have := ih v' vm' (n+1) nv' (by omega)
    omega

/-- **Full fan.** A vertex `w` of a layer `Y` of width `r` whose walks of length `n` (`n + 2 ≤ r`)
never end at a vertex pointing to `s ∈ A`: every vertex of `Y` points to all of `A \ {s}`. -/
theorem fan_full {D : CH.Digraph} {V Y A : Finset ℕ} {r : ℕ} {h0 : ℕ → ℕ}
    (hY : ∀ v ∈ Y, outN D V v ⊆ Y ∪ A) (qY : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hA : A.card = r) (hYc : Y.card = r) (hr : ∀ x ∈ Y, ∀ w ∈ Y, D x w = true → h0 x < h0 w)
    (inj : ∀ x ∈ Y, ∀ w ∈ Y, h0 x = h0 w → x = w) (r2 : 2 ≤ r) {w s : ℕ} (wm : w ∈ Y)
    (sA : s ∈ A) (nop : ∀ v ∈ Y, ∀ n, Near D V w n v → n + 2 ≤ r → ¬ D v s = true) :
    ∀ y ∈ Y, ∀ a ∈ A, a ≠ s → D y a = true := by
  classical
  have nop' : ∀ v ∈ Y, ∀ n, Near D V w n v → n + 1 ≤ r - 1 → ¬ D v s = true :=
    fun v vm n nv hn => nop v vm n nv (by omega)
  have ch := Y_chain hY qY hA hr sA nop' (r - 2) w wm 0 ⟨0, le_rfl, .refl w⟩ (by omega)
  have i1 := Y_in_pos hY qY hA wm sA (nop w wm 0 ⟨0, le_rfl, .refl w⟩ (by omega))
  have bot : ∀ y ∈ Y, h0 w ≤ h0 y := by
    intro y ym
    by_contra hlt
    push Not at hlt
    have yw : y ≠ w := by rintro rfl; omega
    have s1 : above h0 Y w ⊆ (Y.erase w).erase y := by
      intro z zm
      obtain ⟨zY, zl⟩ := mem_filter.mp zm
      refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, zY⟩⟩
      · rintro rfl; omega
      · rintro rfl; omega
    have := card_le_card s1
    rw [card_erase_of_mem (mem_erase.mpr ⟨yw, ym⟩), card_erase_of_mem wm, hYc] at this
    omega
  have hab : (above h0 Y w).card ≤ (r - 2) + 1 := by
    have := above_card_lt (h := h0) wm; omega
  intro y ym a aA as
  exact Y_upfan hY qY hA hr inj sA nop (r - 2) w wm 0 ⟨0, le_rfl, .refl w⟩ (by omega) hab
    y ym (bot y ym) a aA as

namespace DiagH

variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem back (H : DiagH D V L q r k u) {a y n : ℕ} (ay : y ∈ outN D V a)
    (w : Walk D V y a n) (hn : n + 1 ≤ q) : False :=
  H.free y (n+1) (by omega) hn (w.snoc (mem_outN.mp ay).1 (mem_outN.mp ay).2)

theorem back_near (H : DiagH D V L q r k u) {a y n : ℕ} (ay : y ∈ outN D V a)
    (nr : Near D V y n a) (hn : n + 1 ≤ q) : False := by
  obtain ⟨m, hm, w⟩ := nr; exact H.back ay w (by omega)

theorem noRoot (H : DiagH D V L q r k u) {i v y : ℕ} (_i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  exact H.back ym wk (by have := H.kr; have := H.rq; omega)

theorem tail_back (H : DiagH D V L q r k u) {i s : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k)
    (sm : s ∈ L i) (ns : ¬ NT D V L i s) :
    ∃ w ∈ outN D V s, ∃ j, 1 ≤ j ∧ j < i ∧ w ∈ L j := by
  obtain ⟨w, wo, wn⟩ := not_subset.mp ns
  obtain ⟨j, jle, wj⟩ := H.step i i1 ik s sm w wo
  refine ⟨w, wo, j, ?_, ?_, wj⟩
  · rcases Nat.eq_zero_or_pos j with h | h
    · exact absurd (h ▸ wj) (H.noRoot i1 ik sm wo)
    · exact h
  · by_contra hc
    rcases (show j = i ∨ j = i + 1 by omega) with h | h
    · exact wn (mem_union_left _ (h ▸ wj))
    · exact wn (mem_union_right _ (h ▸ wj))

/-- Forward walks through layers without tails. -/
theorem fwd (H : DiagH D V L q r k u) {j : ℕ} (j1 : 1 ≤ j) :
    ∀ d, j + d ≤ k - 1 → (∀ l, j ≤ l → l < j + d → ∀ v ∈ L l, NT D V L l v) →
      ∀ x ∈ L j, ∃ y ∈ L (j + d), Walk D V x y d := by
  classical
  intro d
  induction d with
  | zero => intro _ _ x xm; exact ⟨x, by simpa using xm, .refl x⟩
  | succ d ih =>
    intro hd nt x xm
    obtain ⟨y, ym, w⟩ := ih (by omega) (fun l a b => nt l a (by omega)) x xm
    have hy : ∃ z ∈ outN D V y, z ∈ L (j + d + 1) := by
      by_contra h
      push Not at h
      have sub : outN D V y ⊆ (L (j + d)).erase y := by
        intro z zm
        rcases mem_union.mp (nt (j+d) (by omega) (by omega) y ym zm) with h1 | h1
        · refine mem_erase.mpr ⟨?_, h1⟩
          rintro rfl
          exact H.free z 1 le_rfl (by have := H.r3; have := H.rq; omega)
            (.step (mem_outN.mp zm).1 (mem_outN.mp zm).2 (.refl z))
        · exact absurd h1 (h z zm)
      have := card_le_card sub
      rw [card_erase_of_mem ym, H.size (j+d) (by omega) (by omega)] at this
      have := H.quota (j+d) (by omega) (by omega) y ym
      have := H.r3
      omega
    obtain ⟨z, zm, zl⟩ := hy
    exact ⟨z, by simpa [Nat.add_assoc] using zl, w.snoc (mem_outN.mp zm).1 (mem_outN.mp zm).2⟩

/-- **Reach past a tailed layer.** If some layer in `[j, m]` has a tail and the tail facts hold up
to `m`, every `y ∈ L j` reaches every vertex of `L (m+1)` within `r - 1` (`|L (m+1)| ≤ r`). -/
theorem reach_next (H : DiagH D V L q r k u) {m j y : ℕ} (mk : m + 1 ≤ k)
    (IH : ∀ i, 1 ≤ i → i ≤ m → ∀ s ∈ L i, ¬ NT D V L i s → TF D V L i s)
    (j1 : 1 ≤ j) (jm : j ≤ m) (ym : y ∈ L j)
    (tl : ∃ i1, j ≤ i1 ∧ i1 ≤ m ∧ ∃ s1 ∈ L i1, ¬ NT D V L i1 s1)
    (hnext : (L (m + 1)).card ≤ r) :
    ∀ z ∈ L (m+1), Near D V y (r-1) z := by
  classical
  have r3 := H.r3; have kr := H.kr; have rq := H.rq
  have ex : ∃ i1, j ≤ i1 ∧ i1 ≤ m ∧ ∃ s1 ∈ L i1, ¬ NT D V L i1 s1 := tl
  obtain ⟨ji1, i1m, s1, s1m, ns1⟩ := Nat.find_spec ex
  have below : ∀ l, j ≤ l → l < Nat.find ex → ∀ v ∈ L l, NT D V L l v := by
    intro l jl li v vm
    by_contra hv
    exact Nat.find_min ex li ⟨jl, by omega, v, vm, hv⟩
  generalize hi1 : Nat.find ex = i1 at ji1 i1m s1m ns1 below
  obtain ⟨i12, -, fan1, uniq1, -, w1, w1m, sw1⟩ := IH i1 (by omega) i1m s1 s1m ns1
  -- the layers without their tail
  let M : ℕ → Finset ℕ := fun l => (L l).filter (fun v => NT D V L l v)
  have MV : ∀ l, M l ⊆ V := fun l => (filter_subset _ _).trans (H.sub l)
  have memM : ∀ l v, v ∈ M l ↔ v ∈ L l ∧ NT D V L l v := fun l v => mem_filter
  have szM : ∀ l, 1 ≤ l → l ≤ m → (M l).card ≤ r := fun l a b =>
    (card_le_card (filter_subset _ _)).trans (H.size l a (by omega)).le
  have neM : ∀ l, 1 ≤ l → l ≤ m → (M l).Nonempty := by
    intro l a b
    by_cases tl' : ∃ s ∈ L l, ¬ NT D V L l s
    · obtain ⟨s, sm, ns⟩ := tl'
      obtain ⟨-, -, -, un, -⟩ := IH l a b s sm ns
      have : ((L l).erase s).Nonempty := by
        rw [← card_pos, card_erase_of_mem sm, H.size l a (by omega)]; omega
      obtain ⟨v, vm⟩ := this
      exact ⟨v, (memM l v).mpr ⟨(mem_erase.mp vm).2,
        un v (mem_erase.mp vm).2 (mem_erase.mp vm).1⟩⟩
    · push Not at tl'
      obtain ⟨v, vm⟩ := card_pos.mp (by rw [H.size l a (by omega)]; omega : 0 < (L l).card)
      exact ⟨v, (memM l v).mpr ⟨vm, tl' v vm⟩⟩
  have ranks : ∀ l, ∃ g : ℕ → ℕ, 1 ≤ l → l ≤ m →
      ∀ x ∈ M l, ∀ w ∈ M l, D x w = true → g x < g w := by
    intro l
    by_cases hl : 1 ≤ l ∧ l ≤ m
    · obtain ⟨g, hg⟩ := exists_rank (M l) (H.free.mono_set (MV l))
        ((szM l hl.1 hl.2).trans rq)
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => 0, fun a b => absurd ⟨a, b⟩ hl⟩
  choose g hg using ranks
  have stp : ∀ l, i1 ≤ l → l < m →
      (∀ v ∈ M l, r ≤ (outN D V v).card ∧ outN D V v ⊆ M l ∪ M (l+1)) ∨
      (∀ v ∈ M l, ∀ z ∈ M (l+1), D v z = true) := by
    intro l il lm
    by_cases tn : ∃ s ∈ L (l+1), ¬ NT D V L (l+1) s
    · right
      obtain ⟨s, sm, ns⟩ := tn
      obtain ⟨-, -, fan, -, -, -⟩ := IH (l+1) (by omega) (by omega) s sm ns
      intro v vm z zm
      obtain ⟨vL, -⟩ := (memM l v).mp vm
      obtain ⟨zL, zN⟩ := (memM (l+1) z).mp zm
      refine fan v (by simpa using vL) z zL ?_
      rintro rfl; exact ns zN
    · left
      push Not at tn
      intro v vm
      obtain ⟨vL, vN⟩ := (memM l v).mp vm
      refine ⟨H.quota l (by omega) (by omega) v vL, ?_⟩
      intro y' ym'
      rcases mem_union.mp (vN ym') with h1 | h1
      · by_cases yN : NT D V L l y'
        · exact mem_union_left _ ((memM l y').mpr ⟨h1, yN⟩)
        · exfalso
          obtain ⟨-, -, -, -, noin, -⟩ := IH l (by omega) (by omega) y' h1 yN
          refine noin v vL ?_ (mem_outN.mp ym').2
          rintro rfl; exact yN vN
      · exact mem_union_right _ ((memM (l+1) y').mpr ⟨h1, tn y' h1⟩)
  have fanM : ∀ v ∈ L (i1 - 1), ∀ z ∈ M i1, D v z = true := by
    intro v vm z zm
    obtain ⟨zL, zN⟩ := (memM i1 z).mp zm
    exact fan1 v vm z zL (by rintro rfl; exact ns1 zN)
  have start : ∃ d0, RInv D V r y (M i1) (g i1) d0 ∧ m - i1 + d0 + 1 ≤ r - 2 := by
    rcases Nat.lt_or_ge j i1 with lt | ge
    · -- walk up to `L (i1 - 1)`, then fan
      obtain ⟨v, vm, wk⟩ := H.fwd j1 (i1 - 1 - j) (by omega)
        (fun l a b => below l a (by omega)) y ym
      rw [show j + (i1 - 1 - j) = i1 - 1 by omega] at vm
      refine ⟨i1 - 1 - j, Or.inr (fun z zm => ?_), by omega⟩
      exact ⟨i1 - 1 - j + 1, by omega, wk.snoc (MV i1 zm) (fanM v vm z zm)⟩
    · have ym' : y ∈ L i1 := by rwa [show i1 = j by omega]
      by_cases ys : y = s1
      · refine ⟨1, Or.inr (fun z zm => ?_), by omega⟩
        rw [ys]
        exact ⟨2, le_rfl, .step (H.sub _ w1m) sw1 (.step (MV i1 zm) (fanM w1 w1m z zm) (.refl z))⟩
      · have yM : y ∈ M i1 := (memM i1 y).mpr ⟨ym', uniq1 y ym' ys⟩
        have Msub : M i1 ⊆ (L i1).erase s1 := fun v vm =>
          mem_erase.mpr ⟨fun e => ns1 (e ▸ ((memM i1 v).mp vm).2), ((memM i1 v).mp vm).1⟩
        have c1 := card_le_card Msub
        rw [card_erase_of_mem s1m, H.size i1 (by omega) (by omega)] at c1
        have c2 := above_card_lt (h := g i1) yM
        refine ⟨0, Or.inl ⟨y, yM, ⟨0, le_rfl, .refl y⟩, by omega⟩, by omega⟩
  obtain ⟨d0, st, fin⟩ := start
  obtain ⟨x0, x0m, n0, s0⟩ := reach_up M g i1 m d0 i1m MV
    (fun l a b => hg l (by omega) b) (fun l a b => neM l (by omega) b)
    (fun l a b => szM l (by omega) b) stp st fin
  obtain ⟨x0L, x0N⟩ := (memM m x0).mp x0m
  have up : outN D V x0 ⊆ L (m+1) := by
    intro y' ym'
    rcases mem_union.mp (x0N ym') with h1 | h1
    · exfalso
      by_cases yN : NT D V L m y'
      · exact s0 y' ((memM m y').mpr ⟨h1, yN⟩) (mem_outN.mp ym').2
      · obtain ⟨-, -, -, -, noin, -⟩ := IH m (by omega) le_rfl y' h1 yN
        exact noin x0 x0L (by rintro rfl; exact yN x0N) (mem_outN.mp ym').2
    · exact h1
  have eq := eq_of_subset_of_card_le up
    (hnext.trans (H.quota m (by omega) (by omega) x0 x0L))
  intro z zm
  rw [← eq] at zm
  exact (n0.next zm).mono (by omega)

/-- **Back heads lie one layer down.** For a tail `s` of `L i` (tail facts below `i`), every back
head lies in `L (i-1)`, and the layers from it to `L (i-1)` have no tails. -/
theorem tail_core (H : DiagH D V L q r k u) {i s : ℕ} (ik : i < k)
    (IH : ∀ i', 1 ≤ i' → i' < i → ∀ s' ∈ L i', ¬ NT D V L i' s' → TF D V L i' s')
    (sm : s ∈ L i) {w j : ℕ} (wo : w ∈ outN D V s) (j1 : 1 ≤ j) (ji : j < i) (wj : w ∈ L j) :
    j + 1 = i ∧ ∀ l, j ≤ l → l < i → ∀ v ∈ L l, NT D V L l v := by
  classical
  have r3 := H.r3; have kr := H.kr; have rq := H.rq
  have farS : ∀ n, Near D V w n s → n + 1 ≤ q → False := fun n nr hn => H.back_near wo nr hn
  -- no tailed layer in `[j, i)`
  have A : ∀ l, j ≤ l → l < i → ∀ v ∈ L l, NT D V L l v := by
    intro l jl li v vm
    by_contra hv
    have := H.reach_next (m := i - 1) (by omega) (fun i' a b => IH i' a (by omega)) j1
      (by omega) wj ⟨l, jl, by omega, v, vm, hv⟩
      (le_of_eq (by rw [show i - 1 + 1 = i by omega]; exact H.size i (by omega) ik))
      s (by rwa [show i - 1 + 1 = i by omega])
    exact farS (r-1) this (by omega)
  refine ⟨?_, A⟩
  by_contra hji
  have i3 : j + 2 ≤ i := by omega
  have hY : ∀ v ∈ L (i-2), outN D V v ⊆ L (i-2) ∪ L (i-1) := by
    intro v vm
    have this : outN D V v ⊆ L (i-2) ∪ L (i-2+1) := A (i-2) (by omega) (by omega) v vm
    rwa [show i - 2 + 1 = i - 1 by omega] at this
  have qY : ∀ v ∈ L (i-2), r ≤ (outN D V v).card := H.quota (i-2) (by omega) (by omega)
  have hA : (L (i-1)).card = r := H.size (i-1) (by omega) (by omega)
  have hZ : (L i).card = r := H.size i (by omega) ik
  have AV := H.sub (i-1)
  have ntA : ∀ v ∈ L (i-1), NT D V L (i-1) v := A (i-1) (by omega) (by omega)
  -- the two top vertices of `L (i-1)`
  obtain ⟨a0, a0m, a0s⟩ := exists_sink (H.free.mono_set AV)
    (card_pos.mp (by rw [hA]; omega)) (by rw [hA]; exact rq)
  have a0s' : D a0 s = true := by
    have s1 : outN D V a0 ⊆ L i := by
      intro z zm
      rcases mem_union.mp (ntA a0 a0m zm) with h1 | h1
      · exact absurd (mem_outN.mp zm).2 (a0s z h1)
      · rwa [show i - 1 + 1 = i by omega] at h1
    have eq := eq_of_subset_of_card_le s1
      (by rw [hZ]; exact H.quota (i-1) (by omega) (by omega) a0 a0m)
    have : s ∈ outN D V a0 := by rw [eq]; exact sm
    exact (mem_outN.mp this).2
  obtain ⟨a1, a1m, a1s⟩ := exists_sink (H.free.mono_set ((erase_subset _ _).trans AV))
    (by rw [← card_pos, card_erase_of_mem a0m, hA]; omega)
    ((card_le_card (erase_subset _ _)).trans (by rw [hA]; exact rq))
  obtain ⟨a1ne, a1A⟩ := mem_erase.mp a1m
  have a1or : D a1 a0 = true ∨ D a1 s = true := by
    by_contra hc
    rw [not_or] at hc
    have s1 : outN D V a1 ⊆ (L i).erase s := by
      intro z zm
      rcases mem_union.mp (ntA a1 a1A zm) with h1 | h1
      · exfalso
        by_cases za : z = a0
        · exact hc.1 (za ▸ (mem_outN.mp zm).2)
        · exact a1s z (mem_erase.mpr ⟨za, h1⟩) (mem_outN.mp zm).2
      · refine mem_erase.mpr ⟨?_, by rwa [show i - 1 + 1 = i by omega] at h1⟩
        rintro rfl; exact hc.2 (mem_outN.mp zm).2
    have := card_le_card s1
    rw [card_erase_of_mem sm, hZ] at this
    have := H.quota (i-1) (by omega) (by omega) a1 a1A
    omega
  have sV := H.sub i sm
  have F0 : ∀ v ∈ L (i-2), ∀ n, Near D V w n v → n + 3 ≤ r → ¬ D v a0 = true := by
    intro v vm n nv hn va
    exact farS (n+1+1) ((nv.next (mem_outN.mpr ⟨AV a0m, va⟩)).next
      (mem_outN.mpr ⟨sV, a0s'⟩)) (by omega)
  have F1 : ∀ v ∈ L (i-2), ∀ n, Near D V w n v → n + 4 ≤ r → ¬ D v a1 = true := by
    intro v vm n nv hn va
    have n1 := nv.next (mem_outN.mpr ⟨AV a1A, va⟩)
    rcases a1or with h1 | h1
    · exact farS (n+1+1+1) ((n1.next (mem_outN.mpr ⟨AV a0m, h1⟩)).next
        (mem_outN.mpr ⟨sV, a0s'⟩)) (by omega)
    · exact farS (n+1+1) (n1.next (mem_outN.mpr ⟨sV, h1⟩)) (by omega)
  obtain ⟨h0, hr⟩ := exists_rank (D := D) (L (i-2)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i-2) (by omega) (by omega)]; exact rq)
  have cl := climb L H.free H.sub (by omega) rq (j := j) (k := i) i3
    (fun i' a b => H.size i' (by omega) (by omega))
    (fun i' a b => H.quota i' (by omega) (by omega))
    (fun i' a b => A i' a (by omega)) h0 hr wj
  rcases cl with ⟨v, vm, nv, cv⟩ | ⟨v, vm, nv, cv⟩
  · have := Y_chain2 hY qY hA hr (by omega) a0m a1A (Ne.symm a1ne) F0 F1
      (r - 3 - (i-2-j)) v vm (i-2-j) nv (by omega)
    omega
  · have z0 : (outN D V v ∩ L (i-2)).card = 0 := by
      have := Y_in_le hr (V := V) vm; omega
    have := Y_fan0 hY qY hA vm z0 a0 a0m
    exact F0 v vm (i-1-j) nv (by omega) this

/-- **Tail facts.** Every tail of `L 1 … L (k-1)` satisfies `TF`. -/
theorem tail_facts (H : DiagH D V L q r k u) :
    ∀ i, 1 ≤ i → i < k → ∀ s ∈ L i, ¬ NT D V L i s → TF D V L i s := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
  intro i1 ik s sm ns
  have r3 := H.r3; have kr := H.kr; have rq := H.rq
  have IH' : ∀ i', 1 ≤ i' → i' < i → ∀ s' ∈ L i', ¬ NT D V L i' s' → TF D V L i' s' :=
    fun i' a b => IH i' b a (by omega)
  obtain ⟨w, wo, j, j1, ji, wj⟩ := H.tail_back i1 ik.le sm ns
  obtain ⟨e, A⟩ := H.tail_core ik IH' sm wo j1 ji wj
  have wm : w ∈ L (i-1) := by rwa [show i - 1 = j by omega]
  have ntP : ∀ v ∈ L (i-1), NT D V L (i-1) v := A (i-1) (by omega) (by omega)
  have hY : ∀ v ∈ L (i-1), outN D V v ⊆ L (i-1) ∪ L i := by
    intro v vm
    have this : outN D V v ⊆ L (i-1) ∪ L (i-1+1) := ntP v vm
    rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨h0, hr, inj⟩ := exists_rank_inj (D := D) (L (i-1)) (H.free.mono_set (H.sub _))
    (by rw [H.size (i-1) (by omega) (by omega)]; exact rq)
  have fan : ∀ v ∈ L (i-1), ∀ a ∈ L i, a ≠ s → D v a = true :=
    fan_full hY (H.quota (i-1) (by omega) (by omega)) (H.size i (by omega) ik)
      (H.size (i-1) (by omega) (by omega)) hr inj (by omega) wm sm
      (fun v vm n nv hn vs => H.back_near wo (nv.next (mem_outN.mpr ⟨H.sub i sm, vs⟩))
        (by omega))
  refine ⟨by omega, ntP, fan, ?_, ?_, w, wm, (mem_outN.mp wo).2⟩
  · intro a am as
    by_contra hn
    obtain ⟨w', wo', j', j1', ji', wj'⟩ := H.tail_back i1 ik.le am hn
    obtain ⟨e', -⟩ := H.tail_core ik IH' am wo' j1' ji' wj'
    have wm' : w' ∈ L (i-1) := by rwa [show i - 1 = j' by omega]
    have := fan w' wm' a am as
    exact H.free w' (1+1) (by omega) (by omega)
      (.step (H.sub i am) this (.step (mem_outN.mp wo').1 (mem_outN.mp wo').2 (.refl w')))
  · intro a am as hs
    have wa := fan w wm a am as
    exact H.free w (1+1+1) (by omega) (by omega)
      (.step (H.sub i am) wa (.step (H.sub i sm) hs
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))))

end DiagH

theorem tsmall_from {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} {L : ℕ → Finset ℕ}
    (H : DiagH D V L q r k u) (k2 : 2 ≤ k) (narrow : (L k).card ≤ r)
    {m0 : ℕ} (_m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true)
    (T : Finset ℕ) (Tsub : T ⊆ L k) (Tnc : ∀ t ∈ T, ¬ outN D V t ⊆ L (k+1))
    (Tcl : ∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) : T.card ≤ 1 := by
  classical
  have free := H.free; have sub := H.sub; have r3 := H.r3; have rq := H.rq; have kr := H.kr
  have depth := H.depth; have size := H.size; have quota := H.quota; have step := H.step
  -- at a sink of `G[T]`
  have pack : ∀ s ∈ T, (∀ z ∈ T, ¬ D s z = true) → ∃ y p p₂, y ∈ V ∧ D s y = true ∧
      p ∈ L (k-1) ∧ D p s = true ∧
      ∀ a ∈ L (k-1), a ≠ p → (∃ n, n ≤ r - 2 ∧ Walk D V y a n) ∧
        (a ≠ p₂ → ∃ n, n ≤ r - 3 ∧ Walk D V y a n) := by
    intro s sm ss
    have sk := Tsub sm
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc s sm)
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl s sk y ym
    have yW := Tcl s sm y ym
    have jlow : j + 2 ≤ k := by
      by_contra hc
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · by_cases yT : y ∈ T
        · exact ss y yT (mem_outN.mp ym).2
        · exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, yT⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨p, pm, ps⟩ := pred s sk
    have far : ¬ ∃ n, n ≤ r - 2 ∧ Walk D V y p n := by
      rintro ⟨n, hn, w⟩
      exact deep_rigid free (sub k sk) (mem_outN.mp ym).1 ps (mem_outN.mp ym).2
        ⟨n, by omega, w⟩
    rcases Nat.eq_zero_or_pos j with rfl | jpos
    · exfalso
      have e := walk_zero (depth 0 (by omega) y yj)
      exact far ⟨k-1, by omega, e ▸ depth (k-1) (by omega) p pm⟩
    · have jm0 : m0 ≤ j := by
        by_contra hj
        exact noLow s sk y ym j jpos (by omega) yj
      obtain ⟨p₂, hp₂⟩ := rigid_reach2 L free sub (by omega) rq jlow (by omega)
        (fun i a b => size i (by omega) (by omega))
        (fun i a b => quota i (by omega) (by omega))
        (fun i a b => keep i (by omega) (by omega)) yj pm far
      exact ⟨y, p, p₂, (mem_outN.mp ym).1, (mem_outN.mp ym).2, pm, ps, hp₂⟩
  -- short cycles
  have noS : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 2 ∧ Walk D V y a n) →
      ¬ D a s = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ as
    exact free y (n+1+1) (by omega) (by omega) ((w.snoc sV as).snoc yV sy)
  have noT : ∀ s y, s ∈ V → y ∈ V → D s y = true → ∀ a, (∃ n, n ≤ r - 3 ∧ Walk D V y a n) →
      ∀ t ∈ V, D t s = true → ¬ D a t = true := by
    rintro s y sV yV sy a ⟨n, hn, w⟩ t tV ts hat
    exact free y (n+1+1+1) (by omega) (by omega) (((w.snoc tV hat).snoc sV ts).snoc yV sy)
  have keepA : ∀ a ∈ L (k-1), outN D V a ⊆ L (k-1) ∪ L k := by
    intro a am
    have := keep (k-1) (by omega) (by omega) a am
    rwa [show k - 1 + 1 = k by omega] at this
  have hA := size (k-1) (by omega) (by omega)
  have quotaA := quota (k-1) (by omega) (by omega)
  have AV := sub (k-1)
  by_contra hT
  push Not at hT
  have Tne : T.Nonempty := card_pos.mp (by omega)
  have Tq : T.card ≤ q := (card_le_card Tsub).trans (by omega)
  have Tfree := free.mono_set (Tsub.trans (sub k))
  obtain ⟨s, sm, ss⟩ := exists_sink Tfree Tne Tq
  obtain ⟨y, p, p₂, yV, sy, pm, ps, reach⟩ := pack s sm ss
  have sV := sub k (Tsub sm)
  by_cases two : ∃ s' ∈ T, s' ≠ s ∧ ∀ z ∈ T, ¬ D s' z = true
  · -- two sinks: their predecessors point at each other
    obtain ⟨s', sm', ne, ss'⟩ := two
    obtain ⟨y', p', p₂', yV', sy', pm', ps', reach'⟩ := pack s' sm' ss'
    have sV' := sub k (Tsub sm')
    have half : ∀ s1 ∈ T, ∀ s2 ∈ T, s1 ≠ s2 → ∀ p1 p2, p1 ∈ L (k-1) →
        (∀ a ∈ L (k-1), a ≠ p1 → ¬ D a s1 = true) →
        (∀ a ∈ L (k-1), a ≠ p2 → ¬ D a s2 = true) → p1 ≠ p2 ∧ D p2 p1 = true := by
      intro s1 s1m s2 s2m n12 p1 p2 p1m h1 h2
      have ne1 : ((L (k-1)).erase p1).Nonempty := by
        rw [← card_pos, card_erase_of_mem p1m, hA]; omega
      obtain ⟨a, am, ha⟩ := exists_sink (free.mono_set ((erase_subset _ _).trans AV)) ne1
        ((card_le_card (erase_subset _ _)).trans (hA.le.trans rq))
      obtain ⟨ap1, aA⟩ := mem_erase.mp am
      obtain ⟨ap, az⟩ := forced_heads narrow (Tsub s1m) (quotaA a aA) (keepA a aA) ha
        (h1 a aA ap1)
      have as2 := az s2 (Tsub s2m) n12.symm
      have e : a = p2 := by
        by_contra h'; exact h2 a aA h' as2
      subst e
      exact ⟨fun h' => ap1 h'.symm, ap⟩
    obtain ⟨-, a1⟩ := half s sm s' sm' ne.symm p p' pm
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
    obtain ⟨-, a2⟩ := half s' sm' s sm ne p' p pm'
      (fun a am ap => noS s' y' sV' yV' sy' a (reach' a am ap).1)
      (fun a am ap => noS s y sV yV sy a (reach a am ap).1)
    exact free p (1+1) (by omega) (by omega)
      (.step (sub _ pm') a2 (.step (sub _ pm) a1 (.refl p)))
  · -- a unique sink `s`: some `t ∈ T` has `t → s`; `Q = {p, p₂}`, `P = {p}`
    push Not at two
    have Ene : (T.erase s).Nonempty := by
      rw [← card_pos, card_erase_of_mem sm]; omega
    obtain ⟨t, tm, ts⟩ := exists_sink (Tfree.mono_set (erase_subset _ _)) Ene
      ((card_le_card (erase_subset _ _)).trans Tq)
    obtain ⟨tne, tT⟩ := mem_erase.mp tm
    obtain ⟨z, zT, tz⟩ := two t tT tne
    have zs : z = s := by
      by_contra hz
      exact ts z (mem_erase.mpr ⟨hz, zT⟩) tz
    rw [zs] at tz
    have Qsub : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)) ⊆ L (k-1) := filter_subset _ _
    have Qc : ((L (k-1)).filter (fun a => a = p ∨ a = p₂)).card ≤ 2 := by
      refine (card_le_card (?_ : _ ⊆ ({p, p₂} : Finset ℕ))).trans card_le_two
      intro c cm
      rcases (mem_filter.mp cm).2 with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    refine block_sink2 free AV hA rq quotaA keepA (B := L k)
      (Q := (L (k-1)).filter (fun a => a = p ∨ a = p₂)) (P := {p}) Qsub (by omega) ?_ ?_
      (Tsub sm) (Tsub tT) tne.symm ?_
    · intro c cm
      rw [mem_singleton.mp cm]
      exact mem_filter.mpr ⟨pm, Or.inl rfl⟩
    · have : ((L (k-1)).filter (fun a => a = p ∨ a = p₂) \ {p}).card ≤ 1 := by
        refine (card_le_card (?_ : _ ⊆ ({p₂} : Finset ℕ))).trans (card_singleton _).le
        intro c cm
        obtain ⟨cQ, cp⟩ := mem_sdiff.mp cm
        rcases (mem_filter.mp cQ).2 with rfl | rfl
        · exact absurd (mem_singleton_self _) cp
        · exact mem_singleton_self _
      omega
    · intro a am
      obtain ⟨aA, aQ⟩ := mem_sdiff.mp am
      have ap : a ≠ p := fun e => aQ (mem_filter.mpr ⟨aA, Or.inl e⟩)
      have ap2 : a ≠ p₂ := fun e => aQ (mem_filter.mpr ⟨aA, Or.inr e⟩)
      obtain ⟨r2, r3'⟩ := reach a aA ap
      refine ⟨noS s y sV yV sy a r2,
        noT s y sV yV sy a (r3' ap2) t (sub k (Tsub tT)) tz, ?_⟩
      intro c cm
      have e : c = p := mem_singleton.mp cm
      rw [e]
      exact noT s y sV yV sy a (r3' ap2) p (sub _ pm) ps

theorem cv_closed_top {D : CH.Digraph} {V : Finset ℕ} {q r k : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (keepTop : ∀ v ∈ L (k - 1), outN D V v ⊆ L (k - 1) ∪ L (k - 1 + 1))
    (H1 : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) →
      ∑ a ∈ L (k - 1), (outN D V a ∩ T).card + 1 ≤ r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  by_contra hno
  push Not at hno
  let P : Finset ℕ → Prop := fun T => (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) ∧
    (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k-1) ∪ (L k \ T))
  have hne : ((L k).powerset.filter P).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, by simp, by simp⟩⟩
  obtain ⟨T, Tm, Tmax⟩ := exists_max_image ((L k).powerset.filter P) Finset.card hne
  obtain ⟨Tp, TP⟩ := mem_filter.mp Tm
  have Tsub : T ⊆ L k := mem_powerset.mp Tp
  have Bsub : L k \ T ⊆ L k := sdiff_subset
  have H2 : ∀ z ∈ L k \ T, ∃ y ∈ outN D V z, y ∈ L (k-1) ∪ (L k \ T) := by
    intro z zm
    obtain ⟨zk, zT⟩ := mem_sdiff.mp zm
    by_contra h
    push Not at h
    have PT' : P (insert z T) := by
      refine ⟨?_, ?_⟩
      · intro t tm
        rcases mem_insert.mp tm with rfl | tm
        · exact hno t zk
        · exact TP.1 t tm
      · intro t tm y ym yW
        rcases mem_union.mp yW with h1 | h1
        · rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_left _ h1)
          · exact TP.2 t tm y ym (mem_union_left _ h1)
        · obtain ⟨yk, yzT⟩ := mem_sdiff.mp h1
          have yT : y ∉ T := fun h' => yzT (mem_insert_of_mem h')
          rcases mem_insert.mp tm with rfl | tm
          · exact h y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
          · exact TP.2 t tm y ym (mem_union_right _ (mem_sdiff.mpr ⟨yk, yT⟩))
    have := Tmax (insert z T) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset zk Tsub), PT'⟩)
    rw [card_insert_of_notMem zT] at this
    omega
  have hdef := H1 T Tsub TP.1 TP.2
  have degA : ∀ a ∈ L (k-1),
      r ≤ (outN D (L (k-1) ∪ (L k \ T)) a).card + (outN D V a ∩ T).card := by
    intro a am
    have ka := keepTop a am
    rw [show k - 1 + 1 = k by omega] at ka
    have sp : outN D V a ⊆ outN D (L (k-1) ∪ (L k \ T)) a ∪ (outN D V a ∩ T) := by
      intro y ym
      by_cases yT : y ∈ T
      · exact mem_union_right _ (mem_inter.mpr ⟨ym, yT⟩)
      · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp ym).2⟩)
        rcases mem_union.mp (ka ym) with h | h
        · exact mem_union_left _ h
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yT⟩)
    exact (quota (k-1) (by omega) (by omega) a am).trans
      ((card_le_card sp).trans (card_union_le _ _))
  have disj' : Disjoint (L (k-1)) (L k \ T) := disjoint_of_subset_right Bsub disj
  have Wsub : L (k-1) ∪ (L k \ T) ⊆ V := union_subset (sub _) (Bsub.trans (sub _))
  have degB : ∀ z ∈ L k \ T, (outN D (L (k-1) ∪ (L k \ T)) z).Nonempty := by
    intro z zm
    obtain ⟨y, ym, yW⟩ := H2 z zm
    exact ⟨y, mem_outN.mpr ⟨yW, (mem_outN.mp ym).2⟩⟩
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine local_cv disj' (free.mono_set Wsub) r3 rq (size (k-1) (by omega) (by omega))
      ((card_le_card Bsub).trans narrow) ?_ degB
    intro a am
    have := degA a am
    simpa using this
  · have hB : (L k \ T).card + 1 ≤ q := by
      have := card_sdiff_add_card_eq_card Tsub
      have := card_pos.mpr hTne
      omega
    exact local_cvb disj' (free.mono_set Wsub) (size (k-1) (by omega) (by omega)) hB
      (fun a => (outN D V a ∩ T).card) hdef degA degB

/-- **CV, small closed sets, forward-closed above `m0`, low heads excluded.** -/
theorem cv_s1_from {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} {L : ℕ → Finset ℕ}
    (H : DiagH D V L q r k u) (k2 : 2 ≤ k) (narrow : (L k).card ≤ q)
    (disj : Disjoint (L (k - 1)) (L k))
    {m0 : ℕ} (_m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (Tsmall : ∀ T ⊆ L k, (∀ t ∈ T, ¬ outN D V t ⊆ L (k+1)) →
      (∀ t ∈ T, ∀ y ∈ outN D V t, y ∉ L (k - 1) ∪ (L k \ T)) → T.card ≤ 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have free := H.free; have sub := H.sub; have r3 := H.r3; have rq := H.rq; have kr := H.kr
  have depth := H.depth; have size := H.size; have quota := H.quota; have step := H.step
  refine cv_closed_top L free sub r3 rq k2 size narrow disj quota
    (keep (k-1) (by omega) (by omega)) ?_
  intro T Tsub Tnc Tcl
  rcases Finset.card_le_one_iff_subset_singleton.mp (Tsmall T Tsub Tnc Tcl) with ⟨t, hTt⟩
  rcases (subset_singleton_iff.mp hTt) with hT | hT
  · subst hT; simp; omega
  · subst hT
    have tk := Tsub (mem_singleton_self t)
    obtain ⟨y, ym, yn⟩ := not_subset.mp (Tnc t (mem_singleton_self t))
    obtain ⟨j, jk, yj⟩ := step k (by omega) le_rfl t tk y ym
    have yW := Tcl t (mem_singleton_self t) y ym
    have jlow : j + 2 ≤ k := by
      by_contra h
      rcases (show j = k - 1 ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
      · exact yW (mem_union_left _ (h1 ▸ yj))
      · have : y ≠ t := by
          rintro rfl
          exact free y 1 le_rfl (by omega) (.step (mem_outN.mp ym).1 (mem_outN.mp ym).2 (.refl y))
        exact yW (mem_union_right _ (mem_sdiff.mpr ⟨h1 ▸ yj, by simpa using this⟩))
      · exact yn (h1 ▸ yj)
    obtain ⟨a0, a0m, n, hn, w⟩ : ∃ a0 ∈ L (k-1), ∃ n, n + 2 ≤ q ∧ Walk D V y a0 n := by
      rcases Nat.eq_zero_or_pos j with rfl | jpos
      · have := walk_zero (depth 0 (by omega) y yj)
        subst this
        obtain ⟨a0, a0m⟩ := card_pos.mp (by rw [size (k-1) (by omega) (by omega)]; omega :
          0 < (L (k-1)).card)
        exact ⟨a0, a0m, k-1, by omega, depth (k-1) (by omega) a0 a0m⟩
      · have jm0 : m0 ≤ j := by
          by_contra hj
          exact noLow t tk y ym j jpos (by omega) yj
        obtain ⟨a0, a0m, w⟩ := H.fwd jpos (k-1-j) (by omega)
          (fun l a b => keep l (by omega) (by omega)) y yj
        rw [show j + (k - 1 - j) = k - 1 by omega] at a0m
        exact ⟨a0, a0m, k-1-j, by omega, w⟩
    have na0 : ¬ D a0 t = true := fun h =>
      deep_rigid free (sub k tk) (mem_outN.mp ym).1 h (mem_outN.mp ym).2 ⟨n, hn, w⟩
    have f1 : ∀ a ∈ (L (k-1)).erase a0, (outN D V a ∩ {t}).card ≤ 1 :=
      fun a _ => (card_le_card inter_subset_right).trans (card_singleton t).le
    have f0 : (outN D V a0 ∩ {t}).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro z zm
      obtain ⟨zo, zt⟩ := mem_inter.mp zm
      rw [mem_singleton.mp zt] at zo
      exact na0 (mem_outN.mp zo).2
    rw [← sum_erase_add _ _ a0m, f0]
    have := sum_le_card_nsmul _ _ _ f1
    rw [smul_eq_mul, mul_one, card_erase_of_mem a0m, size (k-1) (by omega) (by omega)] at this
    omega

/-- **CV on the diagonal, forward-closed above `m0`.** If `L m0 … L (k-1)` have no tails and no
vertex of `L k` has a head in `L 1 … L (m0-1)`, `L k` has a clean vertex. -/
theorem cv_diag_from {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} {L : ℕ → Finset ℕ}
    (H : DiagH D V L q r k u) (k2 : 2 ≤ k) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k - 1)) (L k))
    {m0 : ℕ} (m01 : 1 ≤ m0) (m0k : m0 + 1 ≤ k)
    (keep : ∀ i, m0 ≤ i → i < k → ∀ v ∈ L i, outN D V v ⊆ L i ∪ L (i + 1))
    (noLow : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j, 1 ≤ j → j < m0 → y ∉ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) :=
  cv_s1_from H k2 (narrow.trans H.rq) disj m01 m0k keep noLow
    (fun T Tsub Tnc Tcl => tsmall_from H k2 narrow m01 m0k keep noLow pred T Tsub Tnc Tcl)

/-- **CV on the diagonal, no `keep`.** Flat `L 1 … L (k-1)` (width `r`, out-degree `≥ r`, heads
of `L i` in `L 0 … L (i+1)`), BFS depth walks from `u`, `3 ≤ r ≤ q`, `2 ≤ k`, `k + 1 ≤ r`,
`|L k| ≤ r`, `L (k-1)`, `L k` disjoint, BFS predecessors on `L k`: some `z ∈ L k` has all its
heads in `L (k+1)`. In particular at `q = r`. -/
theorem cv_diag_full {D : CH.Digraph} {V : Finset ℕ} {q r k u : ℕ} (L : ℕ → Finset ℕ)
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r3 : 3 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k)
    (kr : k + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (size : ∀ i, 1 ≤ i → i < k → (L i).card = r) (narrow : (L k).card ≤ r)
    (disj : Disjoint (L (k - 1)) (L k))
    (quota : ∀ i, 1 ≤ i → i < k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (pred : ∀ z ∈ L k, ∃ p ∈ L (k - 1), D p z = true) :
    ∃ z ∈ L k, outN D V z ⊆ L (k+1) := by
  classical
  have H : DiagH D V L q r k u := ⟨free, sub, r3, rq, kr, depth, size, quota, step⟩
  have TFall := H.tail_facts
  -- a vertex of `L k` with a head at or below a tailed layer is reached too early
  have lowAvoid : ∀ z ∈ L k, ∀ y ∈ outN D V z, ∀ j i1, 1 ≤ j → j ≤ i1 → i1 ≤ k - 1 →
      (∃ s ∈ L i1, ¬ NT D V L i1 s) → y ∉ L j := by
    intro z zm y ym j i1 j1 ji i1k tl yj
    have reach := H.reach_next (m := k-1) (by omega) (fun i a b => TFall i a (by omega)) j1
      (by omega) yj ⟨i1, ji, i1k, tl⟩
      (by rw [show k - 1 + 1 = k by omega]; exact narrow)
      z (by rwa [show k - 1 + 1 = k by omega])
    exact H.back_near ym reach (by omega)
  by_cases tk : ∃ s ∈ L (k-1), ¬ NT D V L (k-1) s
  · -- a tail `s` in `L (k-1)`: delete it, local CV at `r - 1`
    obtain ⟨s, sA, ns⟩ := tk
    obtain ⟨i2, -, -, uniq, noIntoS, -⟩ := TFall (k-1) (by omega) (by omega) s sA ns
    have hA := size (k-1) (by omega) (by omega)
    have A'card : ((L (k-1)).erase s).card = r - 1 := by rw [card_erase_of_mem sA, hA]
    have keepA' : ∀ a ∈ (L (k-1)).erase s, outN D V a ⊆ (L (k-1)).erase s ∪ L k := by
      intro a am y ym
      obtain ⟨as, aA⟩ := mem_erase.mp am
      have nt : outN D V a ⊆ L (k-1) ∪ L (k-1+1) := uniq a aA as
      rcases mem_union.mp (nt ym) with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noIntoS a aA as (mem_outN.mp ym).2
      · rw [show k - 1 + 1 = k by omega] at h1; exact mem_union_right _ h1
    by_contra hno
    push Not at hno
    have degB : ∀ z ∈ L k, (outN D ((L (k-1)).erase s ∪ L k) z).Nonempty := by
      intro z zm
      obtain ⟨y, ym, yn⟩ := not_subset.mp (hno z zm)
      obtain ⟨j, jle, yj⟩ := step k (by omega) le_rfl z zm y ym
      have zy := (mem_outN.mp ym).2
      refine ⟨y, mem_outN.mpr ⟨?_, zy⟩⟩
      rcases (show j = 0 ∨ (1 ≤ j ∧ j ≤ k - 1) ∨ j = k ∨ j = k + 1 by omega) with
        h1 | h1 | h1 | h1
      · exact absurd (h1 ▸ yj) (H.noRoot (by omega) le_rfl zm ym)
      · by_cases hy : j = k - 1 ∧ y ≠ s
        · exact mem_union_left _ (mem_erase.mpr ⟨hy.2, hy.1 ▸ yj⟩)
        · exact absurd yj (lowAvoid z zm y ym j (k-1) h1.1 h1.2 le_rfl ⟨s, sA, ns⟩)
      · exact mem_union_right _ (h1 ▸ yj)
      · exact absurd (h1 ▸ yj) yn
    have disj' : Disjoint ((L (k-1)).erase s) (L k) :=
      disjoint_of_subset_left (erase_subset _ _) disj
    refine local_cv (r := r - 1) disj'
      (free.mono_set (union_subset ((erase_subset _ _).trans (sub _)) (sub k))) (by omega)
      (by omega) A'card (narrow.trans rq) ?_ degB
    intro a am
    have s1 : outN D V a ⊆ outN D ((L (k-1)).erase s ∪ L k) a :=
      fun y ym => mem_outN.mpr ⟨keepA' a am ym, (mem_outN.mp ym).2⟩
    have := card_le_card s1
    have := quota (k-1) (by omega) (by omega) a (mem_erase.mp am).2
    omega
  · push Not at tk
    by_cases lowt : ∃ i, i ≤ k - 2 ∧ 1 ≤ i ∧ ∃ s ∈ L i, ¬ NT D V L i s
    · -- the highest tailed layer `i*` below `k - 1`
      obtain ⟨i0, i0k, i01, t0⟩ := lowt
      let P : ℕ → Prop := fun i => 1 ≤ i ∧ ∃ s ∈ L i, ¬ NT D V L i s
      have Pi0 : P i0 := ⟨i01, t0⟩
      have hst : P (Nat.findGreatest P (k-2)) := Nat.findGreatest_spec i0k Pi0
      have hle : Nat.findGreatest P (k-2) ≤ k - 2 := Nat.findGreatest_le _
      have hgt : ∀ i, Nat.findGreatest P (k-2) < i → i ≤ k - 2 → ¬ P i :=
        fun i a b => Nat.findGreatest_is_greatest a b
      generalize hs : Nat.findGreatest P (k-2) = st at hst hle hgt
      obtain ⟨st1, tst⟩ := hst
      refine cv_diag_from H k2 narrow disj (m0 := st + 1) (by omega) (by omega) ?_ ?_ pred
      · intro i a b v vm
        by_cases h : i + 2 ≤ k
        · by_contra hv
          exact hgt i (by omega) (by omega) ⟨by omega, v, vm, hv⟩
        · have : i = k - 1 := by omega
          subst this; exact tk v vm
      · intro z zm y ym j j1 jm yj
        exact lowAvoid z zm y ym j st j1 (by omega) (by omega) tst yj
    · -- no tails at all
      push Not at lowt
      refine cv_diag L free sub r3 rq k2 kr depth size narrow disj quota ?_ step pred
      intro i hi ik v vm
      by_cases h : i + 2 ≤ k
      · exact lowt i (by omega) hi v vm
      · have : i = k - 1 := by omega
        subst this; exact tk v vm

end LeanCH.BR.ClaudeTsmall

#print axioms LeanCH.BR.ClaudeTsmall.cv_diag_full
#print axioms LeanCH.BR.ClaudeTsmall.DiagH.tail_facts

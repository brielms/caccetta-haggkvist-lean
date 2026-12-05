import checkpoints.laws_external_20261130.results.ext_separated_slack_one

namespace LeanCH.BR.ExtP1ReachClock
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar

/-- The empty-forward-intersection case charges the length of the path
already walked to the current vertex. -/
theorem far_level_clock {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y x j : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 1 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (coreFloor : ∀ ℓ, j ≤ ℓ → ℓ + 1 ≤ k - 1 → ∀ v ∈ Y ℓ, ∀ n, Near D V y n v →
      (β : ℤ) - n - ((k - (ℓ + 1) : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k ≤ ((Y (ℓ + 1)).card : ℤ))
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) :
    ∀ i ℓ, ℓ + i = k - 1 → j ≤ ℓ → ∀ v ∈ Y ℓ, ∀ n, Near D V y n v →
      ((β : ℤ) - (n : ℤ) - (i : ℤ) - suffixExcess L r ℓ k ≤ ((above (h ℓ) (Y ℓ) v).card : ℤ)) ∧
      (1 ≤ i → (β : ℤ) - (n : ℤ) - (i : ℤ) - suffixExcess L r ℓ k ≤ ((outN D V v ∩ Y ℓ).card : ℤ)) := by
  classical
  have k1 : 1 ≤ k := by omega
  have base := far_base (hr (k - 1) (by omega) le_rfl)
    (by
      intro v hv
      have := Ycl (k - 1) (by omega) le_rfl v hv
      rwa [show k - 1 + 1 = k by omega] at this)
    (qY (k - 1) (by omega) le_rfl) hN xN far
  intro i
  induction i with
  | zero =>
    intro ℓ hℓ hj v vm n nv
    have eℓ : ℓ = k - 1 := by omega
    subst eℓ
    refine ⟨?_, fun h1 => by omega⟩
    rw [suffixExcess_self L r k k1]
    by_cases hn : n + 1 ≤ β
    · have hb := base (β - n - 1) v vm n nv (by omega)
      omega
    · omega
  | succ i ih =>
    intro ℓ hℓ hj v vm n nv
    have hℓ1 : ℓ + 1 + i = k - 1 := by omega
    have hℓlt : ℓ + 1 ≤ k - 1 := by omega
    have hse := suffixExcess_step L r ℓ k hℓlt
    set S := outN D V v ∩ Y (ℓ + 1) with hS
    set F := L (ℓ + 1) \ Y (ℓ + 1) with hF
    -- Bound on `S` from IH at `ℓ + 1` (using `above_count` if `S` nonempty, `coreFloor` if empty)
    have Sbig : (S.card : ℤ) + ((β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k) ≤
        ((Y (ℓ + 1)).card : ℤ) := by
      rcases S.eq_empty_or_nonempty with e | ne
      · rw [e, card_empty]
        have hcf := coreFloor ℓ hj hℓlt v vm n nv
        have hkm : (k - (ℓ + 1) : ℕ) = i + 1 := by omega
        rw [hkm] at hcf
        omega
      · by_cases hpos : 0 ≤ (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k
        · set M : ℕ := ((β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k).toNat
          have hMz : (M : ℤ) = (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k :=
            Int.toNat_of_nonneg hpos
          have hac : S.card + M ≤ (Y (ℓ + 1)).card := by
            refine above_count (h := h (ℓ + 1)) inter_subset_right ne ?_
            intro w wm
            have hw := (ih (ℓ + 1) hℓ1 (by omega) w (mem_inter.mp wm).2 (n + 1)
              (nv.next (mem_inter.mp wm).1)).1
            omega
          omega
        · have hle : S.card ≤ (Y (ℓ + 1)).card := card_le_card (inter_subset_right : S ⊆ Y (ℓ + 1))
          omega
    -- Partition `outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F)`; note `|Y (ℓ+1)| + |F| = |L (ℓ+1)|`
    have sp : outN D V v ⊆ (outN D V v ∩ Y ℓ) ∪ (S ∪ F) := by
      intro z zm
      rcases mem_union.mp (Ycl ℓ hj (by omega) v vm zm) with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨zm, h1⟩)
      · by_cases zY : z ∈ Y (ℓ + 1)
        · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨zm, zY⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨h1, zY⟩))
    have c1 := card_le_card sp
    have c2 := card_union_le (outN D V v ∩ Y ℓ) (S ∪ F)
    have c3 := card_union_le S F
    have hsplit : F.card + (Y (ℓ + 1)).card = (L (ℓ + 1)).card :=
      card_sdiff_add_card_eq_card (YL (ℓ + 1) (by omega) hℓlt)
    have hq := qY ℓ hj (by omega) v vm
    have hin : (β : ℤ) - (n : ℤ) - ((i + 1 : ℕ) : ℤ) - suffixExcess L r ℓ k ≤
        ((outN D V v ∩ Y ℓ).card : ℤ) := by
      omega
    have hab := Y_in_le (hr ℓ hj (by omega)) (V := V) vm
    exact ⟨by omega, fun _ => hin⟩

/-- **Arbitrary-width far contradiction via triangular descent (`far_contra_clock`).**
If `y ∈ Y j` (`j ≤ k - 2`) cannot reach `x ∈ L k` within `β` steps, and
`C ≤ β - (k - 1 - j) - suffixExcess L r j k` satisfies `2 * |Y j| ≤ C * (C + 1)`, contradiction! -/
theorem far_contra_clock {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ}
    {r k β y x j C : ℕ} (h : ℕ → ℕ → ℕ)
    (jk : j + 2 ≤ k)
    (hr : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ u ∈ Y ℓ, ∀ w ∈ Y ℓ, D u w = true → h ℓ u < h ℓ w)
    (YL : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → Y ℓ ⊆ L ℓ)
    (Ycl : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, outN D V v ⊆ Y ℓ ∪ L (ℓ + 1))
    (qY : ∀ ℓ, j ≤ ℓ → ℓ ≤ k - 1 → ∀ v ∈ Y ℓ, r ≤ (outN D V v).card)
    (coreFloor : ∀ ℓ, j ≤ ℓ → ℓ + 1 ≤ k - 1 → ∀ v ∈ Y ℓ, ∀ n, Near D V y n v →
      (β : ℤ) - n - ((k - (ℓ + 1) : ℕ) : ℤ) - suffixExcess L r (ℓ + 1) k ≤ ((Y (ℓ + 1)).card : ℤ))
    (hN : (L k).card ≤ r) (xN : x ∈ L k) (far : ¬ Near D V y β x) (yj : y ∈ Y j)
    (hC : (C : ℤ) ≤ (β : ℤ) - ((k - 1 - j : ℕ) : ℤ) - suffixExcess L r j k)
    (big : 2 * (Y j).card ≤ C * (C + 1)) : False := by
  classical
  have lv := far_level_clock h (by omega) hr YL Ycl qY coreFloor hN xN far
    (k - 1 - j) j (by omega) le_rfl
  have td := tri_descent (C := C) (hr j le_rfl (by omega)) (fun v vm n nv => by
    have hlv := (lv v vm n nv).2 (by omega)
    omega) C 0 (by omega) y yj ⟨0, le_rfl, .refl y⟩
  have top := above_card_lt (h := h j) yj
  omega


#print axioms far_level_clock
#print axioms far_contra_clock

theorem layer_time {D : CH.Digraph} {V : Finset ℕ} {u j m y v n : ℕ}
    (hu : u ∈ V) (yj : y ∈ bfs D V u j) (vm : v ∈ bfs D V u m)
    (near : Near D V y n v) : m ≤ j+n := by
  by_contra! short
  obtain ⟨l,ln,path⟩ := near
  have vv := bfs_sub hu m vm
  rw [bfs_pos (by omega)] at vm
  exact (mem_sdiff.mp vm).2 (mem_ball.mpr ⟨vv,j+l,by omega,(bfs_depth j _ yj).append path⟩)

/-- With actual BFS layers, the required core size depends on the excess
of the remaining suffix and the extra time g, independent of depth. -/
theorem bfs_reach {D : CH.Digraph} {V : Finset ℕ} {u q r k j g C x y : ℕ}
    {Y : ℕ → Finset ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (gap : j + 2 ≤ k) (sub : ∀ m, j ≤ m → m < k → Y m ⊆ bfs D V u m)
    (acyc : ∀ m, j ≤ m → m < k → (Y m).card ≤ q)
    (closed : ∀ m, j ≤ m → m < k → ∀ v ∈ Y m, outN D V v ⊆ Y m ∪ bfs D V u (m + 1))
    (room : ∀ m, j < m → m < k → (g : ℤ) - suffixExcess (bfs D V u) r m k ≤ ((Y m).card : ℤ))
    (start : (C : ℤ) ≤ (g : ℤ) - suffixExcess (bfs D V u) r j k)
    (tri : 2 * (Y j).card ≤ C * (C + 1))
    (top : (bfs D V u k).card ≤ r) (xt : x ∈ bfs D V u k) (ys : y ∈ Y j) :
    Near D V y (k-1-j+g) x := by
  classical
  have ranks (m : ℕ) : ∃ h : ℕ → ℕ, j ≤ m → m ≤ k-1 →
      ∀ a ∈ Y m, ∀ b ∈ Y m, D a b=true → h a<h b := by
    by_cases ok : j ≤ m ∧ m<k
    · obtain ⟨h,up⟩ := ExtTightDipAndWindow.exists_rank (Y m)
        (free.mono_set ((sub m ok.1 ok.2).trans (bfs_sub hu m))) (acyc m ok.1 ok.2)
      exact ⟨h,fun _ _ => up⟩
    exact ⟨id,fun jm mk => (ok ⟨jm,by omega⟩).elim⟩
  choose h hr using ranks
  by_contra far
  apply far_contra_clock (r := r) (C := C) h gap hr
    (fun m jm mk => sub m jm (by omega)) (fun m jm mk => closed m jm (by omega))
    (fun m jm mk v vm => deg v (bfs_sub hu m (sub m jm (by omega) vm))) ?_ top xt far ys ?_ tri
  · intro m jm mk v vm n near
    have timing := layer_time hu (sub j le_rfl (by omega) ys) (sub m jm (by omega) vm) near
    have size := room (m+1) (by omega) (by omega)
    omega
  omega

#print axioms bfs_reach
end LeanCH.BR.ExtP1ReachClock

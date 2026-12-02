import checkpoints.compromise_eleven_20261201.el_FlagSample

namespace CH.CompromiseEleven.Flags
open Finset CH.CompromiseSeven

variable {V : Type} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

theorem shade_lt (y v : V) : shade adj y v < 4 := by unfold shade; split_ifs <;> decide

theorem return_of_shade {y v : V} (h : shade adj y v = 1) : v ∈ returning adj y := by
  unfold shade at h
  split_ifs at h with arc col ret <;> first | contradiction | exact mem_filter.mpr ⟨col,ret⟩

omit [Fintype V] [DecidableEq V] in
theorem mode_lt (u v : V) : mode adj u v < 3 := by unfold mode; split_ifs <;> decide

/-- The only input from the numerical certificate is a finite list of Boolean checks, each of
which concerns the orientation and colours of four vertices. Everything else is counted on
the actual digraph and its actual 32 non-root vertices. -/
theorem no_top_of_checked_blocks (H : Amb11 adj) (y : V) (top : TopFrame adj y)
    (card : Fintype.card V = 33)
    (checked : ∀ i : Fin 16, checkPaletteBlock (returning adj y).card i.val = true) : False := by
  classical
  let B := population y
  let col := shade adj y
  let rho := (returning adj y).card
  let w := fun S u => weights rho (sampleKey adj col S u)
  let bias := fun S u => constant rho (col u) (w S u)
  let eff := fun S u v => effect (w S u) (col u) (col v) (mode adj u v)
  have count : B.card = 32 := by simp [B,population,card]
  apply CH.CompromiseGeneric.FlagExtension.excludes_affine B 3 (by omega) bias eff
  · intro S hS u hu
    exact frame_population_bound H y top u ((mem_powersetCard.mp hS).1 hu) (w S u)
  intro T ht
  obtain ⟨subset, size⟩ := mem_powersetCard.mp ht
  have reduce : (∑ v ∈ T, ∑ u ∈ T.erase v, (bias (T.erase v) u +
      ((∑ x ∈ T.erase v, eff (T.erase v) u x) + ((B \ T.erase v).card : ℤ)*eff (T.erase v) u v))) =
      ∑ v ∈ T, ∑ u ∈ T.erase v, rawTerm (adj := adj) rho col (T.erase v) u v := by
    apply sum_congr rfl
    intro v hv
    have n : (B \ T.erase v).card = 29 := by
      rw [card_sdiff_of_subset ((erase_subset _ _).trans subset),count,card_erase_of_mem hv,size]
    apply sum_congr rfl
    intro u _
    rw [n]
    dsimp [bias,eff,rawTerm,w]
    ring
  rw [reduce]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,s₁,s₂,s₃,shape⟩ := sorted_four T col size
  have ma : a ∈ T := shape ▸ by simp
  have mb : b ∈ T := shape ▸ by simp
  have mc : c ∈ T := shape ▸ by simp
  have md : d ∈ T := shape ▸ by simp
  have capacity : (∑ v ∈ T, if col v = 1 then 1 else 0) ≤ rho := by
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    exact card_le_card (fun v hv => return_of_shade (mem_filter.mp hv).2)
  rw [shape] at capacity ⊢
  rw [sum_insert (by simp [ab,ac,ad]),sum_insert (by simp [bc,bd]),
    sum_insert (by simp [cd]),sum_singleton] at capacity
  rw [score_on_four H rho col a b c d ab ac ad bc bd cd]
  apply positive_of_blocks rho checked _ _ _ _ _ _ _ _ _ _ ⟨s₁,s₂,s₃,shade_lt y d⟩
    (by omega) ⟨mode_lt a b,mode_lt a c,mode_lt a d,mode_lt b c,mode_lt b d,mode_lt c d⟩
  have pair (x₁ x₂ : V) (m₁ : x₁ ∈ T) (m₂ : x₂ ∈ T) :=
    legal_mode_pair H y top (subset m₁) (subset m₂)
  simp only [permitted, pair a b ma mb, pair a c ma mc, pair a d ma md, pair b c mb mc,
    pair b d mb md, pair c d mc md,legal_mode_triangle H, Bool.true_and,col]

end CH.CompromiseEleven.Flags

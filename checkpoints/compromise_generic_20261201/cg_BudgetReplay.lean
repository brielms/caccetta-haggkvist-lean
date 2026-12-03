import checkpoints.compromise_generic_20261201.cg_BudgetTable
import checkpoints.compromise_generic_20261201.cg_BudgetSample
import checkpoints.compromise_generic_20261201.cg_FlagExtension

namespace CH.CompromiseGeneric.BudgetTable
open Finset Four
open CH.CompromiseEleven.Flags (mode sampleKey allowedPair allowedArc permitted noTriangle sorted_four)

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

omit [DecidableEq V] in
theorem triangle_modes (di : ∀ x y, adj x y → ¬ adj y x)
    (tri : ∀ x y z, adj x y → adj y z → ¬ adj z x) (u v w : V) :
    noTriangle (mode adj u v) (mode adj u w) (mode adj v w) = true := by
  have one (x y : V) : mode adj x y = 1 ↔ adj x y := by unfold mode; split_ifs <;> simp_all
  have two (x y : V) : mode adj x y = 2 ↔ adj y x := by unfold mode; split_ifs <;> simp_all
  have forward := tri u v w
  have back := tri u w v
  simp [noTriangle,one,two]
  tauto

/-- A table checked on all legal coloured four-label samples excludes every population
satisfying its affine tests. The ambient graph, all four colour sizes and the table are free. -/
theorem excludes_forms (s : Shape) (forms : Forms)
    (checked : ∀ p : Fin 256, checkPalette (affineTerm (extensions s) forms) (admit s) p.val = true)
    (B : Finset V) (col : V → ℕ) (count : B.card = s.degree+s.neutrals+s.maxIn) (room : 4 ≤ B.card)
    (bounded : ∀ u ∈ B, col u < 4) (capacity : ∀ i < 4, (B.filter (fun x => col x = i)).card = size s i)
    (lo : ∀ u, ¬ adj u u) (di : ∀ u v, adj u v → ¬ adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (arcs : ∀ u ∈ B, ∀ v ∈ B, adj u v → allowedArc (col u) (col v) = true)
    (valid : ∀ T ∈ B.powersetCard 3, ∀ u ∈ T, forms.bias (sampleKey adj col T u) (col u) +
      (∑ x ∈ B, forms.rate (sampleKey adj col T u) (col u) (col x) (mode adj u x)) ≤ 0) : False := by
  classical
  let key := fun T u => sampleKey adj col T u
  let f := fun T u x => forms.rate (key T u) (col u) (col x) (mode adj u x)
  apply FlagExtension.excludes_affine B 3 room (fun T u => forms.bias (key T u) (col u)) f
  · intro S hs u hu
    exact valid S hs u hu
  intro T ht
  obtain ⟨sub,s4⟩ := mem_powersetCard.mp ht
  have reduce : (∑ v ∈ T, ∑ u ∈ T.erase v, (forms.bias (key (T.erase v) u) (col u) +
      ((∑ x ∈ T.erase v, f (T.erase v) u x) + ((B \ T.erase v).card : ℤ)*f (T.erase v) u v))) =
      ∑ v ∈ T, ∑ u ∈ T.erase v, rawTerm (adj := adj) (extensions s) forms col (T.erase v) u v := by
    apply sum_congr rfl
    intro v hv
    have n : (B \ T.erase v).card = extensions s := by
      rw [card_sdiff_of_subset ((erase_subset _ _).trans sub),count,card_erase_of_mem hv,s4]; rfl
    apply sum_congr rfl
    intro u _
    rw [n]
    dsimp [key,f,rawTerm]
    ring
  rw [reduce]
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,s₁,s₂,s₃,shape⟩ := sorted_four T col s4
  have ma : a ∈ B := sub (shape ▸ by simp)
  have mb : b ∈ B := sub (shape ▸ by simp)
  have mc : c ∈ B := sub (shape ▸ by simp)
  have md : d ∈ B := sub (shape ▸ by simp)
  have bound (i : ℕ) (hi : i < 4) : copies i (col a) (col b) (col c) (col d) ≤ size s i := by
    have less : (T.filter (fun x => col x = i)).card ≤ (B.filter (fun x => col x = i)).card :=
      card_le_card (fun x hx => mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
    rw [capacity i hi] at less
    have h : (∑ x ∈ T, if col x = i then 1 else 0) ≤ size s i := by
      rwa [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one]
    rw [shape,sum_insert (by simp [ab,ac,ad]),sum_insert (by simp [bc,bd]),sum_insert (by simp [cd]),
      sum_singleton] at h
    simpa only [copies,beq_iff_eq,Nat.add_assoc] using h
  have pair (u v : V) (hu : u ∈ B) (hv : v ∈ B) :
      allowedPair (col u) (col v) (mode adj u v) = true := by
    by_cases uv : adj u v
    · simp [allowedPair,mode,uv,arcs _ hu _ hv uv]
    · by_cases vu : adj v u
      · simp [allowedPair,mode,uv,vu,arcs _ hv _ hu vu]
      · simp [allowedPair,mode,uv,vu]
  have trit (u v : V) : mode adj u v < 3 := by unfold mode; split_ifs <;> decide
  rw [shape,score_on_four lo di (extensions s) forms col a b c d ab ac ad bc bd cd]
  apply positive_of_checks _ _ checked _ _ _ _ _ _ _ _ _ _ ⟨s₁,s₂,s₃,bounded _ md⟩
    (by simp [admit,bound _ (by decide : 0<4),bound _ (by decide : 1<4),bound _ (by decide : 2<4),
      bound _ (by decide : 3<4)])
    ⟨trit _ _,trit _ _,trit _ _,trit _ _,trit _ _,trit _ _⟩
  simp only [permitted,pair _ _ ma mb,pair _ _ ma mc,pair _ _ ma md,pair _ _ mb mc,pair _ _ mb md,
    pair _ _ mc md,triangle_modes di tri,Bool.true_and]

theorem excludes (s : Shape) (weights : Nat → Row)
    (checked : ∀ p : Fin 256, checkPalette (term s weights) (admit s) p.val = true)
    (B : Finset V) (col : V → ℕ) (count : B.card = s.degree+s.neutrals+s.maxIn) (room : 4 ≤ B.card)
    (bounded : ∀ u ∈ B, col u < 4) (capacity : ∀ i < 4, (B.filter (fun x => col x = i)).card = size s i)
    (lo : ∀ u, ¬adj u u) (di : ∀ u v, adj u v → ¬adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬adj w u)
    (arcs : ∀ u ∈ B, ∀ v ∈ B, adj u v → allowedArc (col u) (col v) = true)
    (valid : ∀ u ∈ B, ∀ w : Row, bias s (col u) w +
      (∑ x ∈ B, rate s (col u) (col x) (mode adj u x) w) ≤ 0) : False :=
  excludes_forms s ⟨fun k a => bias s a (weights k),fun k a b m => rate s a b m (weights k)⟩
    checked B col count room bounded capacity lo di tri arcs
    (fun _ ht u hu => valid u ((mem_powersetCard.mp ht).1 hu) _)

end CH.CompromiseGeneric.BudgetTable

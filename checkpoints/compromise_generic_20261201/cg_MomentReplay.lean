import checkpoints.compromise_generic_20261201.cg_MomentPopulation
import checkpoints.compromise_generic_20261201.cg_RootReplay

namespace CH.CompromiseGeneric.PairMoment
open Finset Four BudgetTable
open CH.CompromiseEleven.Flags (mode sampleKey allowedPair allowedArc permitted sorted_four)

variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

/-- The sum of all rooted affine observations is bounded by its whole-population tests. -/
theorem affine_nonpos (B : Finset V) (s : Shape) (forms : Forms) (col : V → ℕ)
    (count : B.card = s.degree+s.neutrals+s.maxIn)
    (valid : ∀ S ∈ B.powersetCard 3, ∀ u ∈ S, forms.bias (sampleKey adj col S u) (col u) +
      (∑ x ∈ B, forms.rate (sampleKey adj col S u) (col u) (col x) (mode adj u x)) ≤ 0) :
    (∑ T ∈ B.powersetCard 4, ∑ v ∈ T, ∑ u ∈ T.erase v,
      rawTerm (adj := adj) (extensions s) forms col (T.erase v) u v) ≤ 0 := by
  apply FlagExtension.rooted_extension_nonpos
  intro S hs u hu
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  have k : extensions s = (B \ S).card := by rw [card_sdiff_of_subset sub,count,sz]; rfl
  let effect := fun x => forms.rate (sampleKey adj col S u) (col u) (col x) (mode adj u x)
  let c := forms.bias (sampleKey adj col S u) (col u)
  change (∑ v ∈ B \ S, (c + (∑ x ∈ S, effect x) + (extensions s : ℤ)*effect v)) ≤ 0
  simp_rw [add_assoc c]
  rw [k,sum_add_distrib,sum_const,nsmul_eq_mul,FlagExtension.extension_sum B S sub effect,← mul_add]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (valid S hs u hu)

/-- Every local flag score exceeds its observed squares, whereas the sum of affine
scores is nonpositive and the sum of those squares is nonnegative. -/
theorem excludes_adjusted (s : Shape) (weights : ℕ → Row) (factors : ℕ → Factors)
    (extra : Finset V → ℤ) (correction : FullFour.Score)
    (checked : ∀ p : Fin 256, FullFour.checkPalette
      (fun a b c d ab ac ad bc bd cd => netScore s weights (fun p => dot (factors p)) a b c d ab ac ad bc bd cd +
        correction a b c d ab ac ad bc bd cd)
      (admit s) p.val = true)
    (B : Finset V) (col : V → ℕ) (count : B.card = s.degree+s.neutrals+s.maxIn) (room : 4 ≤ B.card)
    (bounded : ∀ u ∈ B, col u < 4) (capacity : ∀ i < 4, (B.filter (fun x => col x = i)).card = size s i)
    (lo : ∀ u, ¬ adj u u) (di : ∀ u v, adj u v → ¬ adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (arcs : ∀ u ∈ B, ∀ v ∈ B, adj u v → allowedArc (col u) (col v) = true)
    (valid : ∀ u ∈ B, ∀ w : Row, bias s (col u) w +
      (∑ x ∈ B, rate s (col u) (col x) (mode adj u x) w) ≤ 0)
    (nonpositive : (∑ T ∈ B.powersetCard 4, extra T) ≤ 0)
    (on_four : ∀ a b c d : V, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      extra {a,b,c,d} = correction (col a) (col b) (col c) (col d) (mode adj a b) (mode adj a c)
        (mode adj a d) (mode adj b c) (mode adj b d) (mode adj c d)) : False := by
  classical
  let gram : Gram := fun p => dot (factors p)
  let forms : Forms := ⟨fun k a => bias s a (weights k),fun k a b m => rate s a b m (weights k)⟩
  let affine := fun (T : Finset V) => ∑ v ∈ T, ∑ u ∈ T.erase v,
    rawTerm (adj := adj) (extensions s) forms col (T.erase v) u v
  let sq := fun (T : Finset V) => observed (adj := adj) (extensions s) gram col T
  have a0 : (∑ T ∈ B.powersetCard 4, affine T) ≤ 0 :=
    affine_nonpos B s forms col count (fun _ ht u hu => valid u ((mem_powersetCard.mp ht).1 hu) _)
  have s0 : 0 ≤ ∑ T ∈ B.powersetCard 4, sq T := by
    have k : extensions s = B.card-3 := by rw [count]; rfl
    simpa only [sq,k,gram] using observed_nonneg (adj := adj) B factors col
  obtain ⟨T0,ht0⟩ := exists_subset_card_eq room
  have live : (B.powersetCard 4).Nonempty := ⟨T0,mem_powersetCard.mpr ht0⟩
  suffices pos : ∀ T ∈ B.powersetCard 4, 0 < affine T - sq T + extra T by
    have both := sum_pos pos live
    rw [sum_add_distrib,sum_sub_distrib] at both
    omega
  intro T ht
  obtain ⟨sub,s4⟩ := mem_powersetCard.mp ht
  dsimp only [affine,sq]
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
  rw [shape]
  rw [score_on_four lo di (extensions s) forms col a b c d ab ac ad bc bd cd,
    observed_four di (extensions s) gram col a b c d ab ac ad bc bd cd,on_four a b c d ab ac ad bc bd cd]
  change 0 < netScore s weights gram _ _ _ _ _ _ _ _ _ _ + correction _ _ _ _ _ _ _ _ _ _
  apply FullFour.positive_of_checks _ _ checked _ _ _ _ _ _ _ _ _ _ ⟨s₁,s₂,s₃,bounded _ md⟩
    (by simp [admit,bound _ (by decide : 0<4),bound _ (by decide : 1<4),bound _ (by decide : 2<4),
      bound _ (by decide : 3<4)])
    ⟨trit _ _,trit _ _,trit _ _,trit _ _,trit _ _,trit _ _⟩
  simp only [permitted,pair _ _ ma mb,pair _ _ ma mc,pair _ _ ma md,pair _ _ mb mc,pair _ _ mb md,
    pair _ _ mc md,triangle_modes di tri,Bool.true_and]

/-- The unadjusted two-anchor certificate. -/
theorem excludes (s : Shape) (weights : ℕ → Row) (factors : ℕ → Factors)
    (checked : ∀ p : Fin 256, FullFour.checkPalette (netScore s weights (fun p => dot (factors p)))
      (admit s) p.val = true)
    (B : Finset V) (col : V → ℕ) (count : B.card = s.degree+s.neutrals+s.maxIn) (room : 4 ≤ B.card)
    (bounded : ∀ u ∈ B, col u < 4) (capacity : ∀ i < 4, (B.filter (fun x => col x = i)).card = size s i)
    (lo : ∀ u, ¬ adj u u) (di : ∀ u v, adj u v → ¬ adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (arcs : ∀ u ∈ B, ∀ v ∈ B, adj u v → allowedArc (col u) (col v) = true)
    (valid : ∀ u ∈ B, ∀ w : Row, bias s (col u) w +
      (∑ x ∈ B, rate s (col u) (col x) (mode adj u x) w) ≤ 0) : False := by
  apply excludes_adjusted s weights factors (fun _ => 0) (fun _ _ _ _ _ _ _ _ _ _ => 0) _ B col count room
    bounded capacity lo di tri arcs valid (by simp) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  simpa only [add_zero] using checked

end CH.CompromiseGeneric.PairMoment

import checkpoints.fisher_ssnc.NashQClasses

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

def OnSupport (S : Finset I) (x : I → ℝ) : Prop := ∀ i, i ∉ S → x i = 0

/-- Row and equilibrium tests on every nonempty induced subgame. An ambient
density with support in S represents a density on the induced game. -/
def PrincipalRows (M : I → I → ℝ) : Prop :=
  ∀ S : Finset I, S.Nonempty → ∀ x ∈ simplex, OnSupport S x → ∃ i ∈ S, row M x i ≤ 0

def PrincipalNashBound (M : I → I → ℝ) : Prop :=
  ∀ S : Finset I, S.Nonempty → ∀ p ∈ simplex, OnSupport S p → ∀ v : ℝ,
    (∀ i ∈ S, 1 + col M p i ≤ v) → (∀ i, 0 < p i → 1 + col M p i = v) → v ≤ 1

def AllEqualizersBound (M : I → I → ℝ) : Prop :=
  ∀ p ∈ simplex, ∀ v : ℝ, (∀ i, 0 < p i → 1 + col M p i = v) → v ≤ 1

private theorem sum_on (S : Finset I) (f : I → ℝ) (h : OnSupport S f) :
    (∑ i, f i) = ∑ i : S, f i := by
  rw [Finset.sum_coe_sort]
  exact (sum_subset (subset_univ S) (fun i _ hi => h i hi)).symm

private def extend (S : Finset I) (p : S → ℝ) (i : I) : ℝ :=
  if h : i ∈ S then p ⟨i,h⟩ else 0

omit [Fintype I] in
private theorem extend_on (S : Finset I) (p : S → ℝ) : OnSupport S (extend S p) :=
  fun i hi => by simp [extend,hi]

private theorem extend_simplex (S : Finset I) {p : S → ℝ} (hp : p ∈ simplex) :
    extend S p ∈ simplex := by
  refine ⟨fun i => ?_,?_⟩
  · by_cases hi : i ∈ S <;> simp [extend,hi,hp.1]
  · rw [sum_on S _ (extend_on S p)]
    simpa [extend] using hp.2

private theorem row_restrict (M : I → I → ℝ) (S : Finset I) (p : I → ℝ)
    (h : OnSupport S p) (i : S) :
    row M p i = row (fun a b : S => M a b) (fun a : S => p a) i :=
  sum_on S _ (fun j hj => by simp [h j hj])

private theorem col_restrict (M : I → I → ℝ) (S : Finset I) (p : I → ℝ)
    (h : OnSupport S p) (i : S) :
    col M p i = col (fun a b : S => M a b) (fun a : S => p a) i :=
  sum_on S _ (fun j hj => by simp [h j hj])

private theorem pos_index {p : I → ℝ} (hp : p ∈ simplex) : ∃ i, 0 < p i := by
  by_contra! h
  have zero (i : I) : p i = 0 := le_antisymm (h i) (hp.1 i)
  have := hp.2
  simp [zero] at this

private theorem positive_payoff (M : I → I → ℝ) {S : Finset I} {x p : I → ℝ}
    (hp : p ∈ simplex) (hs : OnSupport S p) (bad : ∀ i ∈ S, 0 < row M x i) :
    0 < payoff M x p := by
  obtain ⟨j,hj⟩ := pos_index hp
  have inside : j ∈ S := by by_contra h; exact (ne_of_gt hj) (hs j h)
  apply sum_pos'
  · intro i _
    by_cases hi : i ∈ S
    · exact mul_nonneg (hp.1 i) (bad i hi).le
    · simp [hs i hi]
  · exact ⟨j,mem_univ _,mul_pos hj (bad j inside)⟩

private theorem negative_game (M : I → I → ℝ) (w p : I → ℝ) :
    payoff (fun i j => -M i j) w p = -payoff M w p := by
  simp only [payoff,row,neg_mul,sum_neg_distrib,mul_neg]

private theorem restrict_simplex (S : Finset I) {w : I → ℝ} (hw : w ∈ simplex)
    (hs : OnSupport S w) : (fun i : S => w i) ∈ simplex :=
  ⟨fun i => hw.1 i,(sum_on S w hs).symm.trans hw.2⟩

private theorem principal_rows_iff (M : I → I → ℝ) : PrincipalRows M ↔ PrincipalCertificates M := by
  constructor
  · intro allRows
    apply principal_of_subtype
    intro S hn
    let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
    let m := fun i j : S => M i j
    obtain ⟨p,hp,h⟩ := fair_of_no_bad (fun i j => -m i j) (by
      rintro ⟨w,hw,bad⟩
      obtain ⟨i,hi,small⟩ := allRows S hn (extend S w) (extend_simplex S hw) (extend_on S w)
      rw [row_restrict M S _ (extend_on S w) ⟨i,hi⟩] at small
      have b := bad (⟨i,hi⟩ : S)
      simp only [row,neg_mul,sum_neg_distrib,neg_lt_zero] at b
      exact (not_lt_of_ge small) (by simpa [row,extend,m] using b))
    refine ⟨p,hp,fun j => ?_⟩
    have b := h j
    simpa [m,col,mul_neg,sum_neg_distrib] using b
  · intro h S hn w hw hs
    obtain ⟨p,hp,ps,good⟩ := h S hn
    by_contra! bad
    have pos := positive_payoff M hp ps bad
    rw [payoff_transpose] at pos
    apply (not_lt_of_ge (sum_nonpos (s := univ) (f := fun j => w j * col M p j) ?_)) pos
    intro j _
    by_cases hj : j ∈ S
    · exact mul_nonpos_of_nonneg_of_nonpos (hw.1 j) (good j hj)
    · simp [hs j hj]

/-- If the row law first fails on S, the maximizing player's minimax weight has
full support. Complementary slackness then makes every column of the opponent's
strategy equal, giving a violating symmetric Nash equilibrium on S. -/
private theorem rows_of_principal_nash (M : I → I → ℝ) (nash : PrincipalNashBound M) :
    PrincipalRows M := by
  intro S
  refine Finset.strongInductionOn S ?_
  intro S ih hn x hx xs
  by_contra! bad
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  let m := fun i j : S => M i j
  obtain ⟨w,hw,p,hp,hgame⟩ := exists_saddle (fun i j => -m i j)
  have saddle (z) (hz : z ∈ simplex) (r) (hr : r ∈ simplex) :
      payoff m z p ≤ payoff m w r := by
    simpa only [negative_game,neg_le_neg_iff] using hgame z hz r hr
  let value := payoff m w p
  have lower (i : S) : value ≤ row m w i := by
    simpa only [value,payoff_point_right] using saddle w hw (point i) (point_mem i)
  have upper (i : S) : col m p i ≤ value := by
    simpa only [value,payoff_point_left] using saddle (point i) (point_mem i) p hp
  have pos : 0 < value := by
    have posx : 0 < payoff m (fun i : S => x i) p :=
      positive_payoff (S := univ) m hp (fun j hj => (hj (mem_univ j)).elim)
        (fun i _ => by change 0 < row (fun a b : S => M a b) _ i; rw [← row_restrict M S x xs]; exact bad i i.2)
    exact posx.trans_le (saddle _ (restrict_simplex S hx xs) p hp)
  have full (i : S) : 0 < w i := by
    by_contra! zero
    have wi := le_antisymm zero (hw.1 i)
    let T := S.erase i.val
    have ws : OnSupport T (extend S w) := by
      intro j hj
      by_cases eq : j = i.val
      · subst j; simpa [extend] using wi
      · by_cases sj : j ∈ S
        · exact (hj (mem_erase.mpr ⟨eq,sj⟩)).elim
        · simp [extend,sj]
    obtain ⟨j,hj⟩ := pos_index (extend_simplex S hw)
    have nonempty : T.Nonempty := ⟨j,by by_contra h; exact (ne_of_gt hj) (ws j h)⟩
    obtain ⟨k,hk,le⟩ := ih T (erase_ssubset i.2) nonempty (extend S w) (extend_simplex S hw) ws
    have ks : k ∈ S := mem_of_mem_erase hk
    rw [row_restrict M S _ (extend_on S w) ⟨k,ks⟩] at le
    have gt := pos.trans_le (lower ⟨k,ks⟩)
    exact (not_lt_of_ge le) (by simpa [m,row,extend] using gt)
  have tight (i : S) : col m p i = value := by
    apply le_antisymm (upper i)
    by_contra! strict
    have below := sum_lt_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (upper j) (hw.1 j))
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left strict (full i)⟩
    rw [← payoff_transpose,← sum_mul,hw.2,one_mul] at below
    exact (lt_irrefl value) below
  have each (i : I) (hi : i ∈ S) : col M (extend S p) i = value := by
    rw [col_restrict M S _ (extend_on S p) ⟨i,hi⟩]
    simpa [col,extend,m] using tight ⟨i,hi⟩
  have bound := nash S hn _ (extend_simplex S hp) (extend_on S p) (1+value)
    (fun i hi => by rw [each i hi]) (fun i hi => by
      have inside : i ∈ S := by by_contra h; exact (ne_of_gt hi) (extend_on S p i h)
      rw [each i inside])
  linarith only [pos,bound]

/-- These equivalences apply to the nonempty induced subgames of any matrix.
Taking M = qGain q A gives pointwise weighted CH, its LP dual, the maximizing
Nash bound and the support-equalizer bound for I + q Aᵀ. -/
theorem four_way_principal (M : I → I → ℝ) :
    (PrincipalRows M ↔ PrincipalCertificates M) ∧
    (PrincipalCertificates M ↔ PrincipalNashBound M) ∧
    (PrincipalNashBound M ↔ AllEqualizersBound M) := by
  have dr := principal_rows_iff M
  have de : PrincipalCertificates M → AllEqualizersBound M :=
    fun d p hp v h => value_le_of_principal d hp h
  have en : AllEqualizersBound M → PrincipalNashBound M :=
    fun e _ _ p hp _ v _ h => e p hp v h
  have nd : PrincipalNashBound M → PrincipalCertificates M :=
    fun h => dr.mp (rows_of_principal_nash M h)
  exact ⟨dr,⟨en ∘ de,nd⟩,⟨de ∘ nd,en⟩⟩

theorem q_four_way (q : ℕ) (A : I → I → Prop) :
    (PrincipalRows (qGain q A) ↔ PrincipalCertificates (qGain q A)) ∧
    (PrincipalCertificates (qGain q A) ↔ PrincipalNashBound (qGain q A)) ∧
    (PrincipalNashBound (qGain q A) ↔ AllEqualizersBound (qGain q A)) :=
  four_way_principal _

theorem q_gain_out_load (q : ℕ) (A : I → I → Prop) {w : I → ℝ} (hw : w ∈ simplex) (i : I) :
    1 + row (qGain q A) w i = qLoad q (fun u z => A z u) w i := by
  have h := q_gain_load q (fun u z => A z u) hw i
  convert h using 2
  unfold row col qGain
  apply sum_congr rfl
  intro j _
  rw [mul_comm]
  simp only [eq_comm]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.four_way_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.four_way_principal

/-- info: 'LeanCH.Fisher.q_four_way' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_four_way

/-- info: 'LeanCH.Fisher.q_gain_out_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_gain_out_load

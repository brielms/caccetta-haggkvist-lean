import checkpoints.shen_extension.RankedThinning
import checkpoints.shen_extension.NativeReturnAccounts

namespace LeanCH.BR.RankedReachPrice
open Finset BRq2 BRq3 BR45 WeightedSD BRsub

/-- Removing b from an exactly column-priced graph records the entire
weighted row shortfall as a single outgoing-head term at b. -/
theorem erase_balance {q D S b p} (bv : b ∈ S)
    (flat : ∀ j ∈ S, col q D S p j = mass S p) (w : ℕ → ℚ) :
    let U := S.erase b
    (∑i ∈ U,p i*(row q D U w i-mass U w)) = p b*(mass U w-q*mass (outN D U b) w) := by
  intro U
  have cols (j) (ju : j ∈ U) :
      col q D U p j = mass S p-(q:ℚ)*(if D b j=true then p b else 0) := by
    have c := flat j (mem_of_mem_erase ju)
    rw [col,inW_erase bv] at c
    unfold col
    dsimp [U]
    linarith only [c]
  have expand (j) (ju : j ∈ U) : w j*col q D U p j =
      w j*mass S p-((q:ℚ)*p b)*(if D b j=true then w j else 0) := by
    rw [cols j ju]
    split <;> ring
  have dual := (Closure.NativeReturnAccounts.balance q D U w p).trans (sum_congr rfl expand)
  have sm : mass U p+p b=mass S p := sum_erase_add S p bv
  simp only [mul_sub,sum_sub_distrib,←sum_mul,←mul_sum] at dual ⊢
  change (∑i ∈ U,p i*row q D U w i) = mass U w*mass S p-
    ((q:ℚ)*p b)*outW D U w b at dual
  rw [dual,outW_eq_mass]
  change _ - mass U p*mass U w = _
  rw [←sm]
  ring

/-- Native row bounds inside and outside any reached set impose a price on
the missed nonparents. The candidate forward vector may be completely new. -/
theorem missed_mass {q D S b p} (bv : b ∈ S) (loop : D b b = false)
    (flat : ∀ j ∈ S, col q D S p j = mass S p) (nn : ∀ i ∈ S, 0 ≤ p i)
    (w : ℕ → ℚ) {R : Finset ℕ} {t : ℚ}
    (inside : R ⊆ S.erase b \ inN D (S.erase b) b)
    (inner : ∀ i ∈ R, t ≤ row q D (S.erase b) w i - mass (S.erase b) w)
    (outer : ∀ i ∈ S.erase b \ R, -((q : ℚ) - 1) * t ≤ row q D (S.erase b) w i - mass (S.erase b) w) :
    let U := S.erase b
    p b*((q:ℚ)*mass (outN D U b) w-mass U w) ≤
      (q:ℚ)*t*mass ((U\inN D U b)\R) p := by
  intro U
  let P := inN D U b
  let z (i : ℕ) := p i*(row q D U w i - mass U w)
  have ru : R ⊆ U := inside.trans sdiff_subset
  have nnU (i) (im : i ∈ U) := nn i (mem_of_mem_erase im)
  have inSum := sum_le_sum (s:=R) (fun j jm => mul_le_mul_of_nonneg_left (inner j jm) (nnU j (ru jm)))
  have outSum := sum_le_sum (s:=U\R) (fun j jm => mul_le_mul_of_nonneg_left (outer j jm) (nnU j (mem_sdiff.mp jm).1))
  simp only [←sum_mul] at inSum outSum
  change mass R p*t ≤ ∑i ∈ R,z i at inSum
  change mass (U\R) p*(-((q:ℚ)-1)*t) ≤ ∑i ∈ U\R,z i at outSum
  have total := sum_sdiff ru (f:=z)
  have allZ := erase_balance bv flat w
  change (∑i ∈ U,z i) = _ at allZ
  rw [allZ] at total
  have parent : (q:ℚ)*mass P p=mass U p := by
    have c := flat b bv
    rw [col,inW_erase bv] at c
    simp only [loop,Bool.false_eq_true,ite_false,add_zero] at c
    have eq : inW D U p b=mass P p := by simp [mass,P,inN,inW,sum_filter]
    change p b+q*inW D U p b=mass S p at c
    rw [eq] at c
    have split : mass U p+p b=mass S p := sum_erase_add S p bv
    linarith only [c,split]
  have split1 : mass (U\R) p + mass R p=mass U p := sum_sdiff ru
  have split2 : mass (U\P) p+mass P p=mass U p := sum_sdiff (filter_subset _ _)
  have split3 : mass ((U\P)\R) p+mass R p=mass (U\P) p := sum_sdiff inside
  change _ ≤ (q:ℚ)*t*mass ((U\P)\R) p
  nlinarith only [total,inSum,outSum,congrArg (fun x : ℚ=>x*t) split1,
    congrArg (fun x : ℚ=>(q:ℚ)*x*t) split1,congrArg (fun x : ℚ=>(q:ℚ)*x*t) split2,
    congrArg (fun x : ℚ=>(q:ℚ)*x*t) split3,congrArg (fun x : ℚ=>x*t) parent]

#print axioms erase_balance
#print axioms missed_mass
/-- A priced, thinned head bank at b must miss this much nonparent mass.
The right-hand side uses the minimum surplus on the actual reached rows. -/
theorem menu_bill {q D E S b p w H} (two : 2 ≤ q) (free : QFree D S q) (bv : b ∈ S)
    (flat : ∀ j ∈ S, col q D S p j = mass S p) (nn : ∀ i ∈ S, 0 ≤ p i)
    (edges : ∀ i j, E i j = true → D i j = true) (hs : H ⊆ outN D (S.erase b) b)
    (live : H.Nonempty) (pos : ∀ i ∈ S.erase b, 0 ≤ w i)
    (pay : RankedHeadChoices.RowBills q E (S.erase b) H w (q - 2)) :
    let U := S.erase b
    let R := ballSet E U H (q-2)
    ∃ i ∈ R, (∀ j ∈ R,row q E U w i ≤ row q E U w j) ∧
      p b*((q:ℚ)*mass (outN D U b) w-mass U w) ≤
        (q:ℚ)*(row q E U w i-mass U w)*mass ((U\inN D U b)\R) p := by
  intro U R
  obtain ⟨h,hm⟩ := live
  have inside : R ⊆ U\inN D U b := by
    intro j jr
    obtain ⟨v,vm,hit⟩ := mem_ballSet.mp jr
    obtain ⟨ju,k,le,path⟩ := mem_ball.mp hit
    refine mem_sdiff.mpr ⟨ju,fun pr => ?_⟩
    exact free b (k+1+1) (by omega) (by omega)
      (.step (mem_of_mem_erase (outN_subset (hs vm))) (mem_outN.mp (hs vm)).2
        (((walk_sub edges path).mono (erase_subset _ _)).snoc bv (mem_inN.mp pr).2))
  have rl : R.Nonempty := ⟨h,mem_ballSet.mpr ⟨h,hm,mem_ball.mpr ⟨outN_subset (hs hm),0,Nat.zero_le _,.refl _⟩⟩⟩
  obtain ⟨i,im,least⟩ := R.exists_min_image (row q E U w) rl
  have rowLe (v) : row q E U w v ≤ row q D U w v := by
    simp only [row,outW_eq_mass]
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    exact mass_mono (fun _ jm => mem_outN.mpr ⟨outN_subset jm,edges _ _ (mem_outN.mp jm).2⟩)
      (fun j jm => pos j (outN_subset jm))
  refine ⟨i,im,least,missed_mass bv (Bool.eq_false_iff.mpr (loopfree free (by omega) bv)) flat nn w inside ?_ ?_⟩
  · exact fun j jm => sub_le_sub_right ((least j jm).trans (rowLe j)) _
  · intro j jm
    have bill := (pay i im).2 j jm
    linarith only [bill,rowLe j]

private theorem native_reach {q D S b} (two : 2 ≤ q) (bv : b ∈ S) (sat : BRsub.Sat q D S) :
    let U := S.erase b
    U\inN D U b ⊆ ballSet D U (outN D U b) (q-2) := by
  intro U j jm
  obtain ⟨ju,off⟩ := mem_sdiff.mp jm
  have ne := (mem_erase.mp ju).1
  have absent : D j b ≠ true := fun edge => off (mem_inN.mpr ⟨ju,edge⟩)
  obtain ⟨_,_,le,path⟩ := mem_ball.mp (sat b bv j (mem_of_mem_erase ju) absent)
  obtain ⟨k,short,clean⟩ := path.fromStart
  cases clean with
  | refl => exact (ne rfl).elim
  | step hv ed tail => exact mem_ballSet.mpr ⟨_,mem_outN.mpr ⟨hv,ed⟩,mem_ball.mpr ⟨ju,_,by omega,tail⟩⟩

/-- On a saturated puncture with flat positive column prices, the native
heads of any label cannot pay in the native graph at *any* new forward prices. -/
theorem native_heads_blocked {q D S b p} (two : 2 ≤ q) (free : QFree D S q)
    (bv : b ∈ S) (sat : BRsub.Sat q D S) (positive : ∀ i ∈ S, 0 < p i)
    (flat : ∀ j ∈ S, col q D S p j = mass S p) (w : ℕ → ℚ) (pos : ∀ i ∈ S.erase b, 0 ≤ w i)
    (pay : RankedHeadChoices.RowBills q D (S.erase b) (outN D (S.erase b) b) w (q - 2)) :
    (q:ℚ)*mass (outN D (S.erase b) b) w ≤ mass (S.erase b) w := by
  by_cases live : (outN D (S.erase b) b).Nonempty
  · obtain ⟨_,_,_,bound⟩ := menu_bill two free bv flat (fun j jm=>(positive j jm).le)
      (fun _ _ edge=>edge) Subset.rfl live pos pay
    rw [sdiff_eq_empty_iff_subset.mpr (native_reach two bv sat)] at bound
    simp only [mass,sum_empty,mul_zero] at bound
    by_contra! heavy
    exact (not_lt_of_ge bound) (mul_pos (positive b bv) (sub_pos.mpr heavy))
  · rw [not_nonempty_iff_eq_empty.mp live]
    simpa [mass] using (mass_nonneg pos)

#print axioms menu_bill
#print axioms native_heads_blocked

/-- A flat smaller child supplies its own strictly positive dual prices.
The native-head obstruction then holds simultaneously for every second deletion. -/
theorem flat_child {q D S} (two : 2 ≤ q) (free : QFree D S q)
    (sat : BRsub.Sat q D S) (small : SmallRow q D S) (z : ℕ → ℚ)
    (zp : ∀ i ∈ S, 0 < z i) (zm : mass S z = 1) (zr : ∀ i ∈ S, row q D S z i = 1) :
    ∃ p : ℕ→ℚ, (∀i ∈ S,0<p i) ∧ mass S p=1 ∧ (∀j ∈ S,col q D S p j=1) ∧
      ∀ b ∈ S, ∀ w : ℕ→ℚ, (∀i ∈ S.erase b,0 ≤ w i) →
      RankedHeadChoices.RowBills q D (S.erase b) (outN D (S.erase b) b) w (q-2) →
      (q:ℚ)*mass (outN D (S.erase b) b) w ≤ mass (S.erase b) w := by
  obtain ⟨_,p,pp,pm,pc⟩ := normalized_pair_of_no_strict two z zp zm
    (fun i im=>(zr i im).ge) small.not_strictPositiveRows
  exact ⟨p,pp,pm,pc,fun _ bv _ pos pay => native_heads_blocked two free bv sat pp
    (fun j jm=>(pc j jm).trans pm.symm) _ pos pay⟩

#print axioms flat_child


open RankedThinning in
/-- Pay a genuinely underweight chain by increasing the price of one final
head. L is the proposed total after the deposit; all score tests below use
the old weights. No flatness, saturation, or smaller-order premise is used. -/
theorem pair_of_reserve {q D U V} (two : 2 ≤ q) (us : U ⊆ V) (room : U.card + 1 < V.card)
    (w : ℕ → ℚ) (pos : ∀ i ∈ U, 0 < w i) (C : ℕ → Finset ℕ) (start : C 0 ⊆ U)
    (nested : ∀ k < q - 1, C (k + 1) ⊆ C k) (live : (C (q - 1)).Nonempty)
    (L : ℚ) (reserve : mass U w ≤ L)
    (steps : ∀ k < q - 1, ∀ i ∈ C (k + 1), L < row q D (C k) w i ∧
      ∀ j ∈ U, (q : ℚ) * L ≤ ((q : ℚ) - 1) * row q D (C k) w i + row q D U w j)
    (bill : (q : ℚ) * (mass U w - mass (C (q - 1)) w) < ((q : ℚ) - 1) * L) :
    Closure.RankedMerge.PairPays q D V := by
  classical
  let H := C (q-1)
  obtain ⟨h,hh⟩ := live
  have support (k) (bound : k ≤ q-1) : C k ⊆ U := by
    induction k with
    | zero => exact start
    | succ k ih => exact (nested k (by omega)).trans (ih (by omega))
  let z := addWeightAt w h (L-mass U w)
  have inc (i) : w i ≤ z i := by
    by_cases same : i=h <;> simp [z,addWeightAt,same,sub_nonneg.mpr reserve]
  have zp (j) (ju : j ∈ U) : 0<z j := (pos j ju).trans_le (inc j)
  have mu : mass U z=L := by
    rw [show z=addWeightAt w h (L-mass U w) by rfl,
      mass_addWeightAt (support _ le_rfl hh)]
    ring
  have mh : mass H z=mass H w+(L-mass U w) := mass_addWeightAt hh w _
  have larger {S T : Finset ℕ} (sub : S ⊆ T) (tu : T ⊆ U) (i) :
      row q D S w i ≤ row q D T z i := by
    simp only [row,outW_eq_mass]
    apply add_le_add (inc i)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    exact (sum_le_sum (fun j _ => inc j)).trans (mass_mono
      (fun j jm => mem_outN.mpr ⟨sub (outN_subset jm),(mem_outN.mp jm).2⟩)
      (fun j jm => (zp j (tu (outN_subset jm))).le))
  have scale : (0:ℚ) ≤ (q:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q by omega))
  have within (k) : rounds q D U z k ⊆ U := by
    cases k with
    | zero => exact Subset.rfl
    | succ k => rw [←best_eq_rounds]; exact sdiff_subset
  have fits (k) (bound : k ≤ q-1) : C k ⊆ rounds q D U z k := by
    induction k with
    | zero => exact start
    | succ k ih =>
      intro i im
      have earlier := ih (by omega)
      have ⟨strict,compare⟩ := steps k (by omega) i im
      have lift := larger earlier (within k) i
      refine mem_filter.mpr ⟨earlier (nested k (by omega) im),?_⟩
      unfold pays
      rw [←outW_eq_mass]
      change mass U z < row q D (rounds q D U z k) z i ∧ _
      refine ⟨mu ▸ strict.trans_le lift,fun j ju => ?_⟩
      change mass U z ≤ ((q:ℚ)-1)*(row q D (rounds q D U z k) z i-mass U z)+row q D U z j
      rw [mu]
      linarith only [compare j ju,mul_le_mul_of_nonneg_left lift scale,
        larger (S:=U) Subset.rfl Subset.rfl j]
  apply (pair_iff (by omega : 1 ≤ q)).mpr
  refine ⟨U,us,room,z,zp,?_⟩
  rw [best_eq_rounds,show q-2+1=q-1 by omega,mu]
  have grows : mass H z ≤ mass (rounds q D U z (q-1)) z :=
    mass_mono (fits _ le_rfl) (fun j jm=>(zp j (within _ jm)).le)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left grows (Nat.cast_nonneg q))
  rw [mh]
  change (q:ℚ)*(mass U w-mass H w)<((q:ℚ)-1)*L at bill
  linarith only [bill]

#print axioms pair_of_reserve

/-- Starting with the native forward rounds, a positive omitted mass and
the parent-row surplus can pay the final shortfall, even at the old prices
of the entire chain. -/
theorem near_forward {q : ℕ} {D U V} (two : 2 ≤ q) (us : U ⊆ V) (room : U.card + 1 < V.card)
    (w : ℕ → ℚ) (pos : ∀ i ∈ V, 0 < w i) (δ : ℚ) (nn : 0 ≤ δ)
    (omitted : δ < mass (V \ U) w)
    (margin : ∀ j ∈ U, mass V w + (q : ℚ) * δ ≤ row q D V w j)
    (live : (Closure.ForwardMerge.rounds q D V w U (q - 1)).Nonempty)
    (shortfall : mass U w - (q : ℚ) * mass (Closure.ForwardMerge.rounds q D V w U (q - 1)) w
      < ((q : ℚ) - 1) * δ) : Closure.RankedMerge.PairPays q D V := by
  let C := Closure.ForwardMerge.rounds q D V w U
  have split : mass (V\U) w+mass U w=mass V w := sum_sdiff us
  have qp : (0:ℚ) ≤ q := Nat.cast_nonneg q
  have scale : (0:ℚ) ≤ (q:ℚ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q by omega))
  apply pair_of_reserve two us room w (fun i iu=>pos i (us iu)) C Subset.rfl
    (fun _ _ => filter_subset _ _) live (mass U w+δ) (le_add_of_nonneg_right nn)
  · intro k _ i im
    have inner : mass V w ≤ row q D (C k) w i := (mem_filter.mp im).2
    refine ⟨by linarith only [split,omitted,inner],fun j ju=>?_⟩
    have loss : outW D (V\U) w j ≤ mass (V\U) w := by
      rw [outW_eq_mass]
      exact mass_mono outN_subset (fun i iw => (pos i (mem_sdiff.mp iw).1).le)
    have full := margin j ju
    rw [row,outW_split us,mul_add] at full
    unfold row at inner ⊢
    linarith only [full,mul_le_mul_of_nonneg_left loss qp,mul_le_mul_of_nonneg_left inner scale,
      congrArg (fun x : ℚ=>(q:ℚ)*x) split]
  · change mass U w-(q:ℚ)*mass (C (q-1)) w < ((q:ℚ)-1)*δ at shortfall
    linarith only [shortfall]

/-- Failure of the ranked exit gives a quantitative deficit for every native
forward chain with a live final head and a positive parent-row surplus g. -/
theorem forward_deficit {q D U V} (two : 2 ≤ q) (us : U ⊆ V) (room : U.card + 1 < V.card)
    (no : ¬Closure.RankedMerge.PairPays q D V)
    (w : ℕ → ℚ) (pos : ∀ i ∈ V, 0 < w i) {g : ℚ} (gp : 0 < g)
    (margin : ∀ j ∈ U, mass V w + g ≤ row q D V w j)
    (live : (Closure.ForwardMerge.rounds q D V w U (q - 1)).Nonempty) :
    ((q:ℚ)-1)*min (mass (V\U) w) (g/q) ≤
      mass U w-(q:ℚ)*mass (Closure.ForwardMerge.rounds q D V w U (q-1)) w := by
  let a : ℚ := q-1
  have ap : 0<a := sub_pos.mpr (by exact_mod_cast (show 1<q by omega))
  have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  let d := mass U w-(q:ℚ)*mass (Closure.ForwardMerge.rounds q D V w U (q-1)) w
  let K := min (mass (V\U) w) (g/q)
  have cards := card_sdiff_add_card_eq_card us
  have wl : (V\U).Nonempty := card_pos.mp (by omega)
  have kp : 0<K := lt_min (sum_pos (fun i im=>pos i (mem_sdiff.mp im).1) wl) (div_pos gp qp)
  change a*K ≤ d
  by_contra! cheap
  have dk : d/a<K := (div_lt_iff₀ ap).mpr (by linarith only [cheap])
  obtain ⟨δ,lower,upper⟩ := exists_between (max_lt kp dk)
  have cost := (le_div_iff₀ qp).mp (upper.le.trans (min_le_right ..))
  have gt := (div_lt_iff₀ ap).mp ((le_max_right ..).trans_lt lower)
  exact no (near_forward two us room w pos δ ((le_max_left ..).trans lower.le)
    (upper.trans_le (min_le_left ..)) (fun j ju => by linarith only [margin j ju,cost]) live
    (show d<a*δ by linarith only [gt]))

#print axioms near_forward
#print axioms forward_deficit


/-- Every common head of the omitted vertices survives all q-1 forward
rounds: any return to an omitted vertex in this many steps closes a short
cycle. The quantitative price bound thus applies directly to native arcs. -/
theorem common_head_deficit {q D U V H} (two : 2 ≤ q) (free : QFree D V q)
    (us : U ⊆ V) (room : U.card + 1 < V.card) (no : ¬Closure.RankedMerge.PairPays q D V)
    (w : ℕ → ℚ) (pos : ∀ i ∈ V, 0 < w i) {g : ℚ} (gp : 0 < g)
    (margin : ∀ j ∈ U, mass V w + g ≤ row q D V w j)
    (hu : H ⊆ U) (live : H.Nonempty) (heads : ∀ h ∈ H, ∀ a ∈ V \ U, D a h = true) :
    ((q:ℚ)-1)*min (mass (V\U) w) (g/q) ≤ mass U w-(q:ℚ)*mass H w := by
  let C := Closure.ForwardMerge.rounds q D V w U
  have cv (k) : C k ⊆ V := by
    induction k with
    | zero => exact us
    | succ k ih => exact (filter_subset _ _).trans ih
  have far (k i) (iu : i ∈ U) (avoids : ∀a ∈ V\U,∀m ≤ k,¬Walk D V i a m) : i ∈ C k := by
    induction k generalizing i with
    | zero => exact iu
    | succ k ih =>
      refine mem_filter.mpr ⟨ih i iu (fun a am m le => avoids a am m (by omega)),?_⟩
      have eq : outN D (C k) i=outN D V i := by
        ext j
        rw [mem_outN,mem_outN]
        constructor
        · exact fun ⟨jc,ij⟩=>⟨cv _ jc,ij⟩
        · rintro ⟨jv,ij⟩
          have ju : j ∈ U := by
            by_contra off
            exact avoids j (mem_sdiff.mpr ⟨jv,off⟩) 1 (by omega) (.step jv ij (.refl j))
          exact ⟨ih j ju (fun a am m le path => avoids a am (m+1) (by omega) (.step jv ij path)),ij⟩
      have base : mass V w ≤ row q D V w i := by linarith only [margin i iu,gp]
      change mass V w ≤ row q D (C k) w i
      simpa only [row,outW_eq_mass,eq] using base
  have inside : H ⊆ C (q-1) := by
    intro i im
    apply far _ i (hu im)
    intro a am m le path
    exact free a (m+1) (by omega) (by omega) (.step (us (hu im)) (heads i im a am) path)
  have loss := forward_deficit two us room no w pos gp margin (live.mono inside)
  have inc := mul_le_mul_of_nonneg_left (mass_mono inside (fun j jm=>(pos j (cv _ jm)).le)) (Nat.cast_nonneg (α:=ℚ) q)
  change _ ≤ mass U w-(q:ℚ)*mass (C (q-1)) w at loss
  linarith only [loss,inc]

#print axioms common_head_deficit

/-- Every omitted vertex must distinguish itself from the common heads by a
priced set of outgoing arcs. With two omissions and all common heads this is
a lower bound on their directed neighbourhood difference, in both orders. -/
theorem exclusive_heads {q D U V H} (two : 2 ≤ q) (free : QFree D V q)
    (us : U ⊆ V) (room : U.card + 1 < V.card) (no : ¬Closure.RankedMerge.PairPays q D V)
    (w : ℕ → ℚ) (pos : ∀ i ∈ V, 0 < w i) {g : ℚ} (gp : 0 < g)
    (margin : ∀ j ∈ U, mass V w + g ≤ row q D V w j)
    (hu : H ⊆ U) (live : H.Nonempty) (heads : ∀ h ∈ H, ∀ a ∈ V \ U, D a h = true)
    {a : ℕ} (omitted : a ∈ V \ U) :
    mass ((V\U).erase a) w + (row q D V w a-mass V w) +
      ((q:ℚ)-1)*min (mass (V\U) w) (g/q) ≤ (q:ℚ)*mass (outN D V a\H) w := by
  have bound := common_head_deficit two free us room no w pos gp margin hu live heads
  have split : mass (V\U) w+mass U w=mass V w := sum_sdiff us
  have peeled : mass ((V\U).erase a) w+w a=mass (V\U) w := sum_erase_add _ _ omitted
  have sub : H ⊆ outN D V a := fun _ im => mem_outN.mpr ⟨us (hu im),heads _ im _ omitted⟩
  have other : mass (outN D V a\H) w + mass H w=mass (outN D V a) w := sum_sdiff sub
  rw [row,outW_eq_mass]
  linarith only [bound,split,peeled,congrArg (fun x : ℚ=>(q:ℚ)*x) other]

#print axioms exclusive_heads

/-- An omitted label must spend a minimum price outside any nonempty set
of common heads. For two omitted labels the first term is the other price. -/
def SeparatedPrices (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) (g : ℚ) : Prop :=
  ∀ U ⊆ V,U.card+1<V.card → ∀ H ⊆ U,H.Nonempty → (∀h ∈ H,∀a ∈ V\U,D a h=true) →
    ∀a ∈ V\U,mass ((V\U).erase a) w+g+((q:ℚ)-1)*(g/q) ≤ (q:ℚ)*mass (outN D V a\H) w

theorem separated_prices {q D V w c} (two : 2 ≤ q) (free : QFree D V q) (small : SmallerSmallRow q V.card)
    (pos : ∀ i ∈ V, 0 < w i) (high : mass V w < c) (floor : ∀ i ∈ V, c ≤ row q D V w i) :
    SeparatedPrices q D V w (c-mass V w) := by
  intro U us room H hu live heads a am
  have av := (mem_sdiff.mp am).1
  have atom := strict_atom_floor_of_proper two free (fun S ss ne=>small.induced free S ss ne)
    w (fun i im=>(pos i im).le) c high floor a av
  have qp : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have inside : w a ≤ mass (V\U) w := single_le_sum (fun j jm=>(pos j (mem_sdiff.mp jm).1).le) am
  have cost : (c-mass V w)/(q:ℚ) ≤ mass (V\U) w := (div_le_iff₀ qp).mpr (by
    linarith only [atom,pos a av,mul_le_mul_of_nonneg_left inside qp.le])
  have sep := exclusive_heads two free us room (Closure.RankedMerge.no_pair two free small) w pos
    (sub_pos.mpr high) (fun j ju=>by simpa only [add_sub_cancel] using floor j (us ju)) hu live heads am
  rw [min_eq_right cost] at sep
  linarith only [sep,floor a av]

/-- The two normalized price laws and the selected graph appearing at the
capstone give this separation in both orientations, on the same labels. -/
theorem two_sided {q D V x p c} (two : 2 ≤ q) (free : QFree D V q) (small : SmallerSmallRow q V.card)
    (high : 1 < c) (xp : ∀ i ∈ V, 0 < x i) (pp : ∀ i ∈ V, 0 < p i) (xm : mass V x = 1) (pm : mass V p = 1)
    (rows : ∀ i ∈ V, row q D V x i = c) (cols : ∀ i ∈ V, col q D V p i = c) :
    SeparatedPrices q D V x (c-1) ∧ SeparatedPrices q (fun i j=>D j i) V p (c-1) := by
  constructor
  · simpa only [xm] using separated_prices two free small xp (xm ▸ high) (fun i im=>(rows i im).ge)
  · simpa only [pm] using separated_prices two free.reverse small pp (pm ▸ high) (fun i im=>(cols i im).ge)

#print axioms two_sided

end LeanCH.BR.RankedReachPrice

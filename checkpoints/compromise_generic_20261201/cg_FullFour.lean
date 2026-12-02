import checkpoints.compromise_generic_20261201.cg_FourChecks

namespace CH.CompromiseGeneric.FullFour
open CH.CompromiseEleven.Flags (permitted)
open Four (Admission)

/-- A statistic with access to all six oriented pairs of a four-set. -/
abbrev Score := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int

def checkOrientation (score : Score) (a b c d index : Nat) : Bool :=
  let ab := index%3
  let ac := index/3%3
  let ad := index/9%3
  let bc := index/27%3
  let bd := index/81%3
  let cd := index/243%3
  !permitted a b c d ab ac ad bc bd cd ||
    decide (0 < score a b c d ab ac ad bc bd cd)

def checkBlock (score : Score) (a b c d start count : Nat) : Bool :=
  (List.range count).all (fun i => checkOrientation score a b c d (start+i))

def checkPalette (score : Score) (admit : Admission) (p : Nat) : Bool :=
  let a := p/64%4
  let b := p/16%4
  let c := p/4%4
  let d := p%4
  !(a ≤ b && b ≤ c && c ≤ d && admit a b c d) || checkBlock score a b c d 0 729

theorem palette_of_full (score : Score) (admit : Admission) (p : Nat)
    (full : checkBlock score (p/64%4) (p/16%4) (p/4%4) (p%4) 0 729 = true) :
    checkPalette score admit p = true := by
  simp only [checkPalette,full,Bool.or_true]

theorem coverOrientations (score : Score) (a b c d : Nat)
    (blocks : ∀ i : Fin 27, checkBlock score a b c d (27*i.val) 27 = true) :
    checkBlock score a b c d 0 729 = true := by
  apply List.all_eq_true.mpr
  intro j hj
  have bound := List.mem_range.mp hj
  have chosen := blocks ⟨j/27, by omega⟩
  have localCheck := List.all_eq_true.mp chosen (j%27) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkOrientation score a b c d (27*(j/27)+j%27) = true at localCheck
  change checkOrientation score a b c d (0+j) = true
  rwa [show 27*(j/27)+j%27 = 0+j by omega] at localCheck

set_option maxRecDepth 4096 in
theorem positive_of_checks (score : Score) (admit : Admission)
    (checked : ∀ p : Fin 256, checkPalette score admit p.val = true)
    (a b c d ab ac ad bc bd cd : Nat) (sorted : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < 4)
    (admitted : admit a b c d = true)
    (trits : ab < 3 ∧ ac < 3 ∧ ad < 3 ∧ bc < 3 ∧ bd < 3 ∧ cd < 3)
    (legal : permitted a b c d ab ac ad bc bd cd = true) :
    0 < score a b c d ab ac ad bc bd cd := by
  let p := 64*a+16*b+4*c+d
  let j := ab+3*ac+9*ad+27*bc+81*bd+243*cd
  have pal := checked ⟨p, by dsimp [p]; omega⟩
  change checkPalette score admit p = true at pal
  have akey : p/64%4 = a := by dsimp [p]; omega
  have bkey : p/16%4 = b := by dsimp [p]; omega
  have ckey : p/4%4 = c := by dsimp [p]; omega
  have dkey : p%4 = d := by dsimp [p]; omega
  simp [checkPalette,akey,bkey,ckey,dkey,sorted,admitted] at pal
  have fine := List.all_eq_true.mp pal j (List.mem_range.mpr (show j < 729 by dsimp [j]; omega))
  change checkOrientation score a b c d (0+j) = true at fine
  rw [Nat.zero_add] at fine
  have abk : j%3 = ab := by dsimp [j]; omega
  have ack : j/3%3 = ac := by dsimp [j]; omega
  have adk : j/9%3 = ad := by dsimp [j]; omega
  have bck : j/27%3 = bc := by dsimp [j]; omega
  have bdk : j/81%3 = bd := by dsimp [j]; omega
  have cdk : j/243%3 = cd := by dsimp [j]; omega
  simpa [checkOrientation,abk,ack,adk,bck,bdk,cdk,legal] using fine

end CH.CompromiseGeneric.FullFour

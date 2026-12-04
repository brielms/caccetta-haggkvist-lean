import checkpoints.compromise_eleven_20261201.el_FlagPopulation

namespace CH.CompromiseEleven.Flags
open Finset

def populationKey {V : Type*} (adj : V → V → Prop) [DecidableRel adj] (colour : V → Nat)
    (u b c : V) := canonicalKey (colour u) (colour b) (colour c)
      (mode adj u b) (mode adj u c) (mode adj b c)

theorem reverse_mode {V : Type*} {adj : V → V → Prop} [DecidableRel adj]
    (di : ∀ x y, adj x y → ¬ adj y x) (u v : V) : reversePair (mode adj u v) = mode adj v u := by
  by_cases h : adj u v
  · simp [mode, reversePair,h,di u v h]
  · by_cases p : adj v u <;> simp [mode,reversePair,h,p]

theorem key_symmetric {V : Type*} {adj : V → V → Prop} [DecidableRel adj]
    (di : ∀ x y, adj x y → ¬ adj y x) (colour : V → Nat) (u b c : V) :
    populationKey adj colour u b c = populationKey adj colour u c b := by
  simp only [populationKey,canonicalKey,reverse_mode di]; apply min_comm

def sampleKey {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (colour : V → Nat) (S : Finset V) (u : V) : Nat :=
  (S.erase u).sup fun b => ((S.erase u).erase b).sup fun c => populationKey adj colour u b c

theorem sampleKey_pair {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    (di : ∀ x y, adj x y → ¬ adj y x) (colour : V → Nat)
    (S : Finset V) (u b c : V) (ne : b ≠ c) (two : S.erase u = {b,c}) :
    sampleKey adj colour S u = populationKey adj colour u b c := by
  have eb : ({b,c} : Finset V).erase b = {c} := by ext x; simp; grind
  have ec : ({b,c} : Finset V).erase c = {b} := by ext x; simp; grind
  simp only [sampleKey,two,sup_insert,sup_singleton,eb,ec,key_symmetric di colour u c b,sup_idem]

theorem orientation_of_block (rho a b c d start count i : Nat) (hi : i < count)
    (pass : checkBlock rho a b c d start count = true) : checkOrientation rho a b c d (start+i) = true :=
  List.all_eq_true.mp pass i (List.mem_range.mpr hi)

set_option maxRecDepth 4096 in
theorem positive_of_blocks (rho : Nat) (checked : ∀ i : Fin 16, checkPaletteBlock rho i.val = true)
    (a b c d ab ac ad bc bd cd : Nat) (sorted : a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ d < 4)
    (capacity : (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) +
      (if c = 1 then 1 else 0) + (if d = 1 then 1 else 0) ≤ rho)
    (trits : ab < 3 ∧ ac < 3 ∧ ad < 3 ∧ bc < 3 ∧ bd < 3 ∧ cd < 3)
    (legal : permitted a b c d ab ac ad bc bd cd = true) :
    0 < sampleScore rho a b c d ab ac ad bc bd cd := by
  let p := 64*a+16*b+4*c+d
  let j := ab+3*ac+9*ad+27*bc+81*bd+243*cd
  have ps : p < 256 := by dsimp [p]; omega
  have js : j < 729 := by dsimp [j]; omega
  have h := checked ⟨p/16, by omega⟩
  change (List.range 16).all _ = true at h
  have pal := List.all_eq_true.mp h (p%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change checkPalette rho (16*(p/16)+p%16) = true at pal
  rw [show 16*(p/16)+p%16=p by omega] at pal
  have akey : p/64%4 = a := by dsimp [p]; omega
  have bkey : p/16%4 = b := by dsimp [p]; omega
  have ckey : p/4%4 = c := by dsimp [p]; omega
  have dkey : p%4 = d := by dsimp [p]; omega
  simp [checkPalette,akey,bkey,ckey,dkey,sorted,capacity] at pal
  have fine := orientation_of_block rho a b c d 0 729 j js pal
  have abk : j%3 = ab := by dsimp [j]; omega
  have ack : j/3%3 = ac := by dsimp [j]; omega
  have adk : j/9%3 = ad := by dsimp [j]; omega
  have bck : j/27%3 = bc := by dsimp [j]; omega
  have bdk : j/81%3 = bd := by dsimp [j]; omega
  have cdk : j/243%3 = cd := by dsimp [j]; omega
  simpa [checkOrientation,abk,ack,adk,bck,bdk,cdk,legal] using fine

end CH.CompromiseEleven.Flags

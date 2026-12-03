import checkpoints.compromise_generic_20261201.cg_PairedLocalInterval

namespace CH.CompromiseEighteen.Low19
open Finset
open CH.CompromiseEleven.Flags (allowedArc)

def allowed8 (i j : Fin 8) : Bool :=
  if i=6 then (j==7 || (j.val<6 && CH.CompromiseGeneric.Paired.side false j.val==0))
  else if i=7 then (j.val<6 && CH.CompromiseGeneric.Paired.side true j.val==0)
  else if j=6 then CH.CompromiseGeneric.Paired.side false i.val==3
  else if j=7 then CH.CompromiseGeneric.Paired.side true i.val==3
  else (allowedArc (CH.CompromiseGeneric.Paired.side false i.val) (CH.CompromiseGeneric.Paired.side false j.val) &&
        allowedArc (CH.CompromiseGeneric.Paired.side true i.val) (CH.CompromiseGeneric.Paired.side true j.val))

abbrev Index := Fin 8

theorem sum8 {M : Type*} [AddCommMonoid M] (f : Index → M) :
    (∑ j, f j)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7 := by
  simp [Fin.sum_univ_succ,add_assoc]

structure Profile (p : Index → ℕ) (c : Index) (o i : Index → ℕ) : Prop where
  degree : ∑ j, o j=18
  ceiling : ∑ j, i j≤19
  apart : ∀ j, o j+i j+(if c=j then 1 else 0)≤p j
  noOut : ∀ j, allowed8 c j=false → o j=0
  noIn : ∀ j, allowed8 j c=false → i j=0
  yesOut : ∀ j, (6≤c.val ∨ 6≤j.val) → allowed8 c j=true → o j=p j
  yesIn : ∀ j, (6≤c.val ∨ 6≤j.val) → allowed8 j c=true → i j=p j
  gate : ∀ (S T : Finset Index), (∀ k∈T, k∈S ∧ ∀ j, allowed8 k j=true → j∈S) →
    0<∑ j∈T, o j → 2*(∑ j∈T,o j)+3*(∑ j∈S,i j)+55+3*(if c∈S then 1 else 0)≤3*(∑ j∈S,p j)

end CH.CompromiseEighteen.Low19

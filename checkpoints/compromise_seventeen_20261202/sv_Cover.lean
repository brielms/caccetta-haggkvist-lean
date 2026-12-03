import checkpoints.compromise_seventeen_20261202.sv_ProfileFrame
import checkpoints.compromise_seventeen_20261202.sv_PathCounting

namespace LeanCH.BR.CompromiseSeventeenOrder
open Finset CH.CompromiseGeneric CH.CompromiseSeven

def sharedPort : Ports.Port := ⟨1,0,1,1,1⟩
def pathBox (l h : ℕ) : List Ports.Port := [sharedPort,⟨1,0,2,l,h⟩]
def neutralBox (b : ℕ) : List Ports.Port := [sharedPort,⟨1,0,2,12,12⟩,⟨1,2,2,b,b⟩]
def endBox (i : ℕ) : List Ports.Port := [sharedPort,⟨1,0,2,13,13⟩,⟨1,4,2,i,i⟩]
def highBox : List Ports.Port := [sharedPort,⟨1,4,2,16,18⟩]
def coverBoxes := [pathBox 1 4,pathBox 5 6,pathBox 7 8,pathBox 9 10,pathBox 11 11,
  neutralBox 0,neutralBox 1,endBox 14,endBox 15,highBox]

theorem remaining_profile (p : Ports.Profile) (shared : p.shared=1) (start : 1≤p.paths)
    (room : p.paths+p.neutralParents≤13) (upper : p.indegree≤18) (avoid : ∀ box∈coverBoxes, ¬p.fits box) :
    13≤p.paths ∧ p.indegree≤13 := by
  have e0 := avoid (pathBox 1 4) (by decide)
  have e1 := avoid (pathBox 5 6) (by decide)
  have e2 := avoid (pathBox 7 8) (by decide)
  have e3 := avoid (pathBox 9 10) (by decide)
  have e4 := avoid (pathBox 11 11) (by decide)
  have e5 := avoid (neutralBox 0) (by decide)
  have e6 := avoid (neutralBox 1) (by decide)
  have e7 := avoid (endBox 14) (by decide)
  have e8 := avoid (endBox 15) (by decide)
  have e9 := avoid (highBox) (by decide)
  simp [Ports.Profile.fits,Ports.Profile.read,sharedPort,pathBox,neutralBox,endBox,highBox,shared] at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  omega

theorem seventeen_of_boxes (supply : ∀ box∈coverBoxes, CertifiedBox box) : CofinalDegrees.Rung 3 17 := by
  apply MaximumExclusion.rung_of_exclusion_prefix (by decide)
    (fun k hp hk => lower_eight k hp (hk.trans (by decide)))
  intro V _ _ _ A _ order _ di tri degree _ _ _ _ _ _
  let g : RowReplacement.Regular A 17 := ⟨di,tri,degree⟩
  apply excludes_path_profile g order
  intro y x full single
  have con := profile_constraints g order full single
  obtain ⟨shared,start,room,_,upper,_,_⟩ := con
  apply remaining_profile (Ports.observed A y x) shared start room upper
  intro box hb
  have ok : coverBoxes.all (fun row => row.all (fun p => decide (Ports.supported p)))=true := by decide
  exact deny_box g order full single box
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp ok box hb) p hp))
    (supply box hb)

end LeanCH.BR.CompromiseSeventeenOrder

/-- info: 'LeanCH.BR.CompromiseSeventeenOrder.seventeen_of_boxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.CompromiseSeventeenOrder.seventeen_of_boxes

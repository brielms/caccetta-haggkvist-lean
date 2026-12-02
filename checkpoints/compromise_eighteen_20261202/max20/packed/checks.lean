import checkpoints.compromise_eighteen_20261202.max20.packed.p0000
import checkpoints.compromise_eighteen_20261202.max20.packed.p0002
import checkpoints.compromise_eighteen_20261202.max20.packed.p0003
import checkpoints.compromise_eighteen_20261202.max20.packed.p0004
import checkpoints.compromise_eighteen_20261202.max20.packed.p0022
import checkpoints.compromise_eighteen_20261202.max20.packed.p0023
import checkpoints.compromise_eighteen_20261202.max20.packed.p0024
import checkpoints.compromise_eighteen_20261202.max20.packed.p0034
import checkpoints.compromise_eighteen_20261202.max20.packed.p0044
import checkpoints.compromise_eighteen_20261202.max20.packed.p0222
import checkpoints.compromise_eighteen_20261202.max20.packed.p0223
import checkpoints.compromise_eighteen_20261202.max20.packed.p0224
import checkpoints.compromise_eighteen_20261202.max20.packed.p0234
import checkpoints.compromise_eighteen_20261202.max20.packed.p0244
import checkpoints.compromise_eighteen_20261202.max20.packed.p0344
import checkpoints.compromise_eighteen_20261202.max20.packed.p0444
import checkpoints.compromise_eighteen_20261202.max20.packed.p2222
import checkpoints.compromise_eighteen_20261202.max20.packed.p2223
import checkpoints.compromise_eighteen_20261202.max20.packed.p2224
import checkpoints.compromise_eighteen_20261202.max20.packed.p2234
import checkpoints.compromise_eighteen_20261202.max20.packed.p2244
import checkpoints.compromise_eighteen_20261202.max20.packed.p2344
import checkpoints.compromise_eighteen_20261202.max20.packed.p2444
import checkpoints.compromise_eighteen_20261202.max20.packed.p3444
import checkpoints.compromise_eighteen_20261202.max20.packed.p4444

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace CH.CompromiseGeneric.TagCases.n54d18h20
open CH.CompromiseGeneric CH.CompromiseGeneric.Tagged CH.CompromiseGeneric.PairMoment

private theorem of_palette {a b c d : Nat} (good : palette frame plain value a b c d=true) :
    pass a b c d=true := by simp [pass,good]
private theorem level000 : ∀ d : Fin 6, pass 0 0 0 d.val=true
  | ⟨0,_⟩ => of_palette checked0000
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => of_palette checked0002
  | ⟨3,_⟩ => of_palette checked0003
  | ⟨4,_⟩ => of_palette checked0004
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level001 : ∀ d : Fin 6, pass 0 0 1 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level002 : ∀ d : Fin 6, pass 0 0 2 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => of_palette checked0022
  | ⟨3,_⟩ => of_palette checked0023
  | ⟨4,_⟩ => of_palette checked0024
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level003 : ∀ d : Fin 6, pass 0 0 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked0034
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level004 : ∀ d : Fin 6, pass 0 0 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked0044
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level005 : ∀ d : Fin 6, pass 0 0 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level00 : ∀ c d : Fin 6, pass 0 0 c.val d.val=true
  | ⟨0,_⟩ => level000
  | ⟨1,_⟩ => level001
  | ⟨2,_⟩ => level002
  | ⟨3,_⟩ => level003
  | ⟨4,_⟩ => level004
  | ⟨5,_⟩ => level005
  | ⟨n+6,h⟩ => by omega
private theorem level011 : ∀ d : Fin 6, pass 0 1 1 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level012 : ∀ d : Fin 6, pass 0 1 2 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level013 : ∀ d : Fin 6, pass 0 1 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level014 : ∀ d : Fin 6, pass 0 1 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level015 : ∀ d : Fin 6, pass 0 1 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level01 : ∀ c d : Fin 6, pass 0 1 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => level011
  | ⟨2,_⟩ => level012
  | ⟨3,_⟩ => level013
  | ⟨4,_⟩ => level014
  | ⟨5,_⟩ => level015
  | ⟨n+6,h⟩ => by omega
private theorem level022 : ∀ d : Fin 6, pass 0 2 2 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => of_palette checked0222
  | ⟨3,_⟩ => of_palette checked0223
  | ⟨4,_⟩ => of_palette checked0224
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level023 : ∀ d : Fin 6, pass 0 2 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked0234
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level024 : ∀ d : Fin 6, pass 0 2 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked0244
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level025 : ∀ d : Fin 6, pass 0 2 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level02 : ∀ c d : Fin 6, pass 0 2 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => level022
  | ⟨3,_⟩ => level023
  | ⟨4,_⟩ => level024
  | ⟨5,_⟩ => level025
  | ⟨n+6,h⟩ => by omega
private theorem level033 : ∀ d : Fin 6, pass 0 3 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level034 : ∀ d : Fin 6, pass 0 3 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked0344
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level035 : ∀ d : Fin 6, pass 0 3 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level03 : ∀ c d : Fin 6, pass 0 3 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => level033
  | ⟨4,_⟩ => level034
  | ⟨5,_⟩ => level035
  | ⟨n+6,h⟩ => by omega
private theorem level044 : ∀ d : Fin 6, pass 0 4 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked0444
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level045 : ∀ d : Fin 6, pass 0 4 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level04 : ∀ c d : Fin 6, pass 0 4 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => level044
  | ⟨5,_⟩ => level045
  | ⟨n+6,h⟩ => by omega
private theorem level055 : ∀ d : Fin 6, pass 0 5 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level05 : ∀ c d : Fin 6, pass 0 5 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => (fun _ => rfl)
  | ⟨5,_⟩ => level055
  | ⟨n+6,h⟩ => by omega
private theorem level0 : ∀ b c d : Fin 6, pass 0 b.val c.val d.val=true
  | ⟨0,_⟩ => level00
  | ⟨1,_⟩ => level01
  | ⟨2,_⟩ => level02
  | ⟨3,_⟩ => level03
  | ⟨4,_⟩ => level04
  | ⟨5,_⟩ => level05
  | ⟨n+6,h⟩ => by omega
private theorem level111 : ∀ d : Fin 6, pass 1 1 1 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level112 : ∀ d : Fin 6, pass 1 1 2 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level113 : ∀ d : Fin 6, pass 1 1 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level114 : ∀ d : Fin 6, pass 1 1 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level115 : ∀ d : Fin 6, pass 1 1 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level11 : ∀ c d : Fin 6, pass 1 1 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => level111
  | ⟨2,_⟩ => level112
  | ⟨3,_⟩ => level113
  | ⟨4,_⟩ => level114
  | ⟨5,_⟩ => level115
  | ⟨n+6,h⟩ => by omega
private theorem level122 : ∀ d : Fin 6, pass 1 2 2 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level123 : ∀ d : Fin 6, pass 1 2 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level124 : ∀ d : Fin 6, pass 1 2 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level125 : ∀ d : Fin 6, pass 1 2 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level12 : ∀ c d : Fin 6, pass 1 2 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => level122
  | ⟨3,_⟩ => level123
  | ⟨4,_⟩ => level124
  | ⟨5,_⟩ => level125
  | ⟨n+6,h⟩ => by omega
private theorem level133 : ∀ d : Fin 6, pass 1 3 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level134 : ∀ d : Fin 6, pass 1 3 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level135 : ∀ d : Fin 6, pass 1 3 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level13 : ∀ c d : Fin 6, pass 1 3 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => level133
  | ⟨4,_⟩ => level134
  | ⟨5,_⟩ => level135
  | ⟨n+6,h⟩ => by omega
private theorem level144 : ∀ d : Fin 6, pass 1 4 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level145 : ∀ d : Fin 6, pass 1 4 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level14 : ∀ c d : Fin 6, pass 1 4 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => level144
  | ⟨5,_⟩ => level145
  | ⟨n+6,h⟩ => by omega
private theorem level155 : ∀ d : Fin 6, pass 1 5 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level15 : ∀ c d : Fin 6, pass 1 5 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => (fun _ => rfl)
  | ⟨5,_⟩ => level155
  | ⟨n+6,h⟩ => by omega
private theorem level1 : ∀ b c d : Fin 6, pass 1 b.val c.val d.val=true
  | ⟨0,_⟩ => (fun _ _ => rfl)
  | ⟨1,_⟩ => level11
  | ⟨2,_⟩ => level12
  | ⟨3,_⟩ => level13
  | ⟨4,_⟩ => level14
  | ⟨5,_⟩ => level15
  | ⟨n+6,h⟩ => by omega
private theorem level222 : ∀ d : Fin 6, pass 2 2 2 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => of_palette checked2222
  | ⟨3,_⟩ => of_palette checked2223
  | ⟨4,_⟩ => of_palette checked2224
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level223 : ∀ d : Fin 6, pass 2 2 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked2234
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level224 : ∀ d : Fin 6, pass 2 2 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked2244
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level225 : ∀ d : Fin 6, pass 2 2 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level22 : ∀ c d : Fin 6, pass 2 2 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => level222
  | ⟨3,_⟩ => level223
  | ⟨4,_⟩ => level224
  | ⟨5,_⟩ => level225
  | ⟨n+6,h⟩ => by omega
private theorem level233 : ∀ d : Fin 6, pass 2 3 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level234 : ∀ d : Fin 6, pass 2 3 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked2344
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level235 : ∀ d : Fin 6, pass 2 3 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level23 : ∀ c d : Fin 6, pass 2 3 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => level233
  | ⟨4,_⟩ => level234
  | ⟨5,_⟩ => level235
  | ⟨n+6,h⟩ => by omega
private theorem level244 : ∀ d : Fin 6, pass 2 4 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked2444
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level245 : ∀ d : Fin 6, pass 2 4 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level24 : ∀ c d : Fin 6, pass 2 4 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => level244
  | ⟨5,_⟩ => level245
  | ⟨n+6,h⟩ => by omega
private theorem level255 : ∀ d : Fin 6, pass 2 5 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level25 : ∀ c d : Fin 6, pass 2 5 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => (fun _ => rfl)
  | ⟨5,_⟩ => level255
  | ⟨n+6,h⟩ => by omega
private theorem level2 : ∀ b c d : Fin 6, pass 2 b.val c.val d.val=true
  | ⟨0,_⟩ => (fun _ _ => rfl)
  | ⟨1,_⟩ => (fun _ _ => rfl)
  | ⟨2,_⟩ => level22
  | ⟨3,_⟩ => level23
  | ⟨4,_⟩ => level24
  | ⟨5,_⟩ => level25
  | ⟨n+6,h⟩ => by omega
private theorem level333 : ∀ d : Fin 6, pass 3 3 3 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level334 : ∀ d : Fin 6, pass 3 3 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level335 : ∀ d : Fin 6, pass 3 3 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level33 : ∀ c d : Fin 6, pass 3 3 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => level333
  | ⟨4,_⟩ => level334
  | ⟨5,_⟩ => level335
  | ⟨n+6,h⟩ => by omega
private theorem level344 : ∀ d : Fin 6, pass 3 4 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked3444
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level345 : ∀ d : Fin 6, pass 3 4 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level34 : ∀ c d : Fin 6, pass 3 4 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => level344
  | ⟨5,_⟩ => level345
  | ⟨n+6,h⟩ => by omega
private theorem level355 : ∀ d : Fin 6, pass 3 5 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level35 : ∀ c d : Fin 6, pass 3 5 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => (fun _ => rfl)
  | ⟨5,_⟩ => level355
  | ⟨n+6,h⟩ => by omega
private theorem level3 : ∀ b c d : Fin 6, pass 3 b.val c.val d.val=true
  | ⟨0,_⟩ => (fun _ _ => rfl)
  | ⟨1,_⟩ => (fun _ _ => rfl)
  | ⟨2,_⟩ => (fun _ _ => rfl)
  | ⟨3,_⟩ => level33
  | ⟨4,_⟩ => level34
  | ⟨5,_⟩ => level35
  | ⟨n+6,h⟩ => by omega
private theorem level444 : ∀ d : Fin 6, pass 4 4 4 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => of_palette checked4444
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level445 : ∀ d : Fin 6, pass 4 4 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level44 : ∀ c d : Fin 6, pass 4 4 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => level444
  | ⟨5,_⟩ => level445
  | ⟨n+6,h⟩ => by omega
private theorem level455 : ∀ d : Fin 6, pass 4 5 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level45 : ∀ c d : Fin 6, pass 4 5 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => (fun _ => rfl)
  | ⟨5,_⟩ => level455
  | ⟨n+6,h⟩ => by omega
private theorem level4 : ∀ b c d : Fin 6, pass 4 b.val c.val d.val=true
  | ⟨0,_⟩ => (fun _ _ => rfl)
  | ⟨1,_⟩ => (fun _ _ => rfl)
  | ⟨2,_⟩ => (fun _ _ => rfl)
  | ⟨3,_⟩ => (fun _ _ => rfl)
  | ⟨4,_⟩ => level44
  | ⟨5,_⟩ => level45
  | ⟨n+6,h⟩ => by omega
private theorem level555 : ∀ d : Fin 6, pass 5 5 5 d.val=true
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => rfl
  | ⟨2,_⟩ => rfl
  | ⟨3,_⟩ => rfl
  | ⟨4,_⟩ => rfl
  | ⟨5,_⟩ => rfl
  | ⟨n+6,h⟩ => by omega
private theorem level55 : ∀ c d : Fin 6, pass 5 5 c.val d.val=true
  | ⟨0,_⟩ => (fun _ => rfl)
  | ⟨1,_⟩ => (fun _ => rfl)
  | ⟨2,_⟩ => (fun _ => rfl)
  | ⟨3,_⟩ => (fun _ => rfl)
  | ⟨4,_⟩ => (fun _ => rfl)
  | ⟨5,_⟩ => level555
  | ⟨n+6,h⟩ => by omega
private theorem level5 : ∀ b c d : Fin 6, pass 5 b.val c.val d.val=true
  | ⟨0,_⟩ => (fun _ _ => rfl)
  | ⟨1,_⟩ => (fun _ _ => rfl)
  | ⟨2,_⟩ => (fun _ _ => rfl)
  | ⟨3,_⟩ => (fun _ _ => rfl)
  | ⟨4,_⟩ => (fun _ _ => rfl)
  | ⟨5,_⟩ => level55
  | ⟨n+6,h⟩ => by omega
theorem checked : ∀ a b c d : Fin 6, pass  a.val b.val c.val d.val=true
  | ⟨0,_⟩ => level0
  | ⟨1,_⟩ => level1
  | ⟨2,_⟩ => level2
  | ⟨3,_⟩ => level3
  | ⟨4,_⟩ => level4
  | ⟨5,_⟩ => level5
  | ⟨n+6,h⟩ => by omega

end CH.CompromiseGeneric.TagCases.n54d18h20

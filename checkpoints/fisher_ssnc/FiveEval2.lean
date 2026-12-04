import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

private def piece (P : Q → Bool) (a b c d : R) := palette.all fun e => palette.all fun f =>
  let q : Q := ⟨a,b,c,d,e,f⟩
  !q.valid || P q
private theorem mergePieces (P : Q → Bool) (a b c : R)
    (h : ∀ d, piece P a b c d = true) : scan P a b c = true :=
  List.all_eq_true.mpr (fun d _ => h d)

theorem neg2 : symNeg (cert.raw 171 500) rep2 = true := by decide +kernel
theorem neg10 : symNeg (cert.raw 171 500) rep10 = true := by decide +kernel
theorem neg18 : symNeg (cert.raw 171 500) rep18 = true := by decide +kernel
theorem neg26 : symNeg (cert.raw 171 500) rep26 = true := by decide +kernel
theorem neg34 : symNeg (cert.raw 171 500) rep34 = true := by decide +kernel
theorem neg42 : symNeg (cert.raw 171 500) rep42 = true := by decide +kernel
theorem neg50 : symNeg (cert.raw 171 500) rep50 = true := by decide +kernel
theorem neg58 : symNeg (cert.raw 171 500) rep58 = true := by decide +kernel
theorem neg66 : symNeg (cert.raw 171 500) rep66 = true := by decide +kernel
theorem neg74 : symNeg (cert.raw 171 500) rep74 = true := by decide +kernel
theorem neg82 : symNeg (cert.raw 171 500) rep82 = true := by decide +kernel
theorem neg90 : symNeg (cert.raw 171 500) rep90 = true := by decide +kernel
theorem neg98 : symNeg (cert.raw 171 500) rep98 = true := by decide +kernel
theorem neg106 : symNeg (cert.raw 171 500) rep106 = true := by decide +kernel
theorem neg114 : symNeg (cert.raw 171 500) rep114 = true := by decide +kernel
theorem neg122 : symNeg (cert.raw 171 500) rep122 = true := by decide +kernel
theorem neg130 : symNeg (cert.raw 171 500) rep130 = true := by decide +kernel
theorem neg138 : symNeg (cert.raw 171 500) rep138 = true := by decide +kernel
theorem neg146 : symNeg (cert.raw 171 500) rep146 = true := by decide +kernel
theorem neg154 : symNeg (cert.raw 171 500) rep154 = true := by decide +kernel
theorem neg162 : symNeg (cert.raw 171 500) rep162 = true := by decide +kernel
theorem neg170 : symNeg (cert.raw 171 500) rep170 = true := by decide +kernel
theorem neg178 : symNeg (cert.raw 171 500) rep178 = true := by decide +kernel
theorem neg186 : symNeg (cert.raw 171 500) rep186 = true := by decide +kernel
theorem neg194 : symNeg (cert.raw 171 500) rep194 = true := by decide +kernel
theorem neg202 : symNeg (cert.raw 171 500) rep202 = true := by decide +kernel
theorem neg210 : symNeg (cert.raw 171 500) rep210 = true := by decide +kernel
theorem neg218 : symNeg (cert.raw 171 500) rep218 = true := by decide +kernel
theorem neg226 : symNeg (cert.raw 171 500) rep226 = true := by decide +kernel
theorem neg234 : symNeg (cert.raw 171 500) rep234 = true := by decide +kernel
theorem neg242 : symNeg (cert.raw 171 500) rep242 = true := by decide +kernel
theorem neg250 : symNeg (cert.raw 171 500) rep250 = true := by decide +kernel
theorem neg258 : symNeg (cert.raw 171 500) rep258 = true := by decide +kernel
theorem neg266 : symNeg (cert.raw 171 500) rep266 = true := by decide +kernel
theorem neg274 : symNeg (cert.raw 171 500) rep274 = true := by decide +kernel
theorem neg282 : symNeg (cert.raw 171 500) rep282 = true := by decide +kernel
theorem neg290 : symNeg (cert.raw 171 500) rep290 = true := by decide +kernel
theorem neg298 : symNeg (cert.raw 171 500) rep298 = true := by decide +kernel
theorem neg306 : symNeg (cert.raw 171 500) rep306 = true := by decide +kernel
theorem neg314 : symNeg (cert.raw 171 500) rep314 = true := by decide +kernel
theorem neg322 : symNeg (cert.raw 171 500) rep322 = true := by decide +kernel
theorem neg330 : symNeg (cert.raw 171 500) rep330 = true := by decide +kernel
theorem neg338 : symNeg (cert.raw 171 500) rep338 = true := by decide +kernel
theorem neg346 : symNeg (cert.raw 171 500) rep346 = true := by decide +kernel
theorem neg354 : symNeg (cert.raw 171 500) rep354 = true := by decide +kernel
theorem neg362 : symNeg (cert.raw 171 500) rep362 = true := by decide +kernel
theorem neg370 : symNeg (cert.raw 171 500) rep370 = true := by decide +kernel
theorem neg378 : symNeg (cert.raw 171 500) rep378 = true := by decide +kernel
theorem neg386 : symNeg (cert.raw 171 500) rep386 = true := by decide +kernel
theorem neg394 : symNeg (cert.raw 171 500) rep394 = true := by decide +kernel
theorem neg402 : symNeg (cert.raw 171 500) rep402 = true := by decide +kernel
theorem neg410 : symNeg (cert.raw 171 500) rep410 = true := by decide +kernel
theorem neg418 : symNeg (cert.raw 171 500) rep418 = true := by decide +kernel
theorem neg426 : symNeg (cert.raw 171 500) rep426 = true := by decide +kernel
theorem neg434 : symNeg (cert.raw 171 500) rep434 = true := by decide +kernel
theorem neg442 : symNeg (cert.raw 171 500) rep442 = true := by decide +kernel
theorem neg450 : symNeg (cert.raw 171 500) rep450 = true := by decide +kernel
private theorem piece1000 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap gap gap = true := by decide +kernel
private theorem piece1001 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap gap out = true := by decide +kernel
private theorem piece1002 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap gap inc = true := by decide +kernel
private theorem piece1003 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap gap same = true := by decide +kernel
theorem scan100 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap gap = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1000
  · exact piece1001
  · exact piece1002
  · exact piece1003
private theorem piece1010 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap out gap = true := by decide +kernel
private theorem piece1011 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap out out = true := by decide +kernel
private theorem piece1012 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap out inc = true := by decide +kernel
private theorem piece1013 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap out same = true := by decide +kernel
theorem scan101 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap out = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1010
  · exact piece1011
  · exact piece1012
  · exact piece1013
private theorem piece1020 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap inc gap = true := by decide +kernel
private theorem piece1021 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap inc out = true := by decide +kernel
private theorem piece1022 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap inc inc = true := by decide +kernel
private theorem piece1023 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap inc same = true := by decide +kernel
theorem scan102 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap inc = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1020
  · exact piece1021
  · exact piece1022
  · exact piece1023
private theorem piece1030 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap same gap = true := by decide +kernel
private theorem piece1031 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap same out = true := by decide +kernel
private theorem piece1032 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap same inc = true := by decide +kernel
private theorem piece1033 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap same same = true := by decide +kernel
theorem scan103 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out gap same = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1030
  · exact piece1031
  · exact piece1032
  · exact piece1033
private theorem piece1100 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out gap gap = true := by decide +kernel
private theorem piece1101 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out gap out = true := by decide +kernel
private theorem piece1102 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out gap inc = true := by decide +kernel
private theorem piece1103 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out gap same = true := by decide +kernel
theorem scan110 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out gap = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1100
  · exact piece1101
  · exact piece1102
  · exact piece1103
private theorem piece1110 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out out gap = true := by decide +kernel
private theorem piece1111 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out out out = true := by decide +kernel
private theorem piece1112 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out out inc = true := by decide +kernel
private theorem piece1113 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out out same = true := by decide +kernel
theorem scan111 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out out = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1110
  · exact piece1111
  · exact piece1112
  · exact piece1113
private theorem piece1120 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out inc gap = true := by decide +kernel
private theorem piece1121 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out inc out = true := by decide +kernel
private theorem piece1122 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out inc inc = true := by decide +kernel
private theorem piece1123 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out inc same = true := by decide +kernel
theorem scan112 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out inc = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1120
  · exact piece1121
  · exact piece1122
  · exact piece1123
private theorem piece1130 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out same gap = true := by decide +kernel
private theorem piece1131 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out same out = true := by decide +kernel
private theorem piece1132 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out same inc = true := by decide +kernel
private theorem piece1133 : piece (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out same same = true := by decide +kernel
theorem scan113 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out out same = true := by
  apply mergePieces
  intro d; cases d
  · exact piece1130
  · exact piece1131
  · exact piece1132
  · exact piece1133

end LeanCH.Fisher.Five.Checked

import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg3 : symNeg (cert.raw 171 500) rep3 = true := by decide +kernel
theorem neg11 : symNeg (cert.raw 171 500) rep11 = true := by decide +kernel
theorem neg19 : symNeg (cert.raw 171 500) rep19 = true := by decide +kernel
theorem neg27 : symNeg (cert.raw 171 500) rep27 = true := by decide +kernel
theorem neg35 : symNeg (cert.raw 171 500) rep35 = true := by decide +kernel
theorem neg43 : symNeg (cert.raw 171 500) rep43 = true := by decide +kernel
theorem neg51 : symNeg (cert.raw 171 500) rep51 = true := by decide +kernel
theorem neg59 : symNeg (cert.raw 171 500) rep59 = true := by decide +kernel
theorem neg67 : symNeg (cert.raw 171 500) rep67 = true := by decide +kernel
theorem neg75 : symNeg (cert.raw 171 500) rep75 = true := by decide +kernel
theorem neg83 : symNeg (cert.raw 171 500) rep83 = true := by decide +kernel
theorem neg91 : symNeg (cert.raw 171 500) rep91 = true := by decide +kernel
theorem neg99 : symNeg (cert.raw 171 500) rep99 = true := by decide +kernel
theorem neg107 : symNeg (cert.raw 171 500) rep107 = true := by decide +kernel
theorem neg115 : symNeg (cert.raw 171 500) rep115 = true := by decide +kernel
theorem neg123 : symNeg (cert.raw 171 500) rep123 = true := by decide +kernel
theorem neg131 : symNeg (cert.raw 171 500) rep131 = true := by decide +kernel
theorem neg139 : symNeg (cert.raw 171 500) rep139 = true := by decide +kernel
theorem neg147 : symNeg (cert.raw 171 500) rep147 = true := by decide +kernel
theorem neg155 : symNeg (cert.raw 171 500) rep155 = true := by decide +kernel
theorem neg163 : symNeg (cert.raw 171 500) rep163 = true := by decide +kernel
theorem neg171 : symNeg (cert.raw 171 500) rep171 = true := by decide +kernel
theorem neg179 : symNeg (cert.raw 171 500) rep179 = true := by decide +kernel
theorem neg187 : symNeg (cert.raw 171 500) rep187 = true := by decide +kernel
theorem neg195 : symNeg (cert.raw 171 500) rep195 = true := by decide +kernel
theorem neg203 : symNeg (cert.raw 171 500) rep203 = true := by decide +kernel
theorem neg211 : symNeg (cert.raw 171 500) rep211 = true := by decide +kernel
theorem neg219 : symNeg (cert.raw 171 500) rep219 = true := by decide +kernel
theorem neg227 : symNeg (cert.raw 171 500) rep227 = true := by decide +kernel
theorem neg235 : symNeg (cert.raw 171 500) rep235 = true := by decide +kernel
theorem neg243 : symNeg (cert.raw 171 500) rep243 = true := by decide +kernel
theorem neg251 : symNeg (cert.raw 171 500) rep251 = true := by decide +kernel
theorem neg259 : symNeg (cert.raw 171 500) rep259 = true := by decide +kernel
theorem neg267 : symNeg (cert.raw 171 500) rep267 = true := by decide +kernel
theorem neg275 : symNeg (cert.raw 171 500) rep275 = true := by decide +kernel
theorem neg283 : symNeg (cert.raw 171 500) rep283 = true := by decide +kernel
theorem neg291 : symNeg (cert.raw 171 500) rep291 = true := by decide +kernel
theorem neg299 : symNeg (cert.raw 171 500) rep299 = true := by decide +kernel
theorem neg307 : symNeg (cert.raw 171 500) rep307 = true := by decide +kernel
theorem neg315 : symNeg (cert.raw 171 500) rep315 = true := by decide +kernel
theorem neg323 : symNeg (cert.raw 171 500) rep323 = true := by decide +kernel
theorem neg331 : symNeg (cert.raw 171 500) rep331 = true := by decide +kernel
theorem neg339 : symNeg (cert.raw 171 500) rep339 = true := by decide +kernel
theorem neg347 : symNeg (cert.raw 171 500) rep347 = true := by decide +kernel
theorem neg355 : symNeg (cert.raw 171 500) rep355 = true := by decide +kernel
theorem neg363 : symNeg (cert.raw 171 500) rep363 = true := by decide +kernel
theorem neg371 : symNeg (cert.raw 171 500) rep371 = true := by decide +kernel
theorem neg379 : symNeg (cert.raw 171 500) rep379 = true := by decide +kernel
theorem neg387 : symNeg (cert.raw 171 500) rep387 = true := by decide +kernel
theorem neg395 : symNeg (cert.raw 171 500) rep395 = true := by decide +kernel
theorem neg403 : symNeg (cert.raw 171 500) rep403 = true := by decide +kernel
theorem neg411 : symNeg (cert.raw 171 500) rep411 = true := by decide +kernel
theorem neg419 : symNeg (cert.raw 171 500) rep419 = true := by decide +kernel
theorem neg427 : symNeg (cert.raw 171 500) rep427 = true := by decide +kernel
theorem neg435 : symNeg (cert.raw 171 500) rep435 = true := by decide +kernel
theorem neg443 : symNeg (cert.raw 171 500) rep443 = true := by decide +kernel
theorem neg451 : symNeg (cert.raw 171 500) rep451 = true := by decide +kernel
theorem scan120 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out inc gap = true := by decide +kernel
theorem scan121 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out inc out = true := by decide +kernel
theorem scan122 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out inc inc = true := by decide +kernel
theorem scan123 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out inc same = true := by decide +kernel
theorem scan130 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out same gap = true := by decide +kernel
theorem scan131 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out same out = true := by decide +kernel
theorem scan132 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out same inc = true := by decide +kernel
theorem scan133 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) out same same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

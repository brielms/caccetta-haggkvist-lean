import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg5 : symNeg (cert.raw 171 500) rep5 = true := by decide +kernel
theorem neg13 : symNeg (cert.raw 171 500) rep13 = true := by decide +kernel
theorem neg21 : symNeg (cert.raw 171 500) rep21 = true := by decide +kernel
theorem neg29 : symNeg (cert.raw 171 500) rep29 = true := by decide +kernel
theorem neg37 : symNeg (cert.raw 171 500) rep37 = true := by decide +kernel
theorem neg45 : symNeg (cert.raw 171 500) rep45 = true := by decide +kernel
theorem neg53 : symNeg (cert.raw 171 500) rep53 = true := by decide +kernel
theorem neg61 : symNeg (cert.raw 171 500) rep61 = true := by decide +kernel
theorem neg69 : symNeg (cert.raw 171 500) rep69 = true := by decide +kernel
theorem neg77 : symNeg (cert.raw 171 500) rep77 = true := by decide +kernel
theorem neg85 : symNeg (cert.raw 171 500) rep85 = true := by decide +kernel
theorem neg93 : symNeg (cert.raw 171 500) rep93 = true := by decide +kernel
theorem neg101 : symNeg (cert.raw 171 500) rep101 = true := by decide +kernel
theorem neg109 : symNeg (cert.raw 171 500) rep109 = true := by decide +kernel
theorem neg117 : symNeg (cert.raw 171 500) rep117 = true := by decide +kernel
theorem neg125 : symNeg (cert.raw 171 500) rep125 = true := by decide +kernel
theorem neg133 : symNeg (cert.raw 171 500) rep133 = true := by decide +kernel
theorem neg141 : symNeg (cert.raw 171 500) rep141 = true := by decide +kernel
theorem neg149 : symNeg (cert.raw 171 500) rep149 = true := by decide +kernel
theorem neg157 : symNeg (cert.raw 171 500) rep157 = true := by decide +kernel
theorem neg165 : symNeg (cert.raw 171 500) rep165 = true := by decide +kernel
theorem neg173 : symNeg (cert.raw 171 500) rep173 = true := by decide +kernel
theorem neg181 : symNeg (cert.raw 171 500) rep181 = true := by decide +kernel
theorem neg189 : symNeg (cert.raw 171 500) rep189 = true := by decide +kernel
theorem neg197 : symNeg (cert.raw 171 500) rep197 = true := by decide +kernel
theorem neg205 : symNeg (cert.raw 171 500) rep205 = true := by decide +kernel
theorem neg213 : symNeg (cert.raw 171 500) rep213 = true := by decide +kernel
theorem neg221 : symNeg (cert.raw 171 500) rep221 = true := by decide +kernel
theorem neg229 : symNeg (cert.raw 171 500) rep229 = true := by decide +kernel
theorem neg237 : symNeg (cert.raw 171 500) rep237 = true := by decide +kernel
theorem neg245 : symNeg (cert.raw 171 500) rep245 = true := by decide +kernel
theorem neg253 : symNeg (cert.raw 171 500) rep253 = true := by decide +kernel
theorem neg261 : symNeg (cert.raw 171 500) rep261 = true := by decide +kernel
theorem neg269 : symNeg (cert.raw 171 500) rep269 = true := by decide +kernel
theorem neg277 : symNeg (cert.raw 171 500) rep277 = true := by decide +kernel
theorem neg285 : symNeg (cert.raw 171 500) rep285 = true := by decide +kernel
theorem neg293 : symNeg (cert.raw 171 500) rep293 = true := by decide +kernel
theorem neg301 : symNeg (cert.raw 171 500) rep301 = true := by decide +kernel
theorem neg309 : symNeg (cert.raw 171 500) rep309 = true := by decide +kernel
theorem neg317 : symNeg (cert.raw 171 500) rep317 = true := by decide +kernel
theorem neg325 : symNeg (cert.raw 171 500) rep325 = true := by decide +kernel
theorem neg333 : symNeg (cert.raw 171 500) rep333 = true := by decide +kernel
theorem neg341 : symNeg (cert.raw 171 500) rep341 = true := by decide +kernel
theorem neg349 : symNeg (cert.raw 171 500) rep349 = true := by decide +kernel
theorem neg357 : symNeg (cert.raw 171 500) rep357 = true := by decide +kernel
theorem neg365 : symNeg (cert.raw 171 500) rep365 = true := by decide +kernel
theorem neg373 : symNeg (cert.raw 171 500) rep373 = true := by decide +kernel
theorem neg381 : symNeg (cert.raw 171 500) rep381 = true := by decide +kernel
theorem neg389 : symNeg (cert.raw 171 500) rep389 = true := by decide +kernel
theorem neg397 : symNeg (cert.raw 171 500) rep397 = true := by decide +kernel
theorem neg405 : symNeg (cert.raw 171 500) rep405 = true := by decide +kernel
theorem neg413 : symNeg (cert.raw 171 500) rep413 = true := by decide +kernel
theorem neg421 : symNeg (cert.raw 171 500) rep421 = true := by decide +kernel
theorem neg429 : symNeg (cert.raw 171 500) rep429 = true := by decide +kernel
theorem neg437 : symNeg (cert.raw 171 500) rep437 = true := by decide +kernel
theorem neg445 : symNeg (cert.raw 171 500) rep445 = true := by decide +kernel
theorem neg453 : symNeg (cert.raw 171 500) rep453 = true := by decide +kernel
theorem scan220 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc inc gap = true := by decide +kernel
theorem scan221 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc inc out = true := by decide +kernel
theorem scan222 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc inc inc = true := by decide +kernel
theorem scan223 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc inc same = true := by decide +kernel
theorem scan230 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc same gap = true := by decide +kernel
theorem scan231 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc same out = true := by decide +kernel
theorem scan232 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc same inc = true := by decide +kernel
theorem scan233 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc same same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

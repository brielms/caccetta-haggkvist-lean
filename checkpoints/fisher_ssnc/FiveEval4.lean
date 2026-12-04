import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg4 : symNeg (cert.raw 171 500) rep4 = true := by decide +kernel
theorem neg12 : symNeg (cert.raw 171 500) rep12 = true := by decide +kernel
theorem neg20 : symNeg (cert.raw 171 500) rep20 = true := by decide +kernel
theorem neg28 : symNeg (cert.raw 171 500) rep28 = true := by decide +kernel
theorem neg36 : symNeg (cert.raw 171 500) rep36 = true := by decide +kernel
theorem neg44 : symNeg (cert.raw 171 500) rep44 = true := by decide +kernel
theorem neg52 : symNeg (cert.raw 171 500) rep52 = true := by decide +kernel
theorem neg60 : symNeg (cert.raw 171 500) rep60 = true := by decide +kernel
theorem neg68 : symNeg (cert.raw 171 500) rep68 = true := by decide +kernel
theorem neg76 : symNeg (cert.raw 171 500) rep76 = true := by decide +kernel
theorem neg84 : symNeg (cert.raw 171 500) rep84 = true := by decide +kernel
theorem neg92 : symNeg (cert.raw 171 500) rep92 = true := by decide +kernel
theorem neg100 : symNeg (cert.raw 171 500) rep100 = true := by decide +kernel
theorem neg108 : symNeg (cert.raw 171 500) rep108 = true := by decide +kernel
theorem neg116 : symNeg (cert.raw 171 500) rep116 = true := by decide +kernel
theorem neg124 : symNeg (cert.raw 171 500) rep124 = true := by decide +kernel
theorem neg132 : symNeg (cert.raw 171 500) rep132 = true := by decide +kernel
theorem neg140 : symNeg (cert.raw 171 500) rep140 = true := by decide +kernel
theorem neg148 : symNeg (cert.raw 171 500) rep148 = true := by decide +kernel
theorem neg156 : symNeg (cert.raw 171 500) rep156 = true := by decide +kernel
theorem neg164 : symNeg (cert.raw 171 500) rep164 = true := by decide +kernel
theorem neg172 : symNeg (cert.raw 171 500) rep172 = true := by decide +kernel
theorem neg180 : symNeg (cert.raw 171 500) rep180 = true := by decide +kernel
theorem neg188 : symNeg (cert.raw 171 500) rep188 = true := by decide +kernel
theorem neg196 : symNeg (cert.raw 171 500) rep196 = true := by decide +kernel
theorem neg204 : symNeg (cert.raw 171 500) rep204 = true := by decide +kernel
theorem neg212 : symNeg (cert.raw 171 500) rep212 = true := by decide +kernel
theorem neg220 : symNeg (cert.raw 171 500) rep220 = true := by decide +kernel
theorem neg228 : symNeg (cert.raw 171 500) rep228 = true := by decide +kernel
theorem neg236 : symNeg (cert.raw 171 500) rep236 = true := by decide +kernel
theorem neg244 : symNeg (cert.raw 171 500) rep244 = true := by decide +kernel
theorem neg252 : symNeg (cert.raw 171 500) rep252 = true := by decide +kernel
theorem neg260 : symNeg (cert.raw 171 500) rep260 = true := by decide +kernel
theorem neg268 : symNeg (cert.raw 171 500) rep268 = true := by decide +kernel
theorem neg276 : symNeg (cert.raw 171 500) rep276 = true := by decide +kernel
theorem neg284 : symNeg (cert.raw 171 500) rep284 = true := by decide +kernel
theorem neg292 : symNeg (cert.raw 171 500) rep292 = true := by decide +kernel
theorem neg300 : symNeg (cert.raw 171 500) rep300 = true := by decide +kernel
theorem neg308 : symNeg (cert.raw 171 500) rep308 = true := by decide +kernel
theorem neg316 : symNeg (cert.raw 171 500) rep316 = true := by decide +kernel
theorem neg324 : symNeg (cert.raw 171 500) rep324 = true := by decide +kernel
theorem neg332 : symNeg (cert.raw 171 500) rep332 = true := by decide +kernel
theorem neg340 : symNeg (cert.raw 171 500) rep340 = true := by decide +kernel
theorem neg348 : symNeg (cert.raw 171 500) rep348 = true := by decide +kernel
theorem neg356 : symNeg (cert.raw 171 500) rep356 = true := by decide +kernel
theorem neg364 : symNeg (cert.raw 171 500) rep364 = true := by decide +kernel
theorem neg372 : symNeg (cert.raw 171 500) rep372 = true := by decide +kernel
theorem neg380 : symNeg (cert.raw 171 500) rep380 = true := by decide +kernel
theorem neg388 : symNeg (cert.raw 171 500) rep388 = true := by decide +kernel
theorem neg396 : symNeg (cert.raw 171 500) rep396 = true := by decide +kernel
theorem neg404 : symNeg (cert.raw 171 500) rep404 = true := by decide +kernel
theorem neg412 : symNeg (cert.raw 171 500) rep412 = true := by decide +kernel
theorem neg420 : symNeg (cert.raw 171 500) rep420 = true := by decide +kernel
theorem neg428 : symNeg (cert.raw 171 500) rep428 = true := by decide +kernel
theorem neg436 : symNeg (cert.raw 171 500) rep436 = true := by decide +kernel
theorem neg444 : symNeg (cert.raw 171 500) rep444 = true := by decide +kernel
theorem neg452 : symNeg (cert.raw 171 500) rep452 = true := by decide +kernel
theorem scan200 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc gap gap = true := by decide +kernel
theorem scan201 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc gap out = true := by decide +kernel
theorem scan202 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc gap inc = true := by decide +kernel
theorem scan203 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc gap same = true := by decide +kernel
theorem scan210 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc out gap = true := by decide +kernel
theorem scan211 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc out out = true := by decide +kernel
theorem scan212 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc out inc = true := by decide +kernel
theorem scan213 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) inc out same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

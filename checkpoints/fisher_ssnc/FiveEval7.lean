import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg7 : symNeg (cert.raw 171 500) rep7 = true := by decide +kernel
theorem neg15 : symNeg (cert.raw 171 500) rep15 = true := by decide +kernel
theorem neg23 : symNeg (cert.raw 171 500) rep23 = true := by decide +kernel
theorem neg31 : symNeg (cert.raw 171 500) rep31 = true := by decide +kernel
theorem neg39 : symNeg (cert.raw 171 500) rep39 = true := by decide +kernel
theorem neg47 : symNeg (cert.raw 171 500) rep47 = true := by decide +kernel
theorem neg55 : symNeg (cert.raw 171 500) rep55 = true := by decide +kernel
theorem neg63 : symNeg (cert.raw 171 500) rep63 = true := by decide +kernel
theorem neg71 : symNeg (cert.raw 171 500) rep71 = true := by decide +kernel
theorem neg79 : symNeg (cert.raw 171 500) rep79 = true := by decide +kernel
theorem neg87 : symNeg (cert.raw 171 500) rep87 = true := by decide +kernel
theorem neg95 : symNeg (cert.raw 171 500) rep95 = true := by decide +kernel
theorem neg103 : symNeg (cert.raw 171 500) rep103 = true := by decide +kernel
theorem neg111 : symNeg (cert.raw 171 500) rep111 = true := by decide +kernel
theorem neg119 : symNeg (cert.raw 171 500) rep119 = true := by decide +kernel
theorem neg127 : symNeg (cert.raw 171 500) rep127 = true := by decide +kernel
theorem neg135 : symNeg (cert.raw 171 500) rep135 = true := by decide +kernel
theorem neg143 : symNeg (cert.raw 171 500) rep143 = true := by decide +kernel
theorem neg151 : symNeg (cert.raw 171 500) rep151 = true := by decide +kernel
theorem neg159 : symNeg (cert.raw 171 500) rep159 = true := by decide +kernel
theorem neg167 : symNeg (cert.raw 171 500) rep167 = true := by decide +kernel
theorem neg175 : symNeg (cert.raw 171 500) rep175 = true := by decide +kernel
theorem neg183 : symNeg (cert.raw 171 500) rep183 = true := by decide +kernel
theorem neg191 : symNeg (cert.raw 171 500) rep191 = true := by decide +kernel
theorem neg199 : symNeg (cert.raw 171 500) rep199 = true := by decide +kernel
theorem neg207 : symNeg (cert.raw 171 500) rep207 = true := by decide +kernel
theorem neg215 : symNeg (cert.raw 171 500) rep215 = true := by decide +kernel
theorem neg223 : symNeg (cert.raw 171 500) rep223 = true := by decide +kernel
theorem neg231 : symNeg (cert.raw 171 500) rep231 = true := by decide +kernel
theorem neg239 : symNeg (cert.raw 171 500) rep239 = true := by decide +kernel
theorem neg247 : symNeg (cert.raw 171 500) rep247 = true := by decide +kernel
theorem neg255 : symNeg (cert.raw 171 500) rep255 = true := by decide +kernel
theorem neg263 : symNeg (cert.raw 171 500) rep263 = true := by decide +kernel
theorem neg271 : symNeg (cert.raw 171 500) rep271 = true := by decide +kernel
theorem neg279 : symNeg (cert.raw 171 500) rep279 = true := by decide +kernel
theorem neg287 : symNeg (cert.raw 171 500) rep287 = true := by decide +kernel
theorem neg295 : symNeg (cert.raw 171 500) rep295 = true := by decide +kernel
theorem neg303 : symNeg (cert.raw 171 500) rep303 = true := by decide +kernel
theorem neg311 : symNeg (cert.raw 171 500) rep311 = true := by decide +kernel
theorem neg319 : symNeg (cert.raw 171 500) rep319 = true := by decide +kernel
theorem neg327 : symNeg (cert.raw 171 500) rep327 = true := by decide +kernel
theorem neg335 : symNeg (cert.raw 171 500) rep335 = true := by decide +kernel
theorem neg343 : symNeg (cert.raw 171 500) rep343 = true := by decide +kernel
theorem neg351 : symNeg (cert.raw 171 500) rep351 = true := by decide +kernel
theorem neg359 : symNeg (cert.raw 171 500) rep359 = true := by decide +kernel
theorem neg367 : symNeg (cert.raw 171 500) rep367 = true := by decide +kernel
theorem neg375 : symNeg (cert.raw 171 500) rep375 = true := by decide +kernel
theorem neg383 : symNeg (cert.raw 171 500) rep383 = true := by decide +kernel
theorem neg391 : symNeg (cert.raw 171 500) rep391 = true := by decide +kernel
theorem neg399 : symNeg (cert.raw 171 500) rep399 = true := by decide +kernel
theorem neg407 : symNeg (cert.raw 171 500) rep407 = true := by decide +kernel
theorem neg415 : symNeg (cert.raw 171 500) rep415 = true := by decide +kernel
theorem neg423 : symNeg (cert.raw 171 500) rep423 = true := by decide +kernel
theorem neg431 : symNeg (cert.raw 171 500) rep431 = true := by decide +kernel
theorem neg439 : symNeg (cert.raw 171 500) rep439 = true := by decide +kernel
theorem neg447 : symNeg (cert.raw 171 500) rep447 = true := by decide +kernel
theorem neg455 : symNeg (cert.raw 171 500) rep455 = true := by decide +kernel
theorem scan320 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same inc gap = true := by decide +kernel
theorem scan321 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same inc out = true := by decide +kernel
theorem scan322 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same inc inc = true := by decide +kernel
theorem scan323 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same inc same = true := by decide +kernel
theorem scan330 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same same gap = true := by decide +kernel
theorem scan331 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same same out = true := by decide +kernel
theorem scan332 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same same inc = true := by decide +kernel
theorem scan333 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same same same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

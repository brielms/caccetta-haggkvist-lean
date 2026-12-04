import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg0 : symNeg (cert.raw 171 500) rep0 = true := by decide +kernel
theorem neg8 : symNeg (cert.raw 171 500) rep8 = true := by decide +kernel
theorem neg16 : symNeg (cert.raw 171 500) rep16 = true := by decide +kernel
theorem neg24 : symNeg (cert.raw 171 500) rep24 = true := by decide +kernel
theorem neg32 : symNeg (cert.raw 171 500) rep32 = true := by decide +kernel
theorem neg40 : symNeg (cert.raw 171 500) rep40 = true := by decide +kernel
theorem neg48 : symNeg (cert.raw 171 500) rep48 = true := by decide +kernel
theorem neg56 : symNeg (cert.raw 171 500) rep56 = true := by decide +kernel
theorem neg64 : symNeg (cert.raw 171 500) rep64 = true := by decide +kernel
theorem neg72 : symNeg (cert.raw 171 500) rep72 = true := by decide +kernel
theorem neg80 : symNeg (cert.raw 171 500) rep80 = true := by decide +kernel
theorem neg88 : symNeg (cert.raw 171 500) rep88 = true := by decide +kernel
theorem neg96 : symNeg (cert.raw 171 500) rep96 = true := by decide +kernel
theorem neg104 : symNeg (cert.raw 171 500) rep104 = true := by decide +kernel
theorem neg112 : symNeg (cert.raw 171 500) rep112 = true := by decide +kernel
theorem neg120 : symNeg (cert.raw 171 500) rep120 = true := by decide +kernel
theorem neg128 : symNeg (cert.raw 171 500) rep128 = true := by decide +kernel
theorem neg136 : symNeg (cert.raw 171 500) rep136 = true := by decide +kernel
theorem neg144 : symNeg (cert.raw 171 500) rep144 = true := by decide +kernel
theorem neg152 : symNeg (cert.raw 171 500) rep152 = true := by decide +kernel
theorem neg160 : symNeg (cert.raw 171 500) rep160 = true := by decide +kernel
theorem neg168 : symNeg (cert.raw 171 500) rep168 = true := by decide +kernel
theorem neg176 : symNeg (cert.raw 171 500) rep176 = true := by decide +kernel
theorem neg184 : symNeg (cert.raw 171 500) rep184 = true := by decide +kernel
theorem neg192 : symNeg (cert.raw 171 500) rep192 = true := by decide +kernel
theorem neg200 : symNeg (cert.raw 171 500) rep200 = true := by decide +kernel
theorem neg208 : symNeg (cert.raw 171 500) rep208 = true := by decide +kernel
theorem neg216 : symNeg (cert.raw 171 500) rep216 = true := by decide +kernel
theorem neg224 : symNeg (cert.raw 171 500) rep224 = true := by decide +kernel
theorem neg232 : symNeg (cert.raw 171 500) rep232 = true := by decide +kernel
theorem neg240 : symNeg (cert.raw 171 500) rep240 = true := by decide +kernel
theorem neg248 : symNeg (cert.raw 171 500) rep248 = true := by decide +kernel
theorem neg256 : symNeg (cert.raw 171 500) rep256 = true := by decide +kernel
theorem neg264 : symNeg (cert.raw 171 500) rep264 = true := by decide +kernel
theorem neg272 : symNeg (cert.raw 171 500) rep272 = true := by decide +kernel
theorem neg280 : symNeg (cert.raw 171 500) rep280 = true := by decide +kernel
theorem neg288 : symNeg (cert.raw 171 500) rep288 = true := by decide +kernel
theorem neg296 : symNeg (cert.raw 171 500) rep296 = true := by decide +kernel
theorem neg304 : symNeg (cert.raw 171 500) rep304 = true := by decide +kernel
theorem neg312 : symNeg (cert.raw 171 500) rep312 = true := by decide +kernel
theorem neg320 : symNeg (cert.raw 171 500) rep320 = true := by decide +kernel
theorem neg328 : symNeg (cert.raw 171 500) rep328 = true := by decide +kernel
theorem neg336 : symNeg (cert.raw 171 500) rep336 = true := by decide +kernel
theorem neg344 : symNeg (cert.raw 171 500) rep344 = true := by decide +kernel
theorem neg352 : symNeg (cert.raw 171 500) rep352 = true := by decide +kernel
theorem neg360 : symNeg (cert.raw 171 500) rep360 = true := by decide +kernel
theorem neg368 : symNeg (cert.raw 171 500) rep368 = true := by decide +kernel
theorem neg376 : symNeg (cert.raw 171 500) rep376 = true := by decide +kernel
theorem neg384 : symNeg (cert.raw 171 500) rep384 = true := by decide +kernel
theorem neg392 : symNeg (cert.raw 171 500) rep392 = true := by decide +kernel
theorem neg400 : symNeg (cert.raw 171 500) rep400 = true := by decide +kernel
theorem neg408 : symNeg (cert.raw 171 500) rep408 = true := by decide +kernel
theorem neg416 : symNeg (cert.raw 171 500) rep416 = true := by decide +kernel
theorem neg424 : symNeg (cert.raw 171 500) rep424 = true := by decide +kernel
theorem neg432 : symNeg (cert.raw 171 500) rep432 = true := by decide +kernel
theorem neg440 : symNeg (cert.raw 171 500) rep440 = true := by decide +kernel
theorem neg448 : symNeg (cert.raw 171 500) rep448 = true := by decide +kernel
theorem neg456 : symNeg (cert.raw 171 500) rep456 = true := by decide +kernel
theorem scan000 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap gap gap = true := by decide +kernel
theorem scan001 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap gap out = true := by decide +kernel
theorem scan002 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap gap inc = true := by decide +kernel
theorem scan003 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap gap same = true := by decide +kernel
theorem scan010 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap out gap = true := by decide +kernel
theorem scan011 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap out out = true := by decide +kernel
theorem scan012 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap out inc = true := by decide +kernel
theorem scan013 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap out same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

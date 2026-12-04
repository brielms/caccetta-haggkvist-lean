import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg1 : symNeg (cert.raw 171 500) rep1 = true := by decide +kernel
theorem neg9 : symNeg (cert.raw 171 500) rep9 = true := by decide +kernel
theorem neg17 : symNeg (cert.raw 171 500) rep17 = true := by decide +kernel
theorem neg25 : symNeg (cert.raw 171 500) rep25 = true := by decide +kernel
theorem neg33 : symNeg (cert.raw 171 500) rep33 = true := by decide +kernel
theorem neg41 : symNeg (cert.raw 171 500) rep41 = true := by decide +kernel
theorem neg49 : symNeg (cert.raw 171 500) rep49 = true := by decide +kernel
theorem neg57 : symNeg (cert.raw 171 500) rep57 = true := by decide +kernel
theorem neg65 : symNeg (cert.raw 171 500) rep65 = true := by decide +kernel
theorem neg73 : symNeg (cert.raw 171 500) rep73 = true := by decide +kernel
theorem neg81 : symNeg (cert.raw 171 500) rep81 = true := by decide +kernel
theorem neg89 : symNeg (cert.raw 171 500) rep89 = true := by decide +kernel
theorem neg97 : symNeg (cert.raw 171 500) rep97 = true := by decide +kernel
theorem neg105 : symNeg (cert.raw 171 500) rep105 = true := by decide +kernel
theorem neg113 : symNeg (cert.raw 171 500) rep113 = true := by decide +kernel
theorem neg121 : symNeg (cert.raw 171 500) rep121 = true := by decide +kernel
theorem neg129 : symNeg (cert.raw 171 500) rep129 = true := by decide +kernel
theorem neg137 : symNeg (cert.raw 171 500) rep137 = true := by decide +kernel
theorem neg145 : symNeg (cert.raw 171 500) rep145 = true := by decide +kernel
theorem neg153 : symNeg (cert.raw 171 500) rep153 = true := by decide +kernel
theorem neg161 : symNeg (cert.raw 171 500) rep161 = true := by decide +kernel
theorem neg169 : symNeg (cert.raw 171 500) rep169 = true := by decide +kernel
theorem neg177 : symNeg (cert.raw 171 500) rep177 = true := by decide +kernel
theorem neg185 : symNeg (cert.raw 171 500) rep185 = true := by decide +kernel
theorem neg193 : symNeg (cert.raw 171 500) rep193 = true := by decide +kernel
theorem neg201 : symNeg (cert.raw 171 500) rep201 = true := by decide +kernel
theorem neg209 : symNeg (cert.raw 171 500) rep209 = true := by decide +kernel
theorem neg217 : symNeg (cert.raw 171 500) rep217 = true := by decide +kernel
theorem neg225 : symNeg (cert.raw 171 500) rep225 = true := by decide +kernel
theorem neg233 : symNeg (cert.raw 171 500) rep233 = true := by decide +kernel
theorem neg241 : symNeg (cert.raw 171 500) rep241 = true := by decide +kernel
theorem neg249 : symNeg (cert.raw 171 500) rep249 = true := by decide +kernel
theorem neg257 : symNeg (cert.raw 171 500) rep257 = true := by decide +kernel
theorem neg265 : symNeg (cert.raw 171 500) rep265 = true := by decide +kernel
theorem neg273 : symNeg (cert.raw 171 500) rep273 = true := by decide +kernel
theorem neg281 : symNeg (cert.raw 171 500) rep281 = true := by decide +kernel
theorem neg289 : symNeg (cert.raw 171 500) rep289 = true := by decide +kernel
theorem neg297 : symNeg (cert.raw 171 500) rep297 = true := by decide +kernel
theorem neg305 : symNeg (cert.raw 171 500) rep305 = true := by decide +kernel
theorem neg313 : symNeg (cert.raw 171 500) rep313 = true := by decide +kernel
theorem neg321 : symNeg (cert.raw 171 500) rep321 = true := by decide +kernel
theorem neg329 : symNeg (cert.raw 171 500) rep329 = true := by decide +kernel
theorem neg337 : symNeg (cert.raw 171 500) rep337 = true := by decide +kernel
theorem neg345 : symNeg (cert.raw 171 500) rep345 = true := by decide +kernel
theorem neg353 : symNeg (cert.raw 171 500) rep353 = true := by decide +kernel
theorem neg361 : symNeg (cert.raw 171 500) rep361 = true := by decide +kernel
theorem neg369 : symNeg (cert.raw 171 500) rep369 = true := by decide +kernel
theorem neg377 : symNeg (cert.raw 171 500) rep377 = true := by decide +kernel
theorem neg385 : symNeg (cert.raw 171 500) rep385 = true := by decide +kernel
theorem neg393 : symNeg (cert.raw 171 500) rep393 = true := by decide +kernel
theorem neg401 : symNeg (cert.raw 171 500) rep401 = true := by decide +kernel
theorem neg409 : symNeg (cert.raw 171 500) rep409 = true := by decide +kernel
theorem neg417 : symNeg (cert.raw 171 500) rep417 = true := by decide +kernel
theorem neg425 : symNeg (cert.raw 171 500) rep425 = true := by decide +kernel
theorem neg433 : symNeg (cert.raw 171 500) rep433 = true := by decide +kernel
theorem neg441 : symNeg (cert.raw 171 500) rep441 = true := by decide +kernel
theorem neg449 : symNeg (cert.raw 171 500) rep449 = true := by decide +kernel
theorem scan020 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap inc gap = true := by decide +kernel
theorem scan021 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap inc out = true := by decide +kernel
theorem scan022 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap inc inc = true := by decide +kernel
theorem scan023 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap inc same = true := by decide +kernel
theorem scan030 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap same gap = true := by decide +kernel
theorem scan031 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap same out = true := by decide +kernel
theorem scan032 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap same inc = true := by decide +kernel
theorem scan033 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) gap same same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

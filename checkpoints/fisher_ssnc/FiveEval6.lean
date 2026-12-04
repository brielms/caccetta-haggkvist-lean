import checkpoints.fisher_ssnc.FiveCatalog
import checkpoints.fisher_ssnc.FiveData

namespace LeanCH.Fisher.Five.Checked
open R OrbitData Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0

set_option Elab.async false

theorem neg6 : symNeg (cert.raw 171 500) rep6 = true := by decide +kernel
theorem neg14 : symNeg (cert.raw 171 500) rep14 = true := by decide +kernel
theorem neg22 : symNeg (cert.raw 171 500) rep22 = true := by decide +kernel
theorem neg30 : symNeg (cert.raw 171 500) rep30 = true := by decide +kernel
theorem neg38 : symNeg (cert.raw 171 500) rep38 = true := by decide +kernel
theorem neg46 : symNeg (cert.raw 171 500) rep46 = true := by decide +kernel
theorem neg54 : symNeg (cert.raw 171 500) rep54 = true := by decide +kernel
theorem neg62 : symNeg (cert.raw 171 500) rep62 = true := by decide +kernel
theorem neg70 : symNeg (cert.raw 171 500) rep70 = true := by decide +kernel
theorem neg78 : symNeg (cert.raw 171 500) rep78 = true := by decide +kernel
theorem neg86 : symNeg (cert.raw 171 500) rep86 = true := by decide +kernel
theorem neg94 : symNeg (cert.raw 171 500) rep94 = true := by decide +kernel
theorem neg102 : symNeg (cert.raw 171 500) rep102 = true := by decide +kernel
theorem neg110 : symNeg (cert.raw 171 500) rep110 = true := by decide +kernel
theorem neg118 : symNeg (cert.raw 171 500) rep118 = true := by decide +kernel
theorem neg126 : symNeg (cert.raw 171 500) rep126 = true := by decide +kernel
theorem neg134 : symNeg (cert.raw 171 500) rep134 = true := by decide +kernel
theorem neg142 : symNeg (cert.raw 171 500) rep142 = true := by decide +kernel
theorem neg150 : symNeg (cert.raw 171 500) rep150 = true := by decide +kernel
theorem neg158 : symNeg (cert.raw 171 500) rep158 = true := by decide +kernel
theorem neg166 : symNeg (cert.raw 171 500) rep166 = true := by decide +kernel
theorem neg174 : symNeg (cert.raw 171 500) rep174 = true := by decide +kernel
theorem neg182 : symNeg (cert.raw 171 500) rep182 = true := by decide +kernel
theorem neg190 : symNeg (cert.raw 171 500) rep190 = true := by decide +kernel
theorem neg198 : symNeg (cert.raw 171 500) rep198 = true := by decide +kernel
theorem neg206 : symNeg (cert.raw 171 500) rep206 = true := by decide +kernel
theorem neg214 : symNeg (cert.raw 171 500) rep214 = true := by decide +kernel
theorem neg222 : symNeg (cert.raw 171 500) rep222 = true := by decide +kernel
theorem neg230 : symNeg (cert.raw 171 500) rep230 = true := by decide +kernel
theorem neg238 : symNeg (cert.raw 171 500) rep238 = true := by decide +kernel
theorem neg246 : symNeg (cert.raw 171 500) rep246 = true := by decide +kernel
theorem neg254 : symNeg (cert.raw 171 500) rep254 = true := by decide +kernel
theorem neg262 : symNeg (cert.raw 171 500) rep262 = true := by decide +kernel
theorem neg270 : symNeg (cert.raw 171 500) rep270 = true := by decide +kernel
theorem neg278 : symNeg (cert.raw 171 500) rep278 = true := by decide +kernel
theorem neg286 : symNeg (cert.raw 171 500) rep286 = true := by decide +kernel
theorem neg294 : symNeg (cert.raw 171 500) rep294 = true := by decide +kernel
theorem neg302 : symNeg (cert.raw 171 500) rep302 = true := by decide +kernel
theorem neg310 : symNeg (cert.raw 171 500) rep310 = true := by decide +kernel
theorem neg318 : symNeg (cert.raw 171 500) rep318 = true := by decide +kernel
theorem neg326 : symNeg (cert.raw 171 500) rep326 = true := by decide +kernel
theorem neg334 : symNeg (cert.raw 171 500) rep334 = true := by decide +kernel
theorem neg342 : symNeg (cert.raw 171 500) rep342 = true := by decide +kernel
theorem neg350 : symNeg (cert.raw 171 500) rep350 = true := by decide +kernel
theorem neg358 : symNeg (cert.raw 171 500) rep358 = true := by decide +kernel
theorem neg366 : symNeg (cert.raw 171 500) rep366 = true := by decide +kernel
theorem neg374 : symNeg (cert.raw 171 500) rep374 = true := by decide +kernel
theorem neg382 : symNeg (cert.raw 171 500) rep382 = true := by decide +kernel
theorem neg390 : symNeg (cert.raw 171 500) rep390 = true := by decide +kernel
theorem neg398 : symNeg (cert.raw 171 500) rep398 = true := by decide +kernel
theorem neg406 : symNeg (cert.raw 171 500) rep406 = true := by decide +kernel
theorem neg414 : symNeg (cert.raw 171 500) rep414 = true := by decide +kernel
theorem neg422 : symNeg (cert.raw 171 500) rep422 = true := by decide +kernel
theorem neg430 : symNeg (cert.raw 171 500) rep430 = true := by decide +kernel
theorem neg438 : symNeg (cert.raw 171 500) rep438 = true := by decide +kernel
theorem neg446 : symNeg (cert.raw 171 500) rep446 = true := by decide +kernel
theorem neg454 : symNeg (cert.raw 171 500) rep454 = true := by decide +kernel
theorem scan300 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same gap gap = true := by decide +kernel
theorem scan301 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same gap out = true := by decide +kernel
theorem scan302 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same gap inc = true := by decide +kernel
theorem scan303 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same gap same = true := by decide +kernel
theorem scan310 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same out gap = true := by decide +kernel
theorem scan311 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same out out = true := by decide +kernel
theorem scan312 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same out inc = true := by decide +kernel
theorem scan313 : scan (fun q => (cert.actions.get q.code).all (Action.ok q) && covered catalog q) same out same = true := by decide +kernel

end LeanCH.Fisher.Five.Checked

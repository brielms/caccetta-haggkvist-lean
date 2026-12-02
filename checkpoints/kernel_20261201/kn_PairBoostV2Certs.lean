import checkpoints.kernel_20261201.v2certs.Defs
import checkpoints.kernel_20261201.v2certs.Exc01
import checkpoints.kernel_20261201.v2certs.Exc02
import checkpoints.kernel_20261201.v2certs.Exc03
import checkpoints.kernel_20261201.v2certs.Exc04
import checkpoints.kernel_20261201.v2certs.Direct01
import checkpoints.kernel_20261201.v2certs.Direct02
import checkpoints.kernel_20261201.v2certs.Direct03
import checkpoints.kernel_20261201.v2certs.Direct04
import checkpoints.kernel_20261201.v2certs.Direct05
import checkpoints.kernel_20261201.v2certs.Direct06
import checkpoints.kernel_20261201.v2certs.Direct07
import checkpoints.kernel_20261201.v2certs.Direct08
import checkpoints.kernel_20261201.v2certs.Direct09
import checkpoints.kernel_20261201.v2certs.Direct10
import checkpoints.kernel_20261201.v2certs.Direct11
import checkpoints.kernel_20261201.v2certs.Direct12
import checkpoints.kernel_20261201.v2certs.Direct13
import checkpoints.kernel_20261201.v2certs.Direct14
import checkpoints.kernel_20261201.v2certs.Direct15
import checkpoints.kernel_20261201.v2certs.Direct16
import checkpoints.kernel_20261201.v2certs.Direct17
import checkpoints.kernel_20261201.v2certs.Direct18
import checkpoints.kernel_20261201.v2certs.Direct19
import checkpoints.kernel_20261201.v2certs.Direct20
import checkpoints.kernel_20261201.v2certs.Direct21
import checkpoints.kernel_20261201.v2certs.Direct22
import checkpoints.kernel_20261201.v2certs.Direct23
import checkpoints.kernel_20261201.v2certs.Direct24
import checkpoints.kernel_20261201.v2certs.Direct25
import checkpoints.kernel_20261201.v2certs.Direct26
import checkpoints.kernel_20261201.v2certs.Direct27
import checkpoints.kernel_20261201.v2certs.Direct28
import checkpoints.kernel_20261201.v2certs.Direct29

/-!
# Assembled Zero-Import Certificates for `kn_PairBoostV2` (`kn_PairBoostV2Certs.lean`)

Glues the 33 memory-bounded zero-import certificate shards in `v2certs/` into the 5 range/excursion
theorems imported by `kn_PairBoostV2.lean`.
-/

namespace LeanCH.Kernel.PairBoostV2Certs

private theorem checkDirectRangeN_append {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : checkDirectRangeN a b = true) (h2 : checkDirectRangeN b c = true) :
    checkDirectRangeN a c = true := by
  unfold checkDirectRangeN at h1 h2 ⊢
  rw [List.all_eq_true] at h1 h2 ⊢
  intro i hi
  rw [List.mem_range] at hi
  by_cases hlt : a + i < b
  · exact h1 i (List.mem_range.mpr (by omega))
  · have h := h2 (a + i - b) (List.mem_range.mpr (by omega))
    simpa only [show b + (a + i - b) = a + i by omega] using h

theorem cert_excursion_16 :
    excursion16Cells.all (fun p => checkExcursionCellN p.1 p.2) = true := by
  unfold excursion16Cells
  have h1 := List.all_eq_true.mp cert_exc01
  have h2 := List.all_eq_true.mp cert_exc02
  have h3 := List.all_eq_true.mp cert_exc03
  have h4 := List.all_eq_true.mp cert_exc04
  rw [List.all_eq_true]
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 _ (by simp)
  · exact h1 _ (by simp)
  · exact h1 _ (by simp)
  · exact h1 _ (by simp)
  · exact h2 _ (by simp)
  · exact h2 _ (by simp)
  · exact h2 _ (by simp)
  · exact h2 _ (by simp)
  · exact h3 _ (by simp)
  · exact h3 _ (by simp)
  · exact h3 _ (by simp)
  · exact h3 _ (by simp)
  · exact h4 _ (by simp)
  · exact h4 _ (by simp)
  · exact h4 _ (by simp)
  · exact h4 _ (by simp)

theorem cert_direct_7_35 : checkDirectRangeN 7 35 = true :=
  checkDirectRangeN_append (by omega : 7 ≤ 33) (by omega : 33 ≤ 35) (checkDirectRangeN_append (by omega : 7 ≤ 30) (by omega : 30 ≤ 33) (checkDirectRangeN_append (by omega : 7 ≤ 26) (by omega : 26 ≤ 30) (checkDirectRangeN_append (by omega : 7 ≤ 21) (by omega : 21 ≤ 26) (checkDirectRangeN_append (by omega : 7 ≤ 15) (by omega : 15 ≤ 21) (cert_direct_7_15) cert_direct_15_21) cert_direct_21_26) cert_direct_26_30) cert_direct_30_33) cert_direct_33_35

theorem cert_direct_35_50 : checkDirectRangeN 35 50 = true :=
  checkDirectRangeN_append (by omega : 35 ≤ 49) (by omega : 49 ≤ 50) (checkDirectRangeN_append (by omega : 35 ≤ 48) (by omega : 48 ≤ 49) (checkDirectRangeN_append (by omega : 35 ≤ 47) (by omega : 47 ≤ 48) (checkDirectRangeN_append (by omega : 35 ≤ 46) (by omega : 46 ≤ 47) (checkDirectRangeN_append (by omega : 35 ≤ 45) (by omega : 45 ≤ 46) (checkDirectRangeN_append (by omega : 35 ≤ 44) (by omega : 44 ≤ 45) (checkDirectRangeN_append (by omega : 35 ≤ 43) (by omega : 43 ≤ 44) (checkDirectRangeN_append (by omega : 35 ≤ 42) (by omega : 42 ≤ 43) (checkDirectRangeN_append (by omega : 35 ≤ 41) (by omega : 41 ≤ 42) (checkDirectRangeN_append (by omega : 35 ≤ 39) (by omega : 39 ≤ 41) (checkDirectRangeN_append (by omega : 35 ≤ 37) (by omega : 37 ≤ 39) (cert_direct_35_37) cert_direct_37_39) cert_direct_39_41) cert_direct_41_42) cert_direct_42_43) cert_direct_43_44) cert_direct_44_45) cert_direct_45_46) cert_direct_46_47) cert_direct_47_48) cert_direct_48_49) cert_direct_49_50

theorem cert_direct_50_65 : checkDirectRangeN 50 65 = true :=
  checkDirectRangeN_append (by omega : 50 ≤ 62) (by omega : 62 ≤ 65) (checkDirectRangeN_append (by omega : 50 ≤ 60) (by omega : 60 ≤ 62) (checkDirectRangeN_append (by omega : 50 ≤ 58) (by omega : 58 ≤ 60) (checkDirectRangeN_append (by omega : 50 ≤ 56) (by omega : 56 ≤ 58) (checkDirectRangeN_append (by omega : 50 ≤ 54) (by omega : 54 ≤ 56) (checkDirectRangeN_append (by omega : 50 ≤ 52) (by omega : 52 ≤ 54) (cert_direct_50_52) cert_direct_52_54) cert_direct_54_56) cert_direct_56_58) cert_direct_58_60) cert_direct_60_62) cert_direct_62_65

theorem cert_direct_65_80 : checkDirectRangeN 65 80 = true :=
  checkDirectRangeN_append (by omega : 65 ≤ 76) (by omega : 76 ≤ 80) (checkDirectRangeN_append (by omega : 65 ≤ 72) (by omega : 72 ≤ 76) (checkDirectRangeN_append (by omega : 65 ≤ 68) (by omega : 68 ≤ 72) (cert_direct_65_68) cert_direct_68_72) cert_direct_72_76) cert_direct_76_80

end LeanCH.Kernel.PairBoostV2Certs

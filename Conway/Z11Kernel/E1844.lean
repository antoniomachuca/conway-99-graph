import Conway.Z11Kernel
import Conway.Z11Kernel.L1845
import Conway.Z11Kernel.L1846
import Conway.Z11Kernel.E1847
import Conway.Z11Kernel.E1855
import Conway.Z11Kernel.L1862

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1844 : rowOpen [57584] 5 231 8 18 [5] = true := by
  decide +kernel

theorem step_1844_0 : step 0 [57584] 5 231 8 18 5 [5] = some (6, 231, 8, 18, 5, [5]) := by
  decide +kernel

theorem step_1844_1 : step 1 [57584] 5 231 8 18 5 [5] = some (6, 8007, 7, 17, 5, [4]) := by
  decide +kernel

theorem step_1844_2 : step 2 [57584] 5 231 8 18 5 [5] = some (6, 15783, 6, 14, 5, [3]) := by
  decide +kernel

theorem step_1844_3 : step 3 [57584] 5 231 8 18 5 [5] = some (6, 23559, 5, 9, 5, [2]) := by
  decide +kernel

theorem step_1844_4 : step 4 [57584] 5 231 8 18 5 [5] = some (6, 31335, 4, 2, 5, [1]) := by
  decide +kernel

theorem step_1844_5 : step 5 [57584] 5 231 8 18 5 [5] = none := by
  decide +kernel

theorem shape_1844 : search 186 [57584] 5 231 8 18 5 9 [5] =
    (((((search 185 [57584] 6 231 8 18 5 9 [5] ++ search 185 [57584] 6 8007 7 17 5 9 [4]) ++ search 185 [57584] 6 15783 6 14 5 9 [3]) ++ search 185 [57584] 6 23559 5 9 5 9 [2]) ++ search 185 [57584] 6 31335 4 2 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1844]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1844_0, step_1844_1, step_1844_2, step_1844_3, step_1844_4, step_1844_5]

theorem empty_1844 : search 186 [57584] 5 231 8 18 5 9 [5] = [] := by
  rw [shape_1844]
  rw [leaf_1845, leaf_1846, empty_1847, empty_1855, leaf_1862]
  rfl

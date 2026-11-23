import Conway.Z11Kernel
import Conway.Z11Kernel.L7224
import Conway.Z11Kernel.L7225
import Conway.Z11Kernel.L7226
import Conway.Z11Kernel.L7227
import Conway.Z11Kernel.L7228

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7223 : rowOpen [2015584, 5935034, 2126954] 4 487 7 17 [7, 11, 17] = true := by
  decide +kernel

theorem step_7223_0 : step 0 [2015584, 5935034, 2126954] 4 487 7 17 5 [7, 11, 17] = some (5, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_7223_1 : step 1 [2015584, 5935034, 2126954] 4 487 7 17 5 [7, 11, 17] = some (5, 1783, 6, 16, 5, [6, 10, 14]) := by
  decide +kernel

theorem step_7223_2 : step 2 [2015584, 5935034, 2126954] 4 487 7 17 5 [7, 11, 17] = some (5, 3079, 5, 13, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_7223_3 : step 3 [2015584, 5935034, 2126954] 4 487 7 17 5 [7, 11, 17] = some (5, 4375, 4, 8, 5, [4, 8, 8]) := by
  decide +kernel

theorem step_7223_4 : step 4 [2015584, 5935034, 2126954] 4 487 7 17 5 [7, 11, 17] = some (5, 5671, 3, 1, 5, [3, 7, 5]) := by
  decide +kernel

theorem step_7223_5 : step 5 [2015584, 5935034, 2126954] 4 487 7 17 5 [7, 11, 17] = none := by
  decide +kernel

theorem shape_7223 : search 172 [2015584, 5935034, 2126954] 4 487 7 17 5 9 [7, 11, 17] =
    (((((search 171 [2015584, 5935034, 2126954] 5 487 7 17 5 9 [7, 11, 17] ++ search 171 [2015584, 5935034, 2126954] 5 1783 6 16 5 9 [6, 10, 14]) ++ search 171 [2015584, 5935034, 2126954] 5 3079 5 13 5 9 [5, 9, 11]) ++ search 171 [2015584, 5935034, 2126954] 5 4375 4 8 5 9 [4, 8, 8]) ++ search 171 [2015584, 5935034, 2126954] 5 5671 3 1 5 9 [3, 7, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7223]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7223_0, step_7223_1, step_7223_2, step_7223_3, step_7223_4, step_7223_5]

theorem empty_7223 : search 172 [2015584, 5935034, 2126954] 4 487 7 17 5 9 [7, 11, 17] = [] := by
  rw [shape_7223]
  rw [leaf_7224, leaf_7225, leaf_7226, leaf_7227, leaf_7228]
  rfl

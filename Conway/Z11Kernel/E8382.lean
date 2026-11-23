import Conway.Z11Kernel
import Conway.Z11Kernel.L8383
import Conway.Z11Kernel.L8384
import Conway.Z11Kernel.L8385
import Conway.Z11Kernel.L8386
import Conway.Z11Kernel.E8387

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8382 : rowOpen [2015584, 3939194] 6 17066 8 24 [8, 8] = true := by
  decide +kernel

theorem step_8382_0 : step 0 [2015584, 3939194] 6 17066 8 24 5 [8, 8] = some (7, 17066, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_8382_1 : step 1 [2015584, 3939194] 6 17066 8 24 5 [8, 8] = some (7, 63722, 7, 23, 5, [7, 8]) := by
  decide +kernel

theorem step_8382_2 : step 2 [2015584, 3939194] 6 17066 8 24 5 [8, 8] = some (7, 110378, 6, 20, 5, [6, 8]) := by
  decide +kernel

theorem step_8382_3 : step 3 [2015584, 3939194] 6 17066 8 24 5 [8, 8] = some (7, 157034, 5, 15, 5, [5, 8]) := by
  decide +kernel

theorem step_8382_4 : step 4 [2015584, 3939194] 6 17066 8 24 5 [8, 8] = some (7, 203690, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_8382_5 : step 5 [2015584, 3939194] 6 17066 8 24 5 [8, 8] = none := by
  decide +kernel

theorem shape_8382 : search 177 [2015584, 3939194] 6 17066 8 24 5 9 [8, 8] =
    (((((search 176 [2015584, 3939194] 7 17066 8 24 5 9 [8, 8] ++ search 176 [2015584, 3939194] 7 63722 7 23 5 9 [7, 8]) ++ search 176 [2015584, 3939194] 7 110378 6 20 5 9 [6, 8]) ++ search 176 [2015584, 3939194] 7 157034 5 15 5 9 [5, 8]) ++ search 176 [2015584, 3939194] 7 203690 4 8 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8382]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8382_0, step_8382_1, step_8382_2, step_8382_3, step_8382_4, step_8382_5]

theorem empty_8382 : search 177 [2015584, 3939194] 6 17066 8 24 5 9 [8, 8] = [] := by
  rw [shape_8382]
  rw [leaf_8383, leaf_8384, leaf_8385, leaf_8386, empty_8387]
  rfl

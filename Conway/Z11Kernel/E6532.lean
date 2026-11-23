import Conway.Z11Kernel
import Conway.Z11Kernel.L6533
import Conway.Z11Kernel.L6534
import Conway.Z11Kernel.L6535
import Conway.Z11Kernel.L6536
import Conway.Z11Kernel.L6537
import Conway.Z11Kernel.L6538

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6532 : rowOpen [2015584, 719714] 5 1730 9 25 [9, 11] = true := by
  decide +kernel

theorem step_6532_0 : step 0 [2015584, 719714] 5 1730 9 25 5 [9, 11] = some (6, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6532_1 : step 1 [2015584, 719714] 5 1730 9 25 5 [9, 11] = some (6, 9506, 8, 24, 5, [8, 9]) := by
  decide +kernel

theorem step_6532_2 : step 2 [2015584, 719714] 5 1730 9 25 5 [9, 11] = some (6, 17282, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_6532_3 : step 3 [2015584, 719714] 5 1730 9 25 5 [9, 11] = some (6, 25058, 6, 16, 5, [6, 5]) := by
  decide +kernel

theorem step_6532_4 : step 4 [2015584, 719714] 5 1730 9 25 5 [9, 11] = some (6, 32834, 5, 9, 5, [5, 3]) := by
  decide +kernel

theorem step_6532_5 : step 5 [2015584, 719714] 5 1730 9 25 5 [9, 11] = some (6, 40610, 4, 0, 5, [4, 1]) := by
  decide +kernel

theorem shape_6532 : search 178 [2015584, 719714] 5 1730 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 719714] 6 1730 9 25 5 9 [9, 11] ++ search 177 [2015584, 719714] 6 9506 8 24 5 9 [8, 9]) ++ search 177 [2015584, 719714] 6 17282 7 21 5 9 [7, 7]) ++ search 177 [2015584, 719714] 6 25058 6 16 5 9 [6, 5]) ++ search 177 [2015584, 719714] 6 32834 5 9 5 9 [5, 3]) ++ search 177 [2015584, 719714] 6 40610 4 0 5 9 [4, 1]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6532]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6532_0, step_6532_1, step_6532_2, step_6532_3, step_6532_4, step_6532_5]

theorem empty_6532 : search 178 [2015584, 719714] 5 1730 9 25 5 9 [9, 11] = [] := by
  rw [shape_6532]
  rw [leaf_6533, leaf_6534, leaf_6535, leaf_6536, leaf_6537, leaf_6538]
  rfl

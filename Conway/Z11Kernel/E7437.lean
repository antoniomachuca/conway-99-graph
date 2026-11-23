import Conway.Z11Kernel
import Conway.Z11Kernel.L7438
import Conway.Z11Kernel.E7439
import Conway.Z11Kernel.L7458

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7437 : rowOpen [2015584, 2591354] 7 151850 4 10 [4, 6] = true := by
  decide +kernel

theorem step_7437_0 : step 0 [2015584, 2591354] 7 151850 4 10 5 [4, 6] = some (8, 151850, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_7437_1 : step 1 [2015584, 2591354] 7 151850 4 10 5 [4, 6] = some (8, 431786, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_7437_2 : step 2 [2015584, 2591354] 7 151850 4 10 5 [4, 6] = some (8, 711722, 2, 6, 5, [2, 0]) := by
  decide +kernel

theorem step_7437_3 : step 3 [2015584, 2591354] 7 151850 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_7437_4 : step 4 [2015584, 2591354] 7 151850 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_7437_5 : step 5 [2015584, 2591354] 7 151850 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_7437 : search 176 [2015584, 2591354] 7 151850 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 2591354] 8 151850 4 10 5 9 [4, 6] ++ search 175 [2015584, 2591354] 8 431786 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2591354] 8 711722 2 6 5 9 [2, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7437]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7437_0, step_7437_1, step_7437_2, step_7437_3, step_7437_4, step_7437_5]

theorem empty_7437 : search 176 [2015584, 2591354] 7 151850 4 10 5 9 [4, 6] = [] := by
  rw [shape_7437]
  rw [leaf_7438, empty_7439, leaf_7458]
  rfl

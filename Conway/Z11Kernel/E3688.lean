import Conway.Z11Kernel
import Conway.Z11Kernel.L3689
import Conway.Z11Kernel.E3690
import Conway.Z11Kernel.L3744
import Conway.Z11Kernel.E3745

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3688 : rowOpen [2015584] 7 151850 4 10 [4] = true := by
  decide +kernel

theorem step_3688_0 : step 0 [2015584] 7 151850 4 10 5 [4] = some (8, 151850, 4, 10, 5, [4]) := by
  decide +kernel

theorem step_3688_1 : step 1 [2015584] 7 151850 4 10 5 [4] = some (8, 431786, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_3688_2 : step 2 [2015584] 7 151850 4 10 5 [4] = some (8, 711722, 2, 6, 5, [2]) := by
  decide +kernel

theorem step_3688_3 : step 3 [2015584] 7 151850 4 10 5 [4] = some (8, 991658, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_3688_4 : step 4 [2015584] 7 151850 4 10 5 [4] = none := by
  decide +kernel

theorem step_3688_5 : step 5 [2015584] 7 151850 4 10 5 [4] = none := by
  decide +kernel

theorem shape_3688 : search 184 [2015584] 7 151850 4 10 5 9 [4] =
    (((((search 183 [2015584] 8 151850 4 10 5 9 [4] ++ search 183 [2015584] 8 431786 3 9 5 9 [3]) ++ search 183 [2015584] 8 711722 2 6 5 9 [2]) ++ search 183 [2015584] 8 991658 1 1 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3688]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3688_0, step_3688_1, step_3688_2, step_3688_3, step_3688_4, step_3688_5]

theorem empty_3688 : search 184 [2015584] 7 151850 4 10 5 9 [4] = [] := by
  rw [shape_3688]
  rw [leaf_3689, empty_3690, leaf_3744, empty_3745]
  rfl

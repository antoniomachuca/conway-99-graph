import Conway.Z11Kernel
import Conway.Z11Kernel.L6247
import Conway.Z11Kernel.E6248
import Conway.Z11Kernel.L6265
import Conway.Z11Kernel.L6266

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6246 : rowOpen [2015584, 4063394] 6 32834 5 9 [5, 11] = true := by
  decide +kernel

theorem step_6246_0 : step 0 [2015584, 4063394] 6 32834 5 9 5 [5, 11] = some (7, 32834, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_6246_1 : step 1 [2015584, 4063394] 6 32834 5 9 5 [5, 11] = some (7, 79490, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_6246_2 : step 2 [2015584, 4063394] 6 32834 5 9 5 [5, 11] = some (7, 126146, 3, 5, 5, [3, 5]) := by
  decide +kernel

theorem step_6246_3 : step 3 [2015584, 4063394] 6 32834 5 9 5 [5, 11] = some (7, 172802, 2, 0, 5, [2, 2]) := by
  decide +kernel

theorem step_6246_4 : step 4 [2015584, 4063394] 6 32834 5 9 5 [5, 11] = none := by
  decide +kernel

theorem step_6246_5 : step 5 [2015584, 4063394] 6 32834 5 9 5 [5, 11] = none := by
  decide +kernel

theorem shape_6246 : search 177 [2015584, 4063394] 6 32834 5 9 5 9 [5, 11] =
    (((((search 176 [2015584, 4063394] 7 32834 5 9 5 9 [5, 11] ++ search 176 [2015584, 4063394] 7 79490 4 8 5 9 [4, 8]) ++ search 176 [2015584, 4063394] 7 126146 3 5 5 9 [3, 5]) ++ search 176 [2015584, 4063394] 7 172802 2 0 5 9 [2, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6246]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6246_0, step_6246_1, step_6246_2, step_6246_3, step_6246_4, step_6246_5]

theorem empty_6246 : search 177 [2015584, 4063394] 6 32834 5 9 5 9 [5, 11] = [] := by
  rw [shape_6246]
  rw [leaf_6247, empty_6248, leaf_6265, leaf_6266]
  rfl

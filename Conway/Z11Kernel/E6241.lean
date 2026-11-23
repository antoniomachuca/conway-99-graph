import Conway.Z11Kernel
import Conway.Z11Kernel.L6242
import Conway.Z11Kernel.L6243
import Conway.Z11Kernel.L6244
import Conway.Z11Kernel.L6245
import Conway.Z11Kernel.E6246
import Conway.Z11Kernel.L6267

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6241 : rowOpen [2015584, 4063394] 5 1730 9 25 [9, 11] = true := by
  decide +kernel

theorem step_6241_0 : step 0 [2015584, 4063394] 5 1730 9 25 5 [9, 11] = some (6, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6241_1 : step 1 [2015584, 4063394] 5 1730 9 25 5 [9, 11] = some (6, 9506, 8, 24, 5, [8, 11]) := by
  decide +kernel

theorem step_6241_2 : step 2 [2015584, 4063394] 5 1730 9 25 5 [9, 11] = some (6, 17282, 7, 21, 5, [7, 11]) := by
  decide +kernel

theorem step_6241_3 : step 3 [2015584, 4063394] 5 1730 9 25 5 [9, 11] = some (6, 25058, 6, 16, 5, [6, 11]) := by
  decide +kernel

theorem step_6241_4 : step 4 [2015584, 4063394] 5 1730 9 25 5 [9, 11] = some (6, 32834, 5, 9, 5, [5, 11]) := by
  decide +kernel

theorem step_6241_5 : step 5 [2015584, 4063394] 5 1730 9 25 5 [9, 11] = some (6, 40610, 4, 0, 5, [4, 11]) := by
  decide +kernel

theorem shape_6241 : search 178 [2015584, 4063394] 5 1730 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 4063394] 6 1730 9 25 5 9 [9, 11] ++ search 177 [2015584, 4063394] 6 9506 8 24 5 9 [8, 11]) ++ search 177 [2015584, 4063394] 6 17282 7 21 5 9 [7, 11]) ++ search 177 [2015584, 4063394] 6 25058 6 16 5 9 [6, 11]) ++ search 177 [2015584, 4063394] 6 32834 5 9 5 9 [5, 11]) ++ search 177 [2015584, 4063394] 6 40610 4 0 5 9 [4, 11]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6241]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6241_0, step_6241_1, step_6241_2, step_6241_3, step_6241_4, step_6241_5]

theorem empty_6241 : search 178 [2015584, 4063394] 5 1730 9 25 5 9 [9, 11] = [] := by
  rw [shape_6241]
  rw [leaf_6242, leaf_6243, leaf_6244, leaf_6245, empty_6246, leaf_6267]
  rfl

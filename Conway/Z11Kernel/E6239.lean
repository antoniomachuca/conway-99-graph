import Conway.Z11Kernel
import Conway.Z11Kernel.L6240
import Conway.Z11Kernel.E6241
import Conway.Z11Kernel.L6268
import Conway.Z11Kernel.L6269
import Conway.Z11Kernel.L6270

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6239 : rowOpen [2015584, 4063394] 4 434 10 26 [10, 14] = true := by
  decide +kernel

theorem step_6239_0 : step 0 [2015584, 4063394] 4 434 10 26 5 [10, 14] = some (5, 434, 10, 26, 5, [10, 14]) := by
  decide +kernel

theorem step_6239_1 : step 1 [2015584, 4063394] 4 434 10 26 5 [10, 14] = some (5, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6239_2 : step 2 [2015584, 4063394] 4 434 10 26 5 [10, 14] = some (5, 3026, 8, 22, 5, [8, 8]) := by
  decide +kernel

theorem step_6239_3 : step 3 [2015584, 4063394] 4 434 10 26 5 [10, 14] = some (5, 4322, 7, 17, 5, [7, 5]) := by
  decide +kernel

theorem step_6239_4 : step 4 [2015584, 4063394] 4 434 10 26 5 [10, 14] = some (5, 5618, 6, 10, 5, [6, 2]) := by
  decide +kernel

theorem step_6239_5 : step 5 [2015584, 4063394] 4 434 10 26 5 [10, 14] = none := by
  decide +kernel

theorem shape_6239 : search 179 [2015584, 4063394] 4 434 10 26 5 9 [10, 14] =
    (((((search 178 [2015584, 4063394] 5 434 10 26 5 9 [10, 14] ++ search 178 [2015584, 4063394] 5 1730 9 25 5 9 [9, 11]) ++ search 178 [2015584, 4063394] 5 3026 8 22 5 9 [8, 8]) ++ search 178 [2015584, 4063394] 5 4322 7 17 5 9 [7, 5]) ++ search 178 [2015584, 4063394] 5 5618 6 10 5 9 [6, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6239]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6239_0, step_6239_1, step_6239_2, step_6239_3, step_6239_4, step_6239_5]

theorem empty_6239 : search 179 [2015584, 4063394] 4 434 10 26 5 9 [10, 14] = [] := by
  rw [shape_6239]
  rw [leaf_6240, empty_6241, leaf_6268, leaf_6269, leaf_6270]
  rfl

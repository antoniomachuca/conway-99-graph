import Conway.Z11Kernel
import Conway.Z11Kernel.L3969
import Conway.Z11Kernel.E3970
import Conway.Z11Kernel.E4024
import Conway.Z11Kernel.L4173

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3968 : rowOpen [2015584] 5 5402 7 13 [7] = true := by
  decide +kernel

theorem step_3968_0 : step 0 [2015584] 5 5402 7 13 5 [7] = some (6, 5402, 7, 13, 5, [7]) := by
  decide +kernel

theorem step_3968_1 : step 1 [2015584] 5 5402 7 13 5 [7] = some (6, 13178, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_3968_2 : step 2 [2015584] 5 5402 7 13 5 [7] = some (6, 20954, 5, 9, 5, [5]) := by
  decide +kernel

theorem step_3968_3 : step 3 [2015584] 5 5402 7 13 5 [7] = some (6, 28730, 4, 4, 5, [4]) := by
  decide +kernel

theorem step_3968_4 : step 4 [2015584] 5 5402 7 13 5 [7] = none := by
  decide +kernel

theorem step_3968_5 : step 5 [2015584] 5 5402 7 13 5 [7] = none := by
  decide +kernel

theorem shape_3968 : search 186 [2015584] 5 5402 7 13 5 9 [7] =
    (((((search 185 [2015584] 6 5402 7 13 5 9 [7] ++ search 185 [2015584] 6 13178 6 12 5 9 [6]) ++ search 185 [2015584] 6 20954 5 9 5 9 [5]) ++ search 185 [2015584] 6 28730 4 4 5 9 [4]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3968]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3968_0, step_3968_1, step_3968_2, step_3968_3, step_3968_4, step_3968_5]

theorem empty_3968 : search 186 [2015584] 5 5402 7 13 5 9 [7] = [] := by
  rw [shape_3968]
  rw [leaf_3969, empty_3970, empty_4024, leaf_4173]
  rfl

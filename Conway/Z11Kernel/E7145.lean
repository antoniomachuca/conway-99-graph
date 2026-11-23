import Conway.Z11Kernel
import Conway.Z11Kernel.L7146
import Conway.Z11Kernel.E7147
import Conway.Z11Kernel.L7167
import Conway.Z11Kernel.L7168

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7145 : rowOpen [2015584, 4036394] 5 5402 7 13 [7, 15] = true := by
  decide +kernel

theorem step_7145_0 : step 0 [2015584, 4036394] 5 5402 7 13 5 [7, 15] = some (6, 5402, 7, 13, 5, [7, 15]) := by
  decide +kernel

theorem step_7145_1 : step 1 [2015584, 4036394] 5 5402 7 13 5 [7, 15] = some (6, 13178, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_7145_2 : step 2 [2015584, 4036394] 5 5402 7 13 5 [7, 15] = some (6, 20954, 5, 9, 5, [5, 9]) := by
  decide +kernel

theorem step_7145_3 : step 3 [2015584, 4036394] 5 5402 7 13 5 [7, 15] = some (6, 28730, 4, 4, 5, [4, 6]) := by
  decide +kernel

theorem step_7145_4 : step 4 [2015584, 4036394] 5 5402 7 13 5 [7, 15] = none := by
  decide +kernel

theorem step_7145_5 : step 5 [2015584, 4036394] 5 5402 7 13 5 [7, 15] = none := by
  decide +kernel

theorem shape_7145 : search 178 [2015584, 4036394] 5 5402 7 13 5 9 [7, 15] =
    (((((search 177 [2015584, 4036394] 6 5402 7 13 5 9 [7, 15] ++ search 177 [2015584, 4036394] 6 13178 6 12 5 9 [6, 12]) ++ search 177 [2015584, 4036394] 6 20954 5 9 5 9 [5, 9]) ++ search 177 [2015584, 4036394] 6 28730 4 4 5 9 [4, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7145]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7145_0, step_7145_1, step_7145_2, step_7145_3, step_7145_4, step_7145_5]

theorem empty_7145 : search 178 [2015584, 4036394] 5 5402 7 13 5 9 [7, 15] = [] := by
  rw [shape_7145]
  rw [leaf_7146, empty_7147, leaf_7167, leaf_7168]
  rfl

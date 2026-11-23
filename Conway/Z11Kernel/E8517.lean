import Conway.Z11Kernel
import Conway.Z11Kernel.L8518
import Conway.Z11Kernel.L8519
import Conway.Z11Kernel.L8520
import Conway.Z11Kernel.E8521

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8517 : rowOpen [2015584, 2034074] 8 989066 3 9 [3, 3] = true := by
  decide +kernel

theorem step_8517_0 : step 0 [2015584, 2034074] 8 989066 3 9 5 [3, 3] = some (9, 989066, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_8517_1 : step 1 [2015584, 2034074] 8 989066 3 9 5 [3, 3] = some (9, 2668682, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_8517_2 : step 2 [2015584, 2034074] 8 989066 3 9 5 [3, 3] = some (9, 4348298, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_8517_3 : step 3 [2015584, 2034074] 8 989066 3 9 5 [3, 3] = some (9, 6027914, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_8517_4 : step 4 [2015584, 2034074] 8 989066 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_8517_5 : step 5 [2015584, 2034074] 8 989066 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_8517 : search 175 [2015584, 2034074] 8 989066 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2034074] 9 989066 3 9 5 9 [3, 3] ++ search 174 [2015584, 2034074] 9 2668682 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2034074] 9 4348298 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2034074] 9 6027914 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8517]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8517_0, step_8517_1, step_8517_2, step_8517_3, step_8517_4, step_8517_5]

theorem empty_8517 : search 175 [2015584, 2034074] 8 989066 3 9 5 9 [3, 3] = [] := by
  rw [shape_8517]
  rw [leaf_8518, leaf_8519, leaf_8520, empty_8521]
  rfl

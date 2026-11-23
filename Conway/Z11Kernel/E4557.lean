import Conway.Z11Kernel
import Conway.Z11Kernel.L4558
import Conway.Z11Kernel.L4559
import Conway.Z11Kernel.L4560
import Conway.Z11Kernel.L4561
import Conway.Z11Kernel.L4562

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4557 : rowOpen [2015584, 4581794] 3 74 10 24 [8, 18] = true := by
  decide +kernel

theorem step_4557_0 : step 0 [2015584, 4581794] 3 74 10 24 5 [8, 18] = some (4, 74, 10, 24, 5, [8, 18]) := by
  decide +kernel

theorem step_4557_1 : step 1 [2015584, 4581794] 3 74 10 24 5 [8, 18] = some (4, 290, 9, 23, 5, [7, 16]) := by
  decide +kernel

theorem step_4557_2 : step 2 [2015584, 4581794] 3 74 10 24 5 [8, 18] = some (4, 506, 8, 20, 5, [6, 14]) := by
  decide +kernel

theorem step_4557_3 : step 3 [2015584, 4581794] 3 74 10 24 5 [8, 18] = some (4, 722, 7, 15, 5, [5, 12]) := by
  decide +kernel

theorem step_4557_4 : step 4 [2015584, 4581794] 3 74 10 24 5 [8, 18] = some (4, 938, 6, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_4557_5 : step 5 [2015584, 4581794] 3 74 10 24 5 [8, 18] = none := by
  decide +kernel

theorem shape_4557 : search 180 [2015584, 4581794] 3 74 10 24 5 9 [8, 18] =
    (((((search 179 [2015584, 4581794] 4 74 10 24 5 9 [8, 18] ++ search 179 [2015584, 4581794] 4 290 9 23 5 9 [7, 16]) ++ search 179 [2015584, 4581794] 4 506 8 20 5 9 [6, 14]) ++ search 179 [2015584, 4581794] 4 722 7 15 5 9 [5, 12]) ++ search 179 [2015584, 4581794] 4 938 6 8 5 9 [4, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4557]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4557_0, step_4557_1, step_4557_2, step_4557_3, step_4557_4, step_4557_5]

theorem empty_4557 : search 180 [2015584, 4581794] 3 74 10 24 5 9 [8, 18] = [] := by
  rw [shape_4557]
  rw [leaf_4558, leaf_4559, leaf_4560, leaf_4561, leaf_4562]
  rfl

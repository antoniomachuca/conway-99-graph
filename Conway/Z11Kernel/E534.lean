import Conway.Z11Kernel
import Conway.Z11Kernel.L535
import Conway.Z11Kernel.L536
import Conway.Z11Kernel.L537
import Conway.Z11Kernel.E538

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_534 : rowOpen [112014] 8 95091 3 9 [0] = true := by
  decide +kernel

theorem step_534_0 : step 0 [112014] 8 95091 3 9 5 [0] = some (9, 95091, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_534_1 : step 1 [112014] 8 95091 3 9 5 [0] = some (9, 1774707, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_534_2 : step 2 [112014] 8 95091 3 9 5 [0] = some (9, 3454323, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_534_3 : step 3 [112014] 8 95091 3 9 5 [0] = some (9, 5133939, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_534_4 : step 4 [112014] 8 95091 3 9 5 [0] = none := by
  decide +kernel

theorem step_534_5 : step 5 [112014] 8 95091 3 9 5 [0] = none := by
  decide +kernel

theorem shape_534 : search 183 [112014] 8 95091 3 9 5 9 [0] =
    (((((search 182 [112014] 9 95091 3 9 5 9 [0] ++ search 182 [112014] 9 1774707 2 8 5 9 [0]) ++ search 182 [112014] 9 3454323 1 5 5 9 [0]) ++ search 182 [112014] 9 5133939 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_534]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_534_0, step_534_1, step_534_2, step_534_3, step_534_4, step_534_5]

theorem empty_534 : search 183 [112014] 8 95091 3 9 5 9 [0] = [] := by
  rw [shape_534]
  rw [leaf_535, leaf_536, leaf_537, empty_538]
  rfl

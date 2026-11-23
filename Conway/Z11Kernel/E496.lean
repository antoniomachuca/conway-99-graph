import Conway.Z11Kernel
import Conway.Z11Kernel.E497
import Conway.Z11Kernel.L506
import Conway.Z11Kernel.L507
import Conway.Z11Kernel.L508

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_496 : rowOpen [112014] 7 101571 3 9 [0] = true := by
  decide +kernel

theorem step_496_0 : step 0 [112014] 7 101571 3 9 5 [0] = some (8, 101571, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_496_1 : step 1 [112014] 7 101571 3 9 5 [0] = some (8, 381507, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_496_2 : step 2 [112014] 7 101571 3 9 5 [0] = some (8, 661443, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_496_3 : step 3 [112014] 7 101571 3 9 5 [0] = some (8, 941379, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_496_4 : step 4 [112014] 7 101571 3 9 5 [0] = none := by
  decide +kernel

theorem step_496_5 : step 5 [112014] 7 101571 3 9 5 [0] = none := by
  decide +kernel

theorem shape_496 : search 184 [112014] 7 101571 3 9 5 9 [0] =
    (((((search 183 [112014] 8 101571 3 9 5 9 [0] ++ search 183 [112014] 8 381507 2 8 5 9 [0]) ++ search 183 [112014] 8 661443 1 5 5 9 [0]) ++ search 183 [112014] 8 941379 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_496]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_496_0, step_496_1, step_496_2, step_496_3, step_496_4, step_496_5]

theorem empty_496 : search 184 [112014] 7 101571 3 9 5 9 [0] = [] := by
  rw [shape_496]
  rw [empty_497, leaf_506, leaf_507, leaf_508]
  rfl

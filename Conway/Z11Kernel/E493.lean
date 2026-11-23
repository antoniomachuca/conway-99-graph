import Conway.Z11Kernel
import Conway.Z11Kernel.L494
import Conway.Z11Kernel.L495
import Conway.Z11Kernel.E496

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_493 : rowOpen [112014] 6 8259 5 13 [4] = true := by
  decide +kernel

theorem step_493_0 : step 0 [112014] 6 8259 5 13 5 [4] = some (7, 8259, 5, 13, 5, [4]) := by
  decide +kernel

theorem step_493_1 : step 1 [112014] 6 8259 5 13 5 [4] = some (7, 54915, 4, 12, 5, [2]) := by
  decide +kernel

theorem step_493_2 : step 2 [112014] 6 8259 5 13 5 [4] = some (7, 101571, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_493_3 : step 3 [112014] 6 8259 5 13 5 [4] = none := by
  decide +kernel

theorem step_493_4 : step 4 [112014] 6 8259 5 13 5 [4] = none := by
  decide +kernel

theorem step_493_5 : step 5 [112014] 6 8259 5 13 5 [4] = none := by
  decide +kernel

theorem shape_493 : search 185 [112014] 6 8259 5 13 5 9 [4] =
    (((((search 184 [112014] 7 8259 5 13 5 9 [4] ++ search 184 [112014] 7 54915 4 12 5 9 [2]) ++ search 184 [112014] 7 101571 3 9 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_493]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_493_0, step_493_1, step_493_2, step_493_3, step_493_4, step_493_5]

theorem empty_493 : search 185 [112014] 6 8259 5 13 5 9 [4] = [] := by
  rw [shape_493]
  rw [leaf_494, leaf_495, empty_496]
  rfl

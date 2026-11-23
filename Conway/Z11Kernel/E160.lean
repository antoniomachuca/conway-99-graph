import Conway.Z11Kernel
import Conway.Z11Kernel.L161
import Conway.Z11Kernel.E162

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_160 : rowOpen [112014] 8 359463 1 1 [0] = true := by
  decide +kernel

theorem step_160_0 : step 0 [112014] 8 359463 1 1 5 [0] = some (9, 359463, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_160_1 : step 1 [112014] 8 359463 1 1 5 [0] = some (9, 2039079, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_160_2 : step 2 [112014] 8 359463 1 1 5 [0] = none := by
  decide +kernel

theorem step_160_3 : step 3 [112014] 8 359463 1 1 5 [0] = none := by
  decide +kernel

theorem step_160_4 : step 4 [112014] 8 359463 1 1 5 [0] = none := by
  decide +kernel

theorem step_160_5 : step 5 [112014] 8 359463 1 1 5 [0] = none := by
  decide +kernel

theorem shape_160 : search 183 [112014] 8 359463 1 1 5 9 [0] =
    (((((search 182 [112014] 9 359463 1 1 5 9 [0] ++ search 182 [112014] 9 2039079 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_160]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_160_0, step_160_1, step_160_2, step_160_3, step_160_4, step_160_5]

theorem empty_160 : search 183 [112014] 8 359463 1 1 5 9 [0] = [] := by
  rw [shape_160]
  rw [leaf_161, empty_162]
  rfl

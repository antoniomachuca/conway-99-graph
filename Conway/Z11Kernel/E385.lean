import Conway.Z11Kernel
import Conway.Z11Kernel.E386

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_385 : rowOpen [112014] 8 904659 0 0 [0] = true := by
  decide +kernel

theorem step_385_0 : step 0 [112014] 8 904659 0 0 5 [0] = some (9, 904659, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_385_1 : step 1 [112014] 8 904659 0 0 5 [0] = none := by
  decide +kernel

theorem step_385_2 : step 2 [112014] 8 904659 0 0 5 [0] = none := by
  decide +kernel

theorem step_385_3 : step 3 [112014] 8 904659 0 0 5 [0] = none := by
  decide +kernel

theorem step_385_4 : step 4 [112014] 8 904659 0 0 5 [0] = none := by
  decide +kernel

theorem step_385_5 : step 5 [112014] 8 904659 0 0 5 [0] = none := by
  decide +kernel

theorem shape_385 : search 183 [112014] 8 904659 0 0 5 9 [0] =
    (((((search 182 [112014] 9 904659 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_385]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_385_0, step_385_1, step_385_2, step_385_3, step_385_4, step_385_5]

theorem empty_385 : search 183 [112014] 8 904659 0 0 5 9 [0] = [] := by
  rw [shape_385]
  rw [empty_386]
  rfl

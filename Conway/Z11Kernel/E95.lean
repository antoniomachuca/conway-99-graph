import Conway.Z11Kernel
import Conway.Z11Kernel.L96
import Conway.Z11Kernel.L97
import Conway.Z11Kernel.L98

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_95 : rowOpen [112014, 2040159] 2 9 10 24 [16, 12] = true := by
  decide +kernel

theorem step_95_0 : step 0 [112014, 2040159] 2 9 10 24 5 [16, 12] = some (3, 9, 10, 24, 5, [16, 12]) := by
  decide +kernel

theorem step_95_1 : step 1 [112014, 2040159] 2 9 10 24 5 [16, 12] = none := by
  decide +kernel

theorem step_95_2 : step 2 [112014, 2040159] 2 9 10 24 5 [16, 12] = some (3, 81, 8, 18, 5, [10, 10]) := by
  decide +kernel

theorem step_95_3 : step 3 [112014, 2040159] 2 9 10 24 5 [16, 12] = none := by
  decide +kernel

theorem step_95_4 : step 4 [112014, 2040159] 2 9 10 24 5 [16, 12] = some (3, 153, 6, 4, 5, [4, 8]) := by
  decide +kernel

theorem step_95_5 : step 5 [112014, 2040159] 2 9 10 24 5 [16, 12] = none := by
  decide +kernel

theorem shape_95 : search 181 [112014, 2040159] 2 9 10 24 5 9 [16, 12] =
    (((((search 180 [112014, 2040159] 3 9 10 24 5 9 [16, 12] ++ []) ++ search 180 [112014, 2040159] 3 81 8 18 5 9 [10, 10]) ++ []) ++ search 180 [112014, 2040159] 3 153 6 4 5 9 [4, 8]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_95]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_95_0, step_95_1, step_95_2, step_95_3, step_95_4, step_95_5]

theorem empty_95 : search 181 [112014, 2040159] 2 9 10 24 5 9 [16, 12] = [] := by
  rw [shape_95]
  rw [leaf_96, leaf_97, leaf_98]
  rfl

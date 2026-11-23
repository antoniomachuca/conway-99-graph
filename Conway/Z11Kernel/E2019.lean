import Conway.Z11Kernel
import Conway.Z11Kernel.E2020
import Conway.Z11Kernel.L2369

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2019 : rowOpen [336194] 1 4 10 18 [10] = true := by
  decide +kernel

theorem step_2019_0 : step 0 [336194] 1 4 10 18 5 [10] = some (2, 4, 10, 18, 5, [10]) := by
  decide +kernel

theorem step_2019_1 : step 1 [336194] 1 4 10 18 5 [10] = none := by
  decide +kernel

theorem step_2019_2 : step 2 [336194] 1 4 10 18 5 [10] = some (2, 16, 8, 12, 5, [2]) := by
  decide +kernel

theorem step_2019_3 : step 3 [336194] 1 4 10 18 5 [10] = none := by
  decide +kernel

theorem step_2019_4 : step 4 [336194] 1 4 10 18 5 [10] = none := by
  decide +kernel

theorem step_2019_5 : step 5 [336194] 1 4 10 18 5 [10] = none := by
  decide +kernel

theorem shape_2019 : search 190 [336194] 1 4 10 18 5 9 [10] =
    (((((search 189 [336194] 2 4 10 18 5 9 [10] ++ []) ++ search 189 [336194] 2 16 8 12 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2019]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2019_0, step_2019_1, step_2019_2, step_2019_3, step_2019_4, step_2019_5]

theorem empty_2019 : search 190 [336194] 1 4 10 18 5 9 [10] = [] := by
  rw [shape_2019]
  rw [empty_2020, leaf_2369]
  rfl

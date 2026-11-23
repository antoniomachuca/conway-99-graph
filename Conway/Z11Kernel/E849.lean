import Conway.Z11Kernel
import Conway.Z11Kernel.L850
import Conway.Z11Kernel.L851
import Conway.Z11Kernel.L852
import Conway.Z11Kernel.L853

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_849 : rowOpen [337734] 6 10419 5 13 [5] = true := by
  decide +kernel

theorem step_849_0 : step 0 [337734] 6 10419 5 13 5 [5] = some (7, 10419, 5, 13, 5, [5]) := by
  decide +kernel

theorem step_849_1 : step 1 [337734] 6 10419 5 13 5 [5] = some (7, 57075, 4, 12, 5, [4]) := by
  decide +kernel

theorem step_849_2 : step 2 [337734] 6 10419 5 13 5 [5] = some (7, 103731, 3, 9, 5, [3]) := by
  decide +kernel

theorem step_849_3 : step 3 [337734] 6 10419 5 13 5 [5] = some (7, 150387, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_849_4 : step 4 [337734] 6 10419 5 13 5 [5] = none := by
  decide +kernel

theorem step_849_5 : step 5 [337734] 6 10419 5 13 5 [5] = none := by
  decide +kernel

theorem shape_849 : search 185 [337734] 6 10419 5 13 5 9 [5] =
    (((((search 184 [337734] 7 10419 5 13 5 9 [5] ++ search 184 [337734] 7 57075 4 12 5 9 [4]) ++ search 184 [337734] 7 103731 3 9 5 9 [3]) ++ search 184 [337734] 7 150387 2 4 5 9 [2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_849]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_849_0, step_849_1, step_849_2, step_849_3, step_849_4, step_849_5]

theorem empty_849 : search 185 [337734] 6 10419 5 13 5 9 [5] = [] := by
  rw [shape_849]
  rw [leaf_850, leaf_851, leaf_852, leaf_853]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L8612
import Conway.Z11Kernel.E8613
import Conway.Z11Kernel.E8637

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8611 : rowOpen [2015584] 7 111026 3 5 [3] = true := by
  decide +kernel

theorem step_8611_0 : step 0 [2015584] 7 111026 3 5 5 [3] = some (8, 111026, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_8611_1 : step 1 [2015584] 7 111026 3 5 5 [3] = some (8, 390962, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8611_2 : step 2 [2015584] 7 111026 3 5 5 [3] = some (8, 670898, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_8611_3 : step 3 [2015584] 7 111026 3 5 5 [3] = none := by
  decide +kernel

theorem step_8611_4 : step 4 [2015584] 7 111026 3 5 5 [3] = none := by
  decide +kernel

theorem step_8611_5 : step 5 [2015584] 7 111026 3 5 5 [3] = none := by
  decide +kernel

theorem shape_8611 : search 184 [2015584] 7 111026 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 111026 3 5 5 9 [3] ++ search 183 [2015584] 8 390962 2 4 5 9 [2]) ++ search 183 [2015584] 8 670898 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8611]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8611_0, step_8611_1, step_8611_2, step_8611_3, step_8611_4, step_8611_5]

theorem empty_8611 : search 184 [2015584] 7 111026 3 5 5 9 [3] = [] := by
  rw [shape_8611]
  rw [leaf_8612, empty_8613, empty_8637]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L8146
import Conway.Z11Kernel.L8147
import Conway.Z11Kernel.E8148

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8145 : rowOpen [2015584] 8 657722 2 4 [2] = true := by
  decide +kernel

theorem step_8145_0 : step 0 [2015584] 8 657722 2 4 5 [2] = some (9, 657722, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8145_1 : step 1 [2015584] 8 657722 2 4 5 [2] = some (9, 2337338, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8145_2 : step 2 [2015584] 8 657722 2 4 5 [2] = some (9, 4016954, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8145_3 : step 3 [2015584] 8 657722 2 4 5 [2] = none := by
  decide +kernel

theorem step_8145_4 : step 4 [2015584] 8 657722 2 4 5 [2] = none := by
  decide +kernel

theorem step_8145_5 : step 5 [2015584] 8 657722 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8145 : search 183 [2015584] 8 657722 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 657722 2 4 5 9 [2] ++ search 182 [2015584] 9 2337338 1 3 5 9 [1]) ++ search 182 [2015584] 9 4016954 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8145]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8145_0, step_8145_1, step_8145_2, step_8145_3, step_8145_4, step_8145_5]

theorem empty_8145 : search 183 [2015584] 8 657722 2 4 5 9 [2] = [] := by
  rw [shape_8145]
  rw [leaf_8146, leaf_8147, empty_8148]
  rfl

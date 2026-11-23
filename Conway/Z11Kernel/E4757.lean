import Conway.Z11Kernel
import Conway.Z11Kernel.L4758
import Conway.Z11Kernel.E4759

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4757 : rowOpen [2015584] 8 1230338 1 1 [1] = true := by
  decide +kernel

theorem step_4757_0 : step 0 [2015584] 8 1230338 1 1 5 [1] = some (9, 1230338, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_4757_1 : step 1 [2015584] 8 1230338 1 1 5 [1] = some (9, 2909954, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4757_2 : step 2 [2015584] 8 1230338 1 1 5 [1] = none := by
  decide +kernel

theorem step_4757_3 : step 3 [2015584] 8 1230338 1 1 5 [1] = none := by
  decide +kernel

theorem step_4757_4 : step 4 [2015584] 8 1230338 1 1 5 [1] = none := by
  decide +kernel

theorem step_4757_5 : step 5 [2015584] 8 1230338 1 1 5 [1] = none := by
  decide +kernel

theorem shape_4757 : search 183 [2015584] 8 1230338 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 1230338 1 1 5 9 [1] ++ search 182 [2015584] 9 2909954 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4757]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4757_0, step_4757_1, step_4757_2, step_4757_3, step_4757_4, step_4757_5]

theorem empty_4757 : search 183 [2015584] 8 1230338 1 1 5 9 [1] = [] := by
  rw [shape_4757]
  rw [leaf_4758, empty_4759]
  rfl

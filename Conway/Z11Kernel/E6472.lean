import Conway.Z11Kernel
import Conway.Z11Kernel.L6473
import Conway.Z11Kernel.L6474
import Conway.Z11Kernel.E6475

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6472 : rowOpen [2015584] 8 159842 2 4 [2] = true := by
  decide +kernel

theorem step_6472_0 : step 0 [2015584] 8 159842 2 4 5 [2] = some (9, 159842, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_6472_1 : step 1 [2015584] 8 159842 2 4 5 [2] = some (9, 1839458, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_6472_2 : step 2 [2015584] 8 159842 2 4 5 [2] = some (9, 3519074, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_6472_3 : step 3 [2015584] 8 159842 2 4 5 [2] = none := by
  decide +kernel

theorem step_6472_4 : step 4 [2015584] 8 159842 2 4 5 [2] = none := by
  decide +kernel

theorem step_6472_5 : step 5 [2015584] 8 159842 2 4 5 [2] = none := by
  decide +kernel

theorem shape_6472 : search 183 [2015584] 8 159842 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 159842 2 4 5 9 [2] ++ search 182 [2015584] 9 1839458 1 3 5 9 [1]) ++ search 182 [2015584] 9 3519074 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6472]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6472_0, step_6472_1, step_6472_2, step_6472_3, step_6472_4, step_6472_5]

theorem empty_6472 : search 183 [2015584] 8 159842 2 4 5 9 [2] = [] := by
  rw [shape_6472]
  rw [leaf_6473, leaf_6474, empty_6475]
  rfl

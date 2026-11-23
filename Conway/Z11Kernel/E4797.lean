import Conway.Z11Kernel
import Conway.Z11Kernel.L4798
import Conway.Z11Kernel.L4799
import Conway.Z11Kernel.E4800

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4797 : rowOpen [2015584] 8 483842 2 4 [2] = true := by
  decide +kernel

theorem step_4797_0 : step 0 [2015584] 8 483842 2 4 5 [2] = some (9, 483842, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4797_1 : step 1 [2015584] 8 483842 2 4 5 [2] = some (9, 2163458, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_4797_2 : step 2 [2015584] 8 483842 2 4 5 [2] = some (9, 3843074, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4797_3 : step 3 [2015584] 8 483842 2 4 5 [2] = none := by
  decide +kernel

theorem step_4797_4 : step 4 [2015584] 8 483842 2 4 5 [2] = none := by
  decide +kernel

theorem step_4797_5 : step 5 [2015584] 8 483842 2 4 5 [2] = none := by
  decide +kernel

theorem shape_4797 : search 183 [2015584] 8 483842 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 483842 2 4 5 9 [2] ++ search 182 [2015584] 9 2163458 1 3 5 9 [1]) ++ search 182 [2015584] 9 3843074 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4797]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4797_0, step_4797_1, step_4797_2, step_4797_3, step_4797_4, step_4797_5]

theorem empty_4797 : search 183 [2015584] 8 483842 2 4 5 9 [2] = [] := by
  rw [shape_4797]
  rw [leaf_4798, leaf_4799, empty_4800]
  rfl

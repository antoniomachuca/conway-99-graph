import Conway.Z11Kernel
import Conway.Z11Kernel.L4796
import Conway.Z11Kernel.E4797
import Conway.Z11Kernel.E4846

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4795 : rowOpen [2015584] 7 203906 3 5 [3] = true := by
  decide +kernel

theorem step_4795_0 : step 0 [2015584] 7 203906 3 5 5 [3] = some (8, 203906, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_4795_1 : step 1 [2015584] 7 203906 3 5 5 [3] = some (8, 483842, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4795_2 : step 2 [2015584] 7 203906 3 5 5 [3] = some (8, 763778, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_4795_3 : step 3 [2015584] 7 203906 3 5 5 [3] = none := by
  decide +kernel

theorem step_4795_4 : step 4 [2015584] 7 203906 3 5 5 [3] = none := by
  decide +kernel

theorem step_4795_5 : step 5 [2015584] 7 203906 3 5 5 [3] = none := by
  decide +kernel

theorem shape_4795 : search 184 [2015584] 7 203906 3 5 5 9 [3] =
    (((((search 183 [2015584] 8 203906 3 5 5 9 [3] ++ search 183 [2015584] 8 483842 2 4 5 9 [2]) ++ search 183 [2015584] 8 763778 1 1 5 9 [1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4795]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4795_0, step_4795_1, step_4795_2, step_4795_3, step_4795_4, step_4795_5]

theorem empty_4795 : search 184 [2015584] 7 203906 3 5 5 9 [3] = [] := by
  rw [shape_4795]
  rw [leaf_4796, empty_4797, empty_4846]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L2942
import Conway.Z11Kernel.E2943

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2941 : rowOpen [2015584] 8 1004618 1 1 [1] = true := by
  decide +kernel

theorem step_2941_0 : step 0 [2015584] 8 1004618 1 1 5 [1] = some (9, 1004618, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_2941_1 : step 1 [2015584] 8 1004618 1 1 5 [1] = some (9, 2684234, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_2941_2 : step 2 [2015584] 8 1004618 1 1 5 [1] = none := by
  decide +kernel

theorem step_2941_3 : step 3 [2015584] 8 1004618 1 1 5 [1] = none := by
  decide +kernel

theorem step_2941_4 : step 4 [2015584] 8 1004618 1 1 5 [1] = none := by
  decide +kernel

theorem step_2941_5 : step 5 [2015584] 8 1004618 1 1 5 [1] = none := by
  decide +kernel

theorem shape_2941 : search 183 [2015584] 8 1004618 1 1 5 9 [1] =
    (((((search 182 [2015584] 9 1004618 1 1 5 9 [1] ++ search 182 [2015584] 9 2684234 0 0 5 9 [0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2941]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2941_0, step_2941_1, step_2941_2, step_2941_3, step_2941_4, step_2941_5]

theorem empty_2941 : search 183 [2015584] 8 1004618 1 1 5 9 [1] = [] := by
  rw [shape_2941]
  rw [leaf_2942, empty_2943]
  rfl

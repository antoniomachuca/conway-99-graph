import Conway.Z11Kernel
import Conway.Z11Kernel.L4569
import Conway.Z11Kernel.L4570
import Conway.Z11Kernel.E4571

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4568 : rowOpen [2015584] 8 756002 2 4 [2] = true := by
  decide +kernel

theorem step_4568_0 : step 0 [2015584] 8 756002 2 4 5 [2] = some (9, 756002, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4568_1 : step 1 [2015584] 8 756002 2 4 5 [2] = some (9, 2435618, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_4568_2 : step 2 [2015584] 8 756002 2 4 5 [2] = some (9, 4115234, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4568_3 : step 3 [2015584] 8 756002 2 4 5 [2] = none := by
  decide +kernel

theorem step_4568_4 : step 4 [2015584] 8 756002 2 4 5 [2] = none := by
  decide +kernel

theorem step_4568_5 : step 5 [2015584] 8 756002 2 4 5 [2] = none := by
  decide +kernel

theorem shape_4568 : search 183 [2015584] 8 756002 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 756002 2 4 5 9 [2] ++ search 182 [2015584] 9 2435618 1 3 5 9 [1]) ++ search 182 [2015584] 9 4115234 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4568]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4568_0, step_4568_1, step_4568_2, step_4568_3, step_4568_4, step_4568_5]

theorem empty_4568 : search 183 [2015584] 8 756002 2 4 5 9 [2] = [] := by
  rw [shape_4568]
  rw [leaf_4569, leaf_4570, empty_4571]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L2796
import Conway.Z11Kernel.L2797
import Conway.Z11Kernel.E2798
import Conway.Z11Kernel.L2817

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2795 : rowOpen [2015584, 4122794] 5 4538 6 12 [6, 12] = true := by
  decide +kernel

theorem step_2795_0 : step 0 [2015584, 4122794] 5 4538 6 12 5 [6, 12] = some (6, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2795_1 : step 1 [2015584, 4122794] 5 4538 6 12 5 [6, 12] = some (6, 12314, 5, 11, 5, [5, 10]) := by
  decide +kernel

theorem step_2795_2 : step 2 [2015584, 4122794] 5 4538 6 12 5 [6, 12] = some (6, 20090, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_2795_3 : step 3 [2015584, 4122794] 5 4538 6 12 5 [6, 12] = some (6, 27866, 3, 3, 5, [3, 6]) := by
  decide +kernel

theorem step_2795_4 : step 4 [2015584, 4122794] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_2795_5 : step 5 [2015584, 4122794] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_2795 : search 178 [2015584, 4122794] 5 4538 6 12 5 9 [6, 12] =
    (((((search 177 [2015584, 4122794] 6 4538 6 12 5 9 [6, 12] ++ search 177 [2015584, 4122794] 6 12314 5 11 5 9 [5, 10]) ++ search 177 [2015584, 4122794] 6 20090 4 8 5 9 [4, 8]) ++ search 177 [2015584, 4122794] 6 27866 3 3 5 9 [3, 6]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2795]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2795_0, step_2795_1, step_2795_2, step_2795_3, step_2795_4, step_2795_5]

theorem empty_2795 : search 178 [2015584, 4122794] 5 4538 6 12 5 9 [6, 12] = [] := by
  rw [shape_2795]
  rw [leaf_2796, leaf_2797, empty_2798, leaf_2817]
  rfl

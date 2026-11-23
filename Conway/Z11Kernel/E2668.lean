import Conway.Z11Kernel
import Conway.Z11Kernel.L2669
import Conway.Z11Kernel.L2670
import Conway.Z11Kernel.L2671
import Conway.Z11Kernel.E2672

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2668 : rowOpen [2015584, 6027914] 5 4538 6 12 [6, 12] = true := by
  decide +kernel

theorem step_2668_0 : step 0 [2015584, 6027914] 5 4538 6 12 5 [6, 12] = some (6, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2668_1 : step 1 [2015584, 6027914] 5 4538 6 12 5 [6, 12] = some (6, 12314, 5, 11, 5, [5, 11]) := by
  decide +kernel

theorem step_2668_2 : step 2 [2015584, 6027914] 5 4538 6 12 5 [6, 12] = some (6, 20090, 4, 8, 5, [4, 10]) := by
  decide +kernel

theorem step_2668_3 : step 3 [2015584, 6027914] 5 4538 6 12 5 [6, 12] = some (6, 27866, 3, 3, 5, [3, 9]) := by
  decide +kernel

theorem step_2668_4 : step 4 [2015584, 6027914] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem step_2668_5 : step 5 [2015584, 6027914] 5 4538 6 12 5 [6, 12] = none := by
  decide +kernel

theorem shape_2668 : search 178 [2015584, 6027914] 5 4538 6 12 5 9 [6, 12] =
    (((((search 177 [2015584, 6027914] 6 4538 6 12 5 9 [6, 12] ++ search 177 [2015584, 6027914] 6 12314 5 11 5 9 [5, 11]) ++ search 177 [2015584, 6027914] 6 20090 4 8 5 9 [4, 10]) ++ search 177 [2015584, 6027914] 6 27866 3 3 5 9 [3, 9]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2668]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2668_0, step_2668_1, step_2668_2, step_2668_3, step_2668_4, step_2668_5]

theorem empty_2668 : search 178 [2015584, 6027914] 5 4538 6 12 5 9 [6, 12] = [] := by
  rw [shape_2668]
  rw [leaf_2669, leaf_2670, leaf_2671, empty_2672]
  rfl

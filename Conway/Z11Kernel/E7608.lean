import Conway.Z11Kernel
import Conway.Z11Kernel.L7609
import Conway.Z11Kernel.L7610
import Conway.Z11Kernel.E7611

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7608 : rowOpen [2015584, 4295594] 8 407162 2 4 [2, 4] = true := by
  decide +kernel

theorem step_7608_0 : step 0 [2015584, 4295594] 8 407162 2 4 5 [2, 4] = some (9, 407162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7608_1 : step 1 [2015584, 4295594] 8 407162 2 4 5 [2, 4] = some (9, 2086778, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_7608_2 : step 2 [2015584, 4295594] 8 407162 2 4 5 [2, 4] = some (9, 3766394, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7608_3 : step 3 [2015584, 4295594] 8 407162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_7608_4 : step 4 [2015584, 4295594] 8 407162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_7608_5 : step 5 [2015584, 4295594] 8 407162 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_7608 : search 175 [2015584, 4295594] 8 407162 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4295594] 9 407162 2 4 5 9 [2, 4] ++ search 174 [2015584, 4295594] 9 2086778 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4295594] 9 3766394 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7608]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7608_0, step_7608_1, step_7608_2, step_7608_3, step_7608_4, step_7608_5]

theorem empty_7608 : search 175 [2015584, 4295594] 8 407162 2 4 5 9 [2, 4] = [] := by
  rw [shape_7608]
  rw [leaf_7609, leaf_7610, empty_7611]
  rfl

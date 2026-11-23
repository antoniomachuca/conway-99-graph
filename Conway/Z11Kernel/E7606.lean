import Conway.Z11Kernel
import Conway.Z11Kernel.L7607
import Conway.Z11Kernel.E7608
import Conway.Z11Kernel.L7621

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7606 : rowOpen [2015584, 4295594] 7 127226 3 5 [3, 7] = true := by
  decide +kernel

theorem step_7606_0 : step 0 [2015584, 4295594] 7 127226 3 5 5 [3, 7] = some (8, 127226, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_7606_1 : step 1 [2015584, 4295594] 7 127226 3 5 5 [3, 7] = some (8, 407162, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7606_2 : step 2 [2015584, 4295594] 7 127226 3 5 5 [3, 7] = some (8, 687098, 1, 1, 5, [1, 1]) := by
  decide +kernel

theorem step_7606_3 : step 3 [2015584, 4295594] 7 127226 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7606_4 : step 4 [2015584, 4295594] 7 127226 3 5 5 [3, 7] = none := by
  decide +kernel

theorem step_7606_5 : step 5 [2015584, 4295594] 7 127226 3 5 5 [3, 7] = none := by
  decide +kernel

theorem shape_7606 : search 176 [2015584, 4295594] 7 127226 3 5 5 9 [3, 7] =
    (((((search 175 [2015584, 4295594] 8 127226 3 5 5 9 [3, 7] ++ search 175 [2015584, 4295594] 8 407162 2 4 5 9 [2, 4]) ++ search 175 [2015584, 4295594] 8 687098 1 1 5 9 [1, 1]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7606]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7606_0, step_7606_1, step_7606_2, step_7606_3, step_7606_4, step_7606_5]

theorem empty_7606 : search 176 [2015584, 4295594] 7 127226 3 5 5 9 [3, 7] = [] := by
  rw [shape_7606]
  rw [leaf_7607, empty_7608, leaf_7621]
  rfl

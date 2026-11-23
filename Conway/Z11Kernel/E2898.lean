import Conway.Z11Kernel
import Conway.Z11Kernel.L2899
import Conway.Z11Kernel.L2900
import Conway.Z11Kernel.L2901
import Conway.Z11Kernel.E2902
import Conway.Z11Kernel.L2930

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2898 : rowOpen [2015584, 5483594] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_2898_0 : step 0 [2015584, 5483594] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_2898_1 : step 1 [2015584, 5483594] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 14]) := by
  decide +kernel

theorem step_2898_2 : step 2 [2015584, 5483594] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 13]) := by
  decide +kernel

theorem step_2898_3 : step 3 [2015584, 5483594] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 12]) := by
  decide +kernel

theorem step_2898_4 : step 4 [2015584, 5483594] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 11]) := by
  decide +kernel

theorem step_2898_5 : step 5 [2015584, 5483594] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_2898 : search 179 [2015584, 5483594] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 5483594] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 5483594] 5 1946 8 20 5 9 [8, 14]) ++ search 178 [2015584, 5483594] 5 3242 7 17 5 9 [7, 13]) ++ search 178 [2015584, 5483594] 5 4538 6 12 5 9 [6, 12]) ++ search 178 [2015584, 5483594] 5 5834 5 5 5 9 [5, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2898]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2898_0, step_2898_1, step_2898_2, step_2898_3, step_2898_4, step_2898_5]

theorem empty_2898 : search 179 [2015584, 5483594] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_2898]
  rw [leaf_2899, leaf_2900, leaf_2901, empty_2902, leaf_2930]
  rfl

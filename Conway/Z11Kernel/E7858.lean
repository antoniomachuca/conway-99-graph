import Conway.Z11Kernel
import Conway.Z11Kernel.L7859
import Conway.Z11Kernel.E7860
import Conway.Z11Kernel.L7893
import Conway.Z11Kernel.L7894
import Conway.Z11Kernel.L7895
import Conway.Z11Kernel.L7896

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7858 : rowOpen [2015584, 951914] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_7858_0 : step 0 [2015584, 951914] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_7858_1 : step 1 [2015584, 951914] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 15]) := by
  decide +kernel

theorem step_7858_2 : step 2 [2015584, 951914] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 12]) := by
  decide +kernel

theorem step_7858_3 : step 3 [2015584, 951914] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 9]) := by
  decide +kernel

theorem step_7858_4 : step 4 [2015584, 951914] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 6]) := by
  decide +kernel

theorem step_7858_5 : step 5 [2015584, 951914] 3 2 12 30 5 [12, 18] = some (4, 1082, 7, 5, 5, [7, 3]) := by
  decide +kernel

theorem shape_7858 : search 180 [2015584, 951914] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 951914] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 951914] 4 218 11 29 5 9 [11, 15]) ++ search 179 [2015584, 951914] 4 434 10 26 5 9 [10, 12]) ++ search 179 [2015584, 951914] 4 650 9 21 5 9 [9, 9]) ++ search 179 [2015584, 951914] 4 866 8 14 5 9 [8, 6]) ++ search 179 [2015584, 951914] 4 1082 7 5 5 9 [7, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7858]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7858_0, step_7858_1, step_7858_2, step_7858_3, step_7858_4, step_7858_5]

theorem empty_7858 : search 180 [2015584, 951914] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_7858]
  rw [leaf_7859, empty_7860, leaf_7893, leaf_7894, leaf_7895, leaf_7896]
  rfl

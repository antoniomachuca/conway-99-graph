import Conway.Z11Kernel
import Conway.Z11Kernel.L7872
import Conway.Z11Kernel.L7873
import Conway.Z11Kernel.L7874
import Conway.Z11Kernel.L7875
import Conway.Z11Kernel.E7876

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7871 : rowOpen [2015584, 951914] 8 391610 4 16 [4, 0] = true := by
  decide +kernel

theorem step_7871_0 : step 0 [2015584, 951914] 8 391610 4 16 5 [4, 0] = some (9, 391610, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_7871_1 : step 1 [2015584, 951914] 8 391610 4 16 5 [4, 0] = some (9, 2071226, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_7871_2 : step 2 [2015584, 951914] 8 391610 4 16 5 [4, 0] = some (9, 3750842, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_7871_3 : step 3 [2015584, 951914] 8 391610 4 16 5 [4, 0] = some (9, 5430458, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_7871_4 : step 4 [2015584, 951914] 8 391610 4 16 5 [4, 0] = some (9, 7110074, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7871_5 : step 5 [2015584, 951914] 8 391610 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_7871 : search 175 [2015584, 951914] 8 391610 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 951914] 9 391610 4 16 5 9 [4, 0] ++ search 174 [2015584, 951914] 9 2071226 3 15 5 9 [3, 0]) ++ search 174 [2015584, 951914] 9 3750842 2 12 5 9 [2, 0]) ++ search 174 [2015584, 951914] 9 5430458 1 7 5 9 [1, 0]) ++ search 174 [2015584, 951914] 9 7110074 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7871]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7871_0, step_7871_1, step_7871_2, step_7871_3, step_7871_4, step_7871_5]

theorem empty_7871 : search 175 [2015584, 951914] 8 391610 4 16 5 9 [4, 0] = [] := by
  rw [shape_7871]
  rw [leaf_7872, leaf_7873, leaf_7874, leaf_7875, empty_7876]
  rfl

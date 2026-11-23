import Conway.Z11Kernel
import Conway.Z11Kernel.L2279
import Conway.Z11Kernel.L2280
import Conway.Z11Kernel.L2281
import Conway.Z11Kernel.L2282
import Conway.Z11Kernel.L2283

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2278 : rowOpen [336194, 3697744] 5 296 8 22 [6, 10] = true := by
  decide +kernel

theorem step_2278_0 : step 0 [336194, 3697744] 5 296 8 22 5 [6, 10] = some (6, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2278_1 : step 1 [336194, 3697744] 5 296 8 22 5 [6, 10] = some (6, 8072, 7, 21, 5, [5, 9]) := by
  decide +kernel

theorem step_2278_2 : step 2 [336194, 3697744] 5 296 8 22 5 [6, 10] = some (6, 15848, 6, 18, 5, [4, 8]) := by
  decide +kernel

theorem step_2278_3 : step 3 [336194, 3697744] 5 296 8 22 5 [6, 10] = some (6, 23624, 5, 13, 5, [3, 7]) := by
  decide +kernel

theorem step_2278_4 : step 4 [336194, 3697744] 5 296 8 22 5 [6, 10] = some (6, 31400, 4, 6, 5, [2, 6]) := by
  decide +kernel

theorem step_2278_5 : step 5 [336194, 3697744] 5 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem shape_2278 : search 178 [336194, 3697744] 5 296 8 22 5 9 [6, 10] =
    (((((search 177 [336194, 3697744] 6 296 8 22 5 9 [6, 10] ++ search 177 [336194, 3697744] 6 8072 7 21 5 9 [5, 9]) ++ search 177 [336194, 3697744] 6 15848 6 18 5 9 [4, 8]) ++ search 177 [336194, 3697744] 6 23624 5 13 5 9 [3, 7]) ++ search 177 [336194, 3697744] 6 31400 4 6 5 9 [2, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2278]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2278_0, step_2278_1, step_2278_2, step_2278_3, step_2278_4, step_2278_5]

theorem empty_2278 : search 178 [336194, 3697744] 5 296 8 22 5 9 [6, 10] = [] := by
  rw [shape_2278]
  rw [leaf_2279, leaf_2280, leaf_2281, leaf_2282, leaf_2283]
  rfl

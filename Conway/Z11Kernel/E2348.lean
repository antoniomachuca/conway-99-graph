import Conway.Z11Kernel
import Conway.Z11Kernel.L2349
import Conway.Z11Kernel.L2350
import Conway.Z11Kernel.L2351
import Conway.Z11Kernel.L2352

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2348 : rowOpen [336194] 6 16924 5 9 [3] = true := by
  decide +kernel

theorem step_2348_0 : step 0 [336194] 6 16924 5 9 5 [3] = some (7, 16924, 5, 9, 5, [3]) := by
  decide +kernel

theorem step_2348_1 : step 1 [336194] 6 16924 5 9 5 [3] = some (7, 63580, 4, 8, 5, [2]) := by
  decide +kernel

theorem step_2348_2 : step 2 [336194] 6 16924 5 9 5 [3] = some (7, 110236, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_2348_3 : step 3 [336194] 6 16924 5 9 5 [3] = some (7, 156892, 2, 0, 5, [0]) := by
  decide +kernel

theorem step_2348_4 : step 4 [336194] 6 16924 5 9 5 [3] = none := by
  decide +kernel

theorem step_2348_5 : step 5 [336194] 6 16924 5 9 5 [3] = none := by
  decide +kernel

theorem shape_2348 : search 185 [336194] 6 16924 5 9 5 9 [3] =
    (((((search 184 [336194] 7 16924 5 9 5 9 [3] ++ search 184 [336194] 7 63580 4 8 5 9 [2]) ++ search 184 [336194] 7 110236 3 5 5 9 [1]) ++ search 184 [336194] 7 156892 2 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2348]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2348_0, step_2348_1, step_2348_2, step_2348_3, step_2348_4, step_2348_5]

theorem empty_2348 : search 185 [336194] 6 16924 5 9 5 9 [3] = [] := by
  rw [shape_2348]
  rw [leaf_2349, leaf_2350, leaf_2351, leaf_2352]
  rfl

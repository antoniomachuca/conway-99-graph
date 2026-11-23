import Conway.Z11Kernel
import Conway.Z11Kernel.L2319
import Conway.Z11Kernel.L2320
import Conway.Z11Kernel.L2321
import Conway.Z11Kernel.L2322
import Conway.Z11Kernel.L2323

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2318 : rowOpen [336194, 5374984] 5 2672 7 19 [6, 9] = true := by
  decide +kernel

theorem step_2318_0 : step 0 [336194, 5374984] 5 2672 7 19 5 [6, 9] = some (6, 2672, 7, 19, 5, [6, 9]) := by
  decide +kernel

theorem step_2318_1 : step 1 [336194, 5374984] 5 2672 7 19 5 [6, 9] = some (6, 10448, 6, 18, 5, [5, 8]) := by
  decide +kernel

theorem step_2318_2 : step 2 [336194, 5374984] 5 2672 7 19 5 [6, 9] = some (6, 18224, 5, 15, 5, [4, 7]) := by
  decide +kernel

theorem step_2318_3 : step 3 [336194, 5374984] 5 2672 7 19 5 [6, 9] = some (6, 26000, 4, 10, 5, [3, 6]) := by
  decide +kernel

theorem step_2318_4 : step 4 [336194, 5374984] 5 2672 7 19 5 [6, 9] = some (6, 33776, 3, 3, 5, [2, 5]) := by
  decide +kernel

theorem step_2318_5 : step 5 [336194, 5374984] 5 2672 7 19 5 [6, 9] = none := by
  decide +kernel

theorem shape_2318 : search 178 [336194, 5374984] 5 2672 7 19 5 9 [6, 9] =
    (((((search 177 [336194, 5374984] 6 2672 7 19 5 9 [6, 9] ++ search 177 [336194, 5374984] 6 10448 6 18 5 9 [5, 8]) ++ search 177 [336194, 5374984] 6 18224 5 15 5 9 [4, 7]) ++ search 177 [336194, 5374984] 6 26000 4 10 5 9 [3, 6]) ++ search 177 [336194, 5374984] 6 33776 3 3 5 9 [2, 5]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2318]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2318_0, step_2318_1, step_2318_2, step_2318_3, step_2318_4, step_2318_5]

theorem empty_2318 : search 178 [336194, 5374984] 5 2672 7 19 5 9 [6, 9] = [] := by
  rw [shape_2318]
  rw [leaf_2319, leaf_2320, leaf_2321, leaf_2322, leaf_2323]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L8614
import Conway.Z11Kernel.L8615
import Conway.Z11Kernel.E8616

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8613 : rowOpen [2015584] 8 390962 2 4 [2] = true := by
  decide +kernel

theorem step_8613_0 : step 0 [2015584] 8 390962 2 4 5 [2] = some (9, 390962, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8613_1 : step 1 [2015584] 8 390962 2 4 5 [2] = some (9, 2070578, 1, 3, 5, [1]) := by
  decide +kernel

theorem step_8613_2 : step 2 [2015584] 8 390962 2 4 5 [2] = some (9, 3750194, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_8613_3 : step 3 [2015584] 8 390962 2 4 5 [2] = none := by
  decide +kernel

theorem step_8613_4 : step 4 [2015584] 8 390962 2 4 5 [2] = none := by
  decide +kernel

theorem step_8613_5 : step 5 [2015584] 8 390962 2 4 5 [2] = none := by
  decide +kernel

theorem shape_8613 : search 183 [2015584] 8 390962 2 4 5 9 [2] =
    (((((search 182 [2015584] 9 390962 2 4 5 9 [2] ++ search 182 [2015584] 9 2070578 1 3 5 9 [1]) ++ search 182 [2015584] 9 3750194 0 0 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8613]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8613_0, step_8613_1, step_8613_2, step_8613_3, step_8613_4, step_8613_5]

theorem empty_8613 : search 183 [2015584] 8 390962 2 4 5 9 [2] = [] := by
  rw [shape_8613]
  rw [leaf_8614, leaf_8615, empty_8616]
  rfl

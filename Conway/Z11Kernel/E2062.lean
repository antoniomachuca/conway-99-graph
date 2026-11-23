import Conway.Z11Kernel
import Conway.Z11Kernel.L2063
import Conway.Z11Kernel.L2064
import Conway.Z11Kernel.E2065

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2062 : rowOpen [336194] 7 111496 3 5 [2] = true := by
  decide +kernel

theorem step_2062_0 : step 0 [336194] 7 111496 3 5 5 [2] = some (8, 111496, 3, 5, 5, [2]) := by
  decide +kernel

theorem step_2062_1 : step 1 [336194] 7 111496 3 5 5 [2] = some (8, 391432, 2, 4, 5, [1]) := by
  decide +kernel

theorem step_2062_2 : step 2 [336194] 7 111496 3 5 5 [2] = some (8, 671368, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_2062_3 : step 3 [336194] 7 111496 3 5 5 [2] = none := by
  decide +kernel

theorem step_2062_4 : step 4 [336194] 7 111496 3 5 5 [2] = none := by
  decide +kernel

theorem step_2062_5 : step 5 [336194] 7 111496 3 5 5 [2] = none := by
  decide +kernel

theorem shape_2062 : search 184 [336194] 7 111496 3 5 5 9 [2] =
    (((((search 183 [336194] 8 111496 3 5 5 9 [2] ++ search 183 [336194] 8 391432 2 4 5 9 [1]) ++ search 183 [336194] 8 671368 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2062]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2062_0, step_2062_1, step_2062_2, step_2062_3, step_2062_4, step_2062_5]

theorem empty_2062 : search 184 [336194] 7 111496 3 5 5 9 [2] = [] := by
  rw [shape_2062]
  rw [leaf_2063, leaf_2064, empty_2065]
  rfl

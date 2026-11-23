import Conway.Z11Kernel
import Conway.Z11Kernel.L1007
import Conway.Z11Kernel.L1008
import Conway.Z11Kernel.E1009

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1006 : rowOpen [345264] 5 3100 4 6 [6] = true := by
  decide +kernel

theorem step_1006_0 : step 0 [345264] 5 3100 4 6 5 [6] = some (6, 3100, 4, 6, 5, [6]) := by
  decide +kernel

theorem step_1006_1 : step 1 [345264] 5 3100 4 6 5 [6] = some (6, 10876, 3, 5, 5, [4]) := by
  decide +kernel

theorem step_1006_2 : step 2 [345264] 5 3100 4 6 5 [6] = some (6, 18652, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_1006_3 : step 3 [345264] 5 3100 4 6 5 [6] = none := by
  decide +kernel

theorem step_1006_4 : step 4 [345264] 5 3100 4 6 5 [6] = none := by
  decide +kernel

theorem step_1006_5 : step 5 [345264] 5 3100 4 6 5 [6] = none := by
  decide +kernel

theorem shape_1006 : search 186 [345264] 5 3100 4 6 5 9 [6] =
    (((((search 185 [345264] 6 3100 4 6 5 9 [6] ++ search 185 [345264] 6 10876 3 5 5 9 [4]) ++ search 185 [345264] 6 18652 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1006]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1006_0, step_1006_1, step_1006_2, step_1006_3, step_1006_4, step_1006_5]

theorem empty_1006 : search 186 [345264] 5 3100 4 6 5 9 [6] = [] := by
  rw [shape_1006]
  rw [leaf_1007, leaf_1008, empty_1009]
  rfl

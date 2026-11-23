import Conway.Z11Kernel
import Conway.Z11Kernel.L2179
import Conway.Z11Kernel.E2180
import Conway.Z11Kernel.L2191

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2178 : rowOpen [336194, 3710704] 2 8 11 29 [12, 13] = true := by
  decide +kernel

theorem step_2178_0 : step 0 [336194, 3710704] 2 8 11 29 5 [12, 13] = some (3, 8, 11, 29, 5, [12, 13]) := by
  decide +kernel

theorem step_2178_1 : step 1 [336194, 3710704] 2 8 11 29 5 [12, 13] = none := by
  decide +kernel

theorem step_2178_2 : step 2 [336194, 3710704] 2 8 11 29 5 [12, 13] = some (3, 80, 9, 23, 5, [8, 11]) := by
  decide +kernel

theorem step_2178_3 : step 3 [336194, 3710704] 2 8 11 29 5 [12, 13] = none := by
  decide +kernel

theorem step_2178_4 : step 4 [336194, 3710704] 2 8 11 29 5 [12, 13] = some (3, 152, 7, 9, 5, [4, 9]) := by
  decide +kernel

theorem step_2178_5 : step 5 [336194, 3710704] 2 8 11 29 5 [12, 13] = none := by
  decide +kernel

theorem shape_2178 : search 181 [336194, 3710704] 2 8 11 29 5 9 [12, 13] =
    (((((search 180 [336194, 3710704] 3 8 11 29 5 9 [12, 13] ++ []) ++ search 180 [336194, 3710704] 3 80 9 23 5 9 [8, 11]) ++ []) ++ search 180 [336194, 3710704] 3 152 7 9 5 9 [4, 9]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2178]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2178_0, step_2178_1, step_2178_2, step_2178_3, step_2178_4, step_2178_5]

theorem empty_2178 : search 181 [336194, 3710704] 2 8 11 29 5 9 [12, 13] = [] := by
  rw [shape_2178]
  rw [leaf_2179, empty_2180, leaf_2191]
  rfl

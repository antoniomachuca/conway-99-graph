import Conway.Z11Kernel
import Conway.Z11Kernel.L1088
import Conway.Z11Kernel.E1089
import Conway.Z11Kernel.L1104

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1087 : rowOpen [345264] 6 17080 4 6 [2] = true := by
  decide +kernel

theorem step_1087_0 : step 0 [345264] 6 17080 4 6 5 [2] = some (7, 17080, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1087_1 : step 1 [345264] 6 17080 4 6 5 [2] = some (7, 63736, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1087_2 : step 2 [345264] 6 17080 4 6 5 [2] = some (7, 110392, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1087_3 : step 3 [345264] 6 17080 4 6 5 [2] = none := by
  decide +kernel

theorem step_1087_4 : step 4 [345264] 6 17080 4 6 5 [2] = none := by
  decide +kernel

theorem step_1087_5 : step 5 [345264] 6 17080 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1087 : search 185 [345264] 6 17080 4 6 5 9 [2] =
    (((((search 184 [345264] 7 17080 4 6 5 9 [2] ++ search 184 [345264] 7 63736 3 5 5 9 [1]) ++ search 184 [345264] 7 110392 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1087]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1087_0, step_1087_1, step_1087_2, step_1087_3, step_1087_4, step_1087_5]

theorem empty_1087 : search 185 [345264] 6 17080 4 6 5 9 [2] = [] := by
  rw [shape_1087]
  rw [leaf_1088, empty_1089, leaf_1104]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L1201
import Conway.Z11Kernel.E1202
import Conway.Z11Kernel.L1223

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1200 : rowOpen [345264] 6 10420 4 6 [2] = true := by
  decide +kernel

theorem step_1200_0 : step 0 [345264] 6 10420 4 6 5 [2] = some (7, 10420, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1200_1 : step 1 [345264] 6 10420 4 6 5 [2] = some (7, 57076, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1200_2 : step 2 [345264] 6 10420 4 6 5 [2] = some (7, 103732, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1200_3 : step 3 [345264] 6 10420 4 6 5 [2] = none := by
  decide +kernel

theorem step_1200_4 : step 4 [345264] 6 10420 4 6 5 [2] = none := by
  decide +kernel

theorem step_1200_5 : step 5 [345264] 6 10420 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1200 : search 185 [345264] 6 10420 4 6 5 9 [2] =
    (((((search 184 [345264] 7 10420 4 6 5 9 [2] ++ search 184 [345264] 7 57076 3 5 5 9 [1]) ++ search 184 [345264] 7 103732 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1200]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1200_0, step_1200_1, step_1200_2, step_1200_3, step_1200_4, step_1200_5]

theorem empty_1200 : search 185 [345264] 6 10420 4 6 5 9 [2] = [] := by
  rw [shape_1200]
  rw [leaf_1201, empty_1202, leaf_1223]
  rfl

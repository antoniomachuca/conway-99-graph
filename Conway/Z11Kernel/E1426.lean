import Conway.Z11Kernel
import Conway.Z11Kernel.L1427
import Conway.Z11Kernel.E1428
import Conway.Z11Kernel.L1449

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1426 : rowOpen [345264] 6 8260 4 6 [2] = true := by
  decide +kernel

theorem step_1426_0 : step 0 [345264] 6 8260 4 6 5 [2] = some (7, 8260, 4, 6, 5, [2]) := by
  decide +kernel

theorem step_1426_1 : step 1 [345264] 6 8260 4 6 5 [2] = some (7, 54916, 3, 5, 5, [1]) := by
  decide +kernel

theorem step_1426_2 : step 2 [345264] 6 8260 4 6 5 [2] = some (7, 101572, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1426_3 : step 3 [345264] 6 8260 4 6 5 [2] = none := by
  decide +kernel

theorem step_1426_4 : step 4 [345264] 6 8260 4 6 5 [2] = none := by
  decide +kernel

theorem step_1426_5 : step 5 [345264] 6 8260 4 6 5 [2] = none := by
  decide +kernel

theorem shape_1426 : search 185 [345264] 6 8260 4 6 5 9 [2] =
    (((((search 184 [345264] 7 8260 4 6 5 9 [2] ++ search 184 [345264] 7 54916 3 5 5 9 [1]) ++ search 184 [345264] 7 101572 2 2 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1426]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1426_0, step_1426_1, step_1426_2, step_1426_3, step_1426_4, step_1426_5]

theorem empty_1426 : search 185 [345264] 6 8260 4 6 5 9 [2] = [] := by
  rw [shape_1426]
  rw [leaf_1427, empty_1428, leaf_1449]
  rfl

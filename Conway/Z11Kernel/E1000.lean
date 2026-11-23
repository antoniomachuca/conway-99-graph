import Conway.Z11Kernel
import Conway.Z11Kernel.L1001
import Conway.Z11Kernel.L1002
import Conway.Z11Kernel.E1003
import Conway.Z11Kernel.L1058

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1000 : rowOpen [345264] 3 76 8 14 [14] = true := by
  decide +kernel

theorem step_1000_0 : step 0 [345264] 3 76 8 14 5 [14] = some (4, 76, 8, 14, 5, [14]) := by
  decide +kernel

theorem step_1000_1 : step 1 [345264] 3 76 8 14 5 [14] = some (4, 292, 7, 13, 5, [12]) := by
  decide +kernel

theorem step_1000_2 : step 2 [345264] 3 76 8 14 5 [14] = some (4, 508, 6, 10, 5, [10]) := by
  decide +kernel

theorem step_1000_3 : step 3 [345264] 3 76 8 14 5 [14] = some (4, 724, 5, 5, 5, [8]) := by
  decide +kernel

theorem step_1000_4 : step 4 [345264] 3 76 8 14 5 [14] = none := by
  decide +kernel

theorem step_1000_5 : step 5 [345264] 3 76 8 14 5 [14] = none := by
  decide +kernel

theorem shape_1000 : search 188 [345264] 3 76 8 14 5 9 [14] =
    (((((search 187 [345264] 4 76 8 14 5 9 [14] ++ search 187 [345264] 4 292 7 13 5 9 [12]) ++ search 187 [345264] 4 508 6 10 5 9 [10]) ++ search 187 [345264] 4 724 5 5 5 9 [8]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1000]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1000_0, step_1000_1, step_1000_2, step_1000_3, step_1000_4, step_1000_5]

theorem empty_1000 : search 188 [345264] 3 76 8 14 5 9 [14] = [] := by
  rw [shape_1000]
  rw [leaf_1001, leaf_1002, empty_1003, leaf_1058]
  rfl

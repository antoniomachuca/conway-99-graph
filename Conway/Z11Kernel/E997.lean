import Conway.Z11Kernel
import Conway.Z11Kernel.L998
import Conway.Z11Kernel.L999
import Conway.Z11Kernel.E1000
import Conway.Z11Kernel.L1059
import Conway.Z11Kernel.L1060

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_997 : rowOpen [345264] 2 4 10 18 [18] = true := by
  decide +kernel

theorem step_997_0 : step 0 [345264] 2 4 10 18 5 [18] = some (3, 4, 10, 18, 5, [18]) := by
  decide +kernel

theorem step_997_1 : step 1 [345264] 2 4 10 18 5 [18] = some (3, 40, 9, 17, 5, [16]) := by
  decide +kernel

theorem step_997_2 : step 2 [345264] 2 4 10 18 5 [18] = some (3, 76, 8, 14, 5, [14]) := by
  decide +kernel

theorem step_997_3 : step 3 [345264] 2 4 10 18 5 [18] = some (3, 112, 7, 9, 5, [12]) := by
  decide +kernel

theorem step_997_4 : step 4 [345264] 2 4 10 18 5 [18] = some (3, 148, 6, 2, 5, [10]) := by
  decide +kernel

theorem step_997_5 : step 5 [345264] 2 4 10 18 5 [18] = none := by
  decide +kernel

theorem shape_997 : search 189 [345264] 2 4 10 18 5 9 [18] =
    (((((search 188 [345264] 3 4 10 18 5 9 [18] ++ search 188 [345264] 3 40 9 17 5 9 [16]) ++ search 188 [345264] 3 76 8 14 5 9 [14]) ++ search 188 [345264] 3 112 7 9 5 9 [12]) ++ search 188 [345264] 3 148 6 2 5 9 [10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_997]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_997_0, step_997_1, step_997_2, step_997_3, step_997_4, step_997_5]

theorem empty_997 : search 189 [345264] 2 4 10 18 5 9 [18] = [] := by
  rw [shape_997]
  rw [leaf_998, leaf_999, empty_1000, leaf_1059, leaf_1060]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.E1016
import Conway.Z11Kernel.E1045
import Conway.Z11Kernel.L1056

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1015 : rowOpen [345264, 345244] 2 14 10 26 [12, 12] = true := by
  decide +kernel

theorem step_1015_0 : step 0 [345264, 345244] 2 14 10 26 5 [12, 12] = some (3, 14, 10, 26, 5, [12, 12]) := by
  decide +kernel

theorem step_1015_1 : step 1 [345264, 345244] 2 14 10 26 5 [12, 12] = none := by
  decide +kernel

theorem step_1015_2 : step 2 [345264, 345244] 2 14 10 26 5 [12, 12] = some (3, 86, 8, 20, 5, [8, 8]) := by
  decide +kernel

theorem step_1015_3 : step 3 [345264, 345244] 2 14 10 26 5 [12, 12] = none := by
  decide +kernel

theorem step_1015_4 : step 4 [345264, 345244] 2 14 10 26 5 [12, 12] = some (3, 158, 6, 6, 5, [4, 4]) := by
  decide +kernel

theorem step_1015_5 : step 5 [345264, 345244] 2 14 10 26 5 [12, 12] = none := by
  decide +kernel

theorem shape_1015 : search 181 [345264, 345244] 2 14 10 26 5 9 [12, 12] =
    (((((search 180 [345264, 345244] 3 14 10 26 5 9 [12, 12] ++ []) ++ search 180 [345264, 345244] 3 86 8 20 5 9 [8, 8]) ++ []) ++ search 180 [345264, 345244] 3 158 6 6 5 9 [4, 4]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1015]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1015_0, step_1015_1, step_1015_2, step_1015_3, step_1015_4, step_1015_5]

theorem empty_1015 : search 181 [345264, 345244] 2 14 10 26 5 9 [12, 12] = [] := by
  rw [shape_1015]
  rw [empty_1016, empty_1045, leaf_1056]
  rfl

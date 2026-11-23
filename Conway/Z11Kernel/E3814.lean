import Conway.Z11Kernel
import Conway.Z11Kernel.L3815
import Conway.Z11Kernel.E3816
import Conway.Z11Kernel.L3847
import Conway.Z11Kernel.L3848
import Conway.Z11Kernel.L3849

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3814 : rowOpen [2015584, 5392874] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3814_0 : step 0 [2015584, 5392874] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3814_1 : step 1 [2015584, 5392874] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_3814_2 : step 2 [2015584, 5392874] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 9]) := by
  decide +kernel

theorem step_3814_3 : step 3 [2015584, 5392874] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 6]) := by
  decide +kernel

theorem step_3814_4 : step 4 [2015584, 5392874] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 3]) := by
  decide +kernel

theorem step_3814_5 : step 5 [2015584, 5392874] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3814 : search 179 [2015584, 5392874] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 5392874] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 5392874] 5 1946 8 20 5 9 [8, 12]) ++ search 178 [2015584, 5392874] 5 3242 7 17 5 9 [7, 9]) ++ search 178 [2015584, 5392874] 5 4538 6 12 5 9 [6, 6]) ++ search 178 [2015584, 5392874] 5 5834 5 5 5 9 [5, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3814]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3814_0, step_3814_1, step_3814_2, step_3814_3, step_3814_4, step_3814_5]

theorem empty_3814 : search 179 [2015584, 5392874] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3814]
  rw [leaf_3815, empty_3816, leaf_3847, leaf_3848, leaf_3849]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L3926
import Conway.Z11Kernel.E3927
import Conway.Z11Kernel.L3960
import Conway.Z11Kernel.L3961
import Conway.Z11Kernel.L3962

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3925 : rowOpen [2015584, 2126954] 4 650 9 21 [9, 15] = true := by
  decide +kernel

theorem step_3925_0 : step 0 [2015584, 2126954] 4 650 9 21 5 [9, 15] = some (5, 650, 9, 21, 5, [9, 15]) := by
  decide +kernel

theorem step_3925_1 : step 1 [2015584, 2126954] 4 650 9 21 5 [9, 15] = some (5, 1946, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_3925_2 : step 2 [2015584, 2126954] 4 650 9 21 5 [9, 15] = some (5, 3242, 7, 17, 5, [7, 9]) := by
  decide +kernel

theorem step_3925_3 : step 3 [2015584, 2126954] 4 650 9 21 5 [9, 15] = some (5, 4538, 6, 12, 5, [6, 6]) := by
  decide +kernel

theorem step_3925_4 : step 4 [2015584, 2126954] 4 650 9 21 5 [9, 15] = some (5, 5834, 5, 5, 5, [5, 3]) := by
  decide +kernel

theorem step_3925_5 : step 5 [2015584, 2126954] 4 650 9 21 5 [9, 15] = none := by
  decide +kernel

theorem shape_3925 : search 179 [2015584, 2126954] 4 650 9 21 5 9 [9, 15] =
    (((((search 178 [2015584, 2126954] 5 650 9 21 5 9 [9, 15] ++ search 178 [2015584, 2126954] 5 1946 8 20 5 9 [8, 12]) ++ search 178 [2015584, 2126954] 5 3242 7 17 5 9 [7, 9]) ++ search 178 [2015584, 2126954] 5 4538 6 12 5 9 [6, 6]) ++ search 178 [2015584, 2126954] 5 5834 5 5 5 9 [5, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3925]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3925_0, step_3925_1, step_3925_2, step_3925_3, step_3925_4, step_3925_5]

theorem empty_3925 : search 179 [2015584, 2126954] 4 650 9 21 5 9 [9, 15] = [] := by
  rw [shape_3925]
  rw [leaf_3926, empty_3927, leaf_3960, leaf_3961, leaf_3962]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L3823
import Conway.Z11Kernel.L3824
import Conway.Z11Kernel.L3825
import Conway.Z11Kernel.E3826

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3822 : rowOpen [2015584, 5392874] 7 149690 4 10 [4, 6] = true := by
  decide +kernel

theorem step_3822_0 : step 0 [2015584, 5392874] 7 149690 4 10 5 [4, 6] = some (8, 149690, 4, 10, 5, [4, 6]) := by
  decide +kernel

theorem step_3822_1 : step 1 [2015584, 5392874] 7 149690 4 10 5 [4, 6] = some (8, 429626, 3, 9, 5, [3, 5]) := by
  decide +kernel

theorem step_3822_2 : step 2 [2015584, 5392874] 7 149690 4 10 5 [4, 6] = some (8, 709562, 2, 6, 5, [2, 4]) := by
  decide +kernel

theorem step_3822_3 : step 3 [2015584, 5392874] 7 149690 4 10 5 [4, 6] = some (8, 989498, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_3822_4 : step 4 [2015584, 5392874] 7 149690 4 10 5 [4, 6] = none := by
  decide +kernel

theorem step_3822_5 : step 5 [2015584, 5392874] 7 149690 4 10 5 [4, 6] = none := by
  decide +kernel

theorem shape_3822 : search 176 [2015584, 5392874] 7 149690 4 10 5 9 [4, 6] =
    (((((search 175 [2015584, 5392874] 8 149690 4 10 5 9 [4, 6] ++ search 175 [2015584, 5392874] 8 429626 3 9 5 9 [3, 5]) ++ search 175 [2015584, 5392874] 8 709562 2 6 5 9 [2, 4]) ++ search 175 [2015584, 5392874] 8 989498 1 1 5 9 [1, 3]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3822]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3822_0, step_3822_1, step_3822_2, step_3822_3, step_3822_4, step_3822_5]

theorem empty_3822 : search 176 [2015584, 5392874] 7 149690 4 10 5 9 [4, 6] = [] := by
  rw [shape_3822]
  rw [leaf_3823, leaf_3824, leaf_3825, empty_3826]
  rfl

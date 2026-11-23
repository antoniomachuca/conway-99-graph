import Conway.Z11Kernel
import Conway.Z11Kernel.L8330
import Conway.Z11Kernel.L8331
import Conway.Z11Kernel.L8332
import Conway.Z11Kernel.E8333
import Conway.Z11Kernel.L8351

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8329 : rowOpen [2015584, 2111834] 7 71498 6 18 [6, 6] = true := by
  decide +kernel

theorem step_8329_0 : step 0 [2015584, 2111834] 7 71498 6 18 5 [6, 6] = some (8, 71498, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_8329_1 : step 1 [2015584, 2111834] 7 71498 6 18 5 [6, 6] = some (8, 351434, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_8329_2 : step 2 [2015584, 2111834] 7 71498 6 18 5 [6, 6] = some (8, 631370, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_8329_3 : step 3 [2015584, 2111834] 7 71498 6 18 5 [6, 6] = some (8, 911306, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_8329_4 : step 4 [2015584, 2111834] 7 71498 6 18 5 [6, 6] = some (8, 1191242, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_8329_5 : step 5 [2015584, 2111834] 7 71498 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_8329 : search 176 [2015584, 2111834] 7 71498 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2111834] 8 71498 6 18 5 9 [6, 6] ++ search 175 [2015584, 2111834] 8 351434 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2111834] 8 631370 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2111834] 8 911306 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2111834] 8 1191242 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8329]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8329_0, step_8329_1, step_8329_2, step_8329_3, step_8329_4, step_8329_5]

theorem empty_8329 : search 176 [2015584, 2111834] 7 71498 6 18 5 9 [6, 6] = [] := by
  rw [shape_8329]
  rw [leaf_8330, leaf_8331, leaf_8332, empty_8333, leaf_8351]
  rfl

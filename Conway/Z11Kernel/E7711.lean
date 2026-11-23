import Conway.Z11Kernel
import Conway.Z11Kernel.L7712
import Conway.Z11Kernel.L7713
import Conway.Z11Kernel.L7714
import Conway.Z11Kernel.L7715
import Conway.Z11Kernel.E7716

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7711 : rowOpen [2015584, 5617514] 6 18362 7 21 [7, 7] = true := by
  decide +kernel

theorem step_7711_0 : step 0 [2015584, 5617514] 6 18362 7 21 5 [7, 7] = some (7, 18362, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_7711_1 : step 1 [2015584, 5617514] 6 18362 7 21 5 [7, 7] = some (7, 65018, 6, 20, 5, [6, 7]) := by
  decide +kernel

theorem step_7711_2 : step 2 [2015584, 5617514] 6 18362 7 21 5 [7, 7] = some (7, 111674, 5, 17, 5, [5, 7]) := by
  decide +kernel

theorem step_7711_3 : step 3 [2015584, 5617514] 6 18362 7 21 5 [7, 7] = some (7, 158330, 4, 12, 5, [4, 7]) := by
  decide +kernel

theorem step_7711_4 : step 4 [2015584, 5617514] 6 18362 7 21 5 [7, 7] = some (7, 204986, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_7711_5 : step 5 [2015584, 5617514] 6 18362 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_7711 : search 177 [2015584, 5617514] 6 18362 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 5617514] 7 18362 7 21 5 9 [7, 7] ++ search 176 [2015584, 5617514] 7 65018 6 20 5 9 [6, 7]) ++ search 176 [2015584, 5617514] 7 111674 5 17 5 9 [5, 7]) ++ search 176 [2015584, 5617514] 7 158330 4 12 5 9 [4, 7]) ++ search 176 [2015584, 5617514] 7 204986 3 5 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7711]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7711_0, step_7711_1, step_7711_2, step_7711_3, step_7711_4, step_7711_5]

theorem empty_7711 : search 177 [2015584, 5617514] 6 18362 7 21 5 9 [7, 7] = [] := by
  rw [shape_7711]
  rw [leaf_7712, leaf_7713, leaf_7714, leaf_7715, empty_7716]
  rfl

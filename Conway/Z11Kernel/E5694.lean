import Conway.Z11Kernel
import Conway.Z11Kernel.L5695
import Conway.Z11Kernel.L5696
import Conway.Z11Kernel.L5697
import Conway.Z11Kernel.E5698
import Conway.Z11Kernel.L5707

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5694 : rowOpen [2015584, 2164754] 7 18578 6 18 [6, 6] = true := by
  decide +kernel

theorem step_5694_0 : step 0 [2015584, 2164754] 7 18578 6 18 5 [6, 6] = some (8, 18578, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_5694_1 : step 1 [2015584, 2164754] 7 18578 6 18 5 [6, 6] = some (8, 298514, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_5694_2 : step 2 [2015584, 2164754] 7 18578 6 18 5 [6, 6] = some (8, 578450, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_5694_3 : step 3 [2015584, 2164754] 7 18578 6 18 5 [6, 6] = some (8, 858386, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_5694_4 : step 4 [2015584, 2164754] 7 18578 6 18 5 [6, 6] = some (8, 1138322, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_5694_5 : step 5 [2015584, 2164754] 7 18578 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_5694 : search 176 [2015584, 2164754] 7 18578 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2164754] 8 18578 6 18 5 9 [6, 6] ++ search 175 [2015584, 2164754] 8 298514 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2164754] 8 578450 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2164754] 8 858386 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2164754] 8 1138322 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5694]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5694_0, step_5694_1, step_5694_2, step_5694_3, step_5694_4, step_5694_5]

theorem empty_5694 : search 176 [2015584, 2164754] 7 18578 6 18 5 9 [6, 6] = [] := by
  rw [shape_5694]
  rw [leaf_5695, leaf_5696, leaf_5697, empty_5698, leaf_5707]
  rfl

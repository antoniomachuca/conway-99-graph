import Conway.Z11Kernel
import Conway.Z11Kernel.L6663
import Conway.Z11Kernel.E6664
import Conway.Z11Kernel.L6670
import Conway.Z11Kernel.L6671

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6662 : rowOpen [2015584, 680834] 5 1730 9 25 [9, 11] = true := by
  decide +kernel

theorem step_6662_0 : step 0 [2015584, 680834] 5 1730 9 25 5 [9, 11] = some (6, 1730, 9, 25, 5, [9, 11]) := by
  decide +kernel

theorem step_6662_1 : step 1 [2015584, 680834] 5 1730 9 25 5 [9, 11] = some (6, 9506, 8, 24, 5, [8, 8]) := by
  decide +kernel

theorem step_6662_2 : step 2 [2015584, 680834] 5 1730 9 25 5 [9, 11] = some (6, 17282, 7, 21, 5, [7, 5]) := by
  decide +kernel

theorem step_6662_3 : step 3 [2015584, 680834] 5 1730 9 25 5 [9, 11] = some (6, 25058, 6, 16, 5, [6, 2]) := by
  decide +kernel

theorem step_6662_4 : step 4 [2015584, 680834] 5 1730 9 25 5 [9, 11] = none := by
  decide +kernel

theorem step_6662_5 : step 5 [2015584, 680834] 5 1730 9 25 5 [9, 11] = none := by
  decide +kernel

theorem shape_6662 : search 178 [2015584, 680834] 5 1730 9 25 5 9 [9, 11] =
    (((((search 177 [2015584, 680834] 6 1730 9 25 5 9 [9, 11] ++ search 177 [2015584, 680834] 6 9506 8 24 5 9 [8, 8]) ++ search 177 [2015584, 680834] 6 17282 7 21 5 9 [7, 5]) ++ search 177 [2015584, 680834] 6 25058 6 16 5 9 [6, 2]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6662]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6662_0, step_6662_1, step_6662_2, step_6662_3, step_6662_4, step_6662_5]

theorem empty_6662 : search 178 [2015584, 680834] 5 1730 9 25 5 9 [9, 11] = [] := by
  rw [shape_6662]
  rw [leaf_6663, empty_6664, leaf_6670, leaf_6671]
  rfl

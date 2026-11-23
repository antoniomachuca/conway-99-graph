import Conway.Z11Kernel
import Conway.Z11Kernel.L4478
import Conway.Z11Kernel.L4479
import Conway.Z11Kernel.E4480
import Conway.Z11Kernel.L4515
import Conway.Z11Kernel.E4516

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4477 : rowOpen [2015584] 7 102818 6 20 [6] = true := by
  decide +kernel

theorem step_4477_0 : step 0 [2015584] 7 102818 6 20 5 [6] = some (8, 102818, 6, 20, 5, [6]) := by
  decide +kernel

theorem step_4477_1 : step 1 [2015584] 7 102818 6 20 5 [6] = some (8, 382754, 5, 19, 5, [5]) := by
  decide +kernel

theorem step_4477_2 : step 2 [2015584] 7 102818 6 20 5 [6] = some (8, 662690, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_4477_3 : step 3 [2015584] 7 102818 6 20 5 [6] = some (8, 942626, 3, 11, 5, [3]) := by
  decide +kernel

theorem step_4477_4 : step 4 [2015584] 7 102818 6 20 5 [6] = some (8, 1222562, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_4477_5 : step 5 [2015584] 7 102818 6 20 5 [6] = none := by
  decide +kernel

theorem shape_4477 : search 184 [2015584] 7 102818 6 20 5 9 [6] =
    (((((search 183 [2015584] 8 102818 6 20 5 9 [6] ++ search 183 [2015584] 8 382754 5 19 5 9 [5]) ++ search 183 [2015584] 8 662690 4 16 5 9 [4]) ++ search 183 [2015584] 8 942626 3 11 5 9 [3]) ++ search 183 [2015584] 8 1222562 2 4 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4477]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4477_0, step_4477_1, step_4477_2, step_4477_3, step_4477_4, step_4477_5]

theorem empty_4477 : search 184 [2015584] 7 102818 6 20 5 9 [6] = [] := by
  rw [shape_4477]
  rw [leaf_4478, leaf_4479, empty_4480, leaf_4515, empty_4516]
  rfl

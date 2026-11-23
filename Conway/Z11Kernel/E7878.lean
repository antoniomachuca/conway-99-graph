import Conway.Z11Kernel
import Conway.Z11Kernel.L7879
import Conway.Z11Kernel.L7880
import Conway.Z11Kernel.L7881
import Conway.Z11Kernel.L7882
import Conway.Z11Kernel.L7883

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7878 : rowOpen [2015584, 951914, 7110074] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7878_0 : step 0 [2015584, 951914, 7110074] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7878_1 : step 1 [2015584, 951914, 7110074] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_7878_2 : step 2 [2015584, 951914, 7110074] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 13, 15]) := by
  decide +kernel

theorem step_7878_3 : step 3 [2015584, 951914, 7110074] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 11, 13]) := by
  decide +kernel

theorem step_7878_4 : step 4 [2015584, 951914, 7110074] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_7878_5 : step 5 [2015584, 951914, 7110074] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7878 : search 172 [2015584, 951914, 7110074] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 951914, 7110074] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 951914, 7110074] 5 1351 8 22 5 9 [8, 15, 17]) ++ search 171 [2015584, 951914, 7110074] 5 2647 7 19 5 9 [7, 13, 15]) ++ search 171 [2015584, 951914, 7110074] 5 3943 6 14 5 9 [6, 11, 13]) ++ search 171 [2015584, 951914, 7110074] 5 5239 5 7 5 9 [5, 9, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7878]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7878_0, step_7878_1, step_7878_2, step_7878_3, step_7878_4, step_7878_5]

theorem empty_7878 : search 172 [2015584, 951914, 7110074] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7878]
  rw [leaf_7879, leaf_7880, leaf_7881, leaf_7882, leaf_7883]
  rfl

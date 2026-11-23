import Conway.Z11Kernel
import Conway.Z11Kernel.L5279
import Conway.Z11Kernel.E5280
import Conway.Z11Kernel.L5325
import Conway.Z11Kernel.L5326
import Conway.Z11Kernel.E5327

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5278 : rowOpen [2015584] 7 104114 5 17 [5] = true := by
  decide +kernel

theorem step_5278_0 : step 0 [2015584] 7 104114 5 17 5 [5] = some (8, 104114, 5, 17, 5, [5]) := by
  decide +kernel

theorem step_5278_1 : step 1 [2015584] 7 104114 5 17 5 [5] = some (8, 384050, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_5278_2 : step 2 [2015584] 7 104114 5 17 5 [5] = some (8, 663986, 3, 13, 5, [3]) := by
  decide +kernel

theorem step_5278_3 : step 3 [2015584] 7 104114 5 17 5 [5] = some (8, 943922, 2, 8, 5, [2]) := by
  decide +kernel

theorem step_5278_4 : step 4 [2015584] 7 104114 5 17 5 [5] = some (8, 1223858, 1, 1, 5, [1]) := by
  decide +kernel

theorem step_5278_5 : step 5 [2015584] 7 104114 5 17 5 [5] = none := by
  decide +kernel

theorem shape_5278 : search 184 [2015584] 7 104114 5 17 5 9 [5] =
    (((((search 183 [2015584] 8 104114 5 17 5 9 [5] ++ search 183 [2015584] 8 384050 4 16 5 9 [4]) ++ search 183 [2015584] 8 663986 3 13 5 9 [3]) ++ search 183 [2015584] 8 943922 2 8 5 9 [2]) ++ search 183 [2015584] 8 1223858 1 1 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5278]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5278_0, step_5278_1, step_5278_2, step_5278_3, step_5278_4, step_5278_5]

theorem empty_5278 : search 184 [2015584] 7 104114 5 17 5 9 [5] = [] := by
  rw [shape_5278]
  rw [leaf_5279, empty_5280, leaf_5325, leaf_5326, empty_5327]
  rfl

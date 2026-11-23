import Conway.Z11Kernel
import Conway.Z11Kernel.E2278
import Conway.Z11Kernel.L2284
import Conway.Z11Kernel.L2285
import Conway.Z11Kernel.L2286

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2277 : rowOpen [336194, 3697744] 4 296 8 22 [6, 10] = true := by
  decide +kernel

theorem step_2277_0 : step 0 [336194, 3697744] 4 296 8 22 5 [6, 10] = some (5, 296, 8, 22, 5, [6, 10]) := by
  decide +kernel

theorem step_2277_1 : step 1 [336194, 3697744] 4 296 8 22 5 [6, 10] = some (5, 1592, 7, 21, 5, [5, 7]) := by
  decide +kernel

theorem step_2277_2 : step 2 [336194, 3697744] 4 296 8 22 5 [6, 10] = some (5, 2888, 6, 18, 5, [4, 4]) := by
  decide +kernel

theorem step_2277_3 : step 3 [336194, 3697744] 4 296 8 22 5 [6, 10] = some (5, 4184, 5, 13, 5, [3, 1]) := by
  decide +kernel

theorem step_2277_4 : step 4 [336194, 3697744] 4 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem step_2277_5 : step 5 [336194, 3697744] 4 296 8 22 5 [6, 10] = none := by
  decide +kernel

theorem shape_2277 : search 179 [336194, 3697744] 4 296 8 22 5 9 [6, 10] =
    (((((search 178 [336194, 3697744] 5 296 8 22 5 9 [6, 10] ++ search 178 [336194, 3697744] 5 1592 7 21 5 9 [5, 7]) ++ search 178 [336194, 3697744] 5 2888 6 18 5 9 [4, 4]) ++ search 178 [336194, 3697744] 5 4184 5 13 5 9 [3, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2277]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2277_0, step_2277_1, step_2277_2, step_2277_3, step_2277_4, step_2277_5]

theorem empty_2277 : search 179 [336194, 3697744] 4 296 8 22 5 9 [6, 10] = [] := by
  rw [shape_2277]
  rw [empty_2278, leaf_2284, leaf_2285, leaf_2286]
  rfl

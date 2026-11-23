import Conway.Z11Kernel
import Conway.Z11Kernel.L8555
import Conway.Z11Kernel.L8556
import Conway.Z11Kernel.E8557

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8554 : rowOpen [2015584] 7 103250 4 8 [4] = true := by
  decide +kernel

theorem step_8554_0 : step 0 [2015584] 7 103250 4 8 5 [4] = some (8, 103250, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_8554_1 : step 1 [2015584] 7 103250 4 8 5 [4] = some (8, 383186, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_8554_2 : step 2 [2015584] 7 103250 4 8 5 [4] = some (8, 663122, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_8554_3 : step 3 [2015584] 7 103250 4 8 5 [4] = none := by
  decide +kernel

theorem step_8554_4 : step 4 [2015584] 7 103250 4 8 5 [4] = none := by
  decide +kernel

theorem step_8554_5 : step 5 [2015584] 7 103250 4 8 5 [4] = none := by
  decide +kernel

theorem shape_8554 : search 184 [2015584] 7 103250 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 103250 4 8 5 9 [4] ++ search 183 [2015584] 8 383186 3 7 5 9 [3]) ++ search 183 [2015584] 8 663122 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8554]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8554_0, step_8554_1, step_8554_2, step_8554_3, step_8554_4, step_8554_5]

theorem empty_8554 : search 184 [2015584] 7 103250 4 8 5 9 [4] = [] := by
  rw [shape_8554]
  rw [leaf_8555, leaf_8556, empty_8557]
  rfl

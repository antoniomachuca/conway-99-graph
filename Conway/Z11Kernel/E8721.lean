import Conway.Z11Kernel
import Conway.Z11Kernel.L8722
import Conway.Z11Kernel.E8723
import Conway.Z11Kernel.E8761

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8721 : rowOpen [2015584] 6 19010 4 6 [4] = true := by
  decide +kernel

theorem step_8721_0 : step 0 [2015584] 6 19010 4 6 5 [4] = some (7, 19010, 4, 6, 5, [4]) := by
  decide +kernel

theorem step_8721_1 : step 1 [2015584] 6 19010 4 6 5 [4] = some (7, 65666, 3, 5, 5, [3]) := by
  decide +kernel

theorem step_8721_2 : step 2 [2015584] 6 19010 4 6 5 [4] = some (7, 112322, 2, 2, 5, [2]) := by
  decide +kernel

theorem step_8721_3 : step 3 [2015584] 6 19010 4 6 5 [4] = none := by
  decide +kernel

theorem step_8721_4 : step 4 [2015584] 6 19010 4 6 5 [4] = none := by
  decide +kernel

theorem step_8721_5 : step 5 [2015584] 6 19010 4 6 5 [4] = none := by
  decide +kernel

theorem shape_8721 : search 185 [2015584] 6 19010 4 6 5 9 [4] =
    (((((search 184 [2015584] 7 19010 4 6 5 9 [4] ++ search 184 [2015584] 7 65666 3 5 5 9 [3]) ++ search 184 [2015584] 7 112322 2 2 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8721]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8721_0, step_8721_1, step_8721_2, step_8721_3, step_8721_4, step_8721_5]

theorem empty_8721 : search 185 [2015584] 6 19010 4 6 5 9 [4] = [] := by
  rw [shape_8721]
  rw [leaf_8722, empty_8723, empty_8761]
  rfl

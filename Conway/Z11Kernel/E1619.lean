import Conway.Z11Kernel
import Conway.Z11Kernel.L1620
import Conway.Z11Kernel.L1621
import Conway.Z11Kernel.E1622
import Conway.Z11Kernel.L1635
import Conway.Z11Kernel.L1636

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1619 : rowOpen [57584] 4 435 9 21 [9] = true := by
  decide +kernel

theorem step_1619_0 : step 0 [57584] 4 435 9 21 5 [9] = some (5, 435, 9, 21, 5, [9]) := by
  decide +kernel

theorem step_1619_1 : step 1 [57584] 4 435 9 21 5 [9] = some (5, 1731, 8, 20, 5, [7]) := by
  decide +kernel

theorem step_1619_2 : step 2 [57584] 4 435 9 21 5 [9] = some (5, 3027, 7, 17, 5, [5]) := by
  decide +kernel

theorem step_1619_3 : step 3 [57584] 4 435 9 21 5 [9] = some (5, 4323, 6, 12, 5, [3]) := by
  decide +kernel

theorem step_1619_4 : step 4 [57584] 4 435 9 21 5 [9] = some (5, 5619, 5, 5, 5, [1]) := by
  decide +kernel

theorem step_1619_5 : step 5 [57584] 4 435 9 21 5 [9] = none := by
  decide +kernel

theorem shape_1619 : search 187 [57584] 4 435 9 21 5 9 [9] =
    (((((search 186 [57584] 5 435 9 21 5 9 [9] ++ search 186 [57584] 5 1731 8 20 5 9 [7]) ++ search 186 [57584] 5 3027 7 17 5 9 [5]) ++ search 186 [57584] 5 4323 6 12 5 9 [3]) ++ search 186 [57584] 5 5619 5 5 5 9 [1]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1619]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1619_0, step_1619_1, step_1619_2, step_1619_3, step_1619_4, step_1619_5]

theorem empty_1619 : search 187 [57584] 4 435 9 21 5 9 [9] = [] := by
  rw [shape_1619]
  rw [leaf_1620, leaf_1621, empty_1622, leaf_1635, leaf_1636]
  rfl

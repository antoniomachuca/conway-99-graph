import Conway.Z11Kernel
import Conway.Z11Kernel.L1677
import Conway.Z11Kernel.L1678
import Conway.Z11Kernel.L1679
import Conway.Z11Kernel.L1680
import Conway.Z11Kernel.E1681

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1676 : rowOpen [57584] 6 17103 6 18 [4] = true := by
  decide +kernel

theorem step_1676_0 : step 0 [57584] 6 17103 6 18 5 [4] = some (7, 17103, 6, 18, 5, [4]) := by
  decide +kernel

theorem step_1676_1 : step 1 [57584] 6 17103 6 18 5 [4] = some (7, 63759, 5, 17, 5, [3]) := by
  decide +kernel

theorem step_1676_2 : step 2 [57584] 6 17103 6 18 5 [4] = some (7, 110415, 4, 14, 5, [2]) := by
  decide +kernel

theorem step_1676_3 : step 3 [57584] 6 17103 6 18 5 [4] = some (7, 157071, 3, 9, 5, [1]) := by
  decide +kernel

theorem step_1676_4 : step 4 [57584] 6 17103 6 18 5 [4] = some (7, 203727, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_1676_5 : step 5 [57584] 6 17103 6 18 5 [4] = none := by
  decide +kernel

theorem shape_1676 : search 185 [57584] 6 17103 6 18 5 9 [4] =
    (((((search 184 [57584] 7 17103 6 18 5 9 [4] ++ search 184 [57584] 7 63759 5 17 5 9 [3]) ++ search 184 [57584] 7 110415 4 14 5 9 [2]) ++ search 184 [57584] 7 157071 3 9 5 9 [1]) ++ search 184 [57584] 7 203727 2 2 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1676]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1676_0, step_1676_1, step_1676_2, step_1676_3, step_1676_4, step_1676_5]

theorem empty_1676 : search 185 [57584] 6 17103 6 18 5 9 [4] = [] := by
  rw [shape_1676]
  rw [leaf_1677, leaf_1678, leaf_1679, leaf_1680, empty_1681]
  rfl

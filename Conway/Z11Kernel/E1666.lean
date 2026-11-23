import Conway.Z11Kernel
import Conway.Z11Kernel.L1667
import Conway.Z11Kernel.L1668
import Conway.Z11Kernel.L1669

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1666 : rowOpen [57584] 7 73911 3 5 [0] = true := by
  decide +kernel

theorem step_1666_0 : step 0 [57584] 7 73911 3 5 5 [0] = some (8, 73911, 3, 5, 5, [0]) := by
  decide +kernel

theorem step_1666_1 : step 1 [57584] 7 73911 3 5 5 [0] = some (8, 353847, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1666_2 : step 2 [57584] 7 73911 3 5 5 [0] = some (8, 633783, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1666_3 : step 3 [57584] 7 73911 3 5 5 [0] = none := by
  decide +kernel

theorem step_1666_4 : step 4 [57584] 7 73911 3 5 5 [0] = none := by
  decide +kernel

theorem step_1666_5 : step 5 [57584] 7 73911 3 5 5 [0] = none := by
  decide +kernel

theorem shape_1666 : search 184 [57584] 7 73911 3 5 5 9 [0] =
    (((((search 183 [57584] 8 73911 3 5 5 9 [0] ++ search 183 [57584] 8 353847 2 4 5 9 [0]) ++ search 183 [57584] 8 633783 1 1 5 9 [0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1666]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1666_0, step_1666_1, step_1666_2, step_1666_3, step_1666_4, step_1666_5]

theorem empty_1666 : search 184 [57584] 7 73911 3 5 5 9 [0] = [] := by
  rw [shape_1666]
  rw [leaf_1667, leaf_1668, leaf_1669]
  rfl

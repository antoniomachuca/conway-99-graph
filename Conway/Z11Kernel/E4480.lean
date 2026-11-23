import Conway.Z11Kernel
import Conway.Z11Kernel.L4481
import Conway.Z11Kernel.L4482
import Conway.Z11Kernel.L4483
import Conway.Z11Kernel.L4484
import Conway.Z11Kernel.E4485

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4480 : rowOpen [2015584] 8 662690 4 16 [4] = true := by
  decide +kernel

theorem step_4480_0 : step 0 [2015584] 8 662690 4 16 5 [4] = some (9, 662690, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_4480_1 : step 1 [2015584] 8 662690 4 16 5 [4] = some (9, 2342306, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_4480_2 : step 2 [2015584] 8 662690 4 16 5 [4] = some (9, 4021922, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_4480_3 : step 3 [2015584] 8 662690 4 16 5 [4] = some (9, 5701538, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_4480_4 : step 4 [2015584] 8 662690 4 16 5 [4] = some (9, 7381154, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4480_5 : step 5 [2015584] 8 662690 4 16 5 [4] = none := by
  decide +kernel

theorem shape_4480 : search 183 [2015584] 8 662690 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 662690 4 16 5 9 [4] ++ search 182 [2015584] 9 2342306 3 15 5 9 [3]) ++ search 182 [2015584] 9 4021922 2 12 5 9 [2]) ++ search 182 [2015584] 9 5701538 1 7 5 9 [1]) ++ search 182 [2015584] 9 7381154 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4480]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4480_0, step_4480_1, step_4480_2, step_4480_3, step_4480_4, step_4480_5]

theorem empty_4480 : search 183 [2015584] 8 662690 4 16 5 9 [4] = [] := by
  rw [shape_4480]
  rw [leaf_4481, leaf_4482, leaf_4483, leaf_4484, empty_4485]
  rfl

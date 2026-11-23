import Conway.Z11Kernel
import Conway.Z11Kernel.L4711
import Conway.Z11Kernel.L4712
import Conway.Z11Kernel.L4713
import Conway.Z11Kernel.L4714
import Conway.Z11Kernel.E4715

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4710 : rowOpen [2015584] 8 390530 4 16 [4] = true := by
  decide +kernel

theorem step_4710_0 : step 0 [2015584] 8 390530 4 16 5 [4] = some (9, 390530, 4, 16, 5, [4]) := by
  decide +kernel

theorem step_4710_1 : step 1 [2015584] 8 390530 4 16 5 [4] = some (9, 2070146, 3, 15, 5, [3]) := by
  decide +kernel

theorem step_4710_2 : step 2 [2015584] 8 390530 4 16 5 [4] = some (9, 3749762, 2, 12, 5, [2]) := by
  decide +kernel

theorem step_4710_3 : step 3 [2015584] 8 390530 4 16 5 [4] = some (9, 5429378, 1, 7, 5, [1]) := by
  decide +kernel

theorem step_4710_4 : step 4 [2015584] 8 390530 4 16 5 [4] = some (9, 7108994, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_4710_5 : step 5 [2015584] 8 390530 4 16 5 [4] = none := by
  decide +kernel

theorem shape_4710 : search 183 [2015584] 8 390530 4 16 5 9 [4] =
    (((((search 182 [2015584] 9 390530 4 16 5 9 [4] ++ search 182 [2015584] 9 2070146 3 15 5 9 [3]) ++ search 182 [2015584] 9 3749762 2 12 5 9 [2]) ++ search 182 [2015584] 9 5429378 1 7 5 9 [1]) ++ search 182 [2015584] 9 7108994 0 0 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4710]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4710_0, step_4710_1, step_4710_2, step_4710_3, step_4710_4, step_4710_5]

theorem empty_4710 : search 183 [2015584] 8 390530 4 16 5 9 [4] = [] := by
  rw [shape_4710]
  rw [leaf_4711, leaf_4712, leaf_4713, leaf_4714, empty_4715]
  rfl

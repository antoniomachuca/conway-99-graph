import Conway.Z11Kernel
import Conway.Z11Kernel.L73
import Conway.Z11Kernel.L74
import Conway.Z11Kernel.L75
import Conway.Z11Kernel.L76
import Conway.Z11Kernel.E77

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_72 : rowOpen [112014] 6 10623 6 18 [8] = true := by
  decide +kernel

theorem step_72_0 : step 0 [112014] 6 10623 6 18 5 [8] = some (7, 10623, 6, 18, 5, [8]) := by
  decide +kernel

theorem step_72_1 : step 1 [112014] 6 10623 6 18 5 [8] = some (7, 57279, 5, 17, 5, [6]) := by
  decide +kernel

theorem step_72_2 : step 2 [112014] 6 10623 6 18 5 [8] = some (7, 103935, 4, 14, 5, [4]) := by
  decide +kernel

theorem step_72_3 : step 3 [112014] 6 10623 6 18 5 [8] = some (7, 150591, 3, 9, 5, [2]) := by
  decide +kernel

theorem step_72_4 : step 4 [112014] 6 10623 6 18 5 [8] = some (7, 197247, 2, 2, 5, [0]) := by
  decide +kernel

theorem step_72_5 : step 5 [112014] 6 10623 6 18 5 [8] = none := by
  decide +kernel

theorem shape_72 : search 185 [112014] 6 10623 6 18 5 9 [8] =
    (((((search 184 [112014] 7 10623 6 18 5 9 [8] ++ search 184 [112014] 7 57279 5 17 5 9 [6]) ++ search 184 [112014] 7 103935 4 14 5 9 [4]) ++ search 184 [112014] 7 150591 3 9 5 9 [2]) ++ search 184 [112014] 7 197247 2 2 5 9 [0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_72]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_72_0, step_72_1, step_72_2, step_72_3, step_72_4, step_72_5]

theorem empty_72 : search 185 [112014] 6 10623 6 18 5 9 [8] = [] := by
  rw [shape_72]
  rw [leaf_73, leaf_74, leaf_75, leaf_76, empty_77]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.E579
import Conway.Z11Kernel.L588
import Conway.Z11Kernel.L589
import Conway.Z11Kernel.L590

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_578 : rowOpen [112014] 7 10851 3 9 [0] = true := by
  decide +kernel

theorem step_578_0 : step 0 [112014] 7 10851 3 9 5 [0] = some (8, 10851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_578_1 : step 1 [112014] 7 10851 3 9 5 [0] = some (8, 290787, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_578_2 : step 2 [112014] 7 10851 3 9 5 [0] = some (8, 570723, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_578_3 : step 3 [112014] 7 10851 3 9 5 [0] = some (8, 850659, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_578_4 : step 4 [112014] 7 10851 3 9 5 [0] = none := by
  decide +kernel

theorem step_578_5 : step 5 [112014] 7 10851 3 9 5 [0] = none := by
  decide +kernel

theorem shape_578 : search 184 [112014] 7 10851 3 9 5 9 [0] =
    (((((search 183 [112014] 8 10851 3 9 5 9 [0] ++ search 183 [112014] 8 290787 2 8 5 9 [0]) ++ search 183 [112014] 8 570723 1 5 5 9 [0]) ++ search 183 [112014] 8 850659 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_578]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_578_0, step_578_1, step_578_2, step_578_3, step_578_4, step_578_5]

theorem empty_578 : search 184 [112014] 7 10851 3 9 5 9 [0] = [] := by
  rw [shape_578]
  rw [empty_579, leaf_588, leaf_589, leaf_590]
  rfl

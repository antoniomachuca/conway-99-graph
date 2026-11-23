import Conway.Z11Kernel
import Conway.Z11Kernel.L8642
import Conway.Z11Kernel.L8643
import Conway.Z11Kernel.L8644
import Conway.Z11Kernel.L8645
import Conway.Z11Kernel.L8646

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8641 : rowOpen [2015584, 2350514] 3 2 12 30 [12, 18] = true := by
  decide +kernel

theorem step_8641_0 : step 0 [2015584, 2350514] 3 2 12 30 5 [12, 18] = some (4, 2, 12, 30, 5, [12, 18]) := by
  decide +kernel

theorem step_8641_1 : step 1 [2015584, 2350514] 3 2 12 30 5 [12, 18] = some (4, 218, 11, 29, 5, [11, 14]) := by
  decide +kernel

theorem step_8641_2 : step 2 [2015584, 2350514] 3 2 12 30 5 [12, 18] = some (4, 434, 10, 26, 5, [10, 10]) := by
  decide +kernel

theorem step_8641_3 : step 3 [2015584, 2350514] 3 2 12 30 5 [12, 18] = some (4, 650, 9, 21, 5, [9, 6]) := by
  decide +kernel

theorem step_8641_4 : step 4 [2015584, 2350514] 3 2 12 30 5 [12, 18] = some (4, 866, 8, 14, 5, [8, 2]) := by
  decide +kernel

theorem step_8641_5 : step 5 [2015584, 2350514] 3 2 12 30 5 [12, 18] = none := by
  decide +kernel

theorem shape_8641 : search 180 [2015584, 2350514] 3 2 12 30 5 9 [12, 18] =
    (((((search 179 [2015584, 2350514] 4 2 12 30 5 9 [12, 18] ++ search 179 [2015584, 2350514] 4 218 11 29 5 9 [11, 14]) ++ search 179 [2015584, 2350514] 4 434 10 26 5 9 [10, 10]) ++ search 179 [2015584, 2350514] 4 650 9 21 5 9 [9, 6]) ++ search 179 [2015584, 2350514] 4 866 8 14 5 9 [8, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8641]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8641_0, step_8641_1, step_8641_2, step_8641_3, step_8641_4, step_8641_5]

theorem empty_8641 : search 180 [2015584, 2350514] 3 2 12 30 5 9 [12, 18] = [] := by
  rw [shape_8641]
  rw [leaf_8642, leaf_8643, leaf_8644, leaf_8645, leaf_8646]
  rfl

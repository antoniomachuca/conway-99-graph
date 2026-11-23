import Conway.Z11Kernel
import Conway.Z11Kernel.L3554
import Conway.Z11Kernel.L3555
import Conway.Z11Kernel.E3556

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3553 : rowOpen [2015584, 3766394] 8 936362 2 4 [2, 4] = true := by
  decide +kernel

theorem step_3553_0 : step 0 [2015584, 3766394] 8 936362 2 4 5 [2, 4] = some (9, 936362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_3553_1 : step 1 [2015584, 3766394] 8 936362 2 4 5 [2, 4] = some (9, 2615978, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_3553_2 : step 2 [2015584, 3766394] 8 936362 2 4 5 [2, 4] = some (9, 4295594, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_3553_3 : step 3 [2015584, 3766394] 8 936362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3553_4 : step 4 [2015584, 3766394] 8 936362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_3553_5 : step 5 [2015584, 3766394] 8 936362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_3553 : search 175 [2015584, 3766394] 8 936362 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3766394] 9 936362 2 4 5 9 [2, 4] ++ search 174 [2015584, 3766394] 9 2615978 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3766394] 9 4295594 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3553]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3553_0, step_3553_1, step_3553_2, step_3553_3, step_3553_4, step_3553_5]

theorem empty_3553 : search 175 [2015584, 3766394] 8 936362 2 4 5 9 [2, 4] = [] := by
  rw [shape_3553]
  rw [leaf_3554, leaf_3555, empty_3556]
  rfl

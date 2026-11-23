import Conway.Z11Kernel
import Conway.Z11Kernel.L7151
import Conway.Z11Kernel.L7152
import Conway.Z11Kernel.E7153

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7150 : rowOpen [2015584, 4036394] 7 106490 4 8 [4, 8] = true := by
  decide +kernel

theorem step_7150_0 : step 0 [2015584, 4036394] 7 106490 4 8 5 [4, 8] = some (8, 106490, 4, 8, 5, [4, 8]) := by
  decide +kernel

theorem step_7150_1 : step 1 [2015584, 4036394] 7 106490 4 8 5 [4, 8] = some (8, 386426, 3, 7, 5, [3, 6]) := by
  decide +kernel

theorem step_7150_2 : step 2 [2015584, 4036394] 7 106490 4 8 5 [4, 8] = some (8, 666362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7150_3 : step 3 [2015584, 4036394] 7 106490 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_7150_4 : step 4 [2015584, 4036394] 7 106490 4 8 5 [4, 8] = none := by
  decide +kernel

theorem step_7150_5 : step 5 [2015584, 4036394] 7 106490 4 8 5 [4, 8] = none := by
  decide +kernel

theorem shape_7150 : search 176 [2015584, 4036394] 7 106490 4 8 5 9 [4, 8] =
    (((((search 175 [2015584, 4036394] 8 106490 4 8 5 9 [4, 8] ++ search 175 [2015584, 4036394] 8 386426 3 7 5 9 [3, 6]) ++ search 175 [2015584, 4036394] 8 666362 2 4 5 9 [2, 4]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7150]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7150_0, step_7150_1, step_7150_2, step_7150_3, step_7150_4, step_7150_5]

theorem empty_7150 : search 176 [2015584, 4036394] 7 106490 4 8 5 9 [4, 8] = [] := by
  rw [shape_7150]
  rw [leaf_7151, leaf_7152, empty_7153]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L7154
import Conway.Z11Kernel.L7155
import Conway.Z11Kernel.E7156

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7153 : rowOpen [2015584, 4036394] 8 666362 2 4 [2, 4] = true := by
  decide +kernel

theorem step_7153_0 : step 0 [2015584, 4036394] 8 666362 2 4 5 [2, 4] = some (9, 666362, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_7153_1 : step 1 [2015584, 4036394] 8 666362 2 4 5 [2, 4] = some (9, 2345978, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_7153_2 : step 2 [2015584, 4036394] 8 666362 2 4 5 [2, 4] = some (9, 4025594, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_7153_3 : step 3 [2015584, 4036394] 8 666362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_7153_4 : step 4 [2015584, 4036394] 8 666362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_7153_5 : step 5 [2015584, 4036394] 8 666362 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_7153 : search 175 [2015584, 4036394] 8 666362 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4036394] 9 666362 2 4 5 9 [2, 4] ++ search 174 [2015584, 4036394] 9 2345978 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4036394] 9 4025594 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7153]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7153_0, step_7153_1, step_7153_2, step_7153_3, step_7153_4, step_7153_5]

theorem empty_7153 : search 175 [2015584, 4036394] 8 666362 2 4 5 9 [2, 4] = [] := by
  rw [shape_7153]
  rw [leaf_7154, leaf_7155, empty_7156]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L5612
import Conway.Z11Kernel.L5613
import Conway.Z11Kernel.L5614
import Conway.Z11Kernel.L5615
import Conway.Z11Kernel.E5616

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5611 : rowOpen [2015584, 5197394] 7 65234 5 17 [5, 3] = true := by
  decide +kernel

theorem step_5611_0 : step 0 [2015584, 5197394] 7 65234 5 17 5 [5, 3] = some (8, 65234, 5, 17, 5, [5, 3]) := by
  decide +kernel

theorem step_5611_1 : step 1 [2015584, 5197394] 7 65234 5 17 5 [5, 3] = some (8, 345170, 4, 16, 5, [4, 3]) := by
  decide +kernel

theorem step_5611_2 : step 2 [2015584, 5197394] 7 65234 5 17 5 [5, 3] = some (8, 625106, 3, 13, 5, [3, 3]) := by
  decide +kernel

theorem step_5611_3 : step 3 [2015584, 5197394] 7 65234 5 17 5 [5, 3] = some (8, 905042, 2, 8, 5, [2, 3]) := by
  decide +kernel

theorem step_5611_4 : step 4 [2015584, 5197394] 7 65234 5 17 5 [5, 3] = some (8, 1184978, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_5611_5 : step 5 [2015584, 5197394] 7 65234 5 17 5 [5, 3] = none := by
  decide +kernel

theorem shape_5611 : search 176 [2015584, 5197394] 7 65234 5 17 5 9 [5, 3] =
    (((((search 175 [2015584, 5197394] 8 65234 5 17 5 9 [5, 3] ++ search 175 [2015584, 5197394] 8 345170 4 16 5 9 [4, 3]) ++ search 175 [2015584, 5197394] 8 625106 3 13 5 9 [3, 3]) ++ search 175 [2015584, 5197394] 8 905042 2 8 5 9 [2, 3]) ++ search 175 [2015584, 5197394] 8 1184978 1 1 5 9 [1, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5611]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5611_0, step_5611_1, step_5611_2, step_5611_3, step_5611_4, step_5611_5]

theorem empty_5611 : search 176 [2015584, 5197394] 7 65234 5 17 5 9 [5, 3] = [] := by
  rw [shape_5611]
  rw [leaf_5612, leaf_5613, leaf_5614, leaf_5615, empty_5616]
  rfl

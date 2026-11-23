import Conway.Z11Kernel
import Conway.Z11Kernel.L5972
import Conway.Z11Kernel.L5973
import Conway.Z11Kernel.L5974
import Conway.Z11Kernel.L5975
import Conway.Z11Kernel.E5976

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5971 : rowOpen [2015584, 726194] 8 617330 4 16 [4, 0] = true := by
  decide +kernel

theorem step_5971_0 : step 0 [2015584, 726194] 8 617330 4 16 5 [4, 0] = some (9, 617330, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_5971_1 : step 1 [2015584, 726194] 8 617330 4 16 5 [4, 0] = some (9, 2296946, 3, 15, 5, [3, 0]) := by
  decide +kernel

theorem step_5971_2 : step 2 [2015584, 726194] 8 617330 4 16 5 [4, 0] = some (9, 3976562, 2, 12, 5, [2, 0]) := by
  decide +kernel

theorem step_5971_3 : step 3 [2015584, 726194] 8 617330 4 16 5 [4, 0] = some (9, 5656178, 1, 7, 5, [1, 0]) := by
  decide +kernel

theorem step_5971_4 : step 4 [2015584, 726194] 8 617330 4 16 5 [4, 0] = some (9, 7335794, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_5971_5 : step 5 [2015584, 726194] 8 617330 4 16 5 [4, 0] = none := by
  decide +kernel

theorem shape_5971 : search 175 [2015584, 726194] 8 617330 4 16 5 9 [4, 0] =
    (((((search 174 [2015584, 726194] 9 617330 4 16 5 9 [4, 0] ++ search 174 [2015584, 726194] 9 2296946 3 15 5 9 [3, 0]) ++ search 174 [2015584, 726194] 9 3976562 2 12 5 9 [2, 0]) ++ search 174 [2015584, 726194] 9 5656178 1 7 5 9 [1, 0]) ++ search 174 [2015584, 726194] 9 7335794 0 0 5 9 [0, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5971]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5971_0, step_5971_1, step_5971_2, step_5971_3, step_5971_4, step_5971_5]

theorem empty_5971 : search 175 [2015584, 726194] 8 617330 4 16 5 9 [4, 0] = [] := by
  rw [shape_5971]
  rw [leaf_5972, leaf_5973, leaf_5974, leaf_5975, empty_5976]
  rfl

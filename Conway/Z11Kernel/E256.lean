import Conway.Z11Kernel
import Conway.Z11Kernel.E257
import Conway.Z11Kernel.E267
import Conway.Z11Kernel.L282
import Conway.Z11Kernel.E283
import Conway.Z11Kernel.L289

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_256 : rowOpen [112014] 3 111 8 16 [10] = true := by
  decide +kernel

theorem step_256_0 : step 0 [112014] 3 111 8 16 5 [10] = some (4, 111, 8, 16, 5, [10]) := by
  decide +kernel

theorem step_256_1 : step 1 [112014] 3 111 8 16 5 [10] = some (4, 327, 7, 15, 5, [8]) := by
  decide +kernel

theorem step_256_2 : step 2 [112014] 3 111 8 16 5 [10] = some (4, 543, 6, 12, 5, [6]) := by
  decide +kernel

theorem step_256_3 : step 3 [112014] 3 111 8 16 5 [10] = some (4, 759, 5, 7, 5, [4]) := by
  decide +kernel

theorem step_256_4 : step 4 [112014] 3 111 8 16 5 [10] = some (4, 975, 4, 0, 5, [2]) := by
  decide +kernel

theorem step_256_5 : step 5 [112014] 3 111 8 16 5 [10] = none := by
  decide +kernel

theorem shape_256 : search 188 [112014] 3 111 8 16 5 9 [10] =
    (((((search 187 [112014] 4 111 8 16 5 9 [10] ++ search 187 [112014] 4 327 7 15 5 9 [8]) ++ search 187 [112014] 4 543 6 12 5 9 [6]) ++ search 187 [112014] 4 759 5 7 5 9 [4]) ++ search 187 [112014] 4 975 4 0 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_256]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_256_0, step_256_1, step_256_2, step_256_3, step_256_4, step_256_5]

theorem empty_256 : search 188 [112014] 3 111 8 16 5 9 [10] = [] := by
  rw [shape_256]
  rw [empty_257, empty_267, leaf_282, empty_283, leaf_289]
  rfl

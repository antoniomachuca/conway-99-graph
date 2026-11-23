import Conway.Z11Kernel
import Conway.Z11Kernel.L458
import Conway.Z11Kernel.L459
import Conway.Z11Kernel.L460

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_457 : rowOpen [112014, 935979] 2 9 10 24 [16, 10] = true := by
  decide +kernel

theorem step_457_0 : step 0 [112014, 935979] 2 9 10 24 5 [16, 10] = some (3, 9, 10, 24, 5, [16, 10]) := by
  decide +kernel

theorem step_457_1 : step 1 [112014, 935979] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem step_457_2 : step 2 [112014, 935979] 2 9 10 24 5 [16, 10] = some (3, 81, 8, 18, 5, [10, 8]) := by
  decide +kernel

theorem step_457_3 : step 3 [112014, 935979] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem step_457_4 : step 4 [112014, 935979] 2 9 10 24 5 [16, 10] = some (3, 153, 6, 4, 5, [4, 6]) := by
  decide +kernel

theorem step_457_5 : step 5 [112014, 935979] 2 9 10 24 5 [16, 10] = none := by
  decide +kernel

theorem shape_457 : search 181 [112014, 935979] 2 9 10 24 5 9 [16, 10] =
    (((((search 180 [112014, 935979] 3 9 10 24 5 9 [16, 10] ++ []) ++ search 180 [112014, 935979] 3 81 8 18 5 9 [10, 8]) ++ []) ++ search 180 [112014, 935979] 3 153 6 4 5 9 [4, 6]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_457]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_457_0, step_457_1, step_457_2, step_457_3, step_457_4, step_457_5]

theorem empty_457 : search 181 [112014, 935979] 2 9 10 24 5 9 [16, 10] = [] := by
  rw [shape_457]
  rw [leaf_458, leaf_459, leaf_460]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.E295
import Conway.Z11Kernel.E411
import Conway.Z11Kernel.E483
import Conway.Z11Kernel.E597
import Conway.Z11Kernel.L619

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_294 : rowOpen [112014] 3 51 8 18 [10] = true := by
  decide +kernel

theorem step_294_0 : step 0 [112014] 3 51 8 18 5 [10] = some (4, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_294_1 : step 1 [112014] 3 51 8 18 5 [10] = some (4, 267, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_294_2 : step 2 [112014] 3 51 8 18 5 [10] = some (4, 483, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_294_3 : step 3 [112014] 3 51 8 18 5 [10] = some (4, 699, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_294_4 : step 4 [112014] 3 51 8 18 5 [10] = some (4, 915, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_294_5 : step 5 [112014] 3 51 8 18 5 [10] = none := by
  decide +kernel

theorem shape_294 : search 188 [112014] 3 51 8 18 5 9 [10] =
    (((((search 187 [112014] 4 51 8 18 5 9 [10] ++ search 187 [112014] 4 267 7 17 5 9 [8]) ++ search 187 [112014] 4 483 6 14 5 9 [6]) ++ search 187 [112014] 4 699 5 9 5 9 [4]) ++ search 187 [112014] 4 915 4 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_294]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_294_0, step_294_1, step_294_2, step_294_3, step_294_4, step_294_5]

theorem empty_294 : search 188 [112014] 3 51 8 18 5 9 [10] = [] := by
  rw [shape_294]
  rw [empty_295, empty_411, empty_483, empty_597, leaf_619]
  rfl

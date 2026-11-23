import Conway.Z11Kernel
import Conway.Z11Kernel.E296
import Conway.Z11Kernel.E315
import Conway.Z11Kernel.E341
import Conway.Z11Kernel.E396
import Conway.Z11Kernel.L410

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_295 : rowOpen [112014] 4 51 8 18 [10] = true := by
  decide +kernel

theorem step_295_0 : step 0 [112014] 4 51 8 18 5 [10] = some (5, 51, 8, 18, 5, [10]) := by
  decide +kernel

theorem step_295_1 : step 1 [112014] 4 51 8 18 5 [10] = some (5, 1347, 7, 17, 5, [8]) := by
  decide +kernel

theorem step_295_2 : step 2 [112014] 4 51 8 18 5 [10] = some (5, 2643, 6, 14, 5, [6]) := by
  decide +kernel

theorem step_295_3 : step 3 [112014] 4 51 8 18 5 [10] = some (5, 3939, 5, 9, 5, [4]) := by
  decide +kernel

theorem step_295_4 : step 4 [112014] 4 51 8 18 5 [10] = some (5, 5235, 4, 2, 5, [2]) := by
  decide +kernel

theorem step_295_5 : step 5 [112014] 4 51 8 18 5 [10] = none := by
  decide +kernel

theorem shape_295 : search 187 [112014] 4 51 8 18 5 9 [10] =
    (((((search 186 [112014] 5 51 8 18 5 9 [10] ++ search 186 [112014] 5 1347 7 17 5 9 [8]) ++ search 186 [112014] 5 2643 6 14 5 9 [6]) ++ search 186 [112014] 5 3939 5 9 5 9 [4]) ++ search 186 [112014] 5 5235 4 2 5 9 [2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_295]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_295_0, step_295_1, step_295_2, step_295_3, step_295_4, step_295_5]

theorem empty_295 : search 187 [112014] 4 51 8 18 5 9 [10] = [] := by
  rw [shape_295]
  rw [empty_296, empty_315, empty_341, empty_396, leaf_410]
  rfl

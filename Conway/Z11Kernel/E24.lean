import Conway.Z11Kernel
import Conway.Z11Kernel.E25
import Conway.Z11Kernel.E292
import Conway.Z11Kernel.L626

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_24 : rowOpen [112014] 1 3 11 25 [19] = true := by
  decide +kernel

theorem step_24_0 : step 0 [112014] 1 3 11 25 5 [19] = some (2, 3, 11, 25, 5, [19]) := by
  decide +kernel

theorem step_24_1 : step 1 [112014] 1 3 11 25 5 [19] = none := by
  decide +kernel

theorem step_24_2 : step 2 [112014] 1 3 11 25 5 [19] = some (2, 15, 9, 19, 5, [13]) := by
  decide +kernel

theorem step_24_3 : step 3 [112014] 1 3 11 25 5 [19] = none := by
  decide +kernel

theorem step_24_4 : step 4 [112014] 1 3 11 25 5 [19] = some (2, 27, 7, 5, 5, [7]) := by
  decide +kernel

theorem step_24_5 : step 5 [112014] 1 3 11 25 5 [19] = none := by
  decide +kernel

theorem shape_24 : search 190 [112014] 1 3 11 25 5 9 [19] =
    (((((search 189 [112014] 2 3 11 25 5 9 [19] ++ []) ++ search 189 [112014] 2 15 9 19 5 9 [13]) ++ []) ++ search 189 [112014] 2 27 7 5 5 9 [7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (1 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_24]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_24_0, step_24_1, step_24_2, step_24_3, step_24_4, step_24_5]

theorem empty_24 : search 190 [112014] 1 3 11 25 5 9 [19] = [] := by
  rw [shape_24]
  rw [empty_25, empty_292, leaf_626]
  rfl

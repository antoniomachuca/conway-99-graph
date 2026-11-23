import Conway.Z11Kernel
import Conway.Z11Kernel.L8072
import Conway.Z11Kernel.L8073
import Conway.Z11Kernel.L8074
import Conway.Z11Kernel.L8075
import Conway.Z11Kernel.L8076

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_8071 : rowOpen [2015584, 3479114, 4582874] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_8071_0 : step 0 [2015584, 3479114, 4582874] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_8071_1 : step 1 [2015584, 3479114, 4582874] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_8071_2 : step 2 [2015584, 3479114, 4582874] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 13, 15]) := by
  decide +kernel

theorem step_8071_3 : step 3 [2015584, 3479114, 4582874] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 11, 13]) := by
  decide +kernel

theorem step_8071_4 : step 4 [2015584, 3479114, 4582874] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 9, 11]) := by
  decide +kernel

theorem step_8071_5 : step 5 [2015584, 3479114, 4582874] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_8071 : search 172 [2015584, 3479114, 4582874] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 3479114, 4582874] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 3479114, 4582874] 5 1351 8 22 5 9 [8, 15, 17]) ++ search 171 [2015584, 3479114, 4582874] 5 2647 7 19 5 9 [7, 13, 15]) ++ search 171 [2015584, 3479114, 4582874] 5 3943 6 14 5 9 [6, 11, 13]) ++ search 171 [2015584, 3479114, 4582874] 5 5239 5 7 5 9 [5, 9, 11]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_8071]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_8071_0, step_8071_1, step_8071_2, step_8071_3, step_8071_4, step_8071_5]

theorem empty_8071 : search 172 [2015584, 3479114, 4582874] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_8071]
  rw [leaf_8072, leaf_8073, leaf_8074, leaf_8075, leaf_8076]
  rfl

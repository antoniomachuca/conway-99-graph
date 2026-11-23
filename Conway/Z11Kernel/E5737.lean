import Conway.Z11Kernel
import Conway.Z11Kernel.L5738
import Conway.Z11Kernel.L5739
import Conway.Z11Kernel.L5740
import Conway.Z11Kernel.L5741
import Conway.Z11Kernel.E5742

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5737 : rowOpen [2015584, 5625074] 6 10802 7 21 [7, 7] = true := by
  decide +kernel

theorem step_5737_0 : step 0 [2015584, 5625074] 6 10802 7 21 5 [7, 7] = some (7, 10802, 7, 21, 5, [7, 7]) := by
  decide +kernel

theorem step_5737_1 : step 1 [2015584, 5625074] 6 10802 7 21 5 [7, 7] = some (7, 57458, 6, 20, 5, [6, 7]) := by
  decide +kernel

theorem step_5737_2 : step 2 [2015584, 5625074] 6 10802 7 21 5 [7, 7] = some (7, 104114, 5, 17, 5, [5, 7]) := by
  decide +kernel

theorem step_5737_3 : step 3 [2015584, 5625074] 6 10802 7 21 5 [7, 7] = some (7, 150770, 4, 12, 5, [4, 7]) := by
  decide +kernel

theorem step_5737_4 : step 4 [2015584, 5625074] 6 10802 7 21 5 [7, 7] = some (7, 197426, 3, 5, 5, [3, 7]) := by
  decide +kernel

theorem step_5737_5 : step 5 [2015584, 5625074] 6 10802 7 21 5 [7, 7] = none := by
  decide +kernel

theorem shape_5737 : search 177 [2015584, 5625074] 6 10802 7 21 5 9 [7, 7] =
    (((((search 176 [2015584, 5625074] 7 10802 7 21 5 9 [7, 7] ++ search 176 [2015584, 5625074] 7 57458 6 20 5 9 [6, 7]) ++ search 176 [2015584, 5625074] 7 104114 5 17 5 9 [5, 7]) ++ search 176 [2015584, 5625074] 7 150770 4 12 5 9 [4, 7]) ++ search 176 [2015584, 5625074] 7 197426 3 5 5 9 [3, 7]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5737]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5737_0, step_5737_1, step_5737_2, step_5737_3, step_5737_4, step_5737_5]

theorem empty_5737 : search 177 [2015584, 5625074] 6 10802 7 21 5 9 [7, 7] = [] := by
  rw [shape_5737]
  rw [leaf_5738, leaf_5739, leaf_5740, leaf_5741, empty_5742]
  rfl

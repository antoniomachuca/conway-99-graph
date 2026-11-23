import Conway.Z11Kernel
import Conway.Z11Kernel.L4055
import Conway.Z11Kernel.L4056
import Conway.Z11Kernel.L4057
import Conway.Z11Kernel.L4058
import Conway.Z11Kernel.L4059

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4054 : rowOpen [2015584, 3986714, 4075274] 4 115 9 23 [9, 19, 17] = true := by
  decide +kernel

theorem step_4054_0 : step 0 [2015584, 3986714, 4075274] 4 115 9 23 5 [9, 19, 17] = some (5, 115, 9, 23, 5, [9, 19, 17]) := by
  decide +kernel

theorem step_4054_1 : step 1 [2015584, 3986714, 4075274] 4 115 9 23 5 [9, 19, 17] = some (5, 1411, 8, 22, 5, [8, 15, 17]) := by
  decide +kernel

theorem step_4054_2 : step 2 [2015584, 3986714, 4075274] 4 115 9 23 5 [9, 19, 17] = some (5, 2707, 7, 19, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_4054_3 : step 3 [2015584, 3986714, 4075274] 4 115 9 23 5 [9, 19, 17] = some (5, 4003, 6, 14, 5, [6, 7, 17]) := by
  decide +kernel

theorem step_4054_4 : step 4 [2015584, 3986714, 4075274] 4 115 9 23 5 [9, 19, 17] = some (5, 5299, 5, 7, 5, [5, 3, 17]) := by
  decide +kernel

theorem step_4054_5 : step 5 [2015584, 3986714, 4075274] 4 115 9 23 5 [9, 19, 17] = none := by
  decide +kernel

theorem shape_4054 : search 172 [2015584, 3986714, 4075274] 4 115 9 23 5 9 [9, 19, 17] =
    (((((search 171 [2015584, 3986714, 4075274] 5 115 9 23 5 9 [9, 19, 17] ++ search 171 [2015584, 3986714, 4075274] 5 1411 8 22 5 9 [8, 15, 17]) ++ search 171 [2015584, 3986714, 4075274] 5 2707 7 19 5 9 [7, 11, 17]) ++ search 171 [2015584, 3986714, 4075274] 5 4003 6 14 5 9 [6, 7, 17]) ++ search 171 [2015584, 3986714, 4075274] 5 5299 5 7 5 9 [5, 3, 17]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4054]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4054_0, step_4054_1, step_4054_2, step_4054_3, step_4054_4, step_4054_5]

theorem empty_4054 : search 172 [2015584, 3986714, 4075274] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  rw [shape_4054]
  rw [leaf_4055, leaf_4056, leaf_4057, leaf_4058, leaf_4059]
  rfl

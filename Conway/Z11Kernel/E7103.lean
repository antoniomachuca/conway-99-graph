import Conway.Z11Kernel
import Conway.Z11Kernel.L7104
import Conway.Z11Kernel.L7105
import Conway.Z11Kernel.L7106
import Conway.Z11Kernel.L7107
import Conway.Z11Kernel.L7108

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7103 : rowOpen [2015584, 4075274, 3986714] 4 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7103_0 : step 0 [2015584, 4075274, 3986714] 4 55 9 23 5 [9, 17, 19] = some (5, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7103_1 : step 1 [2015584, 4075274, 3986714] 4 55 9 23 5 [9, 17, 19] = some (5, 1351, 8, 22, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_7103_2 : step 2 [2015584, 4075274, 3986714] 4 55 9 23 5 [9, 17, 19] = some (5, 2647, 7, 19, 5, [7, 17, 11]) := by
  decide +kernel

theorem step_7103_3 : step 3 [2015584, 4075274, 3986714] 4 55 9 23 5 [9, 17, 19] = some (5, 3943, 6, 14, 5, [6, 17, 7]) := by
  decide +kernel

theorem step_7103_4 : step 4 [2015584, 4075274, 3986714] 4 55 9 23 5 [9, 17, 19] = some (5, 5239, 5, 7, 5, [5, 17, 3]) := by
  decide +kernel

theorem step_7103_5 : step 5 [2015584, 4075274, 3986714] 4 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7103 : search 172 [2015584, 4075274, 3986714] 4 55 9 23 5 9 [9, 17, 19] =
    (((((search 171 [2015584, 4075274, 3986714] 5 55 9 23 5 9 [9, 17, 19] ++ search 171 [2015584, 4075274, 3986714] 5 1351 8 22 5 9 [8, 17, 15]) ++ search 171 [2015584, 4075274, 3986714] 5 2647 7 19 5 9 [7, 17, 11]) ++ search 171 [2015584, 4075274, 3986714] 5 3943 6 14 5 9 [6, 17, 7]) ++ search 171 [2015584, 4075274, 3986714] 5 5239 5 7 5 9 [5, 17, 3]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7103]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7103_0, step_7103_1, step_7103_2, step_7103_3, step_7103_4, step_7103_5]

theorem empty_7103 : search 172 [2015584, 4075274, 3986714] 4 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7103]
  rw [leaf_7104, leaf_7105, leaf_7106, leaf_7107, leaf_7108]
  rfl

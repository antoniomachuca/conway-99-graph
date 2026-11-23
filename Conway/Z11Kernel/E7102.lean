import Conway.Z11Kernel
import Conway.Z11Kernel.E7103
import Conway.Z11Kernel.L7109
import Conway.Z11Kernel.L7110

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7102 : rowOpen [2015584, 4075274, 3986714] 3 55 9 23 [9, 17, 19] = true := by
  decide +kernel

theorem step_7102_0 : step 0 [2015584, 4075274, 3986714] 3 55 9 23 5 [9, 17, 19] = some (4, 55, 9, 23, 5, [9, 17, 19]) := by
  decide +kernel

theorem step_7102_1 : step 1 [2015584, 4075274, 3986714] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_7102_2 : step 2 [2015584, 4075274, 3986714] 3 55 9 23 5 [9, 17, 19] = some (4, 487, 7, 17, 5, [7, 11, 17]) := by
  decide +kernel

theorem step_7102_3 : step 3 [2015584, 4075274, 3986714] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem step_7102_4 : step 4 [2015584, 4075274, 3986714] 3 55 9 23 5 [9, 17, 19] = some (4, 919, 5, 3, 5, [5, 5, 15]) := by
  decide +kernel

theorem step_7102_5 : step 5 [2015584, 4075274, 3986714] 3 55 9 23 5 [9, 17, 19] = none := by
  decide +kernel

theorem shape_7102 : search 173 [2015584, 4075274, 3986714] 3 55 9 23 5 9 [9, 17, 19] =
    (((((search 172 [2015584, 4075274, 3986714] 4 55 9 23 5 9 [9, 17, 19] ++ []) ++ search 172 [2015584, 4075274, 3986714] 4 487 7 17 5 9 [7, 11, 17]) ++ []) ++ search 172 [2015584, 4075274, 3986714] 4 919 5 3 5 9 [5, 5, 15]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7102]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7102_0, step_7102_1, step_7102_2, step_7102_3, step_7102_4, step_7102_5]

theorem empty_7102 : search 173 [2015584, 4075274, 3986714] 3 55 9 23 5 9 [9, 17, 19] = [] := by
  rw [shape_7102]
  rw [empty_7103, leaf_7109, leaf_7110]
  rfl

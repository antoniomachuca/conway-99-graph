import Conway.Z11Kernel
import Conway.Z11Kernel.L3932
import Conway.Z11Kernel.L3933
import Conway.Z11Kernel.L3934
import Conway.Z11Kernel.E3935
import Conway.Z11Kernel.L3954

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3931 : rowOpen [2015584, 2126954] 7 56378 6 18 [6, 6] = true := by
  decide +kernel

theorem step_3931_0 : step 0 [2015584, 2126954] 7 56378 6 18 5 [6, 6] = some (8, 56378, 6, 18, 5, [6, 6]) := by
  decide +kernel

theorem step_3931_1 : step 1 [2015584, 2126954] 7 56378 6 18 5 [6, 6] = some (8, 336314, 5, 17, 5, [5, 5]) := by
  decide +kernel

theorem step_3931_2 : step 2 [2015584, 2126954] 7 56378 6 18 5 [6, 6] = some (8, 616250, 4, 14, 5, [4, 4]) := by
  decide +kernel

theorem step_3931_3 : step 3 [2015584, 2126954] 7 56378 6 18 5 [6, 6] = some (8, 896186, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_3931_4 : step 4 [2015584, 2126954] 7 56378 6 18 5 [6, 6] = some (8, 1176122, 2, 2, 5, [2, 2]) := by
  decide +kernel

theorem step_3931_5 : step 5 [2015584, 2126954] 7 56378 6 18 5 [6, 6] = none := by
  decide +kernel

theorem shape_3931 : search 176 [2015584, 2126954] 7 56378 6 18 5 9 [6, 6] =
    (((((search 175 [2015584, 2126954] 8 56378 6 18 5 9 [6, 6] ++ search 175 [2015584, 2126954] 8 336314 5 17 5 9 [5, 5]) ++ search 175 [2015584, 2126954] 8 616250 4 14 5 9 [4, 4]) ++ search 175 [2015584, 2126954] 8 896186 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2126954] 8 1176122 2 2 5 9 [2, 2]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3931]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3931_0, step_3931_1, step_3931_2, step_3931_3, step_3931_4, step_3931_5]

theorem empty_3931 : search 176 [2015584, 2126954] 7 56378 6 18 5 9 [6, 6] = [] := by
  rw [shape_3931]
  rw [leaf_3932, leaf_3933, leaf_3934, empty_3935, leaf_3954]
  rfl

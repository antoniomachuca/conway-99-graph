import Conway.Z11Kernel
import Conway.Z11Kernel.L3928
import Conway.Z11Kernel.E3929
import Conway.Z11Kernel.L3957
import Conway.Z11Kernel.L3958
import Conway.Z11Kernel.L3959

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_3927 : rowOpen [2015584, 2126954] 5 1946 8 20 [8, 12] = true := by
  decide +kernel

theorem step_3927_0 : step 0 [2015584, 2126954] 5 1946 8 20 5 [8, 12] = some (6, 1946, 8, 20, 5, [8, 12]) := by
  decide +kernel

theorem step_3927_1 : step 1 [2015584, 2126954] 5 1946 8 20 5 [8, 12] = some (6, 9722, 7, 19, 5, [7, 9]) := by
  decide +kernel

theorem step_3927_2 : step 2 [2015584, 2126954] 5 1946 8 20 5 [8, 12] = some (6, 17498, 6, 16, 5, [6, 6]) := by
  decide +kernel

theorem step_3927_3 : step 3 [2015584, 2126954] 5 1946 8 20 5 [8, 12] = some (6, 25274, 5, 11, 5, [5, 3]) := by
  decide +kernel

theorem step_3927_4 : step 4 [2015584, 2126954] 5 1946 8 20 5 [8, 12] = some (6, 33050, 4, 4, 5, [4, 0]) := by
  decide +kernel

theorem step_3927_5 : step 5 [2015584, 2126954] 5 1946 8 20 5 [8, 12] = none := by
  decide +kernel

theorem shape_3927 : search 178 [2015584, 2126954] 5 1946 8 20 5 9 [8, 12] =
    (((((search 177 [2015584, 2126954] 6 1946 8 20 5 9 [8, 12] ++ search 177 [2015584, 2126954] 6 9722 7 19 5 9 [7, 9]) ++ search 177 [2015584, 2126954] 6 17498 6 16 5 9 [6, 6]) ++ search 177 [2015584, 2126954] 6 25274 5 11 5 9 [5, 3]) ++ search 177 [2015584, 2126954] 6 33050 4 4 5 9 [4, 0]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_3927]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_3927_0, step_3927_1, step_3927_2, step_3927_3, step_3927_4, step_3927_5]

theorem empty_3927 : search 178 [2015584, 2126954] 5 1946 8 20 5 9 [8, 12] = [] := by
  rw [shape_3927]
  rw [leaf_3928, empty_3929, leaf_3957, leaf_3958, leaf_3959]
  rfl

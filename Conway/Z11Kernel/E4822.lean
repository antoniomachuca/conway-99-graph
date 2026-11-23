import Conway.Z11Kernel
import Conway.Z11Kernel.L4823
import Conway.Z11Kernel.L4824
import Conway.Z11Kernel.L4825
import Conway.Z11Kernel.L4826
import Conway.Z11Kernel.L4827
import Conway.Z11Kernel.L4828

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4822 : rowOpen [2015584, 3843074, 4218914] 4 85 9 25 [9, 18, 18] = true := by
  decide +kernel

theorem step_4822_0 : step 0 [2015584, 3843074, 4218914] 4 85 9 25 5 [9, 18, 18] = some (5, 85, 9, 25, 5, [9, 18, 18]) := by
  decide +kernel

theorem step_4822_1 : step 1 [2015584, 3843074, 4218914] 4 85 9 25 5 [9, 18, 18] = some (5, 1381, 8, 24, 5, [8, 17, 15]) := by
  decide +kernel

theorem step_4822_2 : step 2 [2015584, 3843074, 4218914] 4 85 9 25 5 [9, 18, 18] = some (5, 2677, 7, 21, 5, [7, 16, 12]) := by
  decide +kernel

theorem step_4822_3 : step 3 [2015584, 3843074, 4218914] 4 85 9 25 5 [9, 18, 18] = some (5, 3973, 6, 16, 5, [6, 15, 9]) := by
  decide +kernel

theorem step_4822_4 : step 4 [2015584, 3843074, 4218914] 4 85 9 25 5 [9, 18, 18] = some (5, 5269, 5, 9, 5, [5, 14, 6]) := by
  decide +kernel

theorem step_4822_5 : step 5 [2015584, 3843074, 4218914] 4 85 9 25 5 [9, 18, 18] = some (5, 6565, 4, 0, 5, [4, 13, 3]) := by
  decide +kernel

theorem shape_4822 : search 172 [2015584, 3843074, 4218914] 4 85 9 25 5 9 [9, 18, 18] =
    (((((search 171 [2015584, 3843074, 4218914] 5 85 9 25 5 9 [9, 18, 18] ++ search 171 [2015584, 3843074, 4218914] 5 1381 8 24 5 9 [8, 17, 15]) ++ search 171 [2015584, 3843074, 4218914] 5 2677 7 21 5 9 [7, 16, 12]) ++ search 171 [2015584, 3843074, 4218914] 5 3973 6 16 5 9 [6, 15, 9]) ++ search 171 [2015584, 3843074, 4218914] 5 5269 5 9 5 9 [5, 14, 6]) ++ search 171 [2015584, 3843074, 4218914] 5 6565 4 0 5 9 [4, 13, 3]) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4822]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4822_0, step_4822_1, step_4822_2, step_4822_3, step_4822_4, step_4822_5]

theorem empty_4822 : search 172 [2015584, 3843074, 4218914] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  rw [shape_4822]
  rw [leaf_4823, leaf_4824, leaf_4825, leaf_4826, leaf_4827, leaf_4828]
  rfl

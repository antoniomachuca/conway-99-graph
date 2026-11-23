import Conway.Z11Kernel
import Conway.Z11Kernel.L4391
import Conway.Z11Kernel.L4392
import Conway.Z11Kernel.E4393

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4390 : rowOpen [2015584, 4316114] 8 386642 2 4 [2, 4] = true := by
  decide +kernel

theorem step_4390_0 : step 0 [2015584, 4316114] 8 386642 2 4 5 [2, 4] = some (9, 386642, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_4390_1 : step 1 [2015584, 4316114] 8 386642 2 4 5 [2, 4] = some (9, 2066258, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_4390_2 : step 2 [2015584, 4316114] 8 386642 2 4 5 [2, 4] = some (9, 3745874, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4390_3 : step 3 [2015584, 4316114] 8 386642 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4390_4 : step 4 [2015584, 4316114] 8 386642 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_4390_5 : step 5 [2015584, 4316114] 8 386642 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_4390 : search 175 [2015584, 4316114] 8 386642 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4316114] 9 386642 2 4 5 9 [2, 4] ++ search 174 [2015584, 4316114] 9 2066258 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4316114] 9 3745874 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4390]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4390_0, step_4390_1, step_4390_2, step_4390_3, step_4390_4, step_4390_5]

theorem empty_4390 : search 175 [2015584, 4316114] 8 386642 2 4 5 9 [2, 4] = [] := by
  rw [shape_4390]
  rw [leaf_4391, leaf_4392, empty_4393]
  rfl

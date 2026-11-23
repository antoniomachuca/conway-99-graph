import Conway.Z11Kernel
import Conway.Z11Kernel.L6808
import Conway.Z11Kernel.L6809
import Conway.Z11Kernel.L6810
import Conway.Z11Kernel.E6811

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6807 : rowOpen [2015584, 2346194] 8 676946 3 9 [3, 3] = true := by
  decide +kernel

theorem step_6807_0 : step 0 [2015584, 2346194] 8 676946 3 9 5 [3, 3] = some (9, 676946, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6807_1 : step 1 [2015584, 2346194] 8 676946 3 9 5 [3, 3] = some (9, 2356562, 2, 8, 5, [2, 2]) := by
  decide +kernel

theorem step_6807_2 : step 2 [2015584, 2346194] 8 676946 3 9 5 [3, 3] = some (9, 4036178, 1, 5, 5, [1, 1]) := by
  decide +kernel

theorem step_6807_3 : step 3 [2015584, 2346194] 8 676946 3 9 5 [3, 3] = some (9, 5715794, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6807_4 : step 4 [2015584, 2346194] 8 676946 3 9 5 [3, 3] = none := by
  decide +kernel

theorem step_6807_5 : step 5 [2015584, 2346194] 8 676946 3 9 5 [3, 3] = none := by
  decide +kernel

theorem shape_6807 : search 175 [2015584, 2346194] 8 676946 3 9 5 9 [3, 3] =
    (((((search 174 [2015584, 2346194] 9 676946 3 9 5 9 [3, 3] ++ search 174 [2015584, 2346194] 9 2356562 2 8 5 9 [2, 2]) ++ search 174 [2015584, 2346194] 9 4036178 1 5 5 9 [1, 1]) ++ search 174 [2015584, 2346194] 9 5715794 0 0 5 9 [0, 0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6807]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6807_0, step_6807_1, step_6807_2, step_6807_3, step_6807_4, step_6807_5]

theorem empty_6807 : search 175 [2015584, 2346194] 8 676946 3 9 5 9 [3, 3] = [] := by
  rw [shape_6807]
  rw [leaf_6808, leaf_6809, leaf_6810, empty_6811]
  rfl

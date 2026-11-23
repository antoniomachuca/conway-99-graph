import Conway.Z11Kernel
import Conway.Z11Kernel.L4350
import Conway.Z11Kernel.E4351

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_4349 : rowOpen [2015584, 5715794] 8 666578 1 1 [1, 3] = true := by
  decide +kernel

theorem step_4349_0 : step 0 [2015584, 5715794] 8 666578 1 1 5 [1, 3] = some (9, 666578, 1, 1, 5, [1, 3]) := by
  decide +kernel

theorem step_4349_1 : step 1 [2015584, 5715794] 8 666578 1 1 5 [1, 3] = some (9, 2346194, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_4349_2 : step 2 [2015584, 5715794] 8 666578 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4349_3 : step 3 [2015584, 5715794] 8 666578 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4349_4 : step 4 [2015584, 5715794] 8 666578 1 1 5 [1, 3] = none := by
  decide +kernel

theorem step_4349_5 : step 5 [2015584, 5715794] 8 666578 1 1 5 [1, 3] = none := by
  decide +kernel

theorem shape_4349 : search 175 [2015584, 5715794] 8 666578 1 1 5 9 [1, 3] =
    (((((search 174 [2015584, 5715794] 9 666578 1 1 5 9 [1, 3] ++ search 174 [2015584, 5715794] 9 2346194 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_4349]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_4349_0, step_4349_1, step_4349_2, step_4349_3, step_4349_4, step_4349_5]

theorem empty_4349 : search 175 [2015584, 5715794] 8 666578 1 1 5 9 [1, 3] = [] := by
  rw [shape_4349]
  rw [leaf_4350, empty_4351]
  rfl

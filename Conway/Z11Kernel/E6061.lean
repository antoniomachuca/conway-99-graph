import Conway.Z11Kernel
import Conway.Z11Kernel.L6062
import Conway.Z11Kernel.L6063
import Conway.Z11Kernel.E6064
import Conway.Z11Kernel.L6073

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6061 : rowOpen [2015584, 2320274] 7 142994 5 13 [5, 7] = true := by
  decide +kernel

theorem step_6061_0 : step 0 [2015584, 2320274] 7 142994 5 13 5 [5, 7] = some (8, 142994, 5, 13, 5, [5, 7]) := by
  decide +kernel

theorem step_6061_1 : step 1 [2015584, 2320274] 7 142994 5 13 5 [5, 7] = some (8, 422930, 4, 12, 5, [4, 5]) := by
  decide +kernel

theorem step_6061_2 : step 2 [2015584, 2320274] 7 142994 5 13 5 [5, 7] = some (8, 702866, 3, 9, 5, [3, 3]) := by
  decide +kernel

theorem step_6061_3 : step 3 [2015584, 2320274] 7 142994 5 13 5 [5, 7] = some (8, 982802, 2, 4, 5, [2, 1]) := by
  decide +kernel

theorem step_6061_4 : step 4 [2015584, 2320274] 7 142994 5 13 5 [5, 7] = none := by
  decide +kernel

theorem step_6061_5 : step 5 [2015584, 2320274] 7 142994 5 13 5 [5, 7] = none := by
  decide +kernel

theorem shape_6061 : search 176 [2015584, 2320274] 7 142994 5 13 5 9 [5, 7] =
    (((((search 175 [2015584, 2320274] 8 142994 5 13 5 9 [5, 7] ++ search 175 [2015584, 2320274] 8 422930 4 12 5 9 [4, 5]) ++ search 175 [2015584, 2320274] 8 702866 3 9 5 9 [3, 3]) ++ search 175 [2015584, 2320274] 8 982802 2 4 5 9 [2, 1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6061]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6061_0, step_6061_1, step_6061_2, step_6061_3, step_6061_4, step_6061_5]

theorem empty_6061 : search 176 [2015584, 2320274] 7 142994 5 13 5 9 [5, 7] = [] := by
  rw [shape_6061]
  rw [leaf_6062, leaf_6063, empty_6064, leaf_6073]
  rfl

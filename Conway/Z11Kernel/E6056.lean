import Conway.Z11Kernel
import Conway.Z11Kernel.E6057
import Conway.Z11Kernel.L6075
import Conway.Z11Kernel.L6076

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6056 : rowOpen [2015584, 2320274] 5 3026 8 22 [8, 10] = true := by
  decide +kernel

theorem step_6056_0 : step 0 [2015584, 2320274] 5 3026 8 22 5 [8, 10] = some (6, 3026, 8, 22, 5, [8, 10]) := by
  decide +kernel

theorem step_6056_1 : step 1 [2015584, 2320274] 5 3026 8 22 5 [8, 10] = some (6, 10802, 7, 21, 5, [7, 6]) := by
  decide +kernel

theorem step_6056_2 : step 2 [2015584, 2320274] 5 3026 8 22 5 [8, 10] = some (6, 18578, 6, 18, 5, [6, 2]) := by
  decide +kernel

theorem step_6056_3 : step 3 [2015584, 2320274] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem step_6056_4 : step 4 [2015584, 2320274] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem step_6056_5 : step 5 [2015584, 2320274] 5 3026 8 22 5 [8, 10] = none := by
  decide +kernel

theorem shape_6056 : search 178 [2015584, 2320274] 5 3026 8 22 5 9 [8, 10] =
    (((((search 177 [2015584, 2320274] 6 3026 8 22 5 9 [8, 10] ++ search 177 [2015584, 2320274] 6 10802 7 21 5 9 [7, 6]) ++ search 177 [2015584, 2320274] 6 18578 6 18 5 9 [6, 2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (5 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6056]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6056_0, step_6056_1, step_6056_2, step_6056_3, step_6056_4, step_6056_5]

theorem empty_6056 : search 178 [2015584, 2320274] 5 3026 8 22 5 9 [8, 10] = [] := by
  rw [shape_6056]
  rw [empty_6057, leaf_6075, leaf_6076]
  rfl

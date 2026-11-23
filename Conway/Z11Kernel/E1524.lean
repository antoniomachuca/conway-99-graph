import Conway.Z11Kernel
import Conway.Z11Kernel.L1525
import Conway.Z11Kernel.L1526
import Conway.Z11Kernel.L1527

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1524 : rowOpen [2015844, 3695344] 2 3 11 25 [19, 10] = true := by
  decide +kernel

theorem step_1524_0 : step 0 [2015844, 3695344] 2 3 11 25 5 [19, 10] = some (3, 3, 11, 25, 5, [19, 10]) := by
  decide +kernel

theorem step_1524_1 : step 1 [2015844, 3695344] 2 3 11 25 5 [19, 10] = none := by
  decide +kernel

theorem step_1524_2 : step 2 [2015844, 3695344] 2 3 11 25 5 [19, 10] = some (3, 75, 9, 19, 5, [13, 10]) := by
  decide +kernel

theorem step_1524_3 : step 3 [2015844, 3695344] 2 3 11 25 5 [19, 10] = none := by
  decide +kernel

theorem step_1524_4 : step 4 [2015844, 3695344] 2 3 11 25 5 [19, 10] = some (3, 147, 7, 5, 5, [7, 10]) := by
  decide +kernel

theorem step_1524_5 : step 5 [2015844, 3695344] 2 3 11 25 5 [19, 10] = none := by
  decide +kernel

theorem shape_1524 : search 181 [2015844, 3695344] 2 3 11 25 5 9 [19, 10] =
    (((((search 180 [2015844, 3695344] 3 3 11 25 5 9 [19, 10] ++ []) ++ search 180 [2015844, 3695344] 3 75 9 19 5 9 [13, 10]) ++ []) ++ search 180 [2015844, 3695344] 3 147 7 5 5 9 [7, 10]) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (2 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1524]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1524_0, step_1524_1, step_1524_2, step_1524_3, step_1524_4, step_1524_5]

theorem empty_1524 : search 181 [2015844, 3695344] 2 3 11 25 5 9 [19, 10] = [] := by
  rw [shape_1524]
  rw [leaf_1525, leaf_1526, leaf_1527]
  rfl

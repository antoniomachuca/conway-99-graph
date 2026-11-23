import Conway.Z11Kernel
import Conway.Z11Kernel.L7966
import Conway.Z11Kernel.L7967
import Conway.Z11Kernel.E7968

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_7965 : rowOpen [2015584, 718634] 7 65018 6 20 [6, 4] = true := by
  decide +kernel

theorem step_7965_0 : step 0 [2015584, 718634] 7 65018 6 20 5 [6, 4] = some (8, 65018, 6, 20, 5, [6, 4]) := by
  decide +kernel

theorem step_7965_1 : step 1 [2015584, 718634] 7 65018 6 20 5 [6, 4] = some (8, 344954, 5, 19, 5, [5, 2]) := by
  decide +kernel

theorem step_7965_2 : step 2 [2015584, 718634] 7 65018 6 20 5 [6, 4] = some (8, 624890, 4, 16, 5, [4, 0]) := by
  decide +kernel

theorem step_7965_3 : step 3 [2015584, 718634] 7 65018 6 20 5 [6, 4] = none := by
  decide +kernel

theorem step_7965_4 : step 4 [2015584, 718634] 7 65018 6 20 5 [6, 4] = none := by
  decide +kernel

theorem step_7965_5 : step 5 [2015584, 718634] 7 65018 6 20 5 [6, 4] = none := by
  decide +kernel

theorem shape_7965 : search 176 [2015584, 718634] 7 65018 6 20 5 9 [6, 4] =
    (((((search 175 [2015584, 718634] 8 65018 6 20 5 9 [6, 4] ++ search 175 [2015584, 718634] 8 344954 5 19 5 9 [5, 2]) ++ search 175 [2015584, 718634] 8 624890 4 16 5 9 [4, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_7965]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_7965_0, step_7965_1, step_7965_2, step_7965_3, step_7965_4, step_7965_5]

theorem empty_7965 : search 176 [2015584, 718634] 7 65018 6 20 5 9 [6, 4] = [] := by
  rw [shape_7965]
  rw [leaf_7966, leaf_7967, empty_7968]
  rfl

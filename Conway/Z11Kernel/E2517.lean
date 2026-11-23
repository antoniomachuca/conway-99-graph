import Conway.Z11Kernel
import Conway.Z11Kernel.L2518
import Conway.Z11Kernel.L2519
import Conway.Z11Kernel.E2520

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_2517 : rowOpen [2015584] 7 165890 4 8 [4] = true := by
  decide +kernel

theorem step_2517_0 : step 0 [2015584] 7 165890 4 8 5 [4] = some (8, 165890, 4, 8, 5, [4]) := by
  decide +kernel

theorem step_2517_1 : step 1 [2015584] 7 165890 4 8 5 [4] = some (8, 445826, 3, 7, 5, [3]) := by
  decide +kernel

theorem step_2517_2 : step 2 [2015584] 7 165890 4 8 5 [4] = some (8, 725762, 2, 4, 5, [2]) := by
  decide +kernel

theorem step_2517_3 : step 3 [2015584] 7 165890 4 8 5 [4] = none := by
  decide +kernel

theorem step_2517_4 : step 4 [2015584] 7 165890 4 8 5 [4] = none := by
  decide +kernel

theorem step_2517_5 : step 5 [2015584] 7 165890 4 8 5 [4] = none := by
  decide +kernel

theorem shape_2517 : search 184 [2015584] 7 165890 4 8 5 9 [4] =
    (((((search 183 [2015584] 8 165890 4 8 5 9 [4] ++ search 183 [2015584] 8 445826 3 7 5 9 [3]) ++ search 183 [2015584] 8 725762 2 4 5 9 [2]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_2517]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_2517_0, step_2517_1, step_2517_2, step_2517_3, step_2517_4, step_2517_5]

theorem empty_2517 : search 184 [2015584] 7 165890 4 8 5 9 [4] = [] := by
  rw [shape_2517]
  rw [leaf_2518, leaf_2519, empty_2520]
  rfl

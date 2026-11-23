import Conway.Z11Kernel
import Conway.Z11Kernel.L6199
import Conway.Z11Kernel.L6200
import Conway.Z11Kernel.E6201

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6198 : rowOpen [2015584, 4296674] 8 406082 2 4 [2, 4] = true := by
  decide +kernel

theorem step_6198_0 : step 0 [2015584, 4296674] 8 406082 2 4 5 [2, 4] = some (9, 406082, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6198_1 : step 1 [2015584, 4296674] 8 406082 2 4 5 [2, 4] = some (9, 2085698, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_6198_2 : step 2 [2015584, 4296674] 8 406082 2 4 5 [2, 4] = some (9, 3765314, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6198_3 : step 3 [2015584, 4296674] 8 406082 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6198_4 : step 4 [2015584, 4296674] 8 406082 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6198_5 : step 5 [2015584, 4296674] 8 406082 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_6198 : search 175 [2015584, 4296674] 8 406082 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 4296674] 9 406082 2 4 5 9 [2, 4] ++ search 174 [2015584, 4296674] 9 2085698 1 3 5 9 [1, 2]) ++ search 174 [2015584, 4296674] 9 3765314 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6198]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6198_0, step_6198_1, step_6198_2, step_6198_3, step_6198_4, step_6198_5]

theorem empty_6198 : search 175 [2015584, 4296674] 8 406082 2 4 5 9 [2, 4] = [] := by
  rw [shape_6198]
  rw [leaf_6199, leaf_6200, empty_6201]
  rfl

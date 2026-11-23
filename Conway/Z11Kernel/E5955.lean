import Conway.Z11Kernel
import Conway.Z11Kernel.E5956

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_5955 : rowOpen [2015584] 8 726194 0 0 [0] = true := by
  decide +kernel

theorem step_5955_0 : step 0 [2015584] 8 726194 0 0 5 [0] = some (9, 726194, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_5955_1 : step 1 [2015584] 8 726194 0 0 5 [0] = none := by
  decide +kernel

theorem step_5955_2 : step 2 [2015584] 8 726194 0 0 5 [0] = none := by
  decide +kernel

theorem step_5955_3 : step 3 [2015584] 8 726194 0 0 5 [0] = none := by
  decide +kernel

theorem step_5955_4 : step 4 [2015584] 8 726194 0 0 5 [0] = none := by
  decide +kernel

theorem step_5955_5 : step 5 [2015584] 8 726194 0 0 5 [0] = none := by
  decide +kernel

theorem shape_5955 : search 183 [2015584] 8 726194 0 0 5 9 [0] =
    (((((search 182 [2015584] 9 726194 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_5955]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_5955_0, step_5955_1, step_5955_2, step_5955_3, step_5955_4, step_5955_5]

theorem empty_5955 : search 183 [2015584] 8 726194 0 0 5 9 [0] = [] := by
  rw [shape_5955]
  rw [empty_5956]
  rfl

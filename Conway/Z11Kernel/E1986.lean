import Conway.Z11Kernel
import Conway.Z11Kernel.L1987
import Conway.Z11Kernel.L1988
import Conway.Z11Kernel.L1989
import Conway.Z11Kernel.L1990

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1986 : rowOpen [57584] 7 93579 5 13 [0] = true := by
  decide +kernel

theorem step_1986_0 : step 0 [57584] 7 93579 5 13 5 [0] = some (8, 93579, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1986_1 : step 1 [57584] 7 93579 5 13 5 [0] = some (8, 373515, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1986_2 : step 2 [57584] 7 93579 5 13 5 [0] = some (8, 653451, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1986_3 : step 3 [57584] 7 93579 5 13 5 [0] = some (8, 933387, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1986_4 : step 4 [57584] 7 93579 5 13 5 [0] = none := by
  decide +kernel

theorem step_1986_5 : step 5 [57584] 7 93579 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1986 : search 184 [57584] 7 93579 5 13 5 9 [0] =
    (((((search 183 [57584] 8 93579 5 13 5 9 [0] ++ search 183 [57584] 8 373515 4 12 5 9 [0]) ++ search 183 [57584] 8 653451 3 9 5 9 [0]) ++ search 183 [57584] 8 933387 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1986]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1986_0, step_1986_1, step_1986_2, step_1986_3, step_1986_4, step_1986_5]

theorem empty_1986 : search 184 [57584] 7 93579 5 13 5 9 [0] = [] := by
  rw [shape_1986]
  rw [leaf_1987, leaf_1988, leaf_1989, leaf_1990]
  rfl

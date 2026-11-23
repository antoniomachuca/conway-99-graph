import Conway.Z11Kernel
import Conway.Z11Kernel.L1969
import Conway.Z11Kernel.L1970
import Conway.Z11Kernel.L1971
import Conway.Z11Kernel.L1972

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1968 : rowOpen [57584] 7 94659 5 13 [0] = true := by
  decide +kernel

theorem step_1968_0 : step 0 [57584] 7 94659 5 13 5 [0] = some (8, 94659, 5, 13, 5, [0]) := by
  decide +kernel

theorem step_1968_1 : step 1 [57584] 7 94659 5 13 5 [0] = some (8, 374595, 4, 12, 5, [0]) := by
  decide +kernel

theorem step_1968_2 : step 2 [57584] 7 94659 5 13 5 [0] = some (8, 654531, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1968_3 : step 3 [57584] 7 94659 5 13 5 [0] = some (8, 934467, 2, 4, 5, [0]) := by
  decide +kernel

theorem step_1968_4 : step 4 [57584] 7 94659 5 13 5 [0] = none := by
  decide +kernel

theorem step_1968_5 : step 5 [57584] 7 94659 5 13 5 [0] = none := by
  decide +kernel

theorem shape_1968 : search 184 [57584] 7 94659 5 13 5 9 [0] =
    (((((search 183 [57584] 8 94659 5 13 5 9 [0] ++ search 183 [57584] 8 374595 4 12 5 9 [0]) ++ search 183 [57584] 8 654531 3 9 5 9 [0]) ++ search 183 [57584] 8 934467 2 4 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1968]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1968_0, step_1968_1, step_1968_2, step_1968_3, step_1968_4, step_1968_5]

theorem empty_1968 : search 184 [57584] 7 94659 5 13 5 9 [0] = [] := by
  rw [shape_1968]
  rw [leaf_1969, leaf_1970, leaf_1971, leaf_1972]
  rfl

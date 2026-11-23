import Conway.Z11Kernel
import Conway.Z11Kernel.L1712
import Conway.Z11Kernel.L1713
import Conway.Z11Kernel.L1714
import Conway.Z11Kernel.E1715

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1711 : rowOpen [57584] 8 377391 3 9 [0] = true := by
  decide +kernel

theorem step_1711_0 : step 0 [57584] 8 377391 3 9 5 [0] = some (9, 377391, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1711_1 : step 1 [57584] 8 377391 3 9 5 [0] = some (9, 2057007, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_1711_2 : step 2 [57584] 8 377391 3 9 5 [0] = some (9, 3736623, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_1711_3 : step 3 [57584] 8 377391 3 9 5 [0] = some (9, 5416239, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_1711_4 : step 4 [57584] 8 377391 3 9 5 [0] = none := by
  decide +kernel

theorem step_1711_5 : step 5 [57584] 8 377391 3 9 5 [0] = none := by
  decide +kernel

theorem shape_1711 : search 183 [57584] 8 377391 3 9 5 9 [0] =
    (((((search 182 [57584] 9 377391 3 9 5 9 [0] ++ search 182 [57584] 9 2057007 2 8 5 9 [0]) ++ search 182 [57584] 9 3736623 1 5 5 9 [0]) ++ search 182 [57584] 9 5416239 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1711]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1711_0, step_1711_1, step_1711_2, step_1711_3, step_1711_4, step_1711_5]

theorem empty_1711 : search 183 [57584] 8 377391 3 9 5 9 [0] = [] := by
  rw [shape_1711]
  rw [leaf_1712, leaf_1713, leaf_1714, empty_1715]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L1830
import Conway.Z11Kernel.L1831
import Conway.Z11Kernel.L1832
import Conway.Z11Kernel.L1833

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1829 : rowOpen [57584] 7 103695 4 10 [0] = true := by
  decide +kernel

theorem step_1829_0 : step 0 [57584] 7 103695 4 10 5 [0] = some (8, 103695, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1829_1 : step 1 [57584] 7 103695 4 10 5 [0] = some (8, 383631, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1829_2 : step 2 [57584] 7 103695 4 10 5 [0] = some (8, 663567, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1829_3 : step 3 [57584] 7 103695 4 10 5 [0] = some (8, 943503, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1829_4 : step 4 [57584] 7 103695 4 10 5 [0] = none := by
  decide +kernel

theorem step_1829_5 : step 5 [57584] 7 103695 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1829 : search 184 [57584] 7 103695 4 10 5 9 [0] =
    (((((search 183 [57584] 8 103695 4 10 5 9 [0] ++ search 183 [57584] 8 383631 3 9 5 9 [0]) ++ search 183 [57584] 8 663567 2 6 5 9 [0]) ++ search 183 [57584] 8 943503 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1829]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1829_0, step_1829_1, step_1829_2, step_1829_3, step_1829_4, step_1829_5]

theorem empty_1829 : search 184 [57584] 7 103695 4 10 5 9 [0] = [] := by
  rw [shape_1829]
  rw [leaf_1830, leaf_1831, leaf_1832, leaf_1833]
  rfl

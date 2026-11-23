import Conway.Z11Kernel
import Conway.Z11Kernel.L1958
import Conway.Z11Kernel.L1959
import Conway.Z11Kernel.L1960
import Conway.Z11Kernel.L1961

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1957 : rowOpen [57584] 7 108915 4 10 [0] = true := by
  decide +kernel

theorem step_1957_0 : step 0 [57584] 7 108915 4 10 5 [0] = some (8, 108915, 4, 10, 5, [0]) := by
  decide +kernel

theorem step_1957_1 : step 1 [57584] 7 108915 4 10 5 [0] = some (8, 388851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_1957_2 : step 2 [57584] 7 108915 4 10 5 [0] = some (8, 668787, 2, 6, 5, [0]) := by
  decide +kernel

theorem step_1957_3 : step 3 [57584] 7 108915 4 10 5 [0] = some (8, 948723, 1, 1, 5, [0]) := by
  decide +kernel

theorem step_1957_4 : step 4 [57584] 7 108915 4 10 5 [0] = none := by
  decide +kernel

theorem step_1957_5 : step 5 [57584] 7 108915 4 10 5 [0] = none := by
  decide +kernel

theorem shape_1957 : search 184 [57584] 7 108915 4 10 5 9 [0] =
    (((((search 183 [57584] 8 108915 4 10 5 9 [0] ++ search 183 [57584] 8 388851 3 9 5 9 [0]) ++ search 183 [57584] 8 668787 2 6 5 9 [0]) ++ search 183 [57584] 8 948723 1 1 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (7 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1957]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1957_0, step_1957_1, step_1957_2, step_1957_3, step_1957_4, step_1957_5]

theorem empty_1957 : search 184 [57584] 7 108915 4 10 5 9 [0] = [] := by
  rw [shape_1957]
  rw [leaf_1958, leaf_1959, leaf_1960, leaf_1961]
  rfl

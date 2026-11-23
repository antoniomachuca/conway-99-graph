import Conway.Z11Kernel
import Conway.Z11Kernel.L1795
import Conway.Z11Kernel.L1796
import Conway.Z11Kernel.L1797
import Conway.Z11Kernel.L1798

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_1794 : rowOpen [57584] 3 75 9 21 [7] = true := by
  decide +kernel

theorem step_1794_0 : step 0 [57584] 3 75 9 21 5 [7] = some (4, 75, 9, 21, 5, [7]) := by
  decide +kernel

theorem step_1794_1 : step 1 [57584] 3 75 9 21 5 [7] = some (4, 291, 8, 20, 5, [5]) := by
  decide +kernel

theorem step_1794_2 : step 2 [57584] 3 75 9 21 5 [7] = some (4, 507, 7, 17, 5, [3]) := by
  decide +kernel

theorem step_1794_3 : step 3 [57584] 3 75 9 21 5 [7] = some (4, 723, 6, 12, 5, [1]) := by
  decide +kernel

theorem step_1794_4 : step 4 [57584] 3 75 9 21 5 [7] = none := by
  decide +kernel

theorem step_1794_5 : step 5 [57584] 3 75 9 21 5 [7] = none := by
  decide +kernel

theorem shape_1794 : search 188 [57584] 3 75 9 21 5 9 [7] =
    (((((search 187 [57584] 4 75 9 21 5 9 [7] ++ search 187 [57584] 4 291 8 20 5 9 [5]) ++ search 187 [57584] 4 507 7 17 5 9 [3]) ++ search 187 [57584] 4 723 6 12 5 9 [1]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (3 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_1794]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_1794_0, step_1794_1, step_1794_2, step_1794_3, step_1794_4, step_1794_5]

theorem empty_1794 : search 188 [57584] 3 75 9 21 5 9 [7] = [] := by
  rw [shape_1794]
  rw [leaf_1795, leaf_1796, leaf_1797, leaf_1798]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L445
import Conway.Z11Kernel.L446
import Conway.Z11Kernel.L447
import Conway.Z11Kernel.E448

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_444 : rowOpen [112014] 8 96171 3 9 [0] = true := by
  decide +kernel

theorem step_444_0 : step 0 [112014] 8 96171 3 9 5 [0] = some (9, 96171, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_444_1 : step 1 [112014] 8 96171 3 9 5 [0] = some (9, 1775787, 2, 8, 5, [0]) := by
  decide +kernel

theorem step_444_2 : step 2 [112014] 8 96171 3 9 5 [0] = some (9, 3455403, 1, 5, 5, [0]) := by
  decide +kernel

theorem step_444_3 : step 3 [112014] 8 96171 3 9 5 [0] = some (9, 5135019, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_444_4 : step 4 [112014] 8 96171 3 9 5 [0] = none := by
  decide +kernel

theorem step_444_5 : step 5 [112014] 8 96171 3 9 5 [0] = none := by
  decide +kernel

theorem shape_444 : search 183 [112014] 8 96171 3 9 5 9 [0] =
    (((((search 182 [112014] 9 96171 3 9 5 9 [0] ++ search 182 [112014] 9 1775787 2 8 5 9 [0]) ++ search 182 [112014] 9 3455403 1 5 5 9 [0]) ++ search 182 [112014] 9 5135019 0 0 5 9 [0]) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_444]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_444_0, step_444_1, step_444_2, step_444_3, step_444_4, step_444_5]

theorem empty_444 : search 183 [112014] 8 96171 3 9 5 9 [0] = [] := by
  rw [shape_444]
  rw [leaf_445, leaf_446, leaf_447, empty_448]
  rfl

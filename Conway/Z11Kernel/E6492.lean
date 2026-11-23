import Conway.Z11Kernel
import Conway.Z11Kernel.L6493
import Conway.Z11Kernel.L6494
import Conway.Z11Kernel.E6495

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_6492 : rowOpen [2015584, 3519074] 8 1183682 2 4 [2, 4] = true := by
  decide +kernel

theorem step_6492_0 : step 0 [2015584, 3519074] 8 1183682 2 4 5 [2, 4] = some (9, 1183682, 2, 4, 5, [2, 4]) := by
  decide +kernel

theorem step_6492_1 : step 1 [2015584, 3519074] 8 1183682 2 4 5 [2, 4] = some (9, 2863298, 1, 3, 5, [1, 2]) := by
  decide +kernel

theorem step_6492_2 : step 2 [2015584, 3519074] 8 1183682 2 4 5 [2, 4] = some (9, 4542914, 0, 0, 5, [0, 0]) := by
  decide +kernel

theorem step_6492_3 : step 3 [2015584, 3519074] 8 1183682 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6492_4 : step 4 [2015584, 3519074] 8 1183682 2 4 5 [2, 4] = none := by
  decide +kernel

theorem step_6492_5 : step 5 [2015584, 3519074] 8 1183682 2 4 5 [2, 4] = none := by
  decide +kernel

theorem shape_6492 : search 175 [2015584, 3519074] 8 1183682 2 4 5 9 [2, 4] =
    (((((search 174 [2015584, 3519074] 9 1183682 2 4 5 9 [2, 4] ++ search 174 [2015584, 3519074] 9 2863298 1 3 5 9 [1, 2]) ++ search 174 [2015584, 3519074] 9 4542914 0 0 5 9 [0, 0]) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_6492]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_6492_0, step_6492_1, step_6492_2, step_6492_3, step_6492_4, step_6492_5]

theorem empty_6492 : search 175 [2015584, 3519074] 8 1183682 2 4 5 9 [2, 4] = [] := by
  rw [shape_6492]
  rw [leaf_6493, leaf_6494, empty_6495]
  rfl

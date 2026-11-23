import Conway.Z11Kernel
import Conway.Z11Kernel.E578

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_577 : rowOpen [112014] 6 10851 3 9 [0] = true := by
  decide +kernel

theorem step_577_0 : step 0 [112014] 6 10851 3 9 5 [0] = some (7, 10851, 3, 9, 5, [0]) := by
  decide +kernel

theorem step_577_1 : step 1 [112014] 6 10851 3 9 5 [0] = none := by
  decide +kernel

theorem step_577_2 : step 2 [112014] 6 10851 3 9 5 [0] = none := by
  decide +kernel

theorem step_577_3 : step 3 [112014] 6 10851 3 9 5 [0] = none := by
  decide +kernel

theorem step_577_4 : step 4 [112014] 6 10851 3 9 5 [0] = none := by
  decide +kernel

theorem step_577_5 : step 5 [112014] 6 10851 3 9 5 [0] = none := by
  decide +kernel

theorem shape_577 : search 185 [112014] 6 10851 3 9 5 9 [0] =
    (((((search 184 [112014] 7 10851 3 9 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (6 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_577]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_577_0, step_577_1, step_577_2, step_577_3, step_577_4, step_577_5]

theorem empty_577 : search 185 [112014] 6 10851 3 9 5 9 [0] = [] := by
  rw [shape_577]
  rw [empty_578]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.E637

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_636 : rowOpen [] 8 337734 0 0 [] = true := by
  decide +kernel

theorem step_636_0 : step 0 [] 8 337734 0 0 1 [] = some (9, 337734, 0, 0, 0, []) := by
  decide +kernel

theorem step_636_1 : step 1 [] 8 337734 0 0 1 [] = none := by
  decide +kernel

theorem step_636_2 : step 2 [] 8 337734 0 0 1 [] = none := by
  decide +kernel

theorem step_636_3 : step 3 [] 8 337734 0 0 1 [] = none := by
  decide +kernel

theorem step_636_4 : step 4 [] 8 337734 0 0 1 [] = none := by
  decide +kernel

theorem step_636_5 : step 5 [] 8 337734 0 0 1 [] = none := by
  decide +kernel

theorem shape_636 : search 192 [] 8 337734 0 0 1 9 [] =
    (((((search 191 [] 9 337734 0 0 0 9 [] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_636]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_636_0, step_636_1, step_636_2, step_636_3, step_636_4, step_636_5]

theorem empty_636 : search 192 [] 8 337734 0 0 1 9 [] = [] := by
  rw [shape_636]
  rw [empty_637]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.E995

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_994 : rowOpen [] 8 345264 0 0 [] = true := by
  decide +kernel

theorem step_994_0 : step 0 [] 8 345264 0 0 1 [] = some (9, 345264, 0, 0, 0, []) := by
  decide +kernel

theorem step_994_1 : step 1 [] 8 345264 0 0 1 [] = none := by
  decide +kernel

theorem step_994_2 : step 2 [] 8 345264 0 0 1 [] = none := by
  decide +kernel

theorem step_994_3 : step 3 [] 8 345264 0 0 1 [] = none := by
  decide +kernel

theorem step_994_4 : step 4 [] 8 345264 0 0 1 [] = none := by
  decide +kernel

theorem step_994_5 : step 5 [] 8 345264 0 0 1 [] = none := by
  decide +kernel

theorem shape_994 : search 192 [] 8 345264 0 0 1 9 [] =
    (((((search 191 [] 9 345264 0 0 0 9 [] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_994]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_994_0, step_994_1, step_994_2, step_994_3, step_994_4, step_994_5]

theorem empty_994 : search 192 [] 8 345264 0 0 1 9 [] = [] := by
  rw [shape_994]
  rw [empty_995]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.L985
import Conway.Z11Kernel.L986
import Conway.Z11Kernel.E987

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_984 : rowOpen [] 4 528 6 10 [] = true := by
  decide +kernel

theorem step_984_0 : step 0 [] 4 528 6 10 2 [] = some (5, 528, 6, 10, 0, []) := by
  decide +kernel

theorem step_984_1 : step 1 [] 4 528 6 10 2 [] = some (5, 1824, 5, 9, 1, []) := by
  decide +kernel

theorem step_984_2 : step 2 [] 4 528 6 10 2 [] = some (5, 3120, 4, 6, 2, []) := by
  decide +kernel

theorem step_984_3 : step 3 [] 4 528 6 10 2 [] = none := by
  decide +kernel

theorem step_984_4 : step 4 [] 4 528 6 10 2 [] = none := by
  decide +kernel

theorem step_984_5 : step 5 [] 4 528 6 10 2 [] = none := by
  decide +kernel

theorem shape_984 : search 196 [] 4 528 6 10 2 9 [] =
    (((((search 195 [] 5 528 6 10 0 9 [] ++ search 195 [] 5 1824 5 9 1 9 []) ++ search 195 [] 5 3120 4 6 2 9 []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (4 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_984]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_984_0, step_984_1, step_984_2, step_984_3, step_984_4, step_984_5]

theorem empty_984 : search 196 [] 4 528 6 10 2 9 [] = [] := by
  rw [shape_984]
  rw [leaf_985, leaf_986, empty_987]
  rfl

import Conway.Z11Kernel
import Conway.Z11Kernel.E476

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false

theorem open_475 : rowOpen [112014] 8 858219 0 0 [0] = true := by
  decide +kernel

theorem step_475_0 : step 0 [112014] 8 858219 0 0 5 [0] = some (9, 858219, 0, 0, 5, [0]) := by
  decide +kernel

theorem step_475_1 : step 1 [112014] 8 858219 0 0 5 [0] = none := by
  decide +kernel

theorem step_475_2 : step 2 [112014] 8 858219 0 0 5 [0] = none := by
  decide +kernel

theorem step_475_3 : step 3 [112014] 8 858219 0 0 5 [0] = none := by
  decide +kernel

theorem step_475_4 : step 4 [112014] 8 858219 0 0 5 [0] = none := by
  decide +kernel

theorem step_475_5 : step 5 [112014] 8 858219 0 0 5 [0] = none := by
  decide +kernel

theorem shape_475 : search 183 [112014] 8 858219 0 0 5 9 [0] =
    (((((search 182 [112014] 9 858219 0 0 5 9 [0] ++ []) ++ []) ++ []) ++ []) ++ []) := by
  rw [search.eq_2]
  rw [if_neg (by decide : ¬ (8 : Nat) ≥ 9)]
  conv => lhs; zeta
  rw [open_475]
  rw [if_neg (by decide : ¬ ((true : Bool) = false))]
  rw [step_475_0, step_475_1, step_475_2, step_475_3, step_475_4, step_475_5]

theorem empty_475 : search 183 [112014] 8 858219 0 0 5 9 [0] = [] := by
  rw [shape_475]
  rw [empty_476]
  rfl

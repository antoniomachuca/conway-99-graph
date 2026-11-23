import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5250 : search 174 [2015584, 4536434] 9 166322 2 4 5 9 [2, 4] = [] := by
  decide +kernel

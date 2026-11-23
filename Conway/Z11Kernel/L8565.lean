import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8565 : search 178 [2015584, 4022354] 5 1298 11 29 5 9 [11, 17] = [] := by
  decide +kernel

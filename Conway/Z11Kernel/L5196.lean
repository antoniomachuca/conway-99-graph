import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5196 : search 178 [2015584, 7335794] 5 1730 9 25 5 9 [9, 12] = [] := by
  decide +kernel

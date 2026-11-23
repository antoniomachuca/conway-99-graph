import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7486 : search 178 [2015584, 2124794] 5 218 11 29 5 9 [11, 15] = [] := by
  decide +kernel

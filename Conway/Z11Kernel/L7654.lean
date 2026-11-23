import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7654 : search 177 [2015584, 4062314] 6 18362 7 21 5 9 [7, 11] = [] := by
  decide +kernel

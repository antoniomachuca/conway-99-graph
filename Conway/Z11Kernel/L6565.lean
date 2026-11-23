import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6565 : search 176 [2015584, 3946754] 7 56162 7 23 5 9 [7, 8] = [] := by
  decide +kernel

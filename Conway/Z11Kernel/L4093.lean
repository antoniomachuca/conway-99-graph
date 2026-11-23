import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4093 : search 176 [2015584, 3753434] 7 16202 7 17 5 9 [7, 11] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7970 : search 174 [2015584, 718634] 9 2304506 3 15 5 9 [3, 0] = [] := by
  decide +kernel

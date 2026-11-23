import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4115 : search 177 [2015584, 3753434] 6 31754 5 5 5 9 [5, 7] = [] := by
  decide +kernel

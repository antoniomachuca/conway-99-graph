import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5347 : search 174 [2015584, 2903474] 9 1799282 2 8 5 9 [2, 2] = [] := by
  decide +kernel

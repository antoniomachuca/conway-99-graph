import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5938 : search 176 [2015584, 3525554] 7 104114 5 17 5 9 [5, 1] = [] := by
  decide +kernel

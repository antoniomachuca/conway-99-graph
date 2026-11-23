import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6637 : search 176 [2015584, 3480194] 7 196130 4 8 5 9 [4, 0] = [] := by
  decide +kernel

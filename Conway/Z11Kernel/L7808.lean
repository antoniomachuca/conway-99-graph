import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7808 : search 179 [2015584, 5150954] 4 2 12 30 5 9 [12, 18] = [] := by
  decide +kernel

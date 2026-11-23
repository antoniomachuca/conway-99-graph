import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6955 : search 176 [2015584, 2074034] 7 202610 4 6 5 9 [4, 2] = [] := by
  decide +kernel

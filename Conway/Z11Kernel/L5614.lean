import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5614 : search 175 [2015584, 5197394] 8 625106 3 13 5 9 [3, 3] = [] := by
  decide +kernel

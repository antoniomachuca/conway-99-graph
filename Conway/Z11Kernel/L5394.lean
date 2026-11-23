import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5394 : search 171 [2015584, 3836594, 4225394] 5 1381 8 24 5 9 [8, 16, 16] = [] := by
  decide +kernel

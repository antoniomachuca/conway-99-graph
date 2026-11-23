import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6766 : search 171 [2015584, 3745874, 4316114] 5 1381 8 24 5 9 [8, 14, 18] = [] := by
  decide +kernel

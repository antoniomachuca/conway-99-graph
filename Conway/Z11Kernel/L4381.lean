import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4381 : search 178 [2015584, 4316114] 5 3026 8 22 5 9 [8, 14] = [] := by
  decide +kernel

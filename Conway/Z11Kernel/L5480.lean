import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5480 : search 175 [2015584, 5897234] 8 205202 2 2 5 9 [2, 6] = [] := by
  decide +kernel

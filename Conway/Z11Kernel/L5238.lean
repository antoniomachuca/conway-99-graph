import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5238 : search 178 [2015584, 4536434] 5 434 10 26 5 9 [10, 14] = [] := by
  decide +kernel

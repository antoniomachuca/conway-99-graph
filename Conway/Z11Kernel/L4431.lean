import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4431 : search 178 [2015584, 4082834] 5 1730 9 25 5 9 [9, 14] = [] := by
  decide +kernel

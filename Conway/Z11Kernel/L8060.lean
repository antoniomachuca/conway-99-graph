import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8060 : search 176 [2015584, 3479114] 7 57242 7 23 5 9 [7, 6] = [] := by
  decide +kernel

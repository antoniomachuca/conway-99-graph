import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2815 : search 176 [2015584, 4122794] 7 66746 3 7 5 9 [3, 4] = [] := by
  decide +kernel

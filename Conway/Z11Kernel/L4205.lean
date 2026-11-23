import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4205 : search 176 [2015584, 5987954] 7 67826 3 5 5 9 [3, 8] = [] := by
  decide +kernel

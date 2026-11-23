import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3594 : search 176 [2015584, 2366714] 7 3242 7 17 5 9 [7, 11] = [] := by
  decide +kernel

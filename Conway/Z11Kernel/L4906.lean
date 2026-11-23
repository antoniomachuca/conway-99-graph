import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4906 : search 176 [2015584, 3998594] 7 97634 5 13 5 9 [5, 9] = [] := by
  decide +kernel

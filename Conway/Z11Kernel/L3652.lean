import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3652 : search 176 [2015584, 5937194] 7 71930 4 10 5 9 [4, 8] = [] := by
  decide +kernel

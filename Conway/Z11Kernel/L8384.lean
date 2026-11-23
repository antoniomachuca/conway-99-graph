import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8384 : search 176 [2015584, 3939194] 7 63722 7 23 5 9 [7, 8] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8385 : search 176 [2015584, 3939194] 7 110378 6 20 5 9 [6, 8] = [] := by
  decide +kernel

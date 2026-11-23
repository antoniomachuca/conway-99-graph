import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2665 : search 178 [2015584, 6027914] 5 650 9 21 5 9 [9, 15] = [] := by
  decide +kernel

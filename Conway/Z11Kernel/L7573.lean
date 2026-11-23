import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7573 : search 177 [2015584, 5695274] 6 41690 4 0 5 9 [4, 11] = [] := by
  decide +kernel

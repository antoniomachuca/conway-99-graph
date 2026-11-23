import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3786 : search 178 [2015584, 2671274] 5 3242 7 17 5 9 [7, 9] = [] := by
  decide +kernel

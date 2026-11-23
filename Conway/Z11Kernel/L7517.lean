import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7517 : search 176 [2015584, 2124794] 7 105194 5 15 5 9 [5, 3] = [] := by
  decide +kernel

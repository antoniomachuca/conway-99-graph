import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6805 : search 175 [2015584, 2346194] 8 117074 5 13 5 9 [5, 7] = [] := by
  decide +kernel

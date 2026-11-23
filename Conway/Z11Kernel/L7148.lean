import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7148 : search 176 [2015584, 4036394] 7 13178 6 12 5 9 [6, 12] = [] := by
  decide +kernel

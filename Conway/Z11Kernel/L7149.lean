import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7149 : search 176 [2015584, 4036394] 7 59834 5 11 5 9 [5, 10] = [] := by
  decide +kernel

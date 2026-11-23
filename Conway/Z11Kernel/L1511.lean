import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1511 : search 187 [2015844] 4 232 7 11 5 9 [8] = [] := by
  decide +kernel

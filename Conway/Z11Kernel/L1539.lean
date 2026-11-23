import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1539 : search 184 [2015844] 7 9124 5 9 5 9 [5] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1565 : search 185 [2015844] 6 2644 5 7 5 9 [5] = [] := by
  decide +kernel

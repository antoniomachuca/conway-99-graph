import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1550 : search 180 [2015844, 3974884] 3 153 6 4 5 9 [3, 3] = [] := by
  decide +kernel

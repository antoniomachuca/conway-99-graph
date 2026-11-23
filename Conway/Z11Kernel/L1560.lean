import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1560 : search 183 [2015844] 8 343492 2 4 5 9 [2] = [] := by
  decide +kernel

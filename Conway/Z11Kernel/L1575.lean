import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1575 : search 187 [2015844] 4 268 6 10 5 9 [5] = [] := by
  decide +kernel

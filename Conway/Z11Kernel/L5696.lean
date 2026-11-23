import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5696 : search 175 [2015584, 2164754] 8 298514 5 17 5 9 [5, 5] = [] := by
  decide +kernel

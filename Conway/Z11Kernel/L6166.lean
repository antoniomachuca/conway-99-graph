import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6166 : search 178 [2015584, 5696354] 5 4322 7 17 5 9 [7, 5] = [] := by
  decide +kernel

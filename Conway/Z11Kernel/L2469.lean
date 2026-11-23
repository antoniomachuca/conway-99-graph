import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2469 : search 179 [2015584, 4357154] 4 938 6 8 5 9 [4, 18] = [] := by
  decide +kernel

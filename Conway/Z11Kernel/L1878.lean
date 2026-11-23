import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1878 : search 179 [57584, 4060599] 4 75 9 19 5 9 [7, 13] = [] := by
  decide +kernel

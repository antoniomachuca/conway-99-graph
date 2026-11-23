import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1117 : search 180 [345264, 3696424] 3 2 12 30 5 9 [20, 14] = [] := by
  decide +kernel

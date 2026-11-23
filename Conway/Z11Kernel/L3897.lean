import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3897 : search 175 [2015584, 2593514] 8 709562 2 6 5 9 [2, 0] = [] := by
  decide +kernel

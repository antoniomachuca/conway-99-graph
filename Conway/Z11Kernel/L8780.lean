import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8780 : search 187 [2015584] 4 254 10 28 5 9 [9] = [] := by
  decide +kernel

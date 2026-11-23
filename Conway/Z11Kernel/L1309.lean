import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1309 : search 178 [345264, 2334364] 5 5408 6 12 5 9 [6, 6] = [] := by
  decide +kernel

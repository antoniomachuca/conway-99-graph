import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1267 : search 178 [345264, 3701644] 5 224 10 28 5 9 [14, 10] = [] := by
  decide +kernel

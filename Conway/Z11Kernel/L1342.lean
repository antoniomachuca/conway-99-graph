import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1342 : search 179 [345264, 3928444] 4 296 8 22 5 9 [10, 8] = [] := by
  decide +kernel

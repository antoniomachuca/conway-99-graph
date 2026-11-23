import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2137 : search 179 [336194, 4255024] 4 80 9 23 5 9 [8, 11] = [] := by
  decide +kernel

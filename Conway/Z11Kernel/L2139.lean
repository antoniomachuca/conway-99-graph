import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2139 : search 178 [336194, 4255024] 5 296 8 22 5 9 [6, 10] = [] := by
  decide +kernel

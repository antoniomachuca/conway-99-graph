import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2147 : search 180 [336194, 4255024] 3 152 7 9 5 9 [4, 9] = [] := by
  decide +kernel

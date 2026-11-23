import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2311 : search 178 [336194, 5374984] 5 80 9 23 5 9 [8, 11] = [] := by
  decide +kernel

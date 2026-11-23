import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2328 : search 177 [336194, 5374984] 6 27296 3 5 5 9 [2, 5] = [] := by
  decide +kernel

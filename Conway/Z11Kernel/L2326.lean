import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2326 : search 177 [336194, 5374984] 6 11744 5 13 5 9 [4, 7] = [] := by
  decide +kernel

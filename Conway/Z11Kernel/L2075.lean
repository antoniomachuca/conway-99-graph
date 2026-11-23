import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2075 : search 177 [336194, 2350984] 6 512 7 19 5 9 [4, 11] = [] := by
  decide +kernel

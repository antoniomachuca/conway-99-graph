import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2304 : search 182 [336194] 9 2015752 2 8 5 9 [0] = [] := by
  decide +kernel

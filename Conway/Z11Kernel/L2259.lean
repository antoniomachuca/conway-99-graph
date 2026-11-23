import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2259 : search 179 [336194, 3470944] 4 728 6 14 5 9 [2, 8] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1186 : search 179 [345264, 3702724] 4 656 8 20 5 9 [10, 11] = [] := by
  decide +kernel

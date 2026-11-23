import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2641 : search 186 [2015584] 5 6482 7 5 5 9 [7] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2647 : search 184 [2015584] 7 9290 9 27 5 9 [9] = [] := by
  decide +kernel

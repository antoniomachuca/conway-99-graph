import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2634 : search 179 [2015584, 4039634] 4 506 8 20 5 9 [6, 18] = [] := by
  decide +kernel

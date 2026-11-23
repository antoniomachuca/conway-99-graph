import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8781 : search 187 [2015584] 4 470 9 25 5 9 [8] = [] := by
  decide +kernel

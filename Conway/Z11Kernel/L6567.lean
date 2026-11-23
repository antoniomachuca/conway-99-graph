import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6567 : search 176 [2015584, 3946754] 7 149474 5 15 5 9 [5, 8] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6343 : search 177 [2015584, 4218914] 6 1730 9 25 5 9 [9, 11] = [] := by
  decide +kernel

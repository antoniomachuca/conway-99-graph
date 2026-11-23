import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2810 : search 171 [2015584, 4122794, 3939194] 5 2707 7 19 5 9 [7, 17, 11] = [] := by
  decide +kernel

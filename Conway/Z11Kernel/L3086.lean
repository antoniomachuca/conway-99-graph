import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3086 : search 177 [2015584, 7382234] 6 34346 3 1 5 9 [3, 7] = [] := by
  decide +kernel

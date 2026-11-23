import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3726 : search 171 [2015584, 5470634, 2591354] 5 4435 4 8 5 9 [4, 8, 8] = [] := by
  decide +kernel

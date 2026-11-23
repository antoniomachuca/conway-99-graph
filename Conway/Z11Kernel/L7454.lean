import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7454 : search 171 [2015584, 2591354, 5470634] 5 3079 5 13 5 9 [5, 9, 11] = [] := by
  decide +kernel

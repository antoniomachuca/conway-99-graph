import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7449 : search 171 [2015584, 2591354, 5470634] 5 3943 6 14 5 9 [6, 14, 10] = [] := by
  decide +kernel

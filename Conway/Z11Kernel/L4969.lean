import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4969 : search 171 [2015584, 3765314, 4296674] 5 2677 7 21 5 9 [7, 16, 12] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2680 : search 172 [2015584, 6027914, 2034074] 4 115 9 23 5 9 [9, 19, 17] = [] := by
  decide +kernel

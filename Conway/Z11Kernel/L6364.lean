import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6364 : search 172 [2015584, 4218914, 3843074] 4 517 7 19 5 9 [7, 14, 14] = [] := by
  decide +kernel

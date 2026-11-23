import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4831 : search 176 [2015584, 3843074] 7 66530 4 12 5 9 [4, 3] = [] := by
  decide +kernel

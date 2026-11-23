import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3312 : search 176 [2015584, 7110074] 7 18794 5 13 5 9 [5, 7] = [] := by
  decide +kernel

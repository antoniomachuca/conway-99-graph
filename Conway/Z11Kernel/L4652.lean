import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4652 : search 179 [2015584, 7342274] 4 74 10 24 5 9 [8, 18] = [] := by
  decide +kernel

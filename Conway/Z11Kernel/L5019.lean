import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5019 : search 176 [2015584, 2365634] 7 144290 4 8 5 9 [4, 5] = [] := by
  decide +kernel

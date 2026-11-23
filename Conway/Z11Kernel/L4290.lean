import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4290 : search 176 [2015584, 4354994] 7 21170 4 6 5 9 [4, 10] = [] := by
  decide +kernel

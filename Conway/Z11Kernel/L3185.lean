import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3185 : search 178 [2015584, 4116314] 5 4538 6 12 5 9 [6, 9] = [] := by
  decide +kernel

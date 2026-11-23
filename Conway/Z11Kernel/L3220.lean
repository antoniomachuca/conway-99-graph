import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3220 : search 176 [2015584, 7343354] 7 65450 4 12 5 9 [4, 6] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_7381 : search 176 [2015584, 5390714] 7 105194 5 15 5 9 [5, 7] = [] := by
  decide +kernel

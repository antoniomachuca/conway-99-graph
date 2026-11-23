import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3933 : search 175 [2015584, 2126954] 8 336314 5 17 5 9 [5, 5] = [] := by
  decide +kernel

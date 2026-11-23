import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3956 : search 176 [2015584, 2126954] 7 149690 4 10 5 9 [4, 0] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3934 : search 175 [2015584, 2126954] 8 616250 4 14 5 9 [4, 4] = [] := by
  decide +kernel

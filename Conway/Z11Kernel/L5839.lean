import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5839 : search 175 [2015584, 5158514] 8 663986 3 13 5 9 [3, 3] = [] := by
  decide +kernel

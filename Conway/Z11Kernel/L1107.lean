import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1107 : search 185 [345264] 6 2824 5 7 5 9 [4] = [] := by
  decide +kernel

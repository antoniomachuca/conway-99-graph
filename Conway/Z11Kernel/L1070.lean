import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1070 : search 184 [345264] 7 55960 4 8 5 9 [3] = [] := by
  decide +kernel

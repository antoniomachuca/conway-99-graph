import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1256 : search 184 [345264] 7 15820 4 6 5 9 [2] = [] := by
  decide +kernel

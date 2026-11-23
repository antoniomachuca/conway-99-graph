import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1230 : search 184 [345264] 7 8044 5 9 5 9 [4] = [] := by
  decide +kernel

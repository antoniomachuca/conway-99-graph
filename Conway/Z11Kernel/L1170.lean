import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1170 : search 180 [345264, 2341924] 3 80 9 23 5 9 [12, 9] = [] := by
  decide +kernel

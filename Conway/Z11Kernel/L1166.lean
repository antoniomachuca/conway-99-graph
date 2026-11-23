import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1166 : search 179 [345264, 2341924] 4 440 9 25 5 9 [12, 11] = [] := by
  decide +kernel

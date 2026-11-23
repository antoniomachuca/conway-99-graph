import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1243 : search 178 [345264, 2340844] 5 1520 9 27 5 9 [12, 10] = [] := by
  decide +kernel

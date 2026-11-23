import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1250 : search 179 [345264, 2340844] 4 872 7 13 5 9 [8, 7] = [] := by
  decide +kernel

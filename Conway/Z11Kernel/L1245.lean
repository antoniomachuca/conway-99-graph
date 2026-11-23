import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1245 : search 178 [345264, 2340844] 5 4112 7 19 5 9 [8, 10] = [] := by
  decide +kernel

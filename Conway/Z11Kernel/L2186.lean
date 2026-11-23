import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2186 : search 178 [336194, 3710704] 5 4184 5 13 5 9 [3, 7] = [] := by
  decide +kernel

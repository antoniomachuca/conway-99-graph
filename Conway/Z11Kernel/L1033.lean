import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1033 : search 178 [345264, 345244] 5 4118 6 16 5 9 [4, 4] = [] := by
  decide +kernel

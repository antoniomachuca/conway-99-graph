import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1053 : search 179 [345264, 345244] 4 518 6 16 5 9 [4, 4] = [] := by
  decide +kernel

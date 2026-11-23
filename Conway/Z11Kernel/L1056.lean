import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1056 : search 180 [345264, 345244] 3 158 6 6 5 9 [4, 4] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_5160 : search 171 [2015584, 4342034, 3719954] 5 6565 4 0 5 9 [4, 8, 8] = [] := by
  decide +kernel

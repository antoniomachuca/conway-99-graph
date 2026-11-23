import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6022 : search 171 [2015584, 3719954, 4342034] 5 85 9 25 5 9 [9, 18, 18] = [] := by
  decide +kernel

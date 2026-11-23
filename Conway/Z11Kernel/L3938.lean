import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3938 : search 174 [2015584, 2126954] 9 4255418 1 5 5 9 [1, 1] = [] := by
  decide +kernel

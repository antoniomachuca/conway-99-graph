import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6160 : search 172 [2015584, 5696354, 2365634] 4 85 9 25 5 9 [9, 18, 18] = [] := by
  decide +kernel

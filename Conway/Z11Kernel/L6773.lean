import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6773 : search 176 [2015584, 3745874] 7 210386 3 1 5 9 [3, 3] = [] := by
  decide +kernel

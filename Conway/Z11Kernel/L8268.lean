import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8268 : search 177 [2015584, 2578394] 6 17066 8 24 5 9 [8, 10] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6896 : search 176 [2015584, 2307314] 7 15986 8 22 5 9 [8, 10] = [] := by
  decide +kernel

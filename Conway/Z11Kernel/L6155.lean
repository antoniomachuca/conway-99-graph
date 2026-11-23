import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6155 : search 175 [2015584, 5696354] 8 406082 2 4 5 9 [2, 5] = [] := by
  decide +kernel

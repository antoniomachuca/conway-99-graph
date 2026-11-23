import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4587 : search 175 [2015584, 4115234] 8 307586 3 7 5 9 [3, 6] = [] := by
  decide +kernel

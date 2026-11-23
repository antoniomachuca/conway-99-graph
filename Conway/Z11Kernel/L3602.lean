import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_3602 : search 174 [2015584, 2366714] 9 4015658 1 5 5 9 [1, 1] = [] := by
  decide +kernel

import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8173 : search 171 [2015584, 4016954, 4045034] 5 2647 7 19 5 9 [7, 11, 17] = [] := by
  decide +kernel
